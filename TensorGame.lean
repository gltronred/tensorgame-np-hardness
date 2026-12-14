module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Binary TensorGame and graph 3-colorability

Lean 4.36.0 with mathlib v4.36.0. The main theorem is TG.Stream.reduction.
The file is self-contained apart from the Mathlib imports above.

* TG.Game is the length decision predicate with the zero column excluded.
* TG.Frame.extract is the algebraic implication for an arbitrary decomposition.
* TG.certificate includes the input promise and explicit bounds.
* TG.Stream.reduction also verifies the uniform output rule and its probe count.

Graph 3-colorability as an NP-hard source and the interpretation of the
fixed loops and probes as bit complexity are explained in the accompanying proof.
-/

@[expose] public section

/-! ## 1. The decision problem -/

/-!
Shared notation. A column is one binary move. We use row indexing for
decompositions, with an explicit finite type of column positions.
-/
namespace TG

abbrev F := ZMod 2

def moment {J : Type} [Fintype J] {I : Type} (R : I → J → F)
    (i j k : I) := ∑ t, R i t * R j t * R k t

def Game {I : Type} (S : I → I → I → F) (budget : ℕ) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ budget) (R : I → Fin k → F),
    (∀ t, ∃ i, R i t ≠ 0) ∧ ∀ i j l, moment R i j l = S i j l

end TG

/-! ## 2. Formal differentiation -/

/-!
Generic coefficients with formal partial derivatives. We construct the
derivatives by substituting t_j + ε [i=j] in the dual numbers, ε² = 0.
-/
namespace TG
open TrivSqZeroExt MvPolynomial
open scoped nonZeroDivisors
noncomputable section

structure Parameters (X : Type) [DecidableEq X] (K : Type) [Field K] where
  e : F →+* K
  t : X → K
  D : X → K →+ K
  prod : ∀ i a b, D i (a*b) = D i a * b + a * D i b
  const : ∀ i c, D i (e c) = 0
  var : ∀ i j, D i (t j) = if i = j then 1 else 0

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 75000 in
theorem generic (X : Type) [DecidableEq X] :
    ∃ (K : Type) (_ : Field K), Nonempty (Parameters X K) := by
  let P := MvPolynomial X F
  let K := FractionRing P
  let a := algebraMap P K
  let c : F →+* K := a.comp MvPolynomial.C
  let t (j : X) := a (MvPolynomial.X j)
  let H := TrivSqZeroExt K K
  let pr : H →+* K := (fstHom K K K).toRingHom
  let inc : K →+* H := algebraMap K H
  let g (i j : X) : H := ⟨t j, if i = j then 1 else 0⟩
  let b (i : X) : P →+* H := eval₂Hom (S₁ := H) (R := F) (inc.comp c)
    (g i)
  have proj (i : X) : pr.comp (b i) = a := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, b]; erw [eval₂Hom_C]
      rfl
    · simp only [RingHom.comp_apply, b]; erw [eval₂Hom_X']
      rfl
  have units (i : X) (s : P⁰) : IsUnit (b i s) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    change IsUnit ((pr.comp (b i)) s)
    rw [proj]
    exact IsLocalization.map_units K s
  let f (i : X) : K →+* H := IsLocalization.lift (units i)
  have extB (i : X) (p : P) : f i (a p) = b i p := IsLocalization.lift_eq (units i) p
  have hf (i : X) (x : K) : (f i x).fst = x := by
    have eq : pr.comp (f i) = RingHom.id K := by
      apply IsLocalization.ringHom_ext P⁰
      apply RingHom.ext
      intro p
      change pr (f i (a p)) = a p
      rw [extB]
      exact DFunLike.congr_fun (proj i) p
    exact DFunLike.congr_fun eq x
  let d (i : X) : K →+ K :=
    (sndHom K K).toAddMonoidHom.comp (f i).toAddMonoidHom
  refine ⟨K, inferInstance, ⟨⟨c, t, d, ?_, ?_, ?_⟩⟩⟩
  · intro i x y
    change (f i (x*y)).snd = (f i x).snd * y + x * (f i y).snd
    rw [map_mul, snd_mul, hf, hf]
    change x * (f i y).snd + (f i x).snd * y = _
    rw [add_comm]
  · intro i r
    change (f i (a (MvPolynomial.C r))).snd = 0
    rw [extB]
    unfold b
    erw [eval₂Hom_C]
    rfl
  · intro i j
    change (f i (a (MvPolynomial.X j))).snd = _
    rw [extB]
    unfold b
    erw [eval₂Hom_X']
    rfl
end
end TG

/-! ## 3. Algebraic lifts -/

/-!
Extending first-order variations across algebraic parameters. No
separability is assumed. Holding one parameter fixed costs at most one
linear equation, from its minimal polynomial.
-/
namespace TG
open TrivSqZeroExt Polynomial
noncomputable section
variable {B K : Type} [Field B] [Field K]

structure Jet (e : B →+* K) where
  d : B →+ K
  prod : ∀ a b, d (a*b) = d a * e b + e a * d b

namespace Jet
variable {e : B →+* K}

lemma zeroOne (D : Jet e) : D.d 1 = 0 := by
  have E := D.prod 1 1
  simp at E
  exact E

def combine (D E : Jet e) (u v : K) : Jet e where
  d := u • D.d + v • E.d
  prod := by intros; simp [D.prod,E.prod]; ring

@[simp] lemma combine_d (D E : Jet e) (u v : K) (x : B) :
    (combine D E u v).d x = u * D.d x + v * E.d x := rfl

def hom (D : Jet e) : B →+* TrivSqZeroExt K K :=
  { toFun := fun x => ⟨e x, D.d x⟩
    map_zero' := by simp; rfl
    map_one' := by simp [zeroOne]; rfl
    map_add' := by intros; simp; rfl
    map_mul' := by
      intro a b
      apply TrivSqZeroExt.ext
      · exact map_mul e a b
      · change D.d (a*b) = e a * D.d b + D.d a * e b
        rw [prod, add_comm] }

def eps0 (r : K) : TrivSqZeroExt K K := ⟨r,0⟩
def test (D : Jet e) (r : K) (q : B[X]) : K := (q.eval₂ D.hom (eps0 r)).snd

lemma test_combo (D E : Jet e) (r : K) (q : B[X]) (u v : K) :
    (combine D E u v).test r q = u * D.test r q + v * E.test r q := by
  suffices H : (q.eval₂ (combine D E u v).hom (eps0 r)).snd =
      u * (q.eval₂ D.hom (eps0 r)).snd + v * (q.eval₂ E.hom (eps0 r)).snd from H
  induction q using Polynomial.induction_on with
  | C a => simp only [eval₂_C]; rfl
  | add p q hp hq => simp only [eval₂_add, snd_add,hp,hq]; ring
  | monomial n a ih =>
    have H (w : TrivSqZeroExt K K) : (w * eps0 r).snd = w.snd * r := by
      rw [snd_mul]; change w.fst * 0 + w.snd * r = _; simp
    simp only [pow_succ, ← mul_assoc, eval₂_mul, eval₂_X, H] at *
    rw [ih]; ring

lemma lift (q : B[X]) (r : K) (h : q.eval₂ e r = 0) (D : Jet e)
    (ht : D.test r q = 0) [Fact (Irreducible q)] :
    ∃ E : Jet (AdjoinRoot.lift e r h),
      (∀ a, E.d (AdjoinRoot.of q a) = D.d a) ∧ E.d (AdjoinRoot.root q) = 0 := by
  let pr := (fstHom K K K).toRingHom
  have ev (f : B[X]) : pr (f.eval₂ D.hom (eps0 r)) = f.eval₂ e r := by
    rw [Polynomial.hom_eval₂]
    rfl
  have hr : q.eval₂ D.hom (eps0 r) = 0 :=
    TrivSqZeroExt.ext ((ev q).trans h) ht
  let g := AdjoinRoot.lift D.hom (eps0 r) hr
  have proj (x : AdjoinRoot q) : (g x).fst = AdjoinRoot.lift e r h x := by
    obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
    unfold g
    rw [AdjoinRoot.lift_mk, AdjoinRoot.lift_mk]
    exact ev f
  let d := (sndHom K K).toAddMonoidHom.comp g.toAddMonoidHom
  have hd (x) : d x = (g x).snd := rfl
  have rule (a b) : d (a*b) = d a * AdjoinRoot.lift e r h b + AdjoinRoot.lift e r h a * d b := by
    simp only [hd, map_mul, snd_mul, proj]
    rw [add_comm]; rfl
  refine ⟨⟨d,rule⟩, ?_, ?_⟩
  · intro a
    change (g _).snd = _
    unfold g; rw [AdjoinRoot.lift_of]; rfl
  · change (g _).snd = 0
    unfold g; rw [AdjoinRoot.lift_root]; rfl
end Jet
end
end TG

/-! ## 4. First-order variations -/

/-! Variations of a rational function field with one or two elements fixed. -/
namespace TG
noncomputable section
open Polynomial
variable {B K I : Type} [Field B] [Field K]

def Free (e : B →+* K) (z : I → B) : Prop :=
  ∀ f : I → K, ∃ D : Jet e, ∀ i, D.d (z i) = f i

def Flex2 (e : B →+* K) (z : I → B) (l : B) : Prop :=
  ∀ f g : I → K, ∃ (u v : K) (D : Jet e), (u ≠ 0 ∨ v ≠ 0) ∧ D.d l = 0 ∧
    ∀ i, D.d (z i) = u * f i + v * g i

def Flex3 (e : B →+* K) (z : I → B) (l m : B) : Prop :=
  ∀ f g h : I → K, ∃ (u v w : K) (D : Jet e), (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
    D.d l = 0 ∧ D.d m = 0 ∧ ∀ i, D.d (z i) = u * f i + v * g i + w * h i

lemma kill (a b : K) : ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧ u * a + v * b = 0 := by
  by_cases h : a = 0
  · exact ⟨1,0,by simp [h]⟩
  · exact ⟨-b,a,Or.inr h,by ring⟩

lemma oneVar [Algebra B K] [Algebra.IsAlgebraic B K] (z : I → B)
    (fr : Free (algebraMap B K) z) (r : K) :
    ∃ (E : Type) (_ : Field E) (e : E →+* K) (y : I → E) (l : E),
      e l = r ∧ (∀ i, e (y i) = algebraMap B K (z i)) ∧ Flex2 e y l := by
  let q := minpoly B r
  have : Fact (Irreducible q) := ⟨minpoly.irreducible (Algebra.IsIntegral.isIntegral r)⟩
  have hr : q.eval₂ (algebraMap B K) r = 0 := minpoly.aeval B r
  refine ⟨AdjoinRoot q,inferInstance,AdjoinRoot.lift _ _ hr,fun i => AdjoinRoot.of q (z i),
    AdjoinRoot.root q, AdjoinRoot.lift_root hr, fun _ => AdjoinRoot.lift_of hr, ?_⟩
  intro f g
  obtain ⟨D,hD⟩ := fr f
  obtain ⟨E,hE⟩ := fr g
  obtain ⟨u,v,ne,zero⟩ := kill (D.test r q) (E.test r q)
  obtain ⟨L,hl,hz⟩ := Jet.lift q r hr (D.combine E u v) (by rwa [Jet.test_combo])
  exact ⟨u,v,L,ne,hz,fun i => by rw [hl,Jet.combine_d,hD,hE]⟩

lemma twoVar [Algebra B K] [Algebra.IsAlgebraic B K] (z : I → B)
    (fr : Free (algebraMap B K) z) (r s : K) :
    ∃ (E : Type) (_ : Field E) (e : E →+* K) (y : I → E) (l m : E),
      e l = r ∧ e m = s ∧ (∀ i, e (y i) = algebraMap B K (z i)) ∧ Flex3 e y l m := by
  let q := minpoly B r
  have : Fact (Irreducible q) := ⟨minpoly.irreducible (Algebra.IsIntegral.isIntegral r)⟩
  have hr : q.eval₂ (algebraMap B K) r = 0 := minpoly.aeval B r
  let e := AdjoinRoot.lift _ _ hr
  let : Algebra (AdjoinRoot q) K := e.toAlgebra
  have : IsScalarTower B (AdjoinRoot q) K := IsScalarTower.of_algebraMap_eq fun _ =>
    (AdjoinRoot.lift_of hr).symm
  have : Algebra.IsAlgebraic (AdjoinRoot q) K :=
    Algebra.IsAlgebraic.tower_top (K := B) (AdjoinRoot q)
  let p := minpoly (AdjoinRoot q) s
  have : Fact (Irreducible p) := ⟨minpoly.irreducible (Algebra.IsIntegral.isIntegral s)⟩
  have hs : p.eval₂ e s = 0 := minpoly.aeval (AdjoinRoot q) s
  refine ⟨AdjoinRoot p,inferInstance,AdjoinRoot.lift _ _ hs,
    fun i => AdjoinRoot.of p (AdjoinRoot.of q (z i)),AdjoinRoot.of p (AdjoinRoot.root q),
    AdjoinRoot.root p,?_,AdjoinRoot.lift_root hs,?_,?_⟩
  · rw [AdjoinRoot.lift_of]; exact AdjoinRoot.lift_root hr
  · intro; rw [AdjoinRoot.lift_of]; exact AdjoinRoot.lift_of hr
  intro f g h
  obtain ⟨A,ha⟩ := fr f
  obtain ⟨D,hd⟩ := fr g
  obtain ⟨G,hg⟩ := fr h
  obtain ⟨a,b,ab,hab⟩ := kill (A.test r q) (D.test r q)
  obtain ⟨R,xr,yr⟩ := Jet.lift q r hr (A.combine D a b) (by rwa [Jet.test_combo])
  classical
  let J := if a = 0 then A else D
  obtain ⟨c,d,cd,hcd⟩ := kill (J.test r q) (G.test r q)
  obtain ⟨S,xs,ys⟩ := Jet.lift q r hr (J.combine G c d) (by rwa [Jet.test_combo])
  obtain ⟨u,v,uv,huv⟩ := kill (R.test s p) (S.test s p)
  obtain ⟨L,xl,yl⟩ := Jet.lift p s hs (R.combine S u v) (by rwa [Jet.test_combo])
  by_cases H : a = 0
  · have hb := ab.resolve_left (not_not.mpr H)
    refine ⟨v*c,u*b,v*d,L,?_,by rw [xl,Jet.combine_d,yr,ys]; simp,yl,?_⟩
    · rcases uv with U|V
      · exact Or.inr (Or.inl (mul_ne_zero U hb))
      · exact cd.imp (mul_ne_zero V) (fun d => Or.inr (mul_ne_zero V d))
    · intro i
      rw [xl,Jet.combine_d,xr,xs,Jet.combine_d,Jet.combine_d]
      simp only [J, ite_eq_left H, ha,hd,hg,H]; ring
  · refine ⟨u*a,u*b+v*c,v*d,L,?_,by rw [xl,Jet.combine_d,yr,ys]; simp,yl,?_⟩
    · by_cases U : u = 0
      · have hv := uv.resolve_left (not_not.mpr U)
        simp only [U,zero_mul,zero_add]
        exact Or.inr (cd.imp (mul_ne_zero hv) (mul_ne_zero hv))
      · exact Or.inl (mul_ne_zero U H)
    · intro i
      rw [xl,Jet.combine_d,xr,xs,Jet.combine_d,Jet.combine_d]
      simp only [J, ite_eq_right H, ha,hd,hg]; ring

theorem freeField (I : Type) [DecidableEq I] [Fintype I] :
    ∃ (B : Type) (_ : Field B) (z : I → B),
      CharP B 2 ∧ Free (algebraMap B (AlgebraicClosure B)) z := by
  obtain ⟨B,hB,⟨p⟩⟩ := generic I
  let e := algebraMap B (AlgebraicClosure B)
  have hc : CharP B 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
    (by simpa only [map_ofNat,map_zero] using congrArg p.e (CharTwo.two_eq_zero (R := F)))
  refine ⟨B,hB,p.t,hc,?_⟩
  intro f
  let d : B →+ AlgebraicClosure B := ∑ i, f i • (e.toAddMonoidHom.comp (p.D i))
  have hd (x) : d x = ∑ i, f i * e (p.D i x) := by
    simp [d]
  have h (x y) : d (x*y) = d x * e y + e x * d y := by
    simp only [hd, Finset.sum_mul,Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [p.prod,map_add,map_mul,map_mul]; ring
  refine ⟨⟨d,h⟩,fun i => ?_⟩
  change d _ = _
  rw [hd]; simp [p.var, apply_ite e]

end
end TG

/-! ## 5. Dimension of the orthogonal space -/

/-! Dimension estimates for the coordinate dot product, in any characteristic. -/
namespace TG
noncomputable section
open Module LinearMap.BilinForm
variable {K J : Type} [Field K] [Fintype J]

def dotForm (K J : Type) [Field K] [Fintype J] : LinearMap.BilinForm K (J → K) :=
  LinearMap.mk₂ K (fun x y => ∑ j, x j * y j)
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_assoc])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm])

lemma dotDim (U : Submodule K (J → K)) :
    finrank K ((dotForm K J).orthogonal U) = Fintype.card J - finrank K U := by
  have hn : (dotForm K J).Nondegenerate := by
    constructor
    · exact fun x h => dotProduct_eq_zero x h
    · intro x h
      exact dotProduct_eq_zero x (fun y => by rw [dotProduct_comm]; exact h y)
  rw [finrank_orthogonal hn U, finrank_pi]


lemma selfDual {M : Type} [Fintype M]
    (L : ((M → K) × (M → K)) →ₗ[K] (J → K))
    (inj : Function.Injective L)
    (iso : ∀ a b, (∑ j, L a j * L b j) = 0)
    (size : Fintype.card J ≤ 4 * Fintype.card M) :
    ∀ z : J → K, (∀ a, (∑ j, L a j * z j) = 0) → ∃ b, L b = z := by
  let U := LinearMap.range L
  have h : U ≤ (dotForm K J).orthogonal U := by
    rintro _ ⟨b, rfl⟩
    apply mem_orthogonal_iff.mpr
    rintro _ ⟨a, rfl⟩
    exact iso a b
  have eq : U = (dotForm K J).orthogonal U := by
    apply Submodule.eq_of_le_of_finrank_le h
    rw [dotDim]
    have rank : finrank K U = Fintype.card M + Fintype.card M := by
      rw [show U = LinearMap.range L from rfl, LinearMap.finrank_range_of_inj inj,
        finrank_prod, finrank_pi]
    omega
  intro z hz
  change z ∈ U
  rw [eq]
  apply mem_orthogonal_iff.mpr
  rintro _ ⟨a, rfl⟩
  exact hz a

end
end TG

/-! ## 6. Binary moments and their bilinear forms -/

/-! Marker rows, their scalar extensions and alternating forms. -/
namespace TG
set_option linter.unusedSectionVars false

theorem bit (x : F) : x = 0 ∨ x = 1 := by revert x; decide
@[simp] theorem bit_sq (x : F) : x * x = x := by rcases bit x with h|h <;> simp [h]

structure Frame (M X J : Type) [Fintype J] [DecidableEq M] where
  w : M → J → F
  x : X → J → F
  www : ∀ m n p, (∑ j, w m j * w n j * w p j) = 0
  wwx : ∀ m n i, (∑ j, w m j * w n j * x i j) = 0
  readout : ∀ n : M, ∃ i l : X, ∀ m,
    (∑ j, w m j * x i j * x l j) = if m = n then 1 else 0

noncomputable section
variable {M X J K : Type} [Fintype J] [DecidableEq M] [Fintype M]
  [DecidableEq X] [Fintype X] [Field K] [CharP K 2]
def inc (K : Type) [Field K] [CharP K 2] : F →+* K := ZMod.castHom (dvd_refl 2) K

def mix {I : Type} [Fintype I] (w : I → J → F) : (I → K) →ₗ[K] (J → K) :=
  { toFun := fun a j => ∑ i, a i * inc K (w i j)
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum] }

lemma mix_apply {I : Type} [Fintype I] (w : I → J → F) (a : I → K) (j : J) :
    mix w a j = ∑ i, a i * inc K (w i j) := rfl
@[simp] lemma mix_basis {I : Type} [Fintype I] [DecidableEq I] (w : I → J → F) (i : I) (j : J) :
    mix w (Pi.single i (1 : K)) j = inc K (w i j) := by simp [mix_apply, Pi.single_apply]

namespace Frame
variable (B : Frame M X J)

def A : (X → K) →ₗ[K] (M → K) →ₗ[K] (J → K) :=
  LinearMap.mk₂ K (fun a v => mix B.w v * mix B.x a)
    (by intros; rw [map_add, mul_add])
    (by intros; rw [map_smul, mul_smul_comm])
    (by intros; rw [map_add, add_mul])
    (by intros; rw [map_smul, smul_mul_assoc])

lemma AA (a b : X → K) (v w : M → K) :
    B.A a v ⬝ᵥ B.A b w = B.A b v ⬝ᵥ B.A a w := by
  apply Finset.sum_congr rfl
  intro j _
  change mix B.w v j * mix B.x a j * (mix B.w w j * mix B.x b j) =
    mix B.w v j * mix B.x b j * (mix B.w w j * mix B.x a j)
  ring

lemma WWf (a b : M → K) (f : J → K)
    (h : ∀ m n, (∑ j, inc K (B.w m j) * inc K (B.w n j) * f j) = 0) :
    (∑ j, mix B.w a j * mix B.w b j * f j) = 0 := by
  simp only [mix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro n _
  convert congrArg (fun z => a n * b m * z) (h m n) using 1
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  · simp

lemma WW (a b : M → K) : mix B.w a ⬝ᵥ mix B.w b = 0 := by
  have E := B.WWf a b (fun _ => 1) (by
    intro m n
    simpa only [map_sum, map_mul, map_zero, bit_sq, mul_one]
      using congrArg (inc K) (B.www m m n))
  simpa only [dotProduct,mul_one] using E

lemma WA (a : X → K) (u v : M → K) : mix B.w u ⬝ᵥ B.A a v = 0 := by
  change (∑ j, mix B.w u j * (mix B.w v j * mix B.x a j)) = 0
  simp_rw [← mul_assoc]
  apply B.WWf
  intro m n
  simp only [mix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have E := congrArg (inc K) (B.wwx m n i)
  simp only [map_sum, map_mul, map_zero] at E
  conv_rhs => rw [← mul_zero (a i), ← E, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros; ring

lemma AA0 (a : X → K) (u v : M → K) : B.A a u ⬝ᵥ B.A a v = 0 := by
  rw [← B.WA (a^2) u v]
  apply Finset.sum_congr rfl
  intro j _
  have he : mix B.x a j ^ 2 = mix B.x (a^2) j := by
    simp only [mix_apply, CharTwo.sum_sq, mul_pow, Pi.pow_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_two (inc K _), ← map_mul, bit_sq]
  change mix B.w u j * mix B.x a j * (mix B.w v j * mix B.x a j) =
    mix B.w u j * (mix B.w v j * mix B.x (a^2) j)
  rw [← he]; ring

def form (v : M → K) : LinearMap.BilinForm K (X → K) :=
  LinearMap.mk₂ K (fun a b => B.A a v ⬝ᵥ B.A b v)
    (by intros; simp [add_dotProduct])
    (by intros; simp [smul_dotProduct])
    (by intros; simp [dotProduct_add])
    (by intros; simp [dotProduct_smul])

lemma form_apply (v : M → K) (a b : X → K) : B.form v a b = B.A a v ⬝ᵥ B.A b v := rfl
@[simp] lemma alt (v : M → K) (a : X → K) : B.form v a a = 0 := B.AA0 a v v
lemma sym (v : M → K) (a b : X → K) : B.form v a b = B.form v b a := B.AA a b v v

lemma entry (v : M → K) (i l : X) :
    B.form v (Pi.single i 1) (Pi.single l 1) =
    ∑ m, v m ^ 2 * inc K (∑ j, B.w m j * B.x i j * B.x l j) := by
  have sq (j : J) : mix B.w v j ^ 2 = mix B.w (v^2) j := by
    simp only [mix_apply, CharTwo.sum_sq, mul_pow, Pi.pow_apply]
    apply Finset.sum_congr rfl
    intro m _
    rw [pow_two (inc K _), ← map_mul, bit_sq]
  have E (j : J) : B.A (Pi.single i 1) v j * B.A (Pi.single l 1) v j =
      mix B.w (v^2) j * inc K (B.x i j) * inc K (B.x l j) := by
    change mix B.w v j * mix B.x (Pi.single i 1) j * (mix B.w v j * mix B.x (Pi.single l 1) j) = _
    rw [mix_basis,mix_basis,← sq]; ring
  simp only [form_apply,dotProduct,E,mix_apply,Finset.sum_mul, map_sum, map_mul, Finset.mul_sum,
    Pi.pow_apply, mul_assoc]
  rw [Finset.sum_comm]

lemma pivot (n : M) : ∃ i l : X, ∀ v : M → K,
    B.form v (Pi.single i 1) (Pi.single l 1) = v n ^ 2 := by
  obtain ⟨i,l,h⟩ := B.readout n
  refine ⟨i,l,fun v => ?_⟩
  rw [entry]
  simp [h, apply_ite (inc K)]

lemma mix_inj (v : M → K) (hv : mix B.w v = 0) : v = 0 := by
  funext n
  obtain ⟨i,l,h⟩ := B.pivot (K := K) n
  have he (a : X → K) : B.A a v = 0 := by change mix B.w v * _ = 0; rw [hv,zero_mul]
  have := h v
  rw [form_apply,he,zero_dotProduct] at this
  exact eq_zero_of_pow_eq_zero this.symm

def bad (s : X → K) (v : M → K) : Prop := ∃ u, B.A s v = mix B.w u

end Frame
end
end TG

/-! ## 7. Differentiating a relation -/

/-! Differentiating a pencil kernel relation. -/
namespace TG
set_option linter.unusedSectionVars false
noncomputable section
variable {M X J K E : Type} [Fintype J] [DecidableEq M] [Fintype M]
  [DecidableEq X] [Fintype X] [Field K] [CharP K 2] [Field E] [CharP E 2]
variable {e : E →+* K}

lemma map_inc (e : E →+* K) (x : F) : e (inc E x) = inc K x := by
  rcases bit x with h|h <;> simp [h]
lemma d_inc (D : Jet e) (x : F) : D.d (inc E x) = 0 := by
  rcases bit x with h|h <;> simp [h,D.zeroOne]

lemma map_mix {I : Type} [Fintype I] (e : E →+* K) (w : I → J → F) (a : I → E) (j : J) :
    e (mix w a j) = mix w (e ∘ a) j := by simp [mix_apply, map_sum,map_inc]
lemma d_mix {I : Type} [Fintype I] (D : Jet e) (w : I → J → F) (a : I → E) (j : J) :
    D.d (mix w a j) = mix w (D.d ∘ a) j := by simp [mix_apply, map_sum,D.prod,map_inc,d_inc]

namespace Frame
variable (B : Frame M X J)
lemma A_apply (a : X → K) (v : M → K) (j : J) :
    B.A a v j = mix B.w v j * mix B.x a j := rfl
lemma mapA (e : E →+* K) (a : X → E) (v : M → E) (j : J) :
    e (B.A a v j) = B.A (e ∘ a) (e ∘ v) j := by rw [A_apply,map_mul,map_mix,map_mix]; rfl

lemma tangent (D : Jet e) {s : X → E} {v : M → E} (h : B.bad s v) (x : X → K) :
    B.form (e ∘ v) (D.d ∘ s) x = 0 := by
  obtain ⟨u,hu⟩ := h
  have he : B.A (e ∘ s) (e ∘ v) = mix B.w (e ∘ u) := by
    funext j
    rw [← mapA,hu,map_mix]
  have hd : B.A (e ∘ s) (D.d ∘ v) + B.A (D.d ∘ s) (e ∘ v) = mix B.w (D.d ∘ u) := by
    funext j
    have H := congrArg D.d (congrFun hu j)
    rw [A_apply,D.prod,d_mix,d_mix,d_mix,map_mix,map_mix] at H
    exact H
  have H := congrArg (fun y => y ⬝ᵥ B.A x (e ∘ v)) hd
  simp only [add_dotProduct, B.WA] at H
  rw [B.AA (e ∘ s),he,dotProduct_comm _ (mix B.w _),B.WA, zero_add] at H
  exact H

lemma mapForm (e : E →+* K) (v : M → E) (a b : X → E) :
    e (B.form v a b) = B.form (e ∘ v) (e ∘ a) (e ∘ b) := by
  simp only [form_apply,dotProduct,map_sum,map_mul,mapA]

lemma dForm (D : Jet e) (v : M → E) (a b : X → E) :
    D.d (B.form v a b) = B.form (e ∘ v) (D.d ∘ a) (e ∘ b) +
      B.form (e ∘ v) (e ∘ a) (D.d ∘ b) := by
  simp only [form_apply,dotProduct,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [A_apply,D.prod,d_mix,map_mul,map_mix]
  generalize mix B.w (D.d ∘ v) j = r
  generalize mix B.w (e ∘ v) j = t
  generalize mix B.x (e ∘ a) j = x
  generalize mix B.x (e ∘ b) j = y
  generalize mix B.x (D.d ∘ a) j = dx
  generalize mix B.x (D.d ∘ b) j = dy
  linear_combination (r*t*x*y) * (CharTwo.two_eq_zero (R := K))

lemma detect {v : M → K} (hv : v ≠ 0) : ∃ i j : X → K, B.form v i j ≠ 0 := by
  obtain ⟨n,hn⟩ := Function.ne_iff.mp hv
  obtain ⟨i,j,h⟩ := B.pivot (K := K) n
  exact ⟨Pi.single i 1,Pi.single j 1,by rw [h]; exact pow_ne_zero 2 hn⟩

lemma projectBad (e : E →+* K) {s : X → E} {v : M → K}
    (h : B.bad (e ∘ s) v) (n : M) (hn : v n ≠ 0) :
    ∃ w : M → E, B.bad s w ∧ w n = 1 ∧ ∀ i, v i = 0 → w i = 0 := by
  let : Algebra E K := e.toAlgebra
  obtain ⟨L,hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap E K)
    (LinearMap.ker_eq_bot.mpr e.injective)
  let f : K →ₗ[E] E := L.comp (LinearMap.mulLeft E ((v n)⁻¹))
  have fe (x : K) (y : E) : f (x * e y) = f x * y := by
    rw [mul_comm,mul_comm (f x)]
    exact f.map_smul y x
  have fm (w : M → K) (j : J) : f (mix B.w w j) = mix B.w (f ∘ w) j := by
    simp only [mix_apply, map_sum,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_inc e,fe]
  refine ⟨f ∘ v,?_,?_,fun i hi => by simp [hi]⟩
  · obtain ⟨u,hu⟩ := h
    refine ⟨f ∘ u,funext fun j => ?_⟩
    rw [← fm,← hu,A_apply,A_apply,← map_mix,fe,fm]
  · change L ((v n)⁻¹ * v n) = 1
    rw [inv_mul_cancel₀ hn]
    simpa using DFunLike.congr_fun hl 1

lemma bad_sub {s : X → K} {v w : M → K} (hv : B.bad s v) (hw : B.bad s w) (c : K) :
    B.bad s (v - c • w) := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hw
  exact ⟨a - c • b,by rw [map_sub,map_smul,ha,hb,map_sub,map_smul]⟩

end Frame
end
end TG

/-! ## 8. Generic lines and planes -/

/-! Lines avoid the rank-drop locus. On a generic plane the kernel
is at most one-dimensional and cuts out a decomposable two-form. -/
namespace TG
set_option linter.unusedSectionVars false
noncomputable section
variable {M X J K E : Type} [Fintype J] [DecidableEq M] [Fintype M]
  [DecidableEq X] [Fintype X] [Field K] [CharP K 2] [Field E] [CharP E 2]

abbrev Trio (X : Type) := Fin 3 × X
def vec {R : Type} (z : Trio X → R) (i : Fin 3) : X → R := fun x => z (i,x)
def triple {R : Type} (a b c : X → R) : Trio X → R :=
  fun p => if p.1 = 0 then a p.2 else if p.1 = 1 then b p.2 else c p.2

def pt (z : Trio X → E) (l m : E) : X → E := vec z 2 + l • vec z 0 + m • vec z 1
def line (z : Trio X → E) (i j : Fin 3) (l : E) : X → E := vec z i + l • vec z j

lemma map_pt (e : E →+* K) (z : Trio X → E) (l m : E) :
    e ∘ pt z l m = pt (e ∘ z) (e l) (e m) := by
  ext; simp [pt,vec]

namespace Frame
variable (B : Frame M X J) {e : E →+* K} {z : Trio X → E} {l m : E}

lemma independent2 {v : M → K} {i j : X → K} (h : B.form v i j ≠ 0)
    {r t : K} (H : ∀ x, B.form v (r • i + t • j) x = 0) : r = 0 ∧ t = 0 := by
  have H1 := H j
  have H2 := H i
  simp [B.sym v j i,h] at H1 H2
  exact ⟨H1,H2⟩

lemma avoidAux (flex : Flex2 e z l) (i j : Fin 3) (ne : j ≠ i) (v : M → E)
    (h : B.bad (line z i j l) v) : v = 0 := by
  by_contra hv
  have hn : e ∘ v ≠ 0 := fun hh => hv (funext fun n => e.injective
    ((congrFun hh n).trans (map_zero e).symm))
  obtain ⟨p,q,pq⟩ := B.detect hn
  obtain ⟨r,t,D,rt,dl,H⟩ := flex
    (fun u => if u.1 = i then p u.2 else 0) (fun u => if u.1 = i then q u.2 else 0)
  have he : D.d ∘ line z i j l = r • p + t • q := by
    funext x; simp [line,vec,D.prod,dl,H,ne]
  have H0 := B.tangent D h
  rw [he] at H0
  obtain ⟨r0,t0⟩ := B.independent2 pq H0
  simp [r0,t0] at rt

/-- Two pivot variations remove the two equations imposed by the parameters. -/
lemma move (flex : Flex3 e z l m) {v : M → E} (hv : B.bad (pt z l m) v)
    {i j : X → K} (hp : B.form (e ∘ v) i j ≠ 0) (a b c : X → K) :
    ∃ (D : Jet e) (u r t : K), u ≠ 0 ∧
      D.d ∘ vec z 0 = u • a ∧ D.d ∘ vec z 1 = u • b ∧
      D.d ∘ pt z l m = u • c + (r • i + t • j) := by
  obtain ⟨u,r,t,D,ne,dl,dm,H⟩ := flex (triple a b (c - e l • a - e m • b))
    (triple 0 0 i) (triple 0 0 j)
  have he : D.d ∘ pt z l m = u • c + (r • i + t • j) := by
    funext x
    simp [pt,vec,D.prod,dl,dm,H,triple]; ring
  refine ⟨D,u,r,t,?_,?_,?_,he⟩
  · intro hu
    have H0 := B.tangent D hv
    rw [he,hu,zero_smul,zero_add] at H0
    obtain ⟨hr,ht⟩ := B.independent2 hp H0
    simp [hu,hr,ht] at ne
  · ext; simp [vec,H,triple]
  · ext; simp [vec,H,triple]

lemma transverse (flex : Flex3 e z l m) {v : M → E} (hv : B.bad (pt z l m) v)
    (hn : v ≠ 0) : B.form (e ∘ v) (e ∘ vec z 0) (e ∘ vec z 1) ≠ 0 := by
  have hne : e ∘ v ≠ 0 := fun hh => hn (funext fun n => e.injective
    ((congrFun hh n).trans (map_zero e).symm))
  obtain ⟨i,j,hp⟩ := B.detect hne
  intro he
  rw [← mapForm] at he
  have H : B.form v (vec z 0) (vec z 1) = 0 := e.injective (he.trans (map_zero e).symm)
  have hb (x : X → K) : B.form (e ∘ v) x (e ∘ vec z 1) = 0 := by
    obtain ⟨D,u,r,t,hu,ha,hb,_⟩ := B.move flex hv hp x 0 0
    have h := B.dForm D v (vec z 0) (vec z 1)
    rw [H,map_zero,ha,hb,smul_zero,map_zero,add_zero] at h
    simpa [hu] using h.symm
  have H0 (x : X → E) : B.form v x (vec z 1) = 0 := by
    apply e.injective; rw [mapForm,map_zero,hb]
  obtain ⟨D,u,r,t,hu,_,hb',_⟩ := B.move flex hv hp 0 j 0
  have hx (x : X → E) : B.form (e ∘ v) (e ∘ x) j = 0 := by
    have h := B.dForm D v x (vec z 1)
    rw [H0,map_zero,hb,hb',zero_add] at h
    simpa [hu] using h.symm
  have Z (k : X) : B.form (e ∘ v) (Pi.single k 1) j = 0 := by
    have h : e ∘ (Pi.single k 1 : X → E) = Pi.single k 1 := by
      ext; simp [Pi.single_apply,apply_ite e]
    rw [← h,hx]
  apply hp
  have hsum : i = ∑ k, i k • (Pi.single k 1 : X → K) := by
    ext x; simp [Finset.sum_apply,Pi.single_apply]
  rw [hsum,map_sum,LinearMap.sum_apply]
  exact Finset.sum_eq_zero (fun k _ => by simp [Z])

lemma cover (flex : Flex3 e z l m) {v : M → E} (hv : B.bad (pt z l m) v)
    {i j : X → K} (hp : B.form (e ∘ v) i j ≠ 0) (x : X → K) :
    ∃ r t : K, ∀ w : M → E, B.bad (pt z l m) w →
      ∀ y, B.form (e ∘ w) x y = r * B.form (e ∘ w) i y + t * B.form (e ∘ w) j y := by
  obtain ⟨D,u,r,t,hu,_,_,he⟩ := B.move flex hv hp 0 0 x
  refine ⟨-r/u,-t/u, fun w hw y => ?_⟩
  have h := B.tangent D hw y
  rw [he] at h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  field_simp
  linear_combination h


lemma unique (flex : Flex3 e z l m) {v : M → E} (hv : B.bad (pt z l m) v)
    {n : M} (hn : v n ≠ 0) {w : M → E} (hw : B.bad (pt z l m) w) (h0 : w n = 0) : w = 0 := by
  obtain ⟨i,j,h⟩ := B.pivot (K := K) n
  let I : X → K := Pi.single i 1
  let J' : X → K := Pi.single j 1
  have hp : B.form (e ∘ v) I J' ≠ 0 := by
    rw [h]; simpa using hn
  have hz : B.form (e ∘ w) I J' = 0 := by rw [h]; simp [h0]
  have zero (x : X → K) : B.form (e ∘ w) x I = 0 ∧ B.form (e ∘ w) x J' = 0 := by
    obtain ⟨r,t,he⟩ := B.cover flex hv hp x
    rw [he w hw I,he w hw J',B.sym _ J' I]
    simp [hz]
  by_contra hne
  have he : e ∘ w ≠ 0 := fun hh => hne (funext fun k => e.injective
    ((congrFun hh k).trans (map_zero e).symm))
  obtain ⟨x,y,hxy⟩ := B.detect he
  obtain ⟨r,t,H⟩ := B.cover flex hv hp x
  apply hxy
  rw [H w hw y,B.sym _ I y,B.sym _ J' y,(zero y).1,(zero y).2]
  simp

def good (a b : X → K) (v : M → K) : Prop :=
  B.form v a b ≠ 0 ∧ ∀ x : X → K, ∃ r t : K, ∀ y : X → K,
    B.form v x y = r * B.form v a y + t * B.form v b y

lemma planeAux (flex : Flex3 e z l m) {v : M → K} (hv : B.bad (e ∘ pt z l m) v)
    (ne : v ≠ 0) : B.good (e ∘ vec z 0) (e ∘ vec z 1) v := by
  obtain ⟨n,hn⟩ := Function.ne_iff.mp ne
  obtain ⟨w,hw,wn,_⟩ := B.projectBad e hv n hn
  have wne : w ≠ 0 := fun h => one_ne_zero (wn.symm.trans (congrFun h n))
  have bw : B.bad (e ∘ pt z l m) (e ∘ w) := by
    obtain ⟨u,hu⟩ := hw
    exact ⟨e ∘ u,funext fun j => by rw [← mapA,hu,map_mix]⟩
  have H : v = v n • (e ∘ w) := by
    by_contra h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (sub_ne_zero.mpr h)
    obtain ⟨u,hu,uk,uz⟩ := B.projectBad e (B.bad_sub hv bw (v n)) k hk
    have H0 := B.unique flex hw (n := n) (by simp [wn]) hu (uz n (by simp [wn]))
    exact one_ne_zero (uk.symm.trans (congrFun H0 k))
  have hs (x y : X → K) : B.form v x y = (v n)^2 * B.form (e ∘ w) x y := by
    conv_lhs => rw [H, form_apply,map_smul,map_smul,smul_dotProduct,dotProduct_smul]
    simp only [form_apply, smul_eq_mul]; ring
  have ht := B.transverse flex hw wne
  refine ⟨by rw [hs]; exact mul_ne_zero (pow_ne_zero 2 hn) ht,fun x => ?_⟩
  obtain ⟨r,t,hr⟩ := B.cover flex hw ht x
  refine ⟨r,t,fun y => ?_⟩
  simp only [hs,hr w hw y]; ring

omit [CharP E 2] in
lemma charOf (e : E →+* K) : CharP E 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (e.injective
    (by rw [map_ofNat,map_zero,CharTwo.two_eq_zero]))

theorem genericPlane :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : IsAlgClosed K) (a b c : X → K),
      (∀ v, B.bad a v → v = 0) ∧ (∀ t : K, ∀ v, B.bad (b + t • a) v → v = 0) ∧
      (∀ r t : K, ∀ v, B.bad (c + r • a + t • b) v → v ≠ 0 → B.good a b v) := by
  classical
  obtain ⟨R,hR,u,hc,fr⟩ := freeField (Trio X)
  let L := AlgebraicClosure R
  let g := algebraMap R L
  let : CharP L 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
    (by simpa only [map_ofNat,map_zero] using congrArg g (CharTwo.two_eq_zero (R := R)))
  let Z := g ∘ u
  have avoid (i j : Fin 3) (ij : j ≠ i) (t : L) (v : M → L)
      (h : B.bad (vec Z i + t • vec Z j) v) : v = 0 := by
    obtain ⟨E,hE,e,y,l,hl,hy,flex⟩ := oneVar u fr t
    let : CharP E 2 := charOf e
    have H : e ∘ line y i j l = vec Z i + t • vec Z j := by
      ext; simp [line,vec,Z,hy,hl,g,L]
    rw [← H] at h
    by_contra hne
    obtain ⟨n,hn⟩ := Function.ne_iff.mp hne
    obtain ⟨w,hw,wn,_⟩ := B.projectBad e h n hn
    rw [B.avoidAux flex i j ij w hw] at wn
    exact zero_ne_one wn
  refine ⟨L,inferInstance,inferInstance,inferInstance,vec Z 0,vec Z 1,vec Z 2,
    fun v h => avoid 0 1 (by decide) 0 v (by simpa using h),avoid 1 0 (by decide),?_⟩
  intro r t v hv hn
  obtain ⟨E,hE,e,y,l,m,hl,hm,hy,flex⟩ := twoVar u fr r t
  let : CharP E 2 := charOf e
  have H : e ∘ y = Z := funext hy
  have hp : e ∘ pt y l m = vec Z 2 + r • vec Z 0 + t • vec Z 1 := by
    rw [map_pt,H,hl,hm]; rfl
  rw [← hp] at hv
  rw [← H]
  exact B.planeAux flex hv hn
end Frame
end
end TG

/-! ## 9. Joint eigenvectors -/

/-! An eigenvector argument over an algebraically closed field. -/
namespace TG
open Module
noncomputable section
variable {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

lemma eigIn (U : Submodule K V) (ne : ∃ v ∈ U, v ≠ 0) (P : End K V)
    (inv : ∀ v ∈ U, P v ∈ U) :
    ∃ (v : V) (r : K), v ∈ U ∧ v ≠ 0 ∧ P v = r • v := by
  let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr (U.ne_bot_iff.mpr ne)
  obtain ⟨r,h⟩ := End.exists_eigenvalue (P.restrict inv)
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  exact ⟨v,r,v.2, fun he => hv.2 (Subtype.ext he),
    congrArg Subtype.val hv.apply_eq_smul⟩

lemma common (U : Submodule K V) (ne : ∃ v ∈ U, v ≠ 0) (P Q : End K V)
    (ip : ∀ v ∈ U, P v ∈ U) (iq : ∀ v ∈ U, Q v ∈ U)
    (cm : ∀ v, P (Q v) = Q (P v)) :
    ∃ (v : V) (r t : K), v ∈ U ∧ v ≠ 0 ∧ P v = r • v ∧ Q v = t • v := by
  obtain ⟨v,r,hv,hn,he⟩ := eigIn U ne P ip
  let W := U ⊓ P.eigenspace r
  have inv : ∀ w ∈ W, Q w ∈ W := by
    intro w hw
    refine ⟨iq w hw.1, End.mem_eigenspace_iff.mpr ?_⟩
    rw [cm,End.mem_eigenspace_iff.mp hw.2,map_smul]
  obtain ⟨w,t,hw,nw,eq⟩ := eigIn W ⟨v,⟨hv,End.mem_eigenspace_iff.mpr he⟩,hn⟩ Q inv
  exact ⟨w,r,t,hw.1,nw,End.mem_eigenspace_iff.mp hw.2,eq⟩

/-- If every joint eigenvector is nonisotropic, the joint eigenvectors
meet the complement of every proper hyperplane. -/
lemma seeEig (S : LinearMap.BilinForm K V) (sur : Function.Surjective S)
    (P Q : End K V) (hp : ∀ v w, S (P v) w = S v (P w))
    (hq : ∀ v w, S (Q v) w = S v (Q w))
    (cm : ∀ v, P (Q v) = Q (P v))
    (nz : ∀ (v : V) (r t : K), v ≠ 0 → P v = r • v → Q v = t • v → S v v ≠ 0)
    (f : V →ₗ[K] K) (nf : f ≠ 0) :
    ∃ (v : V) (r t : K), f v ≠ 0 ∧ P v = r • v ∧ Q v = t • v := by
  classical
  by_contra h
  let U : Submodule K V :=
    { carrier := {x | ∀ v : V, ∀ r t : K, P v = r • v → Q v = t • v → S x v = 0}
      zero_mem' := by intros v r t _ _; simp
      add_mem' := by
        intro x y hx hy v r t hv hw
        simp [hx v r t hv hw,hy v r t hv hw]
      smul_mem' := by
        intro c x hx v r t hv hw
        simp [hx v r t hv hw] }
  obtain ⟨x,hx⟩ := sur f
  have ne : ∃ v ∈ U, v ≠ 0 := by
    refine ⟨x,?_,fun he => nf (by rw [← hx,he,map_zero])⟩
    intro v r t he he'
    rw [hx]
    by_contra hn
    exact h ⟨v,r,t,hn,he,he'⟩
  have ip : ∀ v ∈ U, P v ∈ U := by
    intro v hv w r t h1 h2
    rw [hp,h1,map_smul,hv w r t h1 h2,smul_zero]
  have iq : ∀ v ∈ U, Q v ∈ U := by
    intro v hv w r t h1 h2
    rw [hq,h2,map_smul,hv w r t h1 h2,smul_zero]
  obtain ⟨v,r,t,hv,hn,h1,h2⟩ := common U ne P Q ip iq cm
  exact nz v r t hn h1 h2 (hv v r t h1 h2)

end
end TG

/-! ## 10. The dimension bound -/

/-! The length bound turns the generic plane into two commuting operators. -/
namespace TG.Frame
open Module
set_option linter.unusedSectionVars false
open scoped CharTwo
noncomputable section
variable {M X J K : Type} [Fintype J] [DecidableEq M] [Fintype M]
  [DecidableEq X] [Fintype X] [Field K] [CharP K 2] [IsAlgClosed K]
variable (B : Frame M X J)

def block (a : X → K) : ((M → K) × (M → K)) →ₗ[K] (J → K) :=
  (mix B.w).coprod (B.A a)
lemma blk (a : X → K) (v : (M → K) × (M → K)) :
    B.block a v = mix B.w v.1 + B.A a v.2 := rfl
def pair (a b : X → K) : LinearMap.BilinForm K (M → K) :=
  LinearMap.mk₂ K (fun u v => B.A a u ⬝ᵥ B.A b v)
    (by intros; simp [add_dotProduct])
    (by intros; simp [smul_dotProduct])
    (by intros; simp [dotProduct_add])
    (by intros; simp [dotProduct_smul])
lemma pa (a b : X → K) (u v : M → K) : B.pair a b u v = B.A a u ⬝ᵥ B.A b v := rfl
lemma ps (a b : X → K) (u v : M → K) : B.pair a b u v = B.pair a b v u := by
  rw [pa,pa,B.AA,dotProduct_comm]

lemma AW (a : X → K) (v w : M → K) : B.A a v ⬝ᵥ mix B.w w = 0 := by
  rw [dotProduct_comm, B.WA]

lemma dup (x : J → K) : x + x = 0 := funext fun _ => CharTwo.add_self_eq_zero _
lemma cancel {x y : J → K} (h : x + y = 0) : x = y := by
  exact add_right_cancel (h.trans (dup y).symm)

lemma pencil (a b : X → K) (ha : ∀ v, B.bad a v → v = 0)
    (hb : ∀ t : K, ∀ v, B.bad (b + t • a) v → v = 0)
    (size : Fintype.card J ≤ 4 * Fintype.card M) :
    Function.Bijective (B.pair a b) ∧
    ∀ z : J → K, (∀ v, mix B.w v ⬝ᵥ z = 0) → (∀ v, B.A a v ⬝ᵥ z = 0) →
      ∃ v, B.block a v = z := by
  classical
  have inj : Function.Injective (B.block a) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    rw [blk,add_comm] at h
    replace h := cancel h
    have H := ha v.2 ⟨v.1,h⟩
    rw [H,map_zero] at h
    exact Prod.ext (B.mix_inj _ h.symm) H
  have iso (v w) : (∑ j, B.block a v j * B.block a w j) = 0 := by
    change B.block a v ⬝ᵥ B.block a w = 0
    simp only [blk,add_dotProduct,dotProduct_add,B.WW,B.WA,B.AW,B.AA0,add_zero]
  have coverA (z : J → K) (h1 : ∀ v, mix B.w v ⬝ᵥ z = 0) (h2 : ∀ v, B.A a v ⬝ᵥ z = 0) :
      ∃ v, B.block a v = z := by
    apply selfDual _ inj iso size
    intro v; change B.block a v ⬝ᵥ z = 0
    rw [blk,add_dotProduct,h1,h2,add_zero]
  let S := B.pair a b
  let U := LinearMap.ker S
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective (B.block a)
    (LinearMap.ker_eq_bot.mpr inj)
  let P := (LinearMap.snd K (M → K) (M → K)).comp (L.comp (B.A b))
  have lift (v : M → K) (hv : v ∈ U) :
      ∃ w, mix B.w w + B.A a (P v) = B.A b v := by
    have H : ∀ u, B.A a u ⬝ᵥ B.A b v = 0 := by
      intro u
      rw [← pa,B.ps]
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hv) u
    obtain ⟨w,hw⟩ := coverA (B.A b v) (fun u => B.WA b u v) H
    have he : P v = w.2 := by
      change (L (B.A b v)).2 = w.2
      rw [← hw]
      exact congrArg Prod.snd (DFunLike.congr_fun hL w)
    exact ⟨w.1,by rw [he]; exact hw⟩
  have inv : ∀ v ∈ U, P v ∈ U := by
    intro v hv
    obtain ⟨w,hw⟩ := lift v hv
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    change B.A a (P v) ⬝ᵥ B.A b u = 0
    have H := congrArg (fun z => z ⬝ᵥ B.A b u) hw
    simpa only [add_dotProduct,B.WA,zero_add,B.AA0] using H
  have ker : U = ⊥ := by
    by_contra hn
    obtain ⟨v,r,hv,ne,he⟩ := eigIn U (U.ne_bot_iff.mp hn) P inv
    obtain ⟨w,hw⟩ := lift v hv
    apply ne
    apply hb r
    refine ⟨w,?_⟩
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,← hw,he,map_smul,
      add_assoc,dup,add_zero]
  have si := LinearMap.ker_eq_bot.mp ker
  have sur : Function.Surjective S :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := K) (f := S)
      (Subspace.dual_finrank_eq (K := K) (V := M → K)).symm).mp si
  exact ⟨⟨si,sur⟩,coverA⟩

end
end TG.Frame

/-! ## 11. Extraction of a decomposable form -/

/-!
Main algebraic lemma. At a budget of four columns per marker,
the slice space contains a decomposable form detected by any given
nonempty sum of coordinates, after extension of scalars.
-/
namespace TG.Frame
open Module
set_option linter.unusedSectionVars false
noncomputable section
variable {M X J K : Type} [Fintype J] [DecidableEq M] [Fintype M]
  [DecidableEq X] [Fintype X] [Field K] [CharP K 2] [IsAlgClosed K]
variable (B : Frame M X J)

lemma extractAux (a b c : X → K) (ha : ∀ v, B.bad a v → v = 0)
    (hb : ∀ t : K, ∀ v, B.bad (b + t • a) v → v = 0)
    (hc : ∀ r t : K, ∀ v, B.bad (c + r • a + t • b) v → v ≠ 0 → B.good a b v)
    (size : Fintype.card J ≤ 4 * Fintype.card M) (f : (M → K) →ₗ[K] K) (nf : f ≠ 0) :
    ∃ v : M → K, f v ≠ 0 ∧ B.good a b v := by
  obtain ⟨bij,coverA⟩ := B.pencil a b ha hb size
  let S := B.pair a b
  let T := LinearEquiv.ofBijective S bij
  let P := T.symm.toLinearMap.comp (B.pair c b)
  let Q := T.symm.toLinearMap.comp (B.pair a c)
  have p (u v) : S (P u) v = B.A c u ⬝ᵥ B.A b v := by
    exact DFunLike.congr_fun (T.apply_symm_apply (B.pair c b u)) v
  have q (u v) : S (Q u) v = B.A a u ⬝ᵥ B.A c v :=
    DFunLike.congr_fun (T.apply_symm_apply (B.pair a c u)) v
  have hp (u v) : S (P u) v = S u (P v) := by
    rw [B.ps a b u, p,p]; exact B.ps c b u v
  have hq (u v) : S (Q u) v = S u (Q v) := by
    rw [B.ps a b u, q,q]; exact B.ps a c u v
  have decomp (u : M → K) : ∃ w, B.A c u = mix B.w w + B.A a (P u) + B.A b (Q u) := by
    let z := B.A c u + B.A b (Q u)
    have h1 (v) : mix B.w v ⬝ᵥ z = 0 := by simp only [z,dotProduct_add,B.WA,add_zero]
    have h2 (v) : B.A a v ⬝ᵥ z = 0 := by
      change B.A a v ⬝ᵥ (B.A c u + B.A b (Q u)) = 0
      rw [dotProduct_add,← B.pa a b v,← hq v u,q,CharTwo.add_self_eq_zero]
    obtain ⟨w,hw⟩ := coverA z h1 h2
    rw [blk] at hw
    have H (v) := congrArg (fun y => y ⬝ᵥ B.A b v) hw
    have hw2 : w.2 = P u := by
      apply bij.1
      apply LinearMap.ext
      intro v
      change S w.2 v = S (P u) v
      rw [p]
      change B.A a w.2 ⬝ᵥ B.A b v = B.A c u ⬝ᵥ B.A b v
      simpa only [z,add_dotProduct,B.WA,B.AA0,add_zero,zero_add] using H v
    exact ⟨w.1,by rw [← hw2,hw]; unfold z; rw [add_assoc,dup,add_zero]⟩
  have cm (u) : P (Q u) = Q (P u) := by
    apply bij.1
    apply LinearMap.ext
    intro v
    change S (P (Q u)) v = S (Q (P u)) v
    rw [hp,hq (P u)]
    have H := B.AA0 c u v
    obtain ⟨w,hw⟩ := decomp u
    obtain ⟨z,hz⟩ := decomp v
    rw [hw,hz] at H
    simp only [add_dotProduct,dotProduct_add,B.WW,B.WA,B.AW,B.AA0,zero_add,add_zero] at H
    rw [B.AA b a, CharTwo.add_eq_iff_eq_add,zero_add] at H
    exact H
  have goodEig (v : M → K) (r t : K) (ne : v ≠ 0) (hr : P v = r • v) (ht : Q v = t • v) :
      B.good a b v := by
    apply hc r t v _ ne
    obtain ⟨w,hw⟩ := decomp v
    refine ⟨w,?_⟩
    rw [map_add,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,hw,hr,ht,map_smul,map_smul]
    generalize r • B.A a v = y
    generalize t • B.A b v = z
    rw [add_right_comm (mix B.w w + y) z y,add_assoc (mix B.w w) y y,dup,add_zero,
        add_assoc,dup,add_zero]
  obtain ⟨v,r,t,hn,hp',hq'⟩ := seeEig S bij.2 P Q hp hq cm
    (fun v r t ne hr ht => (goodEig v r t ne hr ht).1) f nf
  have ne : v ≠ 0 := fun h => hn (by rw [h,map_zero])
  exact ⟨v,hn,goodEig v r t ne hp' hq'⟩

/-- The given sum of marker coefficients is nonzero. -/
theorem extract {I : Type} [Fintype I] [Nonempty I]
    (size : Fintype.card J ≤ 4 * Fintype.card M) (l : I ↪ M) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (u v : X → K) (d : M → K),
      (∑ i, d (l i)) ≠ 0 ∧ ∀ i j, u i * v j + v i * u j =
        ∑ m, d m * inc K (∑ k, B.w m k * B.x i k * B.x j k) := by
  obtain ⟨K,kf,ch,ac,a,b,c,ha,hb,hc⟩ := B.genericPlane
  let L : (M → K) →ₗ[K] K := ∑ i, LinearMap.proj (l i)
  have Le (x : M → K) : L x = ∑ i, x (l i) := by simp [L,LinearMap.sum_apply]
  have nf : L ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    intro he
    have H := Le (Pi.single (l i) 1)
    rw [he] at H
    rw [Finset.sum_eq_single i] at H
    · simp at H
    · intro j _ hj
      exact Pi.single_eq_of_ne (l.injective.ne hj) _
    · simp
  obtain ⟨z,hn,hab,h⟩ := B.extractAux a b c ha hb hc size L nf
  rw [Le] at hn
  let s := B.form z a b
  let f (i : X) := B.form z a (Pi.single i 1)
  let g (i : X) := B.form z b (Pi.single i 1)
  have H (i j : X) : s * B.form z (Pi.single i 1) (Pi.single j 1) =
      f i * g j + g i * f j := by
    obtain ⟨r,t,he⟩ := h (Pi.single i 1)
    unfold f g s
    rw [B.sym _ a (Pi.single i 1),B.sym _ b (Pi.single i 1),he,he,he,
      B.alt,B.alt,B.sym _ b a]; ring
  refine ⟨K,kf,ch,f,fun i => g i / s,fun m => z m ^ 2,
    ?_,fun i j => ?_⟩
  · rw [← CharTwo.sum_sq]
    exact pow_ne_zero 2 hn
  · have hs : s ≠ 0 := hab
    rw [← mul_div_assoc,div_mul_eq_mul_div,← add_div,← H,mul_div_cancel_left₀ _ hs,B.entry]

end
end TG.Frame

/-! ## 12. Keeping the three colors over extensions -/

/-! An auxiliary graph keeps determinant-one representations faithful
to three colors over every field of characteristic two. -/
namespace TG
set_option linter.unusedSectionVars false
open scoped CharTwo
variable {V K : Type} [Field K] [CharP K 2]
def Three (G : V → V → Prop) : Prop :=
  ∃ c : V → Fin 3, ∀ i j, G i j → c i ≠ c j

def DetColor (G : V → V → Prop) (K : Type) [Field K] : Prop :=
  ∃ x y : V → K, ∀ i j, G i j → x i * y j + y i * x j = 1

def col : Fin 3 → F × F := ![(1,0),(0,1),(1,1)]
lemma det3 : ∀ i j : Fin 3, i ≠ j →
    (col i).1 * (col j).2 + (col i).2 * (col j).1 = 1 := by decide
lemma ofThree {G : V → V → Prop} (h : Three G) : DetColor G F := by
  obtain ⟨c,hc⟩ := h
  exact ⟨fun i => (col (c i)).1,fun i => (col (c i)).2,fun i j e => det3 _ _ (hc i j e)⟩

namespace Gadget
abbrev Nodes (V : Type) := Bool ⊕ (V × Fin 9)
def table : Fin 3 → Fin 9 → Fin 3 :=
  ![![1,2,2,0,1,2,2,0,0], ![2,1,0,2,2,1,0,2,1], ![1,2,2,0,2,1,0,2,2]]
def pal (b : Bool) : Fin 3 := if b then 1 else 0
def guardA (b : Bool) (i : Fin 9) : Prop := ∀ c, pal b ≠ table c i
def guardP (i j : Fin 9) : Prop := ∀ c, table c i ≠ table c j
instance (b i) : Decidable (guardA b i) := by unfold guardA; infer_instance
instance (i j) : Decidable (guardP i j) := by unfold guardP; infer_instance

def edge (G : V → V → Prop) : Nodes V → Nodes V → Prop
 | .inl a,.inl b => pal a ≠ pal b
 | .inl a,.inr (_,j) => guardA a j
 | .inr (_,i),.inl b => guardA b i
 | .inr (v,i),.inr (w,j) => (v = w ∧ guardP i j) ∨ (i = 8 ∧ j = 8 ∧ G v w)

lemma diagonal {G : V → V → Prop} (irr : ∀ x, ¬ G x x) (x : Nodes V) :
    ¬edge G x x := by
  rcases x with a|⟨v,i⟩
  · simp [edge]
  · simp [edge,irr,guardP]

lemma build {G : V → V → Prop} (h : Three G) : Three (edge G) := by
  obtain ⟨c,hc⟩ := h
  have H : ∀ i : Fin 3, table i 8 = i := by decide
  refine ⟨Sum.elim pal (fun p => table (c p.1) p.2),?_⟩
  rintro (a|⟨v,i⟩) (b|⟨w,j⟩) he
  · exact he
  · exact he (c w)
  · exact (he (c v)).symm
  · rcases he with ⟨rfl,hp⟩|⟨rfl,rfl,hg⟩
    · exact hp (c v)
    · simpa only [Sum.elim_inr,H] using (show table (c v) 8 ≠ table (c w) 8 from
        by rw [H,H]; exact hc v w hg)

lemma force (x x' y y' : K) (h1 : x+x' = 1) (h2 : y+y' = 1)
    (h3 : x*y = 0) (h4 : x'*y' = 0) :
    (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by
  rcases mul_eq_zero.mp h3 with a|b <;> rcases mul_eq_zero.mp h4 with c|d <;>
    simp_all

lemma decode {G : V → V → Prop} (h : DetColor (edge G) K) : Three G := by
  classical
  obtain ⟨f,g,H⟩ := h
  let A : Nodes V := .inl false
  let B : Nodes V := .inl true
  let d (i j : Nodes V) := f i * g j + g i * f j
  have ab : d A B = 1 := H A B (by change pal false ≠ pal true; decide)
  let x (i : Nodes V) := d B i
  let y (i : Nodes V) := d A i
  have norm (i j) : x i * y j + y i * x j = d i j := by
    change d B i * d A j + d A i * d B j = d i j
    conv_rhs => rw [← one_mul (d i j), ← ab]
    unfold d
    linear_combination (f B * f A * g i * g j + g B * g A * f i * f j) *
      (CharTwo.two_eq_zero (R := K))
  let p (v : V) (i : Fin 9) : Nodes V := .inr (v,i)
  have pick (v : V) : ∃ c : Fin 3, x (p v 8) = inc K (col c).1 ∧ y (p v 8) = inc K (col c).2 := by
    have ax (i : Fin 9) (he : guardA false i) : y (p v i) = 1 := H A (p v i) he
    have bx (i : Fin 9) (he : guardA true i) : x (p v i) = 1 := H B (p v i) he
    have l (i j : Fin 9) (he : guardP i j) :
        x (p v i) * y (p v j) + y (p v i) * x (p v j) = 1 := by
      rw [norm]; exact H (p v i) (p v j) (Or.inl ⟨rfl,he⟩)
    have pair (i j k t : Fin 9) (h1 : guardA false i) (h2 : guardA false j)
        (h3 : guardA true k) (h4 : guardA true t)
        (h5 : guardP i j) (h6 : guardP k t) (h7 : guardP i k) (h8 : guardP j t) :
        (x (p v i) = 0 ∨ x (p v i) = 1) ∧ (y (p v k) = 0 ∨ y (p v k) = 1) := by
      apply force _ (x (p v j)) _ (y (p v t))
      · simpa [ax _ h1,ax _ h2] using l i j h5
      · simpa [bx _ h3,bx _ h4,add_comm] using l k t h6
      · simpa [ax _ h1,bx _ h3] using l i k h7
      · simpa [ax _ h2,bx _ h4] using l j t h8
    have hX := (pair 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).1
    have hY := (pair 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).2
    have eq1 := l 8 0 (by decide)
    have eq2 := l 8 6 (by decide)
    have eq3 := l 0 6 (by decide)
    rw [ax 0 (by decide),mul_one] at eq1
    rw [bx 6 (by decide),mul_one] at eq2
    rw [ax 0 (by decide),bx 6 (by decide)] at eq3
    rcases hX with X0|X1 <;> rcases hY with Y0|Y1
    · simp [X0] at eq1; simp [Y0] at eq2
      exact ⟨2,by simpa [col],by simpa [col]⟩
    · simp [X0] at eq1; simp [Y1,eq1] at eq2
      exact ⟨0,by simpa [col],by simpa [col]⟩
    · simp [Y0] at eq2; simp [X1,eq2] at eq1
      exact ⟨1,by simpa [col],by simpa [col]⟩
    · simp [X1,Y1] at eq3
  choose c hc using pick
  refine ⟨c,fun i j e he => ?_⟩
  have E : d (p i 8) (p j 8) = 1 := H _ _ (Or.inr ⟨rfl,rfl,e⟩)
  rw [← norm,(hc i).1,(hc i).2,(hc j).1,(hc j).2,he] at E
  rw [mul_comm (inc K (col (c j)).2),CharTwo.add_self_eq_zero] at E
  exact zero_ne_one E

end Gadget
end TG

/-! ## 13. Affine planes of four columns -/

/-! Four affine points give one alternating matrix in each marker slice. -/
namespace TG
open scoped CharTwo
set_option linter.unusedSectionVars false
variable {M X : Type}
abbrev Four := Bool × Bool
def wedge (u v : X → F) (i j : X) := u i * v j + v i * u j
def pt4 (s u v : X → F) (i : X) (p : Four) : F :=
  s i + (if p.1 then u i else 0) + (if p.2 then v i else 0)
def blk3 (s u v : X → F) (i j k : X) :=
  ∑ p, pt4 s u v i p * pt4 s u v j p * pt4 s u v k p
def cub (s : X → F) (i j k : X) := s i * s j * s k
lemma four (f : Four → F) : ∑ p, f p =
    f (true,true) + f (true,false) + (f (false,true) + f (false,false)) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]

lemma blkEq (s u v : X → F) (i j k : X) : blk3 s u v i j k =
    cub (s+u+v) i j k + cub (s+u) i j k + (cub (s+v) i j k + cub s i j k) := by
  rw [blk3,four]
  simp [cub,pt4]
lemma shift (s u v : X → F) (i j k : X) :
    blk3 s u v i j k = blk3 0 u v i j k +
      (wedge u v i j * s k + wedge u v j k * s i + wedge u v k i * s j) := by
  rw [blkEq,blkEq]
  simp only [cub,Pi.add_apply,Pi.zero_apply,wedge]
  ring_nf
  simp
lemma gram4 (s u v : X → F) (i j : X) :
    ∑ p, pt4 s u v i p * pt4 s u v j p = wedge u v i j := by
  rw [four]
  simp [pt4,wedge]
  ring_nf
  simp
lemma sum4 (s u v : X → F) (i : X) : ∑ p, pt4 s u v i p = 0 := by
  rw [four]
  simp [pt4]
  ring_nf
  simp

def tagged (q : M → X → X → F) (d : X → X → X → F) :
    M ⊕ X → M ⊕ X → M ⊕ X → F
  | .inr i,.inr j,.inr k => d i j k
  | .inl n,.inr i,.inr j => q n i j
  | .inr i,.inl n,.inr j => q n i j
  | .inr i,.inr j,.inl n => q n i j
  | _,_,_ => 0

def rows (r : M → M → F) (s u v : M → X → F) : M ⊕ X → M × Four → F
  | .inl n, (m,_) => r m n
  | .inr i, (m,p) => pt4 (s m) (u m) (v m) i p

lemma blocks [Fintype M] (q : M → X → X → F) (d : X → X → X → F)
    (r : M → M → F) (s u v : M → X → F)
    (hr : ∀ m, r m m = 1)
    (hq : ∀ n i j, (∑ m, r m n * wedge (u m) (v m) i j) = q n i j)
    (hd : ∀ i j k, (∑ m, blk3 (s m) (u m) (v m) i j k) = d i j k) :
    Game (tagged q d) (4 * Fintype.card M) := by
  let R := rows r s u v
  have H (a b c : M ⊕ X) : moment R a b c = tagged q d a b c := by
    rw [moment,Fintype.sum_prod_type]
    rcases a with n|i <;> rcases b with l|j <;> rcases c with m|k <;>
      simp only [R,rows,tagged]
    · apply Finset.sum_eq_zero
      intro t _
      rw [four]; simp
    · simp only [← Finset.mul_sum,sum4,mul_zero,Finset.sum_const_zero]
    · simp only [← Finset.sum_mul,← Finset.mul_sum,sum4,mul_zero,zero_mul,Finset.sum_const_zero]
    · simp_rw [mul_assoc, ← Finset.mul_sum,gram4]; exact hq _ _ _
    · simp only [← Finset.sum_mul,sum4,zero_mul,Finset.sum_const_zero]
    · simp_rw [mul_comm (pt4 _ _ _ _ _) (r _ _),mul_assoc, ← Finset.mul_sum,gram4]
      exact hq _ _ _
    · simp_rw [mul_comm _ (r _ _), ← Finset.mul_sum,gram4]
      exact hq _ _ _
    · exact hd _ _ _
  let e := (Fintype.equivFin (M × Four)).symm
  refine ⟨_,?_,fun a t => R a (e t),?_,?_⟩
  · simp [Four,Fintype.card_prod]; omega
  · intro t
    refine ⟨.inl (e t).1,?_⟩
    change r (e t).1 (e t).1 ≠ 0
    rw [hr]; exact one_ne_zero
  · intro a b c
    rw [← H]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end TG

/-! ## 14. The graph-to-tensor construction -/

/-! Construction of the actual instance. Vertex numbers orient the
missing pairs, so a pair occurs only once. -/
namespace TG
open scoped CharTwo
set_option linter.unusedSectionVars false

structure Net (V : Type) where
  G : V → V → Prop
  test : DecidableRel G
  num : V ↪ ℕ
  irr : ∀ i, ¬ G i i
attribute [instance] Net.test
abbrev Data (V : Type) := V ⊕ Four

namespace Net
variable {V : Type} [DecidableEq V] [Fintype V] (N : Net V)
def linked (v w : V) := N.G v w ∨ N.G w v
instance (i j) : Decidable (N.linked i j) := by unfold linked; infer_instance

def valid : V × Data V → Prop
  | (v,.inl w) => N.num v < N.num w ∧ ¬ N.linked v w
  | (_,.inr _) => True
instance (p) : Decidable (N.valid p) := by
  rcases p with ⟨v,w|b⟩ <;> simp only [valid] <;> infer_instance
abbrev Hole := { p : V × Data V // N.valid p }
abbrev Mark := Four ⊕ N.Hole
abbrev Axes := N.Mark ⊕ Data V
def budget := 4 * Fintype.card N.Mark

def left (p : N.Hole) : Data V := .inl p.val.1
def right (p : N.Hole) : Data V := p.val.2
def a (i : Bool) : Data V := .inr (false,i)
def b (i : Bool) : Data V := .inr (true,i)
def unit (i : Data V) (x : Data V) : F := if x = i then 1 else 0
def aa (i : Bool) : Data V → F := unit (a i)
def bb (i : Bool) : Data V → F := unit (b i)
def pU (p : N.Hole) := unit (N.left p)
def pV (p : N.Hole) := unit (N.right p)

def adj : Data V → Data V → F
  | .inl i,.inl j => if N.linked i j then 1 else 0
  | _,_ => 0
def Q : N.Mark → Data V → Data V → F
  | .inl u,i,j => N.adj i j + wedge (aa u.1) (bb u.2) i j
  | .inr p,i,j => wedge (N.pU p) (N.pV p) i j
def cubic (i j k : Data V) : F :=
    (∑ t : Four, blk3 0 (aa t.1) (bb t.2) i j k) +
    ∑ p : N.Hole, blk3 0 (N.pU p) (N.pV p) i j k
def tensor : N.Axes → N.Axes → N.Axes → F := tagged N.Q N.cubic

lemma distinct (p : N.Hole) : N.left p ≠ N.right p := by
  rcases p with ⟨⟨v,w|t⟩,h⟩
  · have H : N.num v < N.num w := h.1
    simp [left,right]; exact fun e => (ne_of_lt H) (congrArg N.num e)
  · simp [left,right]

lemma noRev (p q : N.Hole) : ¬(N.left p = N.right q ∧ N.right p = N.left q) := by
  rcases p with ⟨⟨v,w|t⟩,h⟩ <;> rcases q with ⟨⟨u,x|s⟩,e⟩ <;>
    simp [left,right]
  intro hv hw
  subst x; subst u
  exact not_lt_of_ge (le_of_lt h.1) e.1

lemma hole_entry (p q : N.Hole) :
    wedge (N.pU p) (N.pV p) (N.left q) (N.right q) = if p = q then 1 else 0 := by
  by_cases hp : p = q
  · subst p; simp [wedge,pU,pV,unit,N.distinct q,(N.distinct q).symm]
  rw [ite_eq_right hp]
  have H : N.left q = N.left p → N.right q ≠ N.right p := by
    intro e f
    exact hp (Subtype.ext (Prod.ext (Sum.inl.inj e.symm) f.symm))
  have J : N.left q = N.right p → N.right q ≠ N.left p :=
    fun e f => N.noRev q p ⟨e,f⟩
  unfold wedge pU pV unit
  split_ifs <;> simp_all

lemma hole_zero (p : N.Hole) (i j : Data V)
    (h : ¬ (i = N.left p ∧ j = N.right p) ∧ ¬ (j = N.left p ∧ i = N.right p)) :
    wedge (N.pU p) (N.pV p) i j = 0 := by
  unfold wedge pU pV unit
  split_ifs <;> simp_all

lemma missing (p : N.Hole) : N.adj (N.left p) (N.right p) = 0 := by
  rcases p with ⟨⟨v,w|t⟩,h⟩
  · exact ite_eq_right h.2
  · rfl
lemma adj_sym (i j : Data V) : N.adj i j = N.adj j i := by
  cases i <;> cases j <;> simp [adj,linked,or_comm]

lemma read4 (t : Four) (m : N.Mark) :
    N.Q m (a t.1) (b t.2) = if m = .inl t then 1 else 0 := by
  rcases m with u|p
  · rcases u with ⟨r,s⟩; rcases t with ⟨i,j⟩
    cases r <;> cases s <;> cases i <;> cases j <;> simp [Q,adj,wedge,aa,bb,unit,a,b]
  · simp [Q,wedge,pU,pV,unit,left,a,b]

lemma readP (q : N.Hole) (m : N.Mark) :
    N.Q m (N.left q) (N.right q) = if m = .inr q then 1 else 0 := by
  rcases m with u|p
  · rw [Q,N.missing]
    simp [wedge,aa,bb,unit,a,b,left]
  · simp [Q,N.hole_entry]

lemma supported (i j : V) (e : N.G i j) (p : N.Hole) :
    N.Q (.inr p) (.inl i) (.inl j) = 0 := by
  apply N.hole_zero
  have H : N.adj (.inl i) (.inl j) = 1 := ite_eq_left (Or.inl e)
  constructor
  · rintro ⟨hi,hj⟩; rw [hi,hj,N.missing] at H; exact zero_ne_one H
  · rintro ⟨hj,hi⟩; rw [N.adj_sym,hj,hi,N.missing] at H; exact zero_ne_one H

lemma expand (f : Data V → Data V → F) (sym : ∀ i j, f i j = f j i)
    (diag : ∀ i, f i i = 0) (van : ∀ i j, N.G i j → f (.inl i) (.inl j) = 0)
    (aux : ∀ i j, f (.inr i) (.inr j) = 0) (i j : Data V) :
    (∑ p : N.Hole, f (N.left p) (N.right p) * wedge (N.pU p) (N.pV p) i j) = f i j := by
  have one (p : N.Hole) :
      (∑ r : N.Hole, f (N.left r) (N.right r) *
        wedge (N.pU r) (N.pV r) (N.left p) (N.right p)) = f (N.left p) (N.right p) := by
    simp [N.hole_entry]
  have rev (p : N.Hole) :
      (∑ r : N.Hole, f (N.left r) (N.right r) *
        wedge (N.pU r) (N.pV r) (N.right p) (N.left p)) = f (N.right p) (N.left p) := by
    rw [sym,← one p]
    apply Finset.sum_congr rfl
    intros; unfold wedge; ring
  rcases i with v|x <;> rcases j with w|y
  · by_cases h : N.linked v w
    · have h0 : f (.inl v) (.inl w) = 0 := by
        rcases h with e|e
        · exact van _ _ e
        · rw [sym]; exact van _ _ e
      rw [h0]
      apply Finset.sum_eq_zero
      intro p _
      apply mul_eq_zero_of_right
      rcases h with e|e
      · exact N.supported _ _ e p
      · have ht := N.supported _ _ e p
        rw [Q] at ht
        rw [← ht]; unfold wedge; ring
    rcases lt_trichotomy (N.num v) (N.num w) with H|H|H
    · exact one ⟨(v,.inl w),⟨H,h⟩⟩
    · have e := N.num.injective H; subst w
      rw [diag]
      apply Finset.sum_eq_zero
      intro p _
      unfold wedge; rw [mul_comm (N.pV _ _),CharTwo.add_self_eq_zero,mul_zero]
    · exact rev ⟨(w,.inl v),⟨H,fun e => h (Or.symm e)⟩⟩
  · exact one ⟨(v,.inr y),trivial⟩
  · exact rev ⟨(w,.inr x),trivial⟩
  · simp [wedge,pU,unit,left,aux]
end Net
end TG

/-! ## 15. Translations of the four distinguished planes -/

/-! Translating the four distinguished affine planes changes only one
alternating three-form. Mixed holes can absorb the entire change. -/
namespace TG.Net
open scoped CharTwo
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] [Fintype V] (N : Net V)

def da : Data V → F := aa true + aa false
def db : Data V → F := bb true + bb false
def tilt (d : Data V → F) (i j k : Data V) :=
  wedge d da i j * db k + wedge d da j k * db i + wedge d da k i * db j
def primary (u v : Data V → F) (i j k : Data V) :=
  ∑ t : Four, blk3 0 (u + aa t.1) (v + bb t.2) i j k

lemma primaryEq (u v : Data V → F) (i j k : Data V) :
    primary u v i j k = blk3 (u+v+aa false+bb false) da db i j k := by
  let d := u+v
  have E (r s : Bool) : u + aa r + (v + bb s) = d + aa r + bb s := by unfold d; abel
  have D (f : Data V → F) : f + f = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  have P : d + aa false + bb false + da = d + aa true + bb false := by
    unfold da
    calc
      _ = d + aa true + bb false + (aa false + aa false) := by abel
      _ = _ := by rw [D,add_zero]
  have R (s : Bool) : d + aa s + bb false + db = d + aa s + bb true := by
    unfold db
    calc
      _ = d + aa s + bb true + (bb false + bb false) := by abel
      _ = _ := by rw [D,add_zero]
  change primary u v i j k = blk3 (d+aa false+bb false) da db i j k
  rw [primary,four]
  simp only [blkEq,zero_add,E,P,R,show cub (0 : Data V → F) i j k = 0 by simp [cub],add_zero]
  ring_nf
  simp

lemma primaryShift (u v : Data V → F) (i j k : Data V) :
    primary u v i j k = primary 0 0 i j k + tilt (u+v) i j k := by
  rw [primaryEq,primaryEq,shift,shift (0+0+aa false+bb false)]
  simp only [Pi.add_apply,zero_add,tilt,wedge]
  ring

def displacement (d : Data V → F) (p : N.Hole) (i : Data V) :=
  wedge d da (N.left p) (N.right p) * db i

lemma mixed (d : Data V → F) (off : ∀ t, d (.inr t) = 0)
    (i j k : Data V) :
    ∑ p : N.Hole, wedge (N.pU p) (N.pV p) i j * N.displacement d p k =
      wedge d da i j * db k := by
  have H := N.expand (wedge d da)
    (by intros; unfold wedge; ring)
    (by intro x; unfold wedge; rw [mul_comm (d x), CharTwo.add_self_eq_zero])
    (by intros; simp [wedge,da,aa,a,unit])
    (by intros; simp [wedge,off]) i j
  rw [← H,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  unfold displacement; ring

lemma corrected (d : Data V → F) (off : ∀ t, d (.inr t) = 0)
    (i j k : Data V) :
    (∑ p : N.Hole, blk3 (N.displacement d p) (N.pU p) (N.pV p) i j k) =
    (∑ p : N.Hole, blk3 0 (N.pU p) (N.pV p) i j k) + tilt d i j k := by
  simp only [shift (N.displacement d _),Finset.sum_add_distrib,N.mixed d off,tilt]

end TG.Net

/-! ## 16. From a coloring to a decomposition -/

namespace TG.Net
open scoped CharTwo
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] [Fintype V] (N : Net V)

def gap (u v : Data V → F) (t : Four) (i j : Data V) :=
  N.Q (.inl t) i j + wedge (u + aa t.1) (v + bb t.2) i j
def bt (u v : Data V → F) : N.Mark → N.Mark → F
  | .inr p, .inl t => N.gap u v t (N.left p) (N.right p)
  | .inl s, .inl t => if s = t then 1 else 0
  | .inr p, .inr q => if p = q then 1 else 0
  | _,_ => 0
def bs (u v : Data V → F) : N.Mark → Data V → F
  | .inl _ => 0
  | .inr p => N.displacement (u+v) p
def bu (u : Data V → F) : N.Mark → Data V → F
  | .inl t => u + aa t.1
  | .inr p => N.pU p
def bv (v : Data V → F) : N.Mark → Data V → F
  | .inl t => v + bb t.2
  | .inr p => N.pV p

lemma fill (u v : Data V → F) (hu : ∀ t, u (.inr t) = 0)
    (hv : ∀ t, v (.inr t) = 0)
    (he : ∀ i j, N.G i j → wedge u v (.inl i) (.inl j) = 1) (t : Four) (i j : Data V) :
    (∑ p : N.Hole, N.gap u v t (N.left p) (N.right p) *
      wedge (N.pU p) (N.pV p) i j) = N.gap u v t i j := by
  apply N.expand
  · intro x y
    unfold gap
    rw [Q,Q,N.adj_sym x y]
    unfold wedge; ring
  · intro x
    have H (f g : Data V → F) : wedge f g x x = 0 := by
      unfold wedge; rw [mul_comm (f x),CharTwo.add_self_eq_zero]
    rw [gap,Q,H,H,add_zero,add_zero]
    cases x <;> simp [adj,linked,N.irr]
  · intro x y e
    have hh : N.linked x y := Or.inl e
    have hz := he x y e
    unfold wedge at hz
    simp [gap,Q,adj,hh,wedge,aa,bb,unit,a,b,hz]
  · intro x y
    simp [gap,Q,adj,wedge,hu,hv]

theorem complete (h : DetColor N.G F) : Game N.tensor N.budget := by
  obtain ⟨x,y,hxy⟩ := h
  let u : Data V → F := Sum.elim x (fun _ => 0)
  let v : Data V → F := Sum.elim y (fun _ => 0)
  apply blocks N.Q N.cubic (N.bt u v) (N.bs u v) (N.bu u) (N.bv v)
  · rintro (t|p) <;> simp [bt]
  · rintro (t|p) i j
    · have H := N.fill u v (fun _ => rfl) (fun _ => rfl) hxy t i j
      rw [Fintype.sum_sum_type]
      simp only [bt,bu,bv,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq',H]
      rw [gap,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
    · rw [Fintype.sum_sum_type]
      simp [bt,bu,bv,Q]
  · intro i j k
    rw [Fintype.sum_sum_type,cubic]
    change primary u v i j k + (∑ p : N.Hole, blk3 (N.displacement (u+v) p)
      (N.pU p) (N.pV p) i j k) = _
    rw [primaryShift,N.corrected (u+v) (by intro; exact zero_add 0),
        add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    simp [primary]
end TG.Net

/-! ## 17. From an arbitrary decomposition to a determinant representation -/

namespace TG.Net
variable {V : Type} [DecidableEq V] [Fintype V] (N : Net V)

/-- Soundness against arbitrary moves, including those mixing several markers. -/
theorem sound (h : Game N.tensor N.budget) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2), DetColor N.G K := by
  obtain ⟨k,le,R,_,H⟩ := h
  let B : Frame N.Mark (Data V) (Fin k) :=
    { w := fun m => R (.inl m)
      x := fun i => R (.inr i)
      www := fun m n p => H (.inl m) (.inl n) (.inl p)
      wwx := fun m n i => H (.inl m) (.inl n) (.inr i)
      readout := by
        rintro (t|p)
        · exact ⟨a t.1,b t.2,fun m =>
            (H (.inl m) (.inr _) (.inr _)).trans (N.read4 t m)⟩
        · exact ⟨N.left p,N.right p,fun m =>
            (H (.inl m) (.inr _) (.inr _)).trans (N.readP p m)⟩ }
  let l : Four ↪ N.Mark := ⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨K,fi,ch,u,v,d,dn,eq⟩ := B.extract (by rw [Fintype.card_fin]; exact le) l
  have link (i j : Data V) (m : N.Mark) :
      (∑ l, B.w m l * B.x i l * B.x j l) = N.Q m i j := H (.inl m) (.inr i) (.inr j)
  let r := ∑ s : Four, d (.inl s)
  have hr : r ≠ 0 := dn
  refine ⟨K,fi,ch,fun i => u (.inl i) / r,fun i => v (.inl i),?_⟩
  intro i j e
  have h4 (s : Four) : N.Q (.inl s) (.inl i) (.inl j) = 1 := by
    have hh : N.linked i j := Or.inl e
    simp [Q,adj,hh,wedge,aa,bb,unit,a,b]
  rw [div_mul_eq_mul_div,← mul_div_assoc,← add_div,eq,Fintype.sum_sum_type]
  simp only [link,h4,N.supported i j e,map_one,map_zero,mul_one,mul_zero,
    Finset.sum_const_zero,add_zero]
  exact div_self hr
end TG.Net

/-! ## 18. Validity and fast evaluation -/

/-!
The target can be streamed in constant work per triple of axis labels
with random access to the adjacency matrix. The only apparently long
sum, over missing pairs, is an indicator of a single missing pair.
-/
namespace TG
open scoped CharTwo
set_option linter.unusedSectionVars false

/-- The two conditions in Proposition 3.1 of the supplied paper.
The two adjacent transpositions generate all index permutations. -/
def Signature {I : Type} (S : I → I → I → F) : Prop :=
  (∀ i j k, S i j k = S j i k) ∧ (∀ i j k, S i j k = S i k j) ∧
  (∀ i j, S i i j = S i j j)

namespace Net
variable {V : Type} [DecidableEq V] [Fintype V] (N : Net V)

lemma qsym (m : N.Mark) (i j : Data V) : N.Q m i j = N.Q m j i := by
  cases m <;> simp only [Q,N.adj_sym i j,wedge] <;> ring
lemma qdiag (m : N.Mark) (i : Data V) : N.Q m i i = 0 := by
  have E (u v : Data V → F) : wedge u v i i = 0 := by
    unfold wedge; rw [mul_comm (u i),CharTwo.add_self_eq_zero]
  have H : N.adj i i = 0 := by cases i <;> simp [adj,linked,N.irr]
  cases m <;> simp only [Q,E,H,add_zero]

lemma bsig (s u v : Data V → F) : Signature (blk3 s u v) := by
  refine ⟨?_,?_,?_⟩ <;> intros <;> unfold blk3 <;> apply Finset.sum_congr rfl
  · intros; ring
  · intros; ring
  · intros; rw [bit_sq,mul_assoc,bit_sq]

theorem signature : Signature N.tensor := by
  have h : Signature N.cubic := by
    refine ⟨?_,?_,?_⟩ <;> intros <;> unfold cubic <;>
      congr 1 <;> apply Finset.sum_congr rfl <;> intros
    · exact (bsig _ _ _).1 _ _ _
    · exact (bsig _ _ _).1 _ _ _
    · exact (bsig _ _ _).2.1 _ _ _
    · exact (bsig _ _ _).2.1 _ _ _
    · exact (bsig _ _ _).2.2 _ _
    · exact (bsig _ _ _).2.2 _ _
  refine ⟨?_,?_,?_⟩
  · rintro (a|i) (b|j) (c|k) <;> simp only [tensor,tagged] <;>
      first | exact N.qsym _ _ _ | exact h.1 _ _ _
  · rintro (a|i) (b|j) (c|k) <;> simp only [tensor,tagged] <;>
      first | exact N.qsym _ _ _ | exact h.2.1 _ _ _
  · rintro (a|i) (b|j) <;> simp only [tensor,tagged,N.qdiag]
    exact h.2.2 _ _

def holeBit : Data V → Data V → F
 | .inl v,.inl w => if v = w ∨ N.linked v w then 0 else 1
 | .inr _,.inr _ => 0
 | _,_ => 1

lemma hole_sum (i j : Data V) :
    (∑ p : N.Hole, wedge (N.pU p) (N.pV p) i j) = N.holeBit i j := by
  have H := N.expand N.holeBit
    (by rintro (v|t) (w|s) <;> simp [holeBit,linked,or_comm,eq_comm]; rfl)
    (by rintro (v|t) <;> simp [holeBit])
    (by intro v w e; simp [holeBit,linked,e])
    (by intros; rfl) i j
  have E (p : N.Hole) : N.holeBit (N.left p) (N.right p) = 1 := by
    rcases p with ⟨⟨v,w|t⟩,h⟩
    · have a : v ≠ w := fun e => (ne_of_lt h.1) (congrArg N.num e)
      exact ite_eq_right (not_or.mpr ⟨a,h.2⟩)
    · rfl
  simpa only [E,one_mul] using H

def repeatPair (f : Data V → Data V → F) (i j k : Data V) :=
  if i = j then f i k else if j = k then f i j else if i = k then f i j else 0

lemma point_pair (a b i j k : Data V) :
    blk3 0 (unit a) (unit b) i j k = repeatPair (wedge (unit a) (unit b)) i j k := by
  have same (x y : Data V) : blk3 0 (unit a) (unit b) x x y = wedge (unit a) (unit b) x y := by
    simp only [blk3,bit_sq,gram4]
  unfold repeatPair
  split_ifs with h1 h2 h3
  · subst j; exact same _ _
  · subst k; rw [← (bsig _ _ _).2.2,same]
  · subst k; rw [(bsig _ _ _).2.1,same]
  · have H : (i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b) ∨ (k ≠ a ∧ k ≠ b) := by
      by_contra! h
      have ha : i = a ∨ i = b := or_iff_not_imp_left.mpr h.1
      have hb : j = a ∨ j = b := or_iff_not_imp_left.mpr h.2.1
      have hc : k = a ∨ k = b := or_iff_not_imp_left.mpr h.2.2
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
        rcases hc with rfl|rfl <;> contradiction
    unfold blk3
    apply Finset.sum_eq_zero
    intro p _
    rcases H with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> simp [pt4,unit,u,v]

def fastCubic (i j k : Data V) : F :=
    (∑ t : Four, blk3 0 (aa t.1) (bb t.2) i j k) + repeatPair N.holeBit i j k
def fastTensor : N.Axes → N.Axes → N.Axes → F := tagged N.Q N.fastCubic
theorem fast_eq : N.fastTensor = N.tensor := by
  have E : N.fastCubic = N.cubic := by
    funext i j k
    unfold fastCubic cubic
    congr 1
    simp only [pU,pV,point_pair,repeatPair]
    split_ifs <;> first | exact (N.hole_sum _ _).symm | simp
  rw [fastTensor,E]; rfl

end Net
end TG

/-! ## 19. Graph reduction -/

/-!
Main certificate. The input is a loop-free Boolean adjacency matrix.
One may restrict it to symmetric matrices. G and its transpose give
the same coloring constraint, so symmetry is unnecessary here.
-/
namespace TG

namespace Gadget
variable {n : ℕ}

def number : Nodes (Fin n) → ℕ
 | .inl false => 0
 | .inl true => 1
 | .inr (v,i) => 2 + 9*v.val + i.val

lemma number_inj : Function.Injective (number (n := n)) := by
  rintro ((_ | _) | ⟨v,i⟩) ((_ | _) | ⟨w,j⟩) h <;> simp [number] at * <;> omega
def net (G : Fin n → Fin n → Bool) (irr : ∀ i, G i i = false) : Net (Nodes (Fin n)) where
  G := edge (fun i j => G i j = true)
  test := by
    rintro (a|⟨v,i⟩) (b|⟨w,j⟩) <;> simp only [edge] <;> infer_instance
  num := ⟨number,number_inj⟩
  irr := diagonal (by intro i; simp [irr])

end Gadget

def cap (n : ℕ) := let m := 2 + 9*n; 4 + m * (m + 4)
def axesCap (n : ℕ) := cap n + (2 + 9*n + 4)
theorem bounds {n : ℕ} (N : Net (Gadget.Nodes (Fin n))) :
    Fintype.card N.Mark ≤ cap n ∧ Fintype.card N.Axes ≤ axesCap n ∧
    N.budget ≤ 4 * cap n := by
  have H := Fintype.card_subtype_le N.valid
  have eq : Fintype.card (Gadget.Nodes (Fin n)) = 2 + 9*n := by
    simp [Gadget.Nodes,mul_comm]
  have D : Fintype.card (Data (Gadget.Nodes (Fin n))) = 2 + 9*n + 4 := by
    unfold Data; rw [Fintype.card_sum,eq]; simp [Four]
  rw [Fintype.card_prod,eq,D] at H
  have M : Fintype.card N.Mark ≤ cap n := by
    unfold Net.Mark; rw [Fintype.card_sum]
    exact Nat.add_le_add (by decide : Fintype.card Four ≤ 4) H
  exact ⟨M,by unfold Net.Axes; rw [Fintype.card_sum,D]; exact Nat.add_le_add_right M _,
    Nat.mul_le_mul_left 4 M⟩

/-- Graph 3-colorability reduces to the length decision problem.
The tensor is valid even for no instances. The same theorem bounds
the dimension and the move budget by explicit quadratics. -/
theorem certificate {n : ℕ} (G : Fin n → Fin n → Bool) (irr : ∀ i, G i i = false) :
    let N := Gadget.net G irr
    Signature N.fastTensor ∧ Fintype.card N.Axes ≤ axesCap n ∧
      N.budget ≤ 4 * cap n ∧
      (Three (fun i j => G i j = true) ↔ Game N.fastTensor N.budget) := by
  let N := Gadget.net G irr
  change Signature N.fastTensor ∧ _
  simp only [Net.fast_eq]
  refine ⟨N.signature,(bounds N).2.1,(bounds N).2.2,?_,?_⟩
  · intro h
    exact N.complete (ofThree (Gadget.build h))
  · intro h
    obtain ⟨K,kf,ch,hg⟩ := N.sound h
    exact Gadget.decode hg

end TG

/-! ## 20. Uniform construction from adjacency bits -/

/-!
The uniform output rule. Each candidate slot is decided by at most
two input bits. Each tensor entry is also determined by at most two
input bits. Position-dependent constants are computed by comparisons
of explicit labels and arithmetic on a constant number of bits.
-/
namespace TG.Stream
open Gadget Net
variable {n : ℕ}

inductive Probe (n : ℕ)
  | const (b : F)
  | read (i j : Fin n) (offset : F)

def Probe.eval (G : Fin n → Fin n → Bool) : Probe n → F
  | .const b => b
  | .read i j b => (if G i j = true ∨ G j i = true then 1 else 0) + b

def Probe.plus (a : Probe n) (c : F) : Probe n :=
  match a with
  | .const b => .const (b+c)
  | .read i j b => .read i j (b+c)

lemma eval_plus (G : Fin n → Fin n → Bool) (a : Probe n) (c : F) :
    (a.plus c).eval G = a.eval G + c := by cases a <;> simp [Probe.plus,Probe.eval,add_assoc]

abbrev W (n : ℕ) := Nodes (Fin n)
abbrev Candidate (n : ℕ) := W n × Data (W n)
abbrev Label (n : ℕ) := (Four ⊕ Candidate n) ⊕ Data (W n)

def link : W n → W n → Probe n
  | .inl a,.inl b => .const (if pal a ≠ pal b ∨ pal b ≠ pal a then 1 else 0)
  | .inl a,.inr (_,j) => .const (if guardA a j then 1 else 0)
  | .inr (_,i),.inl b => .const (if guardA b i then 1 else 0)
  | .inr (v,i),.inr (w,j) =>
    if (v = w ∧ guardP i j) ∨ (w = v ∧ guardP j i) then .const 1
    else if i = 8 ∧ j = 8 then .read v w 0 else .const 0

def keep : Candidate n → Probe n
  | (v,.inl w) => if number v < number w then (link v w).plus 1 else .const 0
  | (_,.inr _) => .const 1

def missing : Data (W n) → Data (W n) → Probe n
  | .inl v,.inl w => if v = w then .const 0 else (link v w).plus 1
  | .inr _,.inr _ => .const 0
  | _,_ => .const 1

def adjProbe : Data (W n) → Data (W n) → Probe n
  | .inl v,.inl w => link v w
  | _,_ => .const 0

def q : Four ⊕ Candidate n → Data (W n) → Data (W n) → Probe n
  | .inl t,i,j => (adjProbe i j).plus (wedge (aa t.1) (bb t.2) i j)
  | .inr p,i,j => .const (wedge (Net.unit (.inl p.1)) (Net.unit p.2) i j)

def dataProbe (i j k : Data (W n)) : Probe n :=
  (if i = j then missing i k else if j = k then missing i j else if i = k then missing i j
    else .const 0).plus (∑ t : Four, blk3 0 (aa t.1) (bb t.2) i j k)

def out : Label n → Label n → Label n → Probe n
  | .inr i,.inr j,.inr k => dataProbe i j k
  | .inl m,.inr i,.inr j => q m i j
  | .inr i,.inl m,.inr j => q m i j
  | .inr i,.inr j,.inl m => q m i j
  | _,_,_ => .const 0

variable (G : Fin n → Fin n → Bool) (irr : ∀ i, G i i = false)

lemma read_link (i j : W n) :
    (link i j).eval G = if (net G irr).linked i j then 1 else 0 := by
  rcases i with a|⟨v,i⟩ <;> rcases j with b|⟨w,j⟩ <;>
    simp only [link,net,linked,edge,or_self]
  · rfl
  · rfl
  · rfl
  · by_cases h : (v = w ∧ guardP i j) ∨ (w = v ∧ guardP j i)
    · rw [ite_eq_left h,Probe.eval]; symm; apply ite_eq_left
      exact h.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
    · have h1 := (not_or.mp h).1
      have h2 := (not_or.mp h).2
      by_cases f : i = 8 ∧ j = 8
      · rw [ite_eq_right h,ite_eq_left f,Probe.eval,add_zero]
        simp only [h1,h2,false_or]
        simp [f.1,f.2]
      · rw [ite_eq_right h,ite_eq_right f,Probe.eval]
        symm; apply ite_eq_right
        rintro ((u|⟨hi,hj,_⟩)|(v|⟨hj,hi,_⟩))
        · exact h1 u
        · exact f ⟨hi,hj⟩
        · exact h2 v
        · exact f ⟨hi,hj⟩

lemma read_keep (p : Candidate n) :
    (keep p).eval G = 1 ↔ (net G irr).valid p := by
  rcases p with ⟨v,w|t⟩
  · rw [keep,valid]
    change _ ↔ number v < number w ∧ _
    by_cases h : number v < number w
    · rw [ite_eq_left h,eval_plus,read_link G irr]
      by_cases he : (net G irr).linked v w <;> simp [h,he,CharTwo.add_self_eq_zero]
    · simp [h,Probe.eval]
  · exact iff_of_true rfl trivial

lemma read_miss (i j : Data (W n)) :
    (missing i j).eval G = (net G irr).holeBit i j := by
  rcases i with v|x <;> rcases j with w|y <;> try rfl
  rw [missing,holeBit]
  by_cases h : v = w
  · simp [h,Probe.eval]
  · rw [ite_eq_right h,eval_plus,read_link G irr]
    by_cases he : (net G irr).linked v w <;> simp [h,he,CharTwo.add_self_eq_zero]

def undep {V : Type} (N : Net V) : N.Mark → Four ⊕ (V × Data V)
  | .inl t => .inl t
  | .inr p => .inr p.val
def raw {V : Type} (N : Net V) : N.Axes → (Four ⊕ (V × Data V)) ⊕ Data V
  | .inl m => .inl (undep N m)
  | .inr i => .inr i

lemma read_q (m : (net G irr).Mark) (i j : Data (W n)) :
    (q (undep (net G irr) m) i j).eval G = (net G irr).Q m i j := by
  rcases m with t|p
  · rw [undep,q,eval_plus,Q]
    congr 1
    cases i <;> cases j <;> first | exact read_link G irr _ _ | rfl
  · rfl

lemma read_data (i j k : Data (W n)) :
    (dataProbe i j k).eval G = (net G irr).fastCubic i j k := by
  rw [dataProbe,eval_plus,fastCubic,add_comm]
  unfold repeatPair
  split_ifs <;> first | rw [read_miss G irr] | rfl

theorem read_entry (i j k : (net G irr).Axes) :
    (out (raw _ i) (raw _ j) (raw _ k)).eval G = (net G irr).fastTensor i j k := by
  cases i <;> cases j <;> cases k <;> first | rfl | exact read_q G irr _ _ _ | exact read_data G irr _ _ _

theorem count (n : ℕ) :
    Fintype.card (Candidate n) + Fintype.card (Label n)^3 =
    (2+9*n)*(2+9*n+4) + (axesCap n)^3 := by
  simp [Candidate,W,Label,Gadget.Nodes,Data,Four,axesCap,cap,Nat.mul_comm 9]

end TG.Stream

/-! ## 21. Final certificate -/

/-!
Assembly and final statement. The output alphabet is fixed by the
input dimension. An optional marker is active exactly when its probe
returns one. Every other label is active. Emit the tensor entries on
active labels in any consistent order.
-/
namespace TG

theorem transport {I J : Type} (e : I ≃ J) (S : I → I → I → F)
    (T : J → J → J → F) (h : ∀ i j k, S i j k = T (e i) (e j) (e k)) (b : ℕ) :
    Game S b ↔ Game T b := by
  constructor
  · rintro ⟨k,hk,R,nz,H⟩
    refine ⟨k,hk,fun j => R (e.symm j),?_,?_⟩
    · intro t
      obtain ⟨i,hi⟩ := nz t
      exact ⟨e i,by simpa using hi⟩
    · intro i j l
      change moment R (e.symm i) (e.symm j) (e.symm l) = _
      rw [H,h]; simp
  · rintro ⟨k,hk,R,nz,H⟩
    refine ⟨k,hk,fun i => R (e i),?_,?_⟩
    · intro t
      obtain ⟨i,hi⟩ := nz t
      exact ⟨e.symm i,by simpa using hi⟩
    · intro i j l
      rw [h]; exact H _ _ _

namespace Stream
open Gadget
variable {n : ℕ} (G : Fin n → Fin n → Bool)
abbrev Active := {p : Candidate n // (keep p).eval G = 1}
abbrev Axis := (Four ⊕ Active G) ⊕ Data (W n)
def label : Axis G → Label n
  | .inl (.inl t) => .inl (.inl t)
  | .inl (.inr p) => .inl (.inr p.val)
  | .inr i => .inr i
def target (i j k : Axis G) := (out (label G i) (label G j) (label G k)).eval G
def threshold := 4 * (4 + Fintype.card (Active G))

variable (irr : ∀ i, G i i = false)
def equiv : Axis G ≃ (net G irr).Axes :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight
    (fun p => read_keep G irr p))) (Equiv.refl _)

lemma faithful (i j k) : target G i j k =
    (net G irr).fastTensor (equiv G irr i) (equiv G irr j) (equiv G irr k) := by
  have H (x) : label G x = raw _ (equiv G irr x) := by
    rcases x with (t|p)|i <;> rfl
  rw [target,H,H,H,read_entry]

lemma budget_eq : threshold G = (net G irr).budget := by
  have e : Active G ≃ (net G irr).Hole := Equiv.subtypeEquivRight (read_keep G irr)
  unfold threshold Net.budget Net.Mark
  rw [Fintype.card_sum,Fintype.card_congr e, show Fintype.card Four = 4 by decide]

/-- End-to-end reduction from the usual graph adjacency matrix.
One probe is a constant or the OR of two transposed input bits with
an optional bit flip. The last inequality counts all candidate tests
and output bits, even if inactive labels are scanned. -/
theorem reduction (irr : ∀ i, G i i = false) :
    Signature (target G) ∧
    (Three (fun i j => G i j = true) ↔ Game (target G) (threshold G)) ∧
    Fintype.card (Axis G) ≤ axesCap n ∧ threshold G ≤ 4 * cap n ∧
    Fintype.card (Candidate n) + Fintype.card (Axis G)^3 ≤
      (2+9*n)*(2+9*n+4) + (axesCap n)^3 := by
  obtain ⟨hS,hN,hB,hG⟩ := certificate G irr
  have hcard := (Fintype.card_congr (equiv G irr)).le.trans hN
  refine ⟨?_,?_,hcard,(budget_eq G irr).le.trans hB,?_⟩
  · refine ⟨?_,?_,?_⟩ <;> intros <;> rw [faithful G irr,faithful G irr]
    · exact hS.1 _ _ _
    · exact hS.2.1 _ _ _
    · exact hS.2.2 _ _
  · rw [budget_eq G irr,transport (equiv G irr) _ _ (faithful G irr)]
    exact hG
  · have eq : Fintype.card (Candidate n) = (2+9*n)*(2+9*n+4) := by
      simp [Candidate,W,Data,Nodes,Four,Nat.mul_comm 9]
    rw [eq]; exact Nat.add_le_add_left (Nat.pow_le_pow_left hcard _) _
end Stream
end TG

#print axioms TG.Stream.reduction
