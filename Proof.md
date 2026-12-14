# NP-completeness of binary TensorGame

**Theorem.** For variable dimension, deciding whether a given signature tensor $S$ has $\ell(S)\le k$ is NP-complete. Computing the optimum in the CNOT+T model of the paper is NP-hard.

Here $\ell$ is the minimum number of nonzero binary cubes $v^{\otimes 3}$ summing to $S$. We use Sections 1.1–1.2 and Proposition 3.1 of Beiersdorf et al., *Rigorous bounds for T+CNOT quantum circuit optimisation*. The input is an individual tensor. We reduce graph 3-colorability, using its classical NP-hardness [Garey, Johnson and Stockmeyer, Theorem 2.1](https://doi.org/10.1016/0304-3975(76)90059-1).

## 1. Extraction lemma

Use $d$ marker coordinates and a set of data coordinates. All entries involving two or more markers vanish. The one-marker slices are alternating matrices $Q_m$. Assume each marker has a private data pair on which its slice is one and all other slices are zero.

**Lemma.** Given a decomposition with at most $4d$ columns, for any nonempty set $I$ of markers there is a characteristic-two extension field in which
$$
\sum_{m\in I}d_m\ne0,\qquad
\sum_m d_m Q_m=u\wedge v,\qquad
(u\wedge v)_{ij}=u_iv_j+v_iu_j.
$$

This is TG.Frame.extract. Write $Ww$ and $Xx$ for linear combinations of marker and data rows of the decomposition. Put $A_xw=(Ww)\cdot(Xx)$ with coordinatewise multiplication. With the ordinary dot product,
$$
\langle Wp,Wq\rangle=\langle Wp,A_xq\rangle=\langle A_xp,A_xq\rangle=0.
$$
The last equality uses $(Xx)^2=X(x^2)$ coordinatewise because the original rows are binary. Also $\langle A_xp,A_yq\rangle=\langle A_yp,A_xq\rangle$ and
$$
F_w(x,y)=\langle A_xw,A_yw\rangle=\sum_m w_m^2 Q_m(x,y).
$$
The private entries imply $F_w\ne0$ whenever $w\ne0$, and $W$ is injective.

### Generic lines and planes

Take vectors $a,b,c$ of independent indeterminates and work in the algebraic closure of their rational function field. Call $w$ a kernel vector at $s$ if $A_sw=Wq$ for some $q$. Differentiate this equation and pair with $A_yw$ to get $F_w(Ds,y)=0$ for every $y$. The term with $Dq$ vanishes by orthogonality and the term with $Dw$ pairs $A_yDw$ with $A_sw=Wq$.

Work first over the field obtained by adjoining the one or two parameters of $s$ to the rational function field. A variation of the independent coordinates defines a derivation into the algebraic closure. Holding an adjoined element fixed costs at most one linear condition. In the dual numbers send $x$ to $x+\epsilon Dx$ and the new element to itself. The coefficient of $\epsilon$ in its minimal polynomial must vanish, and that condition suffices by the quotient presentation of a simple extension. Thus among two variations with one parameter fixed, or three with two fixed, a nontrivial linear combination lifts. No separability assumption is needed.

For $s=b+\lambda a$ a nonzero kernel vector would have a pair $i,j$ with $F_w(i,j)\ne0$. Vary $b$ in directions $i,j$. No nonzero combination can be in the radical of $F_w$, a contradiction. This covers $s=a$ by exchanging the two vectors.

At $s=c+\lambda a+\mu b$, suppose $w\ne0$ is in the kernel. Choose coordinate directions $i,j$ with $F_w(i,j)\ne0$. Given proposed changes of $a,b,s$, use the corresponding change of $c$ and two extra variations of $c$ in directions $i,j$. A lifting combination must have nonzero coefficient on the proposed change, since the two extra directions alone are impossible. Rescale it. Consequently every direction differs by a combination of $i,j$ from a direction in the radical of every kernel vector's form. All these forms are determined by their entry at $i,j$. This gives rank two for $F_w$ and kernel dimension one by the private entries and injectivity of squaring. The conclusions pass to the algebraic closure by linear elimination.

Furthermore $F_w(a,b)\ne0$. Otherwise differentiate that zero equality with $w$ chosen over the parameter field. The coefficients $w_m^2$ have zero derivative, and changes of $a,b$ can be prescribed arbitrarily. Vary $a$ alone to get $F_w(x,b)=0$ for every coordinate direction $x$. Vary $b$ in these equalities to obtain $F_w=0$, a contradiction. This proves TG.Frame.genericPlane.

### Joint eigenvectors

The space $U=\mathrm{im}(W)+\mathrm{im}(A_a)$ is isotropic of dimension $2d$ by the line assertion. The column bound forces exactly $4d$ positions and $U=U^\perp$. The symmetric pairing $S(p,q)=\langle A_ap,A_bq\rangle$ is nonsingular. Indeed for $v$ in its kernel, $A_bv=A_aw$ modulo the marker span for a unique $w$. The map $v\mapsto w$ preserves that kernel by orthogonality of $A_b$ with itself. A nonzero kernel would give an eigenvector, contradicting the line assertion.

The images of $A_a,A_b$ are complementary in $\mathrm{im}(W)^\perp/\mathrm{im}(W)$. Write $A_c=A_aP+A_bQ$ there. The pairing identities give self-adjointness of $P,Q$ for $S$, and $\langle A_cp,A_cq\rangle=0$ gives $PQ=QP$. Each joint eigenvector $w$ is a kernel vector at a point of the generic plane, so $S(w,w)\ne0$. These vectors span. Otherwise their orthogonal complement is nonzero, invariant under both operators, and contains a joint eigenvector, contradicting its nonzero self-pairing. Choose one with $\sum_{m\in I}w_m\ne0$. Then $d_m=w_m^2$ work because a rank-two alternating form is a wedge.

## 2. Enforcing three colors over extensions

Replace each vertex by nine local vertices numbered 0 through 8, and add two global adjacent anchors. For each of the three colors use this local color table. The anchors always have colors 0 and 1.

| Color | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 1 | 2 | 2 | 0 | 1 | 2 | 2 | 0 | 0 |
| 1 | 2 | 1 | 0 | 2 | 2 | 1 | 0 | 2 | 1 |
| 2 | 1 | 2 | 2 | 0 | 2 | 1 | 0 | 2 | 2 |

Within each copy including its anchors join pairs whose colors differ in all three rows. Join the vertices numbered 8 across copies along original edges. Call the resulting graph $H$. A coloring extends by the table. The three nonzero binary pairs represent the colors, with determinant one on every edge.

Conversely, suppose vectors over any characteristic-two field have determinant one on the edges of $H$. Normalize the two anchors to $(1,0),(0,1)$. Local vertices 0 through 3 have vectors $(x,1),(x',1),(1,y),(1,y')$. Their edges force $x+x'=y+y'=1$ and $xy=x'y'=0$, so $x,y$ are binary. The same holds for 4 through 7. Vertices 0 and 6 are therefore $(x,1),(1,z)$ with binary $x,z$ and $xz=0$. Vertex 8 has determinant one with both and must be one of the three nonzero binary pairs. The original edges now give a proper coloring. See TG.Gadget.decode.

## 3. The tensor and the two implications

The data coordinates are the vertices of $H$ and four additional coordinates $a_0,a_1,b_0,b_1$. Also use these letters for their unit vectors. Write $A$ for the adjacency matrix extended by zero. Introduce four distinguished markers with slices $A+a_i\wedge b_j$. Introduce one further marker for every unordered nonedge between distinct vertices and every vertex–additional-coordinate pair. Call these pairs holes. The slice for a hole $p=\{r,s\}$ is $E_p=e_r\wedge e_s$. These slices have the required private entries. Let $d$ count all markers and set $k=4d$.

Write $C(t;u,v)$ for the sum of the four cubes at $t+\alpha u+\beta v$ for binary $\alpha,\beta$. The data-only tensor is
$$
\sum_{i,j} C(0;a_i,b_j)+\sum_{p=\{r,s\}}C(0;e_r,e_s).
$$
Together with the one-marker slices and zero entries for two or more markers, this is a valid signature by Proposition 3.1.

**Soundness.** Apply the lemma with the four distinguished markers. On every graph edge the extracted matrix has the same nonzero entry, the sum of their coefficients. Divide one wedge factor by that scalar. The resulting determinant representation of $H$ yields a 3-coloring.

**Completeness.** Let $u,v$ be the two binary color components on $H$, zero on the four extra coordinates. For each distinguished marker use the four points of $C(0;u+a_i,v+b_j)$, tagged by its unit marker. For each hole use the four points of $C(t_p;e_r,e_s)$, tagged by its own unit marker plus the following distinguished bits. Bit $ij$ equals the entry at $p$ of
$A+a_i\wedge b_j+(u+a_i)\wedge(v+b_j)$.
This difference is supported on holes, so the one-marker slices are correct. Every block has constant nonzero marker label and zero data sum, giving the required zeros for two or more markers.

Set $h=u+v$, $a=a_0+a_1$, $b=b_0+b_1$, and $t_p=(h\wedge a)_p b$. Translation changes a four-point sum by the cyclic sum of $(u\wedge v)_{ij}t_k$ with the corresponding two directions. In the four distinguished blocks all terms cancel in pairs except the cubes at $h+a_i+b_j$. Their change from the target is therefore the cyclic sum of $(h\wedge a)_{ij}b_k$. The hole translations produce precisely this same change since $h\wedge a$ is supported on holes. They cancel in characteristic two. This constructs $4d$ nonzero moves. See TG.Net.complete.

## 4. Complexity and verification scope

For $n$ original vertices put $m=9n+2$. There are at most $4+m(m+4)$ markers and $m+4$ data coordinates. A hole contributes to a data-only entry exactly when its three indices use both endpoints and no others. Thus each candidate marker test and each tensor bit is a constant or the OR of two transposed input bits with an optional flip. The uniform rules in TG.Stream scan $O(n^6)$ positions with $O(\log n)$-bit indices. Filtering the labels and counting four moves per active marker takes polynomial time.

Membership in NP follows because a shortest sum uses linearly independent cubes, hence at most the ambient dimension $N^3$ for $N$ coordinates. Verify each entry by parity. The paper's triangular basis of cubes of support at most three also synthesizes any output tensor as a polynomial-size circuit using parity computation, a T gate and uncomputation.

Lean verifies TG.Stream.reduction, including both implications, signature validity, the output rule and its polynomial probe bound. The standard NP-hardness of graph 3-colorability, the bit-cost interpretation of the explicit loops, NP membership and the paper's circuit correspondence are mathematical arguments outside the Lean theorem.
