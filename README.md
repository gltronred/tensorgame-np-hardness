# Binary TensorGame and graph 3-colorability

The main result `TG.Stream.reduction` certifies the reduction from graph 3-colorability to binary TensorGame. It proves signature validity, both directions of the equivalence, and bounds on the dimension, threshold and number of probes. The separate argument in [Proof.md](Proof.md) explains the NP-hardness of the starting problem, the bit complexity of the loops, NP membership and the relation to CNOT+T circuits.

## Checking the proof

This project pins Lean and Mathlib to v4.36.0. The included Lake manifest fixes Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and records its transitive dependencies.

With Elan installed, unpack the archive and run these commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env leanchecker --verbose TensorGame
```

The build compiles `TensorGame.lean` and prints the axiom report. The last command asks Lean's kernel to replay this module's declarations against its imports. To display the report again, run `lake env lean TensorGame.lean`. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

The direct compiler and kernel replay logs are in `verification.txt`. They were recorded using the pinned dependencies already on the module search path. The file names in the log refer to the verification workspace. The commands above use Lake's default build directory.

## Changes for v4.36.0

This version uses Lean’s module system and exports the declarations for downstream proofs. The statement of `TG.Stream.reduction` is unchanged from the v4.19.0 certificate. This version updates the square-zero extension import, supplies both sides of nondegeneracy for the dot product, and specifies the field and map explicitly in the dimension argument. Other edits adapt the proof to current lemma names and simplification rules.
