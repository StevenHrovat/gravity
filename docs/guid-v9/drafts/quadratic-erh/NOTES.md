# V9Quad: ERH for every quadratic field from (H_D), Mathlib-native

Lean v4.37.0-rc2, Mathlib master 9f5e3ee (2026-12-07). Imports: Mathlib only. No sorry/axiom/native_decide.
Build: `lake build`; axioms: `lake env lean Check.lean` -> [propext, Classical.choice, Quot.sound].

Main: `V9Quad.erh_quadratic (K) [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
  V9GRH.DirichletLZerosOnLine → V9GRH.ExtendedRiemannHypothesis K`
via `dedekindZeta_eq_mul` (ζ_K = ζ · L(χ_D), Re s > 1) -> `dirichletFactorization_quadratic` -> `erh_of_factorization`.

χ_D level: |D| when D ≡ 1 mod 4 (n ↦ J(n | |D|)); 4|D| when D ≡ 0 mod 4 (n ↦ J(D | n) on odd n), same values as the
primitive character mod |D|.
V9Quad/Reduction.lean = verbatim copy of the V9GRH defs + erh_of_factorization (pinned project is on v4.34.0).
