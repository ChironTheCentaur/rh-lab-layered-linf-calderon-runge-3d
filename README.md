# Measurable `L∞` Weak `H¹(Q_L)` 3D Calderón Uniqueness, `H¹` Runge Layer-Peeling & Arbitrarily Small-Patch Local-Data Recovery (Lean 4)

Consolidated standalone Lean 4 (`v4.36.0`) + Mathlib formalization uniting measurable `L∞` weak `H¹(Q_L)` Dirichlet lifting, `H¹` Runge approximation density, Kohn–Vogelius nested-cube layer peeling, discontinuous shells + unknown `C¹` core uniqueness, and arbitrarily small single-face open-patch known-collar partial-data uniqueness (`C¹` and monotone measurable `L∞` anisotropic tensors).

## Main Results (`Palomar/Challenge.lean` & `Palomar/Solution.lean`, 10 Compared Theorems)

1. `exists_unique_weakAnisoDirichletLiftMeas`: unconditional Lax–Milgram weak `H¹(Q_L)` Dirichlet solvability for arbitrary `AEStronglyMeasurable` uniformly elliptic symmetric `L∞` tensors.
2. `linf_local_bdry_matrix_determination_3D_H1`: local `L∞` essential-limit anisotropic boundary matrix determination in boundary-normal gauge.
3. `runge_density_harm_inner_cube_3D_H1`: full `H¹(Q_{L₂})` Runge approximation density for measurable elliptic operators with constant outer shell.
4. `layer_peeling_dtn_reduction_3D_H1`: layer-stripping weak `H¹` DtN reduction across known constant shells.
5. `nonmonotone_nested_cube_layered_calderon_3D_H1`: global uniqueness for arbitrarily many non-monotone discontinuous concentric nested-cube layers.
6. `discontinuous_shells_plus_c1_core_calderon_3D_H1`: global uniqueness for `n` arbitrary discontinuous shells surrounding an unknown `C¹` core.
7. `hasEqualWeakH1AnisoDtN_of_local_patch_known_collar`: arbitrarily small single-face open-patch `(a₁, b₁) × (a₂, b₂) ⊂ {x₀ = L/2}` to full-boundary weak `H¹` DtN extension with a known Euclidean collar.
8. `local_patch_c1_calderon_uniqueness_3D_H1`: arbitrarily small-patch 3D `C¹` Calderón uniqueness (known collar).
9. `local_patch_measurable_aniso_monotone_3D_H1`: arbitrarily small-patch discontinuous measurable `L∞` anisotropic monotone uniqueness (`A₂ ⪰ I₃` or `A₂ ⪯ I₃`).
10. `threeLayerCond_witness`: explicit non-monotone discontinuous 3-layer witness (`1, 3, 1/2`) separated from `1` in weak `H¹` DtN data.

## Verification

```bash
lake exe cache get
lake build LayeredLInfCalderonRunge3D Palomar.Solution AxiomAudit
lake env lean AxiomAudit.lean
```
