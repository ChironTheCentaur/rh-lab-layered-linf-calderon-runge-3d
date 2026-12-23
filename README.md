# Layered Discontinuous L^infty 3D Calderon Uniqueness, Boundary Determination, and H^1 Runge Density (Lean 4)

Standalone Lean 4 (v4.36.0) + Mathlib formalization of layered discontinuous L^infty 3D Calderon uniqueness, local L^infty essential-limit boundary determination, and full H^1(Q_L) Runge approximation density and layer peeling: proves non-monotone global uniqueness for arbitrary finite nested-cube layers, discontinuous shells surrounding an unknown C^1 core (with unknown unnormalized boundary constants via Haberman-Tataru), smooth DtN approximation, and an explicit non-monotone three-layer witness (1, 3, 1/2).

## Verified Compared Theorems (`Palomar.Challenge` / `Palomar.Solution`)

- `LayeredLInfCalderonRunge3DChallenge.linf_local_bdry_matrix_determination_3D_H1`
- `LayeredLInfCalderonRunge3DChallenge.runge_density_harm_inner_cube_3D_H1`
- `LayeredLInfCalderonRunge3DChallenge.layer_peeling_dtn_reduction_3D_H1`
- `LayeredLInfCalderonRunge3DChallenge.nonmonotone_nested_cube_layered_calderon_3D_H1`
- `LayeredLInfCalderonRunge3DChallenge.discontinuous_shells_plus_c1_core_calderon_3D_H1`
- `LayeredLInfCalderonRunge3DChallenge.threeLayerCond_witness`

## Verification

Built and audited under Lean `4.36.0` and Mathlib `v4.36.0` (`344` `MathlibExt` modules, zero `sorry`, strictly standard axioms `{propext, Classical.choice, Quot.sound}`):

```bash
python3 check.py
lake build Palomar.Challenge
```

## License & Attribution

Original work Copyright 2026 Skyler Niedzielski, licensed under the Apache License, Version 2.0 (`LICENSE`).
