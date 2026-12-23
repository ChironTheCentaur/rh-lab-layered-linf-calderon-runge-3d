/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Layered Discontinuous `L∞` 3D Calderón Uniqueness, Boundary Determination, and `H¹` Runge Density

Six self-contained Mathlib-only theorems formulated strictly in the non-vacuous Hilbert Sobolev
space `H¹(Q_L)` with weak conormal Dirichlet-to-Neumann (DtN) pairing for bounded measurable (`L∞`)
conductivities with jump discontinuities:

1. `linf_local_bdry_matrix_determination_3D_H1`: local `L∞` essential-limit anisotropic boundary
   matrix determination in boundary normal gauge (unit tangential determinant) from equal weak `H¹`
   DtN forms.
2. `runge_density_harm_inner_cube_3D_H1`: full `H¹(Q_{L₂})` Runge approximation density — every
   weak `A`-harmonic Dirichlet lift on the inner cube `Q_{L₂}` with `C²` data is approximated in
   `H¹(Q_{L₂})` norm by restrictions of weak `A`-harmonic lifts on `Q_{L₁}`.
3. `layer_peeling_dtn_reduction_3D_H1`: layer-stripping DtN reduction — peels any known constant
   isotropic shell `Q_{L₁} \ Q_{L₂}` and transfers weak `H¹` DtN equality to `Q_{L₂}` for arbitrary
   bounded measurable elliptic matrix fields inside.
4. `nonmonotone_nested_cube_layered_calderon_3D_H1`: global uniqueness for arbitrarily many
   concentric nested-cube discontinuous layers with arbitrary positive values (zero monotonicity,
   zero smallness).
5. `discontinuous_shells_plus_c1_core_calderon_3D_H1`: global uniqueness for `n` arbitrary
   discontinuous shells surrounding an unknown `C¹` core with unknown boundary constants `κ₁, κ₂`.
6. `threeLayerCond_witness`: explicit discontinuous, non-monotone (`1, 3, 1/2`, comparable with `1`
   in neither direction) witness uniquely solvable on `cornerSqTrace L` and separated from `1` in
   weak `H¹` DtN data.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace LayeredLInfCalderonRunge3DChallenge
open MeasureTheory Metric Set Matrix _root_.InnerProductSpace
open scoped RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
def pt3 (y : R2) (z : ℝ) : R3 := y 0 • b3 0 + y 1 • b3 1 + z • b3 2
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ (x : Rd d), (A x).IsSymm ∧ ∀ (v : Fin d → ℝ),
    c_min * (∑ i : Fin d, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
    dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin d, v i ^ 2)

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsMeasurableAnisoElliptic (L c_min C_max : ℝ) (A : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => A x i j) (μBox3 L)) ∧
  (∀ᵐ x ∂(μBox3 L), (A x).IsSymm ∧
    ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
      dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

def HasEqualWeakH1AnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

/-- `A` has essential boundary limit `M` at `p` relative to `Q_L`. -/
def HasEssBdryLimit (L : ℝ) (A : AnisoMatR 3) (p : R3) (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᵐ x ∂(μBox3 L), ‖x - p‖ < δ → ∀ i j : Fin 3, |A x i j - M i j| ≤ ε

open scoped Classical in
/-- Layered conductivity equal to `a k` on shell `Q_{ℓ k} \ Q_{ℓ (k+1)}` (`k < n`) and `core` on `Q_{ℓ n}`. -/
noncomputable def layeredCond : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → (R3 → ℝ) → R3 → ℝ
  | 0, _, _, core => core
  | n + 1, a, ℓ, core => fun x =>
      if x ∈ boxSetND b3 (ℓ 1) then layeredCond n (fun k => a (k + 1)) (fun k => ℓ (k + 1)) core x
      else a 0

/-- Piecewise-constant conductivity on `n + 1` concentric nested cubes. -/
noncomputable def nestedCubeCond (n : ℕ) (a ℓ : ℕ → ℝ) : R3 → ℝ :=
  layeredCond n a ℓ fun _ => a n

/-- Layer values `1, 3, 1/2` for the non-monotone three-layer witness. -/
noncomputable def witnessVal (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 3 else 1 / 2

/-- Dyadic nested cube sides `L, L/2, L/4, ...`. -/
noncomputable def dyadicSide (L : ℝ) (k : ℕ) : ℝ := L / 2 ^ k

/-- Non-monotone discontinuous three-layer conductivity (`1`, `3`, `1/2`). -/
noncomputable def threeLayerCond (L : ℝ) : R3 → ℝ := nestedCubeCond 2 witnessVal (dyadicSide L)

/-- Corner squared-distance trace `x ↦ ‖x - (L/2, L/2, L/2)‖²` on `Q_L`. -/
noncomputable def cornerSqTrace (L : ℝ) (x : R3) : ℝ :=
  ‖x - WithLp.toLp 2 ![L / 2, L / 2, L / 2]‖ ^ 2

/-- Pure boundary support predicate on `∂Q_L`: `φ` vanishes on all five faces other than `{x₀ = L/2}`
and on `{x₀ = L/2}` outside `(a₁, b₁) × (a₂, b₂)`. -/
def VanishesOutsidePatch3D (L a₁ b₁ a₂ b₂ : ℝ) (φ : R3 → ℝ) : Prop :=
  ∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    φ (boxPoint b3 i (-L / 2) y) = 0 ∧
    ((i = 0 → (y 0 ≤ a₁ ∨ b₁ ≤ y 0 ∨ y 1 ≤ a₂ ∨ b₂ ≤ y 1)) →
      φ (boxPoint b3 i (L / 2) y) = 0)

/-- Double-local single-face open-patch weak `H¹(Q_L)` DtN equality on `{L/2} × (a₁, b₁) × (a₂, b₂)`. -/
def HasEqualWeakH1LocalPatchDtN (L a₁ b₁ a₂ b₂ : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ g → VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

/-- **Local `L∞` Essential-Limit Anisotropic Boundary Matrix Determination:**
if two bounded measurable uniformly elliptic tensors have equal weak `H¹(Q_L)` DtN forms and
essential boundary limits `M₁, M₂` at `(x₀, -L/2)` in boundary normal gauge with unit tangential
determinant, then `M₁ = M₂`. -/
theorem linf_local_bdry_matrix_determination_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₁ : IsAnisoElliptic c_min C_max (fun _ : R3 => M₁))
    (hM₂ : IsAnisoElliptic c_min C_max (fun _ : R3 => M₂))
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hlim₁ : HasEssBdryLimit L A₁ (pt3 x₀ (-L / 2)) M₁)
    (hlim₂ : HasEssBdryLimit L A₂ (pt3 x₀ (-L / 2)) M₂)
    (hn₁ : M₁ 0 2 = 0 ∧ M₁ 1 2 = 0 ∧ M₁ 0 0 * M₁ 1 1 - M₁ 0 1 ^ 2 = 1)
    (hn₂ : M₂ 0 2 = 0 ∧ M₂ 1 2 = 0 ∧ M₂ 0 0 * M₂ 1 1 - M₂ 0 1 ^ 2 = 1)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) :
    M₁ = M₂ := by
  sorry

/-- **Full `H¹(Q_{L₂})` Runge Approximation Density for Measurable `L∞` Elliptic Operators:**
for `L₂ < L₁` and `A` measurable elliptic on `Q_{L₁}` equal to `c I₃` (`c ≠ 0`) a.e. on the shell
`Q_{L₁} \ Q_{L₂}`, every weak `A`-harmonic lift `U_in` on `Q_{L₂}` with `C²` data is approximated
to any precision `ε > 0` in `H¹(Q_{L₂})` norm by the restriction of a weak `A`-harmonic lift on
`Q_{L₁}` with `C²` data. -/
theorem runge_density_harm_inner_cube_3D_H1 {L₁ L₂ c c_min C_max : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (h : L₂ < L₁) (hc_min : 0 < c_min) (hc : c ≠ 0) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A)
    (hA : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    {G : R3 → ℝ} (hG : ContDiff ℝ 2 G) {G_in U_in : H1Ambient L₂}
    (hG_jet : IsH1Jet L₂ G G_in)
    (hU_in : IsWeakH1AnisoHarmonic L₂ A U_in) (hU_sub : U_in - G_in ∈ H10Box3 L₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : R3 → ℝ) (G_out U_out : H1Ambient L₁) (U_restr : H1Ambient L₂),
      ContDiff ℝ 2 g ∧ IsH1Jet L₁ g G_out ∧
      IsWeakH1AnisoHarmonic L₁ A U_out ∧ U_out - G_out ∈ H10Box3 L₁ ∧
      (U_restr : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L₂] (U_out : R3 → EuclideanSpace ℝ (Fin 4)) ∧
      ‖U_restr - U_in‖ < ε := by
  sorry

/-- **Layer-Stripping Weak `H¹` DtN Reduction:**
if two bounded measurable uniformly elliptic tensors equal `c I₃` (`c ≠ 0`) a.e. on the shell
`Q_{L₁} \ Q_{L₂}` and have equal weak `H¹(Q_{L₁})` DtN forms, then they have equal weak `H¹(Q_{L₂})`
DtN forms on the inner cube `Q_{L₂}`. -/
theorem layer_peeling_dtn_reduction_3D_H1 {L₁ L₂ c c_min C_max : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (h : L₂ < L₁) (hc_min : 0 < c_min) (hc : c ≠ 0) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L₁ c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L₁ c_min C_max A₂)
    (hA₁ : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A₁ x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hA₂ : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A₂ x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hdtn : HasEqualWeakH1AnisoDtN L₁ A₁ A₂) :
    HasEqualWeakH1AnisoDtN L₂ A₁ A₂ := by
  sorry

/-- **Global Uniqueness for Non-Monotone Discontinuous Layered Conductivities (`n + 1` Nested Cubes):**
equal weak `H¹` DtN forms on `Q_{ℓ 0}` uniquely recover all `n + 1` arbitrary positive layer values
`a k = b k` (zero ordering/monotonicity and zero smallness). -/
theorem nonmonotone_nested_cube_layered_calderon_3D_H1 {n : ℕ} {a b ℓ : ℕ → ℝ} {c_min C_max : ℝ}
    (hc_min : 0 < c_min) (hℓ : ∀ k, 0 < ℓ k) (hdec : ∀ k < n, ℓ (k + 1) < ℓ k)
    (ha : ∀ k ≤ n, c_min ≤ a k ∧ a k ≤ C_max) (hb : ∀ k ≤ n, c_min ≤ b k ∧ b k ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN (ℓ 0) (isoMat3 (nestedCubeCond n a ℓ))
      (isoMat3 (nestedCubeCond n b ℓ))) :
    (∀ k ≤ n, a k = b k) ∧ nestedCubeCond n a ℓ = nestedCubeCond n b ℓ := by
  sorry

/-- **Global Uniqueness for Discontinuous Shells Surrounding an Unknown `C¹` Core:**
equal weak `H¹` DtN forms on `Q_{ℓ 0}` recover all `n` arbitrary discontinuous shell constants AND
the unknown `C¹` core `γ₁ = γ₂` (with unknown, unnormalized boundary constants `κ₁, κ₂`). -/
theorem discontinuous_shells_plus_c1_core_calderon_3D_H1 {n : ℕ} {a b ℓ : ℕ → ℝ}
    {γ₁ γ₂ : R3 → ℝ} {R κ₁ κ₂ c_min C_max : ℝ} (hc_min : 0 < c_min) (hℓ : ∀ k, 0 < ℓ k)
    (hdec : ∀ k < n, ℓ (k + 1) < ℓ k)
    (ha : ∀ k < n, c_min ≤ a k ∧ a k ≤ C_max) (hb : ∀ k < n, c_min ≤ b k ∧ b k ≤ C_max)
    (hR : 0 ≤ R) (hRL : 2 * R < ℓ n) (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - κ₁) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - κ₂) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN (ℓ 0) (isoMat3 (layeredCond n a ℓ γ₁))
      (isoMat3 (layeredCond n b ℓ γ₂))) :
    (∀ k < n, a k = b k) ∧ γ₁ = γ₂ ∧ layeredCond n a ℓ γ₁ = layeredCond n b ℓ γ₂ := by
  sorry

/-- **Non-Monotone Discontinuous Three-Layer Witness (`1, 3, 1/2`):**
`threeLayerCond L` is discontinuous, comparable with `1` in neither direction a.e., uniquely
solvable in `H¹(Q_L)` on `cornerSqTrace L`, and strictly separated from `1` by its weak `H¹` DtN. -/
theorem threeLayerCond_witness {L : ℝ} (hL : 0 < L) :
    (¬ Continuous (threeLayerCond L)) ∧
    (¬ ∀ᵐ x ∂(μBox3 L), 1 ≤ threeLayerCond L x) ∧
    (¬ ∀ᵐ x ∂(μBox3 L), threeLayerCond L x ≤ 1) ∧
    (∃ G : H1Ambient L, IsH1Jet L (cornerSqTrace L) G ∧
      ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L (isoMat3 (threeLayerCond L)) U ∧
        U - G ∈ H10Box3 L) ∧
    (¬ HasEqualWeakH1AnisoDtN L (isoMat3 (threeLayerCond L)) (isoMat3 fun _ => 1)) := by
  sorry


/-- Unconditional measurable `L∞` weak `H¹(Q_L)` Lax–Milgram Dirichlet solvability. -/
theorem exists_unique_weakAnisoDirichletLiftMeas {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) :
    ∀ G ∈ H1Box3 L, ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L A U ∧ U - G ∈ H10Box3 L := by
  sorry

/-- Arbitrarily small single-face open-patch to full-boundary weak `H¹` DtN extension (known collar). -/
theorem hasEqualWeakH1AnisoDtN_of_local_patch_known_collar
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hlocal : HasEqualWeakH1LocalPatchDtN L a₁ b₁ a₂ b₂ A₁ A₂) :
    HasEqualWeakH1AnisoDtN L A₁ A₂ := by
  sorry

/-- Arbitrarily small single-face patch 3D `C¹` Calderón uniqueness with known Euclidean collar. -/
theorem local_patch_c1_calderon_uniqueness_3D_H1
    {R L c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlocal : HasEqualWeakH1LocalPatchDtN L a₁ b₁ a₂ b₂ (isoMat3 γ₁) (isoMat3 γ₂)) :
    γ₁ = γ₂ := by
  sorry

/-- Arbitrarily small-patch discontinuous measurable `L∞` anisotropic monotone uniqueness (`A₂ ⪰ I₃` or `A₂ ⪯ I₃`). -/
theorem local_patch_measurable_aniso_monotone_3D_H1
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ 1) (hC_ge : 1 ≤ C_max)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hmono : (∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
        dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≤ dotProduct v ((A₂ x).mulVec v)) ∨
      (∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
        dotProduct v ((A₂ x).mulVec v) ≤ dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v)))
    (hlocal : HasEqualWeakH1LocalPatchDtN L a₁ b₁ a₂ b₂ (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) A₂) :
    A₂ =ᵐ[μBox3 L] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  sorry

end LayeredLInfCalderonRunge3DChallenge
end
