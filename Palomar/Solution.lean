/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import LayeredLInfCalderonRunge3D

/-!
# Solution: Layered Discontinuous `L∞` 3D Calderón Uniqueness, Boundary Determination, and `H¹` Runge Density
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

section Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]
          ext x
          constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V
    constructor
    · rintro ⟨e, he, hb, hjet⟩
      exact ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨_, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakAnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => ?_⟩
    exact hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma hasEqualWeakH1MeasurableAnisoDtN_toExt {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) :
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.HasEqualWeakH1MeasurableAnisoDtN
      hL hc_min hE₁ hE₂ := by
  intro g h hg hh
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₂ G
  have hU₁ : IsWeakH1AnisoHarmonic L A₁ U₁.1 :=
    (isWeakAnisoHarmonic_iff hL A₁ U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁ G⟩
  have hU₂ : IsWeakH1AnisoHarmonic L A₂ U₂.1 :=
    (isWeakAnisoHarmonic_iff hL A₂ U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂ G⟩
  have hsub₁ : U₁.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ G⟩
  have hsub₂ : U₂.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ G⟩
  exact hdtn g h hg hh G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    hU₁ hsub₁ hU₂ hsub₂

private lemma hasEqualWeakH1MeasurableAnisoDtN_ofExt {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hdtn : MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.HasEqualWeakH1MeasurableAnisoDtN
      hL hc_min hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN L A₁ A₂ := by
  intro g h hg hh G H U₁ U₂ hG hH hU₁ hsub₁ hU₂ hsub₂
  let G' := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H' := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  have hG_eq : G = G'.1 := eq_embH1_of_isH1Jet hL (hg.of_le (by norm_num)) hG
  have hH_eq : H = H'.1 := eq_embH1_of_isH1Jet hL (hh.of_le (by norm_num)) hH
  subst hG_eq; subst hH_eq
  obtain ⟨hU₁_mem, hU₁_h⟩ := (isWeakAnisoHarmonic_iff hL A₁ U₁).mp hU₁
  obtain ⟨hU₂_mem, hU₂_h⟩ := (isWeakAnisoHarmonic_iff hL A₂ U₂).mp hU₂
  obtain ⟨_, hsub₁'⟩ := (mem_H10Box3_iff hL _).mp hsub₁
  obtain ⟨_, hsub₂'⟩ := (mem_H10Box3_iff hL _).mp hsub₂
  have hu₁ : (⟨U₁, hU₁_mem⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₁ G' :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique hL hc_min hE₁ hsub₁' hU₁_h
  have hu₂ : (⟨U₂, hU₂_mem⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₂ G' :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique hL hc_min hE₂ hsub₂' hU₂_h
  have hU₁_eq : U₁ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₁ G').1 :=
    congrArg Subtype.val hu₁
  have hU₂_eq : U₂ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₂ G').1 :=
    congrArg Subtype.val hu₂
  rw [hU₁_eq, hU₂_eq]
  exact hdtn g h hg hh

private lemma layeredCond_eq_ext (n : ℕ) (a ℓ : ℕ → ℝ) (core : R3 → ℝ) :
    layeredCond n a ℓ core =
      MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.layeredCond n a ℓ core := by
  induction n generalizing a ℓ with
  | zero => rfl
  | succ n ih =>
    funext x
    dsimp only [layeredCond,
      MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.layeredCond]
    by_cases hx : x ∈ boxSetND b3 (ℓ 1)
    · have hx' : x ∈ MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.boxSetND
          MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.b3 (ℓ 1) := hx
      rw [if_pos hx, if_pos hx', ih]
    · have hx' : x ∉ MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.boxSetND
          MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.b3 (ℓ 1) := hx
      rw [if_neg hx, if_neg hx']

private lemma nestedCubeCond_eq_ext (n : ℕ) (a ℓ : ℕ → ℝ) :
    nestedCubeCond n a ℓ =
      MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.nestedCubeCond n a ℓ :=
  layeredCond_eq_ext n a ℓ (fun _ => a n)

private lemma threeLayerCond_eq_ext (L : ℝ) :
    threeLayerCond L =
      MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.threeLayerCond L :=
  nestedCubeCond_eq_ext 2 witnessVal (dyadicSide L)


private lemma hasEqualWeakH1LocalPatchMeasurableDtN_toExt {L c_min C_max a₁ b₁ a₂ b₂ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hlocal : HasEqualWeakH1LocalPatchDtN L a₁ b₁ a₂ b₂ A₁ A₂) :
    MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D.HasEqualWeakH1LocalPatchMeasurableDtN
      hL hc_min a₁ b₁ a₂ b₂ hE₁ hE₂ := by
  intro g h hg hh hgp hhp
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₂ G
  have hU₁ : IsWeakH1AnisoHarmonic L A₁ U₁.1 :=
    (isWeakAnisoHarmonic_iff hL A₁ U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁ G⟩
  have hU₂ : IsWeakH1AnisoHarmonic L A₂ U₂.1 :=
    (isWeakAnisoHarmonic_iff hL A₂ U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂ G⟩
  have hsub₁ : U₁.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ G⟩
  have hsub₂ : U₂.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ G⟩
  exact hlocal g h hg hh hgp hhp G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    hU₁ hsub₁ hU₂ hsub₂

private lemma hasEqualWeakH1LocalPatchDtN_toExt {L c_min C_max a₁ b₁ a₂ b₂ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlocal : HasEqualWeakH1LocalPatchDtN L a₁ b₁ a₂ b₂ (isoMat3 γ₁) (isoMat3 γ₂)) :
    MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D.HasEqualWeakH1LocalPatchDtN
      hL hc_min a₁ b₁ a₂ b₂
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁_cont)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂_cont)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂) := by
  intro g h hg hh hgp hhp
  let hA₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁_cont
  let hA₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂_cont
  let hE₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁
  let hE₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₁ hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₂ hE₂ G
  have hU₁ : IsWeakH1AnisoHarmonic L (isoMat3 γ₁) U₁.1 :=
    (isWeakAnisoHarmonic_iff hL (isoMat3 γ₁) U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ G⟩
  have hU₂ : IsWeakH1AnisoHarmonic L (isoMat3 γ₂) U₂.1 :=
    (isWeakAnisoHarmonic_iff hL (isoMat3 γ₂) U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ G⟩
  have hsub₁ : U₁.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ G⟩
  have hsub₂ : U₂.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ G⟩
  exact hlocal g h hg hh hgp hhp G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    hU₁ hsub₁ hU₂ hsub₂

end Bridge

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
    M₁ = M₂ :=
  MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.linf_local_bdry_matrix_determination_3D_H1
    hL hc_min hE₁ hE₂ hM₁ hM₂ hx0 hx1 hlim₁ hlim₂ hn₁ hn₂
    (hasEqualWeakH1MeasurableAnisoDtN_toExt hL hc_min hE₁ hE₂ hdtn)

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
  let G' := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L₂ hL₂ G (hG.of_le (by norm_num))
  have hG_eq : G_in = G'.1 := eq_embH1_of_isH1Jet hL₂ (hG.of_le (by norm_num)) hG_jet
  subst hG_eq
  obtain ⟨hU_mem, hU_h⟩ := (isWeakAnisoHarmonic_iff hL₂ A U_in).mp hU_in
  obtain ⟨_, hsub'⟩ := (mem_H10Box3_iff hL₂ _).mp hU_sub
  let hE₂ := MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.isMeasurableAnisoElliptic_restrict hE h.le
  have hu_eq : (⟨U_in, hU_mem⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L₂) =
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL₂ hc_min hE₂ G' :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique hL₂ hc_min hE₂ hsub' hU_h
  have hmem := MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.runge_density_harm_inner_cube_3D_H1
    hL₁ hL₂ h hc_min hc hE hA G hG
  rw [← hu_eq] at hmem
  obtain ⟨v, hv_mem, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  rcases hv_mem with ⟨g, hg, rfl⟩
  let G_out := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L₁ hL₁ g (hg.of_le (by norm_num))
  let U_out := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL₁ hc_min hE G_out
  let U_restr := MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.restrH1 hL₂ h.le U_out
  refine ⟨g, G_out.1, U_out.1, U_restr.1, hg, isH1Jet_embH1 hL₁ (hg.of_le (by norm_num)),
    (isWeakAnisoHarmonic_iff hL₁ A U_out.1).mpr ⟨U_out.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic hL₁ hc_min hE G_out⟩,
    (mem_H10Box3_iff hL₁ _).mpr ⟨(U_out - G_out).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem hL₁ hc_min hE G_out⟩,
    MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.restrH1_coeFn hL₂ h.le U_out, ?_⟩
  rw [dist_comm, dist_eq_norm] at hdist
  exact hdist

theorem layer_peeling_dtn_reduction_3D_H1 {L₁ L₂ c c_min C_max : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (h : L₂ < L₁) (hc_min : 0 < c_min) (hc : c ≠ 0) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L₁ c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L₁ c_min C_max A₂)
    (hA₁ : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A₁ x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hA₂ : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A₂ x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hdtn : HasEqualWeakH1AnisoDtN L₁ A₁ A₂) :
    HasEqualWeakH1AnisoDtN L₂ A₁ A₂ :=
  hasEqualWeakH1MeasurableAnisoDtN_ofExt hL₂ hc_min
    (MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.isMeasurableAnisoElliptic_restrict hE₁ h.le)
    (MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.isMeasurableAnisoElliptic_restrict hE₂ h.le)
    (MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.layer_peeling_dtn_reduction_3D_H1
      hL₁ hL₂ h hc_min hc hE₁ hE₂ hA₁ hA₂
      (hasEqualWeakH1MeasurableAnisoDtN_toExt hL₁ hc_min hE₁ hE₂ hdtn))

theorem nonmonotone_nested_cube_layered_calderon_3D_H1 {n : ℕ} {a b ℓ : ℕ → ℝ} {c_min C_max : ℝ}
    (hc_min : 0 < c_min) (hℓ : ∀ k, 0 < ℓ k) (hdec : ∀ k < n, ℓ (k + 1) < ℓ k)
    (ha : ∀ k ≤ n, c_min ≤ a k ∧ a k ≤ C_max) (hb : ∀ k ≤ n, c_min ≤ b k ∧ b k ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN (ℓ 0) (isoMat3 (nestedCubeCond n a ℓ))
      (isoMat3 (nestedCubeCond n b ℓ))) :
    (∀ k ≤ n, a k = b k) ∧ nestedCubeCond n a ℓ = nestedCubeCond n b ℓ := by
  rw [nestedCubeCond_eq_ext n a ℓ, nestedCubeCond_eq_ext n b ℓ] at hdtn ⊢
  exact MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.nonmonotone_nested_cube_layered_calderon_3D_H1
    hc_min hℓ hdec ha hb
    (hasEqualWeakH1MeasurableAnisoDtN_toExt (hℓ 0) hc_min
      (MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.isMeasurableAnisoElliptic_nestedCubeCond (n := n) (ℓ := ℓ) ha)
      (MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.isMeasurableAnisoElliptic_nestedCubeCond (n := n) (ℓ := ℓ) hb)
      hdtn)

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
  rw [layeredCond_eq_ext n a ℓ γ₁, layeredCond_eq_ext n b ℓ γ₂] at hdtn ⊢
  exact MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.discontinuous_shells_plus_c1_core_calderon_3D_H1
    hc_min hℓ hdec ha hb hR hRL hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂
    (hasEqualWeakH1MeasurableAnisoDtN_toExt (hℓ 0) hc_min
      (MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.isMeasurableAnisoElliptic_layeredCond (n := n) (ℓ := ℓ) hγ₁.continuous.measurable ha hbnd₁)
      (MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.isMeasurableAnisoElliptic_layeredCond (n := n) (ℓ := ℓ) hγ₂.continuous.measurable hb hbnd₂)
      hdtn)

theorem threeLayerCond_witness {L : ℝ} (hL : 0 < L) :
    (¬ Continuous (threeLayerCond L)) ∧
    (¬ ∀ᵐ x ∂(μBox3 L), 1 ≤ threeLayerCond L x) ∧
    (¬ ∀ᵐ x ∂(μBox3 L), threeLayerCond L x ≤ 1) ∧
    (∃ G : H1Ambient L, IsH1Jet L (cornerSqTrace L) G ∧
      ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L (isoMat3 (threeLayerCond L)) U ∧
        U - G ∈ H10Box3 L) ∧
    (¬ HasEqualWeakH1AnisoDtN L (isoMat3 (threeLayerCond L)) (isoMat3 fun _ => 1)) := by
  rw [threeLayerCond_eq_ext L]
  obtain ⟨hnc, hnm1, hnm2, _, hndtn⟩ :=
    MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.threeLayerCond_witness hL
  refine ⟨hnc, hnm1, hnm2, ?_, fun hdtn =>
    hndtn (hasEqualWeakH1MeasurableAnisoDtN_toExt hL (by norm_num : (0 : ℝ) < 1 / 2)
      MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.isMeasurableAnisoElliptic_threeLayerCond
      MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.isMeasurableAnisoElliptic_one hdtn)⟩
  let hE := MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D.isMeasurableAnisoElliptic_threeLayerCond (L := L)
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.cornerSqTrace L)
    ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.contDiff_cornerSqTrace L).of_le (by simp))
  let u := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL (by norm_num : (0 : ℝ) < 1 / 2) hE G
  refine ⟨G.1, isH1Jet_embH1 hL
    ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.contDiff_cornerSqTrace L).of_le (by simp)),
    ⟨u.1, ⟨(isWeakAnisoHarmonic_iff hL _ u.1).mpr ⟨u.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic hL (by norm_num : (0 : ℝ) < 1 / 2) hE G⟩,
      (mem_H10Box3_iff hL _).mpr ⟨(u - G).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem hL (by norm_num : (0 : ℝ) < 1 / 2) hE G⟩⟩,
      ?_⟩⟩
  rintro V ⟨hV_harm, hV_sub⟩
  obtain ⟨hV_mem, hV_h⟩ := (isWeakAnisoHarmonic_iff hL _ V).mp hV_harm
  obtain ⟨_, hV_0⟩ := (mem_H10Box3_iff hL _).mp hV_sub
  exact congrArg Subtype.val
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique
      hL (by norm_num : (0 : ℝ) < 1 / 2) hE hV_0 hV_h)


theorem exists_unique_weakAnisoDirichletLiftMeas {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) :
    ∀ G ∈ H1Box3 L, ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L A U ∧ U - G ∈ H10Box3 L := by
  intro G hG
  let g : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :=
    ⟨G, (mem_H1Box3_iff L G).mp hG⟩
  let u := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE g
  refine ⟨u.1, ⟨(isWeakAnisoHarmonic_iff hL A u.1).mpr ⟨u.2,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g⟩,
    (mem_H10Box3_iff hL _).mpr ⟨(u - g).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g⟩⟩, ?_⟩
  rintro V ⟨hV_harm, hV_sub⟩
  obtain ⟨hV_mem, hV_h⟩ := (isWeakAnisoHarmonic_iff hL A V).mp hV_harm
  obtain ⟨_, hV_0⟩ := (mem_H10Box3_iff hL _).mp hV_sub
  exact congrArg Subtype.val
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique
      hL hc_min hE hV_0 hV_h)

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
    HasEqualWeakH1AnisoDtN L A₁ A₂ :=
  hasEqualWeakH1MeasurableAnisoDtN_ofExt hL hc_min hE₁ hE₂
    (MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D.hasEqualWeakH1MeasurableAnisoDtN_of_local_patch_known_collar
      hL hR hRL hc_min ha₁ h1 hb₁ ha₂ h2 hb₂ hE₁ hE₂ hA₁_collar hA₂_collar
      (hasEqualWeakH1LocalPatchMeasurableDtN_toExt hL hc_min hE₁ hE₂ hlocal))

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
    γ₁ = γ₂ :=
  MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D.local_patch_c1_calderon_uniqueness_3D_H1
    hL hR hRL hc_min ha₁ h1 hb₁ ha₂ h2 hb₂ hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂
    (hasEqualWeakH1LocalPatchDtN_toExt hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ hlocal)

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
  have hE₁ : IsMeasurableAnisoElliptic L c_min C_max (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.isMeasurableAnisoElliptic_const
      Matrix.isSymm_one (fun v => by
        rw [Matrix.one_mulVec]
        have hsq : dotProduct v v = ∑ i : Fin 3, v i ^ 2 := by
          unfold dotProduct; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsq]
        have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact ⟨by nlinarith, by nlinarith⟩)
  rcases hmono with hge | hle
  · exact MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D.local_patch_measurable_aniso_monotone_ge_3D_H1
      hL hR hRL hc_min hc_le hC_ge ha₁ h1 hb₁ ha₂ h2 hb₂ hE₂ hA₂_collar hge
      (hasEqualWeakH1LocalPatchMeasurableDtN_toExt hL hc_min hE₁ hE₂ hlocal)
  · exact MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D.local_patch_measurable_aniso_monotone_le_3D_H1
      hL hR hRL hc_min hc_le hC_ge ha₁ h1 hb₁ ha₂ h2 hb₂ hE₂ hA₂_collar hle
      (hasEqualWeakH1LocalPatchMeasurableDtN_toExt hL hc_min hE₁ hE₂ hlocal)

end LayeredLInfCalderonRunge3DChallenge
end
