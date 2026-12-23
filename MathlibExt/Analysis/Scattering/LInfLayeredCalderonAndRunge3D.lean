/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
public import MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D

/-!
# Layered discontinuous 3D Calderón uniqueness, boundary determination and Runge density (`AH68`)

Weak `H¹(Q_L)` Dirichlet-to-Neumann (DtN) results on the cube for bounded measurable (`L∞`)
conductivities with jump discontinuities.

## Contents

1. **Boundary value determination.** `linf_bdry_energy_asymp_3D_H1` bounds the DtN energy of the
   localized boundary quasimodes `roughWkbCos/Sin`, using only that the measurable field `A` is
   close to a constant matrix `M` a.e. in a small ball around the boundary point `(x₀, -L/2)`
   (`HasEssBdryLimit`). It gives `linf_local_bdry_value_determination_3D_H1` (isotropic values) and
   `linf_local_bdry_matrix_determination_3D_H1` (matrices in boundary normal form with unit
   tangential determinant). Being a.e. constant near the point, or Hölder at the point, suffices.
2. **Runge density and layer peeling.** `h1_h10_ibp` and `mem_H10Box3_of_free_ibp` characterise
   `H¹₀(Q_L)` by integration by parts against free smooth fields. This gives extension by zero
   between cubes, `runge_orthogonality_3D_H1` and `runge_density_harm_inner_cube_3D_H1`: weak
   solutions on `Q_{L₂}` with `C²` data are `H¹` limits of restrictions of weak solutions on
   `Q_{L₁}` when the shell between the cubes is a known constant.
   `layer_peeling_dtn_reduction_3D_H1` transfers equality of DtN forms from `Q_{L₁}` to `Q_{L₂}` for
   arbitrary measurable elliptic matrix fields inside.
3. **Layered uniqueness.** `peel_unknown_shell_3D_H1` and `layered_shells_peeling_3D_H1` recover
   unknown shell constants one by one. `nonmonotone_nested_cube_layered_calderon_3D_H1` recovers all
   values on any finite number of nested cubes, with no ordering or smallness.
   `discontinuous_shells_plus_c1_core_calderon_3D_H1` allows an unknown `C¹` core that is an unknown
   constant near the boundary of the innermost cube.
4. **Smooth approximation.** `lipschitz_mollification_dtn_convergence_3D_H1` (explicit mollifiers,
   uniform rate) and `linf_smooth_dtn_approximation_3D_H1` (any bounded measurable conductivity is
   an a.e. limit of `C^∞` ones with convergent DtN forms).
5. **Witness.** `threeLayerCond_witness`: values `1, 3, 1/2` on dyadic nested cubes. It is
   discontinuous, comparable with `1` in neither direction, uniquely solvable for the boundary data
   `cornerSqTrace L`, and has a DtN form different from that of `1`.

## Attribution and scope

The strategy is classical: boundary determination and layer stripping for piecewise constant and
piecewise analytic conductivities go back to Druskin (1982) and Kohn–Vogelius (1984, 1985); see also
Alessandrini–Vessella (2005) for stability in the piecewise constant case. The density step is the
Runge approximation property of Lax (1956), Malgrange (1956) and Browder (1962). The `C¹` core uses
the formalized Haberman–Tataru (2013) uniqueness theorem.

The two conductivities share the **same, known** nested concentric cubes `Q_{ℓ k}`, the shells are
isotropic constants, and the core is either constant, or `C¹` and constant near its boundary.
Recovery of unknown interfaces is not claimed. The peeling step allows arbitrary measurable cores,
but it only transfers DtN equality to the inner cube and does not identify such a core. The smooth
approximation is a statement about the forward map and implies no uniqueness. No theorem here
addresses uniqueness for general bounded measurable conductivities in three dimensions.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix Convolution
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D (contDiff_mollify3D_two)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru

/-! ## Section 0: Free integration by parts characterises `H¹₀(Q_L)` -/

section FreeIBP

/-- Coordinate form of membership in the half-open cube `Q_L`. -/
theorem mem_boxSetND_b3 {L : ℝ} {x : R3} :
    x ∈ boxSetND b3 L ↔ ∀ k : Fin 3, -L / 2 < x k ∧ x k ≤ L / 2 := by
  refine forall_congr' fun k => ?_
  rw [show ⟪b3 k, x⟫ = x k by simp [b3, EuclideanSpace.inner_single_left]]
  rfl

theorem memLp_coord {L : ℝ} (U : H1Ambient L) (k : Fin 4) :
    MemLp (fun x => (U x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp_memLp' (Lp.memLp U)

theorem integrable_coord_mul {L : ℝ} (U : H1Ambient L) (k : Fin 4) {f : R3 → ℝ}
    (hf : MemLp f 2 (μBox3 L)) :
    Integrable (fun x => (U x : EuclideanSpace ℝ (Fin 4)) k * f x) (μBox3 L) :=
  (memLp_coord U k).integrable_mul hf

theorem embH1_coeFn {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    ∀ᵐ x ∂(μBox3 L), ((embH1 L hL u hu).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 u x :=
  (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp

theorem jet4_zero_apply (u : R3 → ℝ) (x : R3) : jet4 u x 0 = u x := rfl

theorem jet4_succ_apply (u : R3 → ℝ) (x : R3) (j : Fin 3) : jet4 u x j.succ = gradVec u x j := rfl

theorem inner_ibpTestLp_eq_integral {L : ℝ} (U : H1Ambient L) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (j : Fin 3) :
    ⟪U, ibpTestLp L φ hφ j⟫ =
      ∫ x in boxSetND b3 L, ((U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x +
        (U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ j)).coeFn_toLp]
    with x hx
  change ⟪U x, (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ j)).toLp
    (ibpTestVec φ j) x⟫ = _
  rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
  have h1' : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2' : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3' : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp,
    h1', h2', h3']
  fin_cases j <;> simp [Fin.succ] <;> ring

theorem mem_H1Box3_iff {L : ℝ} (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ ∀ φ : R3 → ℝ, ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x in boxSetND b3 L, ((U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x +
        (U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j) = 0 := by
  constructor
  · intro h φ hφ hb j
    rw [← inner_ibpTestLp_eq_integral U (hφ.of_le (by norm_num)) j]
    exact h φ hφ hb j
  · intro h φ hφ hb j
    rw [inner_ibpTestLp_eq_integral]
    exact h φ hφ hb j

/-- `L²` inner product against an embedded `C¹` function, in coordinates. -/
theorem inner_embH1_eq_integral {L : ℝ} (hL : 0 < L) (U : H1Ambient L) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ⟪U, (embH1 L hL φ hφ).1⟫ =
      ∫ x in boxSetND b3 L, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * φ x +
        ∑ j : Fin 3, (U x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec φ x j) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [embH1_coeFn hL hφ] with x hx
  rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_succ (n := 3)]
  change jet4 φ x 0 * _ + ∑ j : Fin 3, jet4 φ x j.succ * _ = _
  simp only [jet4_zero_apply, jet4_succ_apply]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Continuity of `v ↦ ∫_{Q_L} f · v_k` on `H¹(Q_L)` for `f ∈ L²(Q_L)`. -/
theorem continuous_integral_mul_coord {L : ℝ} {f : R3 → ℝ} (hf : MemLp f 2 (μBox3 L))
    (k : Fin 4) :
    Continuous fun v : H1Box3 L =>
      ∫ x in boxSetND b3 L, f x * (v.1 x : EuclideanSpace ℝ (Fin 4)) k := by
  have hF : MemLp (fun x => f x • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 4)))
      2 (μBox3 L) :=
    (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 4))).comp_memLp' hf
  have heq : (fun v : H1Box3 L =>
      ∫ x in boxSetND b3 L, f x * (v.1 x : EuclideanSpace ℝ (Fin 4)) k) =
      fun v : H1Box3 L => ⟪hF.toLp _, v.1⟫ := by
    funext v
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx, inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  rw [heq]
  exact continuous_const.inner continuous_subtype_val

/-- **Mutual integration by parts** between `H¹(Q_L)` and `H¹₀(Q_L)`. -/
theorem h1_h10_ibp {L : ℝ} (hL : 0 < L) (U : H1Box3 L) {e : H1Box3 L} (he : e ∈ H10Box3 L hL)
    (j : Fin 3) :
    ∫ x in boxSetND b3 L,
      ((U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * (e.1 x : EuclideanSpace ℝ (Fin 4)) 0 +
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (e.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) = 0 := by
  have hsplit : ∀ v : H1Box3 L, ∫ x in boxSetND b3 L,
      ((U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 +
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) =
      (∫ x in boxSetND b3 L,
        (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) +
      ∫ x in boxSetND b3 L,
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ :=
    fun v => integral_add (integrable_coord_mul U.1 j.succ (memLp_coord v.1 0))
      (integrable_coord_mul U.1 0 (memLp_coord v.1 j.succ))
  refine H10Box3_closed_prop hL (P := fun v => ∫ x in boxSetND b3 L,
      ((U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 +
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) = 0)
    ?_ (fun φ hφ hb => ?_) e he
  · simp only [hsplit]
    exact isClosed_eq ((continuous_integral_mul_coord (memLp_coord U.1 j.succ) 0).add
      (continuous_integral_mul_coord (memLp_coord U.1 0) j.succ)) continuous_const
  · rw [← (mem_H1Box3_iff U.1).1 U.2 φ hφ hb j]
    refine integral_congr_ae ?_
    filter_upwards [embH1_coeFn hL (hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))] with x hx
    rw [hx, jet4_zero_apply, jet4_succ_apply]

theorem contDiff_gradVec_coord {Φ : R3 → ℝ} (hΦ : ContDiff ℝ 2 Φ) (j : Fin 3) :
    ContDiff ℝ 1 (fun z => gradVec Φ z j) :=
  (hΦ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- **Free integration by parts characterises zero trace.** If `u ∈ H¹(Q_L)` satisfies
`∫_{Q_L} (∂_j u · Ψ + u · ∂_j Ψ) = 0` for every `C¹` function `Ψ`, with no boundary condition on
`Ψ`, then `u ∈ H¹₀(Q_L)`. This is the converse of `h10_ibp_free_test`; the proof tests the
component of `u` orthogonal to `H¹₀(Q_L)` against the Dirichlet sine basis. -/
theorem mem_H10Box3_of_free_ibp {L : ℝ} (hL : 0 < L) {u : H1Box3 L}
    (hu : ∀ Ψ : R3 → ℝ, ContDiff ℝ 1 Ψ → ∀ j : Fin 3,
      ∫ x in boxSetND b3 L, ((u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * Ψ x +
        (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec Ψ x j) = 0) :
    u ∈ H10Box3 L hL := by
  let p : H1Box3 L := (H10Box3 L hL).starProjection u
  have hp : p ∈ H10Box3 L hL := Submodule.starProjection_apply_mem _ u
  let r : H1Box3 L := u - p
  have hr_orth : r ∈ (H10Box3 L hL)ᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hr_ibp : ∀ Ψ : R3 → ℝ, ContDiff ℝ 1 Ψ → ∀ j : Fin 3,
      ∫ x in boxSetND b3 L, ((r.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * Ψ x +
        (r.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec Ψ x j) = 0 := fun Ψ hΨ j => by
    rw [← inner_ibpTestLp_eq_integral r.1 hΨ j]
    change ⟪u.1 - p.1, ibpTestLp L Ψ hΨ j⟫ = 0
    rw [inner_sub_left, inner_ibpTestLp_eq_integral, inner_ibpTestLp_eq_integral, hu Ψ hΨ j,
      h10_ibp_free_test hL hp hΨ j, sub_zero]
  have hval : ∀ m : Fin 3 → ℕ, ∫ x in boxSetND b3 L,
      (r.1 x : EuclideanSpace ℝ (Fin 4)) 0 * sineMode3D L m x = 0 := fun m => by
    have hm2 : ContDiff ℝ 2 (sineMode3D L m) := (contDiff_sineMode3D L m).of_le (by simp)
    have hm1 : ContDiff ℝ 1 (sineMode3D L m) := hm2.of_le (by norm_num)
    have hmem := embH1_mem_H10Box3 hL hm2 (vanishesBoxBdryR_sineMode3D hL m)
    have horth : ⟪r.1, (embH1 L hL (sineMode3D L m) hm1).1⟫ = 0 := by
      have h0 : ⟪embH1 L hL (sineMode3D L m) hm1, r⟫ = 0 := hr_orth _ hmem
      rw [Submodule.coe_inner] at h0
      rw [real_inner_comm]
      exact h0
    rw [inner_embH1_eq_integral hL r.1 hm1] at horth
    have hdj : ∀ j : Fin 3, MemLp (fun x => gradVec (sineMode3D L m) x j) 2 (μBox3 L) := fun j =>
      memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 hm1 j)
    have hddj : ∀ j : Fin 3, MemLp
        (fun x => gradVec (fun z => gradVec (sineMode3D L m) z j) x j) 2 (μBox3 L) := fun j =>
      memLp_two_μBox3_of_continuous L
        (continuous_gradVec_coord_h1 (contDiff_gradVec_coord hm2 j) j)
    have hIj : ∀ j : Fin 3, Integrable (fun x =>
        (r.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j +
          (r.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
            gradVec (fun z => gradVec (sineMode3D L m) z j) x j) (μBox3 L) := fun j =>
      (integrable_coord_mul r.1 j.succ (hdj j)).add (integrable_coord_mul r.1 0 (hddj j))
    have hsum : ∫ x in boxSetND b3 L, ∑ j : Fin 3,
        ((r.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j +
          (r.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
            gradVec (fun z => gradVec (sineMode3D L m) z j) x j) = 0 := by
      rw [integral_finsetSum _ fun j _ => hIj j]
      exact Finset.sum_eq_zero fun j _ => hr_ibp _ (contDiff_gradVec_coord hm2 j) j
    have hI0 : Integrable (fun x => (r.1 x : EuclideanSpace ℝ (Fin 4)) 0 * sineMode3D L m x)
        (μBox3 L) :=
      integrable_coord_mul r.1 0 (memLp_two_μBox3_of_continuous L hm1.continuous)
    have hI1 : Integrable (fun x => (r.1 x : EuclideanSpace ℝ (Fin 4)) 0 * sineMode3D L m x +
        ∑ j : Fin 3, (r.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j)
        (μBox3 L) :=
      hI0.add (integrable_finsetSum _ fun j _ => integrable_coord_mul r.1 j.succ (hdj j))
    have hI2 : Integrable (fun x => ∑ j : Fin 3,
        ((r.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j +
          (r.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
            gradVec (fun z => gradVec (sineMode3D L m) z j) x j)) (μBox3 L) :=
      integrable_finsetSum _ fun j _ => hIj j
    have hdiff := integral_sub hI1 hI2
    rw [horth, hsum, sub_zero] at hdiff
    have hfac : (1 + sineEig3D L m) * ∫ x in boxSetND b3 L,
        (r.1 x : EuclideanSpace ℝ (Fin 4)) 0 * sineMode3D L m x = 0 := by
      rw [← hdiff, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hlap := laplacianR_sineMode3D L m x
      dsimp only
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlap]
      ring
    exact (mul_eq_zero.mp hfac).resolve_left (by linarith [sineEig3D_pos hL m])
  have hr0 : ∀ᵐ x ∂(μBox3 L), (r.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    ae_eq_zero_on_subset_of_sineMode3D_orth hL (measurableSet_boxSetND b3 L) subset_rfl
      (memLp_coord r.1 0) hval
  have hrj : ∀ j : Fin 3, ∀ᵐ x ∂(μBox3 L),
      (r.1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0 := fun j =>
    ae_eq_zero_on_subset_of_sineMode3D_orth hL (measurableSet_boxSetND b3 L) subset_rfl
      (memLp_coord r.1 j.succ) fun m => by
        rw [← hr_ibp (sineMode3D L m) ((contDiff_sineMode3D L m).of_le (by simp)) j]
        refine integral_congr_ae ?_
        filter_upwards [hr0] with x hx
        rw [hx, zero_mul, add_zero]
  have hr_zero : r = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hr0, hrj 0, hrj 1, hrj 2,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)] with x h0 h1 h2 h3 hz
    change (r.1 : R3 → EuclideanSpace ℝ (Fin 4)) x =
      ((0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)) : R3 → EuclideanSpace ℝ (Fin 4)) x
    rw [hz]
    ext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hup : u = p := sub_eq_zero.mp hr_zero
  rw [hup]
  exact hp

end FreeIBP

/-! ## Restriction and zero extension between nested cubes -/

section NestedCubes

theorem boxSetND_mono {L₁ L₂ : ℝ} (h : L₂ ≤ L₁) : boxSetND b3 L₂ ⊆ boxSetND b3 L₁ := fun x hx => by
  rw [mem_boxSetND_b3] at hx ⊢
  exact fun k => ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩

theorem μBox3_mono {L₁ L₂ : ℝ} (h : L₂ ≤ L₁) : μBox3 L₂ ≤ μBox3 L₁ :=
  Measure.restrict_mono (boxSetND_mono h) le_rfl

/-- Ellipticity restricts to smaller concentric cubes. -/
theorem isMeasurableAnisoElliptic_restrict {L₁ L₂ c_min C_max : ℝ} {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A) (h : L₂ ≤ L₁) :
    IsMeasurableAnisoElliptic L₂ c_min C_max A :=
  ⟨fun i j => (hE.1 i j).mono_measure (μBox3_mono h), ae_mono (μBox3_mono h) hE.2⟩

/-- If `f` vanishes a.e. on `Q_{L₁} \ Q_{L₂}`, its integrals over the two cubes agree. -/
theorem setIntegral_box_eq_of_zero_off {L₁ L₂ : ℝ} (h : L₂ ≤ L₁) {f : R3 → ℝ}
    (hf : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → f x = 0) :
    ∫ x in boxSetND b3 L₁, f x = ∫ x in boxSetND b3 L₂, f x := by
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_boxSetND b3 L₁).nullMeasurableSet (boxSetND_mono h) ?_
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L₁)] at hf
  filter_upwards [hf] with x hx hxd
  exact hx hxd.1 hxd.2

/-- Restriction `L²(Q_{L₁}; ℝ⁴) → L²(Q_{L₂}; ℝ⁴)`. -/
noncomputable def restrLp {L₁ L₂ : ℝ} (h : L₂ ≤ L₁) (U : H1Ambient L₁) : H1Ambient L₂ :=
  ((Lp.memLp U).mono_measure (μBox3_mono h)).toLp U

theorem restrLp_coeFn {L₁ L₂ : ℝ} (h : L₂ ≤ L₁) (U : H1Ambient L₁) :
    ∀ᵐ x ∂(μBox3 L₂), restrLp h U x = U x :=
  ((Lp.memLp U).mono_measure (μBox3_mono h)).coeFn_toLp

theorem memLp_zeroExt {L₂ : ℝ} (L₁ : ℝ) (U : H1Ambient L₂) :
    MemLp ((boxSetND b3 L₂).indicator U) 2 (μBox3 L₁) :=
  ((memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L₂).nullMeasurableSet).mpr
    (Lp.memLp U)).restrict _

/-- Extension by zero `L²(Q_{L₂}; ℝ⁴) → L²(Q_{L₁}; ℝ⁴)`. -/
noncomputable def zeroExtLp {L₂ : ℝ} (L₁ : ℝ) (U : H1Ambient L₂) : H1Ambient L₁ :=
  (memLp_zeroExt L₁ U).toLp _

theorem zeroExtLp_off {L₂ : ℝ} (L₁ : ℝ) (U : H1Ambient L₂) :
    ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → zeroExtLp L₁ U x = 0 := by
  filter_upwards [(memLp_zeroExt L₁ U).coeFn_toLp] with x hx hxn
  exact hx.trans (Set.indicator_of_notMem hxn _)

theorem zeroExtLp_on {L₁ L₂ : ℝ} (h : L₂ ≤ L₁) (U : H1Ambient L₂) :
    ∀ᵐ x ∂(μBox3 L₂), zeroExtLp L₁ U x = U x := by
  filter_upwards [ae_mono (μBox3_mono h) (memLp_zeroExt L₁ U).coeFn_toLp,
    ae_restrict_mem (measurableSet_boxSetND b3 L₂)] with x hx hxm
  exact hx.trans (Set.indicator_of_mem hxm _)

/-- Extension by zero maps `H¹₀(Q_{L₂})` into `H¹₀(Q_{L₁})`. -/
theorem zeroExt_mem {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (h : L₂ ≤ L₁) {e : H1Box3 L₂}
    (he : e ∈ H10Box3 L₂ hL₂) :
    ∃ e' : H1Box3 L₁, e'.1 = zeroExtLp L₁ e.1 ∧ e' ∈ H10Box3 L₁ hL₁ := by
  have hfree : ∀ Ψ : R3 → ℝ, ContDiff ℝ 1 Ψ → ∀ j : Fin 3,
      ∫ x in boxSetND b3 L₁, ((zeroExtLp L₁ e.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * Ψ x +
        (zeroExtLp L₁ e.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec Ψ x j) = 0 := fun Ψ hΨ j => by
    rw [setIntegral_box_eq_of_zero_off h, ← h10_ibp_free_test hL₂ he hΨ j]
    · refine integral_congr_ae ?_
      filter_upwards [zeroExtLp_on h e.1] with x hx
      rw [hx]
    · filter_upwards [zeroExtLp_off L₁ e.1] with x hx hxn
      rw [hx hxn]; simp
  have hmem : zeroExtLp L₁ e.1 ∈ H1Box3 L₁ :=
    (mem_H1Box3_iff _).2 fun φ hφ _ j => hfree φ (hφ.of_le (by norm_num)) j
  exact ⟨⟨_, hmem⟩, rfl, mem_H10Box3_of_free_ibp hL₁ hfree⟩

theorem restrLp_mem {L₁ L₂ : ℝ} (hL₂ : 0 < L₂) (h : L₂ ≤ L₁) (U : H1Box3 L₁) :
    restrLp h U.1 ∈ H1Box3 L₂ := by
  rw [mem_H1Box3_iff]
  intro φ hφ hb j
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hL₁ : 0 < L₁ := hL₂.trans_le h
  obtain ⟨e', he'_eq, he'⟩ := zeroExt_mem hL₁ hL₂ h (embH1_mem_H10Box3 hL₂ hφ hb)
  rw [← h1_h10_ibp hL₁ U he' j, he'_eq, setIntegral_box_eq_of_zero_off h]
  · refine integral_congr_ae ?_
    filter_upwards [zeroExtLp_on h (embH1 L₂ hL₂ φ hφ1).1, embH1_coeFn hL₂ hφ1,
      restrLp_coeFn h U.1] with x h1 h2 h3
    rw [h1, h2, h3, jet4_zero_apply, jet4_succ_apply]
  · filter_upwards [zeroExtLp_off L₁ (embH1 L₂ hL₂ φ hφ1).1] with x hx hxn
    rw [hx hxn]; simp

/-- The restriction map `H¹(Q_{L₁}) → H¹(Q_{L₂})` for concentric cubes `L₂ ≤ L₁`. -/
noncomputable def restrH1 {L₁ L₂ : ℝ} (hL₂ : 0 < L₂) (h : L₂ ≤ L₁) :
    H1Box3 L₁ →ₗ[ℝ] H1Box3 L₂ where
  toFun U := ⟨restrLp h U.1, restrLp_mem hL₂ h U⟩
  map_add' U V := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [restrLp_coeFn h (U + V).1, restrLp_coeFn h U.1, restrLp_coeFn h V.1,
      ae_mono (μBox3_mono h) (Lp.coeFn_add U.1 V.1),
      Lp.coeFn_add (restrLp h U.1) (restrLp h V.1)] with x h1 h2 h3 h4 h5
    exact h1.trans (h4.trans (by rw [Pi.add_apply, ← h2, ← h3]; exact h5.symm))
  map_smul' c U := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [restrLp_coeFn h (c • U).1, restrLp_coeFn h U.1,
      ae_mono (μBox3_mono h) (Lp.coeFn_smul c U.1),
      Lp.coeFn_smul c (restrLp h U.1)] with x h1 h2 h4 h5
    exact h1.trans (h4.trans (by rw [Pi.smul_apply, ← h2]; exact h5.symm))

theorem restrH1_coeFn {L₁ L₂ : ℝ} (hL₂ : 0 < L₂) (h : L₂ ≤ L₁) (U : H1Box3 L₁) :
    ∀ᵐ x ∂(μBox3 L₂), (restrH1 hL₂ h U).1 x = U.1 x :=
  restrLp_coeFn h U.1

end NestedCubes

/-! ## Section 2: Unique continuation through a constant shell and Runge density -/

section ShellVanishing

/-- One face: free normal data on the slab next to the face `σ e_j` forces `Φ = 0` there. -/
theorem ae_val_zero_face {L R₀ : ℝ} (hL : 0 < L) (hR₀ : 0 < R₀) (hR₀L : R₀ < L / 2)
    {Φ : H1Box3 L} (hΦ : Φ ∈ H10Box3 L hL)
    (hN : ∀ (j : Fin 3) (s : ℝ), (s = 1 ∨ s = -1) → ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      (∀ x : R3, s * x j ≤ R₀ → φ x = 0) →
        h1AnisoBilin L (fun _ => 1) Φ (embH1 L hL φ (hφ.of_le (by norm_num))) = 0)
    (j : Fin 3) (σ : Bool) :
    ∀ᵐ x ∂(μBox3 L), R₀ < (if !σ then (-1 : ℝ) else 1) * x j →
      (Φ.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  let w : H1Box3 L := pullbackH1Face hL j σ Φ
  obtain ⟨hw, hw_val, hw_bilin⟩ := pullbackH1Face_props hL j σ hΦ
  have hface : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
    fun φ hφ hzero => by
      rw [hw_bilin φ (hφ.of_le (by norm_num))]
      have hψ2 : ContDiff ℝ 2 (φ ∘ (faceIso j σ).symm) :=
        hφ.comp (faceIso j σ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
      refine hN j (if !σ then (-1 : ℝ) else 1) (by split_ifs <;> simp) _ hψ2 fun y hy => ?_
      refine hzero ((faceIso j σ).symm y) ?_
      rw [faceIso_symm_apply]
      simpa [Equiv.swap_apply_left] using hy
  have hfront := front_slab_vanish_of_patch_normal_zero (a₁ := -L / 2) (b₁ := L / 2)
    (a₂ := -L / 2) (b₂ := L / 2) hL (by linarith : -L / 2 ≤ R₀) hR₀L le_rfl (by linarith) le_rfl
    le_rfl (by linarith) le_rfl hw (fun φ hφ _ hzero => hface φ hφ hzero)
    (fun χ η₁ η₂ hχ hη₁ hη₂ hχ0 _ _ => hface _
      (((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
        (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
        (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
      fun x hx => by
        change χ (x 0) * η₁ (x 1) * η₂ (x 2) = 0
        rw [hχ0 (x 0) (by linarith), zero_mul, zero_mul])
  have hSm : MeasurableSet {x : R3 | R₀ < x 0} :=
    (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have heq : volume.restrict (boxSetND b3 L ∩ {x : R3 | R₀ < x 0}) =
      (μBox3 L).restrict {x : R3 | R₀ < x 0} := by
    rw [Set.inter_comm]; exact (Measure.restrict_restrict hSm).symm
  rw [heq, ae_restrict_iff' hSm] at hfront
  have hcomp : ∀ᵐ x ∂(μBox3 L), R₀ < x 0 →
      (Φ.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    filter_upwards [hfront, hw_val] with x h1 h2 hx
    rw [← h2]; exact h1 hx
  have hT : MeasurePreserving (faceIso j σ).toHomeomorph.toMeasurableEquiv (μBox3 L) (μBox3 L) :=
    measurePreserving_faceIso j σ
  have hback := (hT.symm _).quasiMeasurePreserving.ae hcomp
  filter_upwards [hback] with y hy hyj
  have h0 : ((faceIso j σ).toHomeomorph.toMeasurableEquiv.symm y : R3) =
      (faceIso j σ).symm y := rfl
  rw [h0, (faceIso j σ).apply_symm_apply] at hy
  refine hy ?_
  rw [faceIso_symm_apply]
  simpa [Equiv.swap_apply_left] using hyj

/-- Free normal data on all six slabs `{L₂/2 < ± x_j}` forces `Φ = 0` a.e. on the shell
`Q_{L₁} \ Q_{L₂}`. -/
theorem ae_val_zero_shell {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (h : L₂ < L₁)
    {Φ : H1Box3 L₁} (hΦ : Φ ∈ H10Box3 L₁ hL₁)
    (hN : ∀ (j : Fin 3) (s : ℝ), (s = 1 ∨ s = -1) → ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      (∀ x : R3, s * x j ≤ L₂ / 2 → φ x = 0) →
        h1AnisoBilin L₁ (fun _ => 1) Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) = 0) :
    ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → (Φ.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  have hf := ae_val_zero_face hL₁ (half_pos hL₂) (by linarith) hΦ hN
  have hall : ∀ᵐ x ∂(μBox3 L₁), ∀ (j : Fin 3) (σ : Bool),
      L₂ / 2 < (if !σ then (-1 : ℝ) else 1) * x j →
        (Φ.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun σ => hf j σ
  have hne : ∀ᵐ x ∂(μBox3 L₁), ∀ k : Fin 3, x k ≠ -L₂ / 2 :=
    ae_all_iff.2 fun k => ae_coord_ne_μBox3 k _
  filter_upwards [hall, hne] with x hx hxne hxn
  rw [mem_boxSetND_b3] at hxn
  push Not at hxn
  obtain ⟨k, hk⟩ := hxn
  by_cases hlo : -L₂ / 2 < x k
  · exact hx k true (by simpa using hk hlo)
  · have hlt : x k < -L₂ / 2 := lt_of_le_of_ne (not_lt.mp hlo) (hxne k)
    exact hx k false (by simp only [Bool.not_false, ite_true]; linarith)

/-- For `U ∈ H¹(Q_L)`, vanishing of the value a.e. on an open set inside the open cube forces the
weak gradient to vanish a.e. there. -/
theorem ae_grad_zero_of_val_zero {L : ℝ} (U : H1Box3 L) {O : Set R3} (hO : IsOpen O)
    (hOb : ∀ x ∈ O, ∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2)
    (h0 : ∀ᵐ x ∂(μBox3 L), x ∈ O → (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) (j : Fin 3) :
    ∀ᵐ x ∂(μBox3 L), x ∈ O → (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0 := by
  have hOs : O ⊆ boxSetND b3 L := fun x hx =>
    mem_boxSetND_b3.2 fun k => ⟨(hOb x hx k).1, (hOb x hx k).2.le⟩
  have hint : IntegrableOn (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)
      (boxSetND b3 L) volume := (memLp_coord U.1 j.succ).integrable (by norm_num)
  refine ae_restrict_of_ae (hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hint.mono_set hOs).locallyIntegrableOn fun g hg _ hgO => ?_)
  have hg0 : ∀ x, x ∉ O → g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hgO h)
  have hdg0 : ∀ x, x ∉ O → gradVec g x j = 0 := fun x hx => by
    unfold gradVec
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hgO h)]; rfl
  have hbdry : VanishesBoxBdryR L g := fun m y _ => by
    have hm : ∀ t : ℝ, boxPoint b3 m t y m = t := fun t => by
      have h' := boxPoint_inner_same b3 m t y
      rwa [show ⟪b3 m, boxPoint b3 m t y⟫ = boxPoint b3 m t y m by
        simp [b3, EuclideanSpace.inner_single_left]] at h'
    constructor
    · refine hg0 _ fun hx => ?_
      have := (hOb _ hx m).2
      rw [hm] at this; exact lt_irrefl _ this
    · refine hg0 _ fun hx => ?_
      have := (hOb _ hx m).1
      rw [hm] at this; exact lt_irrefl _ this
  have hibp := (mem_H1Box3_iff U.1).1 U.2 g (hg.of_le (by simp)) hbdry j
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b3 L)
    fun x hx => by rw [hg0 x fun h => hx (hOs h), zero_smul], ← hibp]
  refine integral_congr_ae ?_
  filter_upwards [h0] with x hx
  rw [smul_eq_mul, mul_comm]
  by_cases hxO : x ∈ O
  · rw [hx hxO, zero_mul, add_zero]
  · rw [hdg0 x hxO, mul_zero, add_zero]

/-- Vanishing of the value on the shell upgrades to vanishing of the full `H¹` jet. -/
theorem ae_jet_zero_shell {L₁ L₂ : ℝ} (hL₂ : 0 < L₂) (U : H1Box3 L₁)
    (h0 : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) :
    ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ →
      ∀ j : Fin 3, (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0 := by
  let O : Set R3 := {x | ∀ k : Fin 3, -L₁ / 2 < x k ∧ x k < L₁ / 2} ∩ {x | ∃ k, L₂ / 2 < |x k|}
  have hc : ∀ k : Fin 3, Continuous fun x : R3 => x k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k =>
        (isOpen_lt continuous_const (hc k)).inter (isOpen_lt (hc k) continuous_const)
    · simp only [Set.ofPred_exists]
      exact isOpen_iUnion fun k => isOpen_lt continuous_const (hc k).abs
  have hOout : ∀ x ∈ O, x ∉ boxSetND b3 L₂ := fun x hx hmem => by
    obtain ⟨k, hk⟩ := hx.2
    have hb := mem_boxSetND_b3.1 hmem k
    exact absurd hk (not_lt.mpr (abs_le.mpr ⟨by linarith [hb.1], hb.2⟩))
  have hg : ∀ᵐ x ∂(μBox3 L₁), ∀ j : Fin 3,
      x ∈ O → (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0 :=
    ae_all_iff.2 fun j => ae_grad_zero_of_val_zero U hO (fun x hx => hx.1)
      (h0.mono fun x hx hxO => hx (hOout x hxO)) j
  have hne1 : ∀ᵐ x ∂(μBox3 L₁), ∀ k : Fin 3, x k ≠ L₁ / 2 :=
    ae_all_iff.2 fun k => ae_coord_ne_μBox3 k _
  have hne2 : ∀ᵐ x ∂(μBox3 L₁), ∀ k : Fin 3, x k ≠ -L₂ / 2 :=
    ae_all_iff.2 fun k => ae_coord_ne_μBox3 k _
  filter_upwards [hg, hne1, hne2, ae_restrict_mem (measurableSet_boxSetND b3 L₁)]
    with x hx hx1 hx2 hxb hxn j
  refine hx j ⟨fun k => ?_, ?_⟩
  · have hb := mem_boxSetND_b3.1 hxb k
    exact ⟨hb.1, lt_of_le_of_ne hb.2 (hx1 k)⟩
  · rw [mem_boxSetND_b3] at hxn
    push Not at hxn
    obtain ⟨k, hk⟩ := hxn
    refine ⟨k, ?_⟩
    by_cases hlo : -L₂ / 2 < x k
    · exact lt_of_lt_of_le (hk hlo) (le_abs_self _)
    · have hlt : x k < -L₂ / 2 := lt_of_le_of_ne (not_lt.mp hlo) (hx2 k)
      rw [abs_of_neg (by linarith)]; linarith

end ShellVanishing

section Runge

/-- Lax–Milgram on `H¹₀(Q_L)` for a measurable elliptic field and an arbitrary functional. -/
theorem exists_h10_weak_solution {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (F : H1Ambient L) :
    ∃ Φ ∈ H10Box3 L hL, ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A Φ e = ⟪F, e.1⟫ := by
  have hCpos : 0 < C_max := lt_of_lt_of_le hc_min (c_min_le_C_max_of_measurable hL hE)
  have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
    have hsq : h1GradNormSq L u ≤ ‖u‖ ^ 2 := by
      rw [h1_norm_sq_eq]; unfold h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L u‖]
    simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt hsq
  have hbd : ∀ u v : H10Box3 L hL, |h1AnisoBilin L A u.1 v.1| ≤ C_max * ‖u‖ * ‖v‖ := fun u v =>
    (abs_h1AnisoBilin_le_meas hL hc_min hE u.1 v.1).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_le u.1) hCpos.le) (hgrad_le v.1)
        (Real.sqrt_nonneg _) (mul_nonneg hCpos.le (norm_nonneg u.1)))
  let B_lin : H10Box3 L hL →ₗ[ℝ] H10Box3 L hL →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => h1AnisoBilin L A u.1 v.1
          map_add' := fun v₁ v₂ => h1AnisoBilin_add_right_meas hL hc_min hE u.1 v₁.1 v₂.1
          map_smul' := fun c v => h1AnisoBilin_smul_right_meas hL hc_min hE c u.1 v.1 }
      map_add' := fun u₁ u₂ => by
        ext v; exact h1AnisoBilin_add_left_meas hL hc_min hE u₁.1 u₂.1 v.1
      map_smul' := fun c u => by
        ext v; exact h1AnisoBilin_smul_left_meas hL hc_min hE c u.1 v.1 }
  let B : H10Box3 L hL →L[ℝ] H10Box3 L hL →L[ℝ] ℝ := LinearMap.mkContinuous₂ B_lin C_max hbd
  have hα : 0 < c_min / (1 + L ^ 2 / 12) := div_pos hc_min (by positivity)
  have hcoerc : ∀ u : H10Box3 L hL, c_min / (1 + L ^ 2 / 12) * ‖u‖ ^ 2 ≤ B u u := fun u => by
    change c_min / (1 + L ^ 2 / 12) * ‖u.1‖ ^ 2 ≤ h1AnisoBilin L A u.1 u.1
    have hp := h10_norm_sq_le_grad hL u.2
    refine le_trans ?_ (h1AnisoBilin_ge_elliptic_meas hL hc_min hE u.1)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  let ℓ : StrongDual ℝ (H10Box3 L hL) :=
    (innerSL ℝ F).comp ((H1Box3 L).subtypeL.comp (H10Box3 L hL).subtypeL)
  obtain ⟨Φ, hΦ, -⟩ := hilbert_lax_milgram_exists_unique hα hCpos B hbd hcoerc ℓ
  exact ⟨Φ.1, Φ.2, fun e he => hΦ ⟨e, he⟩⟩

/-- `L²` pairing of a zero extension with an ambient element localises to the inner cube. -/
theorem inner_zeroExtLp {L₁ L₂ : ℝ} (h : L₂ ≤ L₁) (r : H1Ambient L₂) (V : H1Ambient L₁)
    {v : H1Ambient L₂} (hv : ∀ᵐ x ∂(μBox3 L₂), V x = v x) :
    ⟪zeroExtLp L₁ r, V⟫ = ⟪r, v⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, setIntegral_box_eq_of_zero_off h]
  · refine integral_congr_ae ?_
    filter_upwards [zeroExtLp_on h r, hv] with x h1 h2
    rw [h1, h2]
  · filter_upwards [zeroExtLp_off L₁ r] with x hx hxn
    rw [hx hxn, inner_zero_left]

/-- Localisation of the energy form when the first gradient vanishes off the inner cube. -/
theorem h1AnisoBilin_localize {L₁ L₂ : ℝ} (h : L₂ ≤ L₁) (A : AnisoMatR 3)
    {U V : H1Box3 L₁} {u v : H1Box3 L₂}
    (hU : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ →
      ∀ j : Fin 3, (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0)
    (hu : ∀ᵐ x ∂(μBox3 L₂), U.1 x = u.1 x) (hv : ∀ᵐ x ∂(μBox3 L₂), V.1 x = v.1 x) :
    h1AnisoBilin L₁ A U V = h1AnisoBilin L₂ A u v := by
  unfold h1AnisoBilin
  rw [setIntegral_box_eq_of_zero_off h]
  · refine integral_congr_ae ?_
    filter_upwards [hu, hv] with x h1 h2
    rw [h1, h2]
  · filter_upwards [hU] with x hx hxn
    have h0 : (fun i : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) = 0 :=
      funext (hx hxn)
    rw [h0, zero_dotProduct]

/-- **Runge orthogonality.** Let `A` be measurable, symmetric and elliptic on `Q_{L₁}` and equal
to a constant multiple `c • 1` of the identity a.e. on the shell `Q_{L₁} \ Q_{L₂}`. If
`r ∈ H¹(Q_{L₂})` is orthogonal to the restriction to `Q_{L₂}` of every weak `A`-harmonic lift on
`Q_{L₁}` with `C²` data, then `r` is orthogonal to every weak `A`-harmonic lift on `Q_{L₂}` with
`C²` data. -/
theorem runge_orthogonality_3D_H1 {L₁ L₂ c c_min C_max : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h : L₂ < L₁) (hc_min : 0 < c_min) (hc : c ≠ 0) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A)
    (hA : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (r : H1Box3 L₂)
    (hr : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪r, restrH1 hL₂ h.le (weakAnisoDirichletLiftMeas hL₁ hc_min hE
        (embH1 L₁ hL₁ g (hg.of_le (by norm_num))))⟫ = 0)
    (G : R3 → ℝ) (hG : ContDiff ℝ 2 G) :
    ⟪r, weakAnisoDirichletLiftMeas hL₂ hc_min (isMeasurableAnisoElliptic_restrict hE h.le)
      (embH1 L₂ hL₂ G (hG.of_le (by norm_num)))⟫ = 0 := by
  have hE₂ := isMeasurableAnisoElliptic_restrict hE h.le
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_h10_weak_solution hL₁ hc_min hE (zeroExtLp L₁ r.1)
  -- `Φ` represents `⟪r, ·⟫` on every `C²` function, with no boundary condition.
  have hfree : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      h1AnisoBilin L₁ A Φ (embH1 L₁ hL₁ g (hg.of_le (by norm_num))) =
        ⟪zeroExtLp L₁ r.1, (embH1 L₁ hL₁ g (hg.of_le (by norm_num))).1⟫ := fun g hg => by
    let eg := embH1 L₁ hL₁ g (hg.of_le (by norm_num))
    let ug := weakAnisoDirichletLiftMeas hL₁ hc_min hE eg
    have h1 := hΦs (ug - eg) (weakAnisoDirichletLiftMeas_sub_mem hL₁ hc_min hE eg)
    have h2 : h1AnisoBilin L₁ A Φ ug = 0 := by
      rw [h1AnisoBilin_symm_meas (hE.2.mono fun x hx => hx.1)]
      exact weakAnisoDirichletLiftMeas_harmonic hL₁ hc_min hE eg Φ hΦ
    have h3 : ⟪zeroExtLp L₁ r.1, ug.1⟫ = 0 := by
      rw [inner_zeroExtLp h.le r.1 ug.1 (v := (restrH1 hL₂ h.le ug).1)
        ((restrH1_coeFn hL₂ h.le ug).mono fun x hx => hx.symm)]
      exact hr g hg
    rw [h1AnisoBilin_sub_right_meas hL₁ hc_min hE, h2] at h1
    have h4 : ⟪zeroExtLp L₁ r.1, (ug - eg).1⟫ =
        ⟪zeroExtLp L₁ r.1, ug.1⟫ - ⟪zeroExtLp L₁ r.1, eg.1⟫ := inner_sub_right _ _ _
    rw [h4, h3] at h1
    linarith
  -- The Neumann data of `Φ` on the six slabs vanish.
  have hN : ∀ (j : Fin 3) (s : ℝ), (s = 1 ∨ s = -1) → ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      (∀ x : R3, s * x j ≤ L₂ / 2 → φ x = 0) →
        h1AnisoBilin L₁ (fun _ => 1) Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) = 0 :=
    fun j s hs φ hφ hzero => by
      have hin : ∀ x ∈ boxSetND b3 L₂, x j ≠ -L₂ / 2 → s * x j ≤ L₂ / 2 := fun x hx _ => by
        have hb := mem_boxSetND_b3.1 hx j
        rcases hs with rfl | rfl <;> linarith [hb.1, hb.2]
      have hjet : ∀ᵐ x ∂(μBox3 L₁), x ∈ boxSetND b3 L₂ → jet4 φ x = 0 := by
        filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L₁) hs j hzero,
          ae_coord_ne_μBox3 (L := L₁) j (-L₂ / 2)] with x hx hne hmem
        have hs' := hin x hmem hne
        ext k
        refine Fin.cases ?_ (fun i => ?_) k
        · exact hzero x hs'
        · change gradVec φ x i = 0
          rw [hx hs']; rfl
      have hcoe := embH1_coeFn hL₁ (hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
      have hB0 : h1AnisoBilin L₁ A Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) = 0 := by
        rw [hfree φ hφ, MeasureTheory.L2.inner_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hjet, hcoe, zeroExtLp_off L₁ r.1] with x h1 h2 h3
        by_cases hx : x ∈ boxSetND b3 L₂
        · rw [h2, h1 hx, inner_zero_right]; rfl
        · rw [h3 hx, inner_zero_left]; rfl
      have hscale : h1AnisoBilin L₁ A Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) =
          c * h1AnisoBilin L₁ (fun _ => 1) Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) := by
        unfold h1AnisoBilin
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hjet, hcoe, hA] with x h1 h2 h3
        by_cases hx : x ∈ boxSetND b3 L₂
        · have hz : (fun j : Fin 3 => ((embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))).1 x :
              EuclideanSpace ℝ (Fin 4)) j.succ) = 0 := by
            funext i; rw [h2, h1 hx]; rfl
          simp [hz]
        · rw [h3 hx, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hscale] at hB0
      exact (mul_eq_zero.mp hB0).resolve_left hc
  have hval := ae_val_zero_shell hL₁ hL₂ h hΦ hN
  have hgrad := ae_jet_zero_shell hL₂ Φ hval
  -- The restriction of `Φ` to the inner cube has zero trace.
  let φ₂ : H1Box3 L₂ := restrH1 hL₂ h.le Φ
  have hφ₂ : ∀ᵐ x ∂(μBox3 L₂), Φ.1 x = φ₂.1 x :=
    (restrH1_coeFn hL₂ h.le Φ).mono fun x hx => hx.symm
  have hφ₂_mem : φ₂ ∈ H10Box3 L₂ hL₂ := by
    refine mem_H10Box3_of_free_ibp hL₂ fun Ψ hΨ j => ?_
    rw [← h10_ibp_free_test hL₁ hΦ hΨ j, setIntegral_box_eq_of_zero_off h.le]
    · refine integral_congr_ae ?_
      filter_upwards [hφ₂] with x hx
      rw [hx]
    · filter_upwards [hval, hgrad] with x h1 h2 hxn
      rw [h1 hxn, h2 hxn j, zero_mul, zero_mul, add_zero]
  -- `⟪r, v⟫ = B(Φ, v)` for the inner lift `v`, which is zero by harmonicity.
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  let eG := embH1 L₂ hL₂ G hG1
  let v := weakAnisoDirichletLiftMeas hL₂ hc_min hE₂ eG
  have he : v - eG ∈ H10Box3 L₂ hL₂ := weakAnisoDirichletLiftMeas_sub_mem hL₂ hc_min hE₂ eG
  obtain ⟨e', he'_eq, he'⟩ := zeroExt_mem hL₁ hL₂ h.le he
  have he'_on : ∀ᵐ x ∂(μBox3 L₂), e'.1 x = (v - eG).1 x := by
    rw [he'_eq]; exact zeroExtLp_on h.le (v - eG).1
  have h1 : ⟪r.1, (v - eG).1⟫ = h1AnisoBilin L₂ A φ₂ (v - eG) := by
    rw [← inner_zeroExtLp h.le r.1 e'.1 he'_on, ← hΦs e' he',
      h1AnisoBilin_localize h.le A hgrad hφ₂ he'_on]
  have hG_on : ∀ᵐ x ∂(μBox3 L₂), (embH1 L₁ hL₁ G hG1).1 x = eG.1 x := by
    filter_upwards [ae_mono (μBox3_mono h.le) (embH1_coeFn hL₁ hG1), embH1_coeFn hL₂ hG1]
      with x h1 h2
    rw [h1, h2]
  have h2 : ⟪r.1, eG.1⟫ = h1AnisoBilin L₂ A φ₂ eG := by
    rw [← inner_zeroExtLp h.le r.1 (embH1 L₁ hL₁ G hG1).1 hG_on, ← hfree G hG,
      h1AnisoBilin_localize h.le A hgrad hφ₂ hG_on]
  have h3 : h1AnisoBilin L₂ A φ₂ v = 0 := by
    rw [h1AnisoBilin_symm_meas (hE₂.2.mono fun x hx => hx.1)]
    exact weakAnisoDirichletLiftMeas_harmonic hL₂ hc_min hE₂ eG φ₂ hφ₂_mem
  have h4 : ⟪r.1, (v - eG).1⟫ = ⟪r.1, v.1⟫ - ⟪r.1, eG.1⟫ := inner_sub_right _ _ _
  rw [h1AnisoBilin_sub_right_meas hL₂ hc_min hE₂, h3] at h1
  change ⟪r.1, v.1⟫ = 0
  linarith

/-- The space of restrictions to `Q_{L₂}` of weak `A`-harmonic lifts on `Q_{L₁}` of `C²` data. -/
def rungeSpace {L₁ L₂ c_min C_max : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (h : L₂ ≤ L₁)
    (hc_min : 0 < c_min) {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A) :
    Submodule ℝ (H1Box3 L₂) where
  carrier := { v | ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
    v = restrH1 hL₂ h (weakAnisoDirichletLiftMeas hL₁ hc_min hE
      (embH1 L₁ hL₁ g (hg.of_le (by norm_num)))) }
  zero_mem' := ⟨0, contDiff_const, by
    have h0 := weakAnisoDirichletLiftMeas_smul hL₁ hc_min hE 0 (0 : H1Box3 L₁)
    rw [zero_smul, zero_smul] at h0
    rw [embH1_zero L₁ hL₁, h0, map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
    refine ⟨g₁ + g₂, hg₁.add hg₂, ?_⟩
    rw [embH1_add hL₁ (hg₁.of_le (by norm_num)) (hg₂.of_le (by norm_num)),
      weakAnisoDirichletLiftMeas_add, map_add]
  smul_mem' := by
    rintro a _ ⟨g, hg, rfl⟩
    refine ⟨a • g, hg.const_smul a, ?_⟩
    rw [embH1_smul hL₁ a (hg.of_le (by norm_num)), weakAnisoDirichletLiftMeas_smul, map_smul]

/-- **Runge density in the full `H¹(Q_{L₂})` norm.** For `A` measurable elliptic on `Q_{L₁}` and
constant isotropic on the shell `Q_{L₁} \ Q_{L₂}`, every weak `A`-harmonic lift on the inner cube
with `C²` data is an `H¹(Q_{L₂})` limit of restrictions of weak `A`-harmonic lifts on the outer
cube with `C²` data. -/
theorem runge_density_harm_inner_cube_3D_H1 {L₁ L₂ c c_min C_max : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (h : L₂ < L₁) (hc_min : 0 < c_min) (hc : c ≠ 0) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A)
    (hA : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (G : R3 → ℝ) (hG : ContDiff ℝ 2 G) :
    weakAnisoDirichletLiftMeas hL₂ hc_min (isMeasurableAnisoElliptic_restrict hE h.le)
        (embH1 L₂ hL₂ G (hG.of_le (by norm_num))) ∈
      (rungeSpace hL₁ hL₂ h.le hc_min hE).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro r hr
  exact runge_orthogonality_3D_H1 hL₁ hL₂ h hc_min hc hE hA r
    (fun g hg => by rw [real_inner_comm]; exact hr _ ⟨g, hg, rfl⟩) G hG

/-- **Layer peeling for the Dirichlet-to-Neumann form.** If two measurable elliptic fields equal
the same constant `c • 1` a.e. on the shell `Q_{L₁} \ Q_{L₂}` and have equal Dirichlet-to-Neumann
forms on `Q_{L₁}`, then they have equal Dirichlet-to-Neumann forms on `Q_{L₂}`. -/
theorem layer_peeling_dtn_reduction_3D_H1 {L₁ L₂ c c_min C_max : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (h : L₂ < L₁) (hc_min : 0 < c_min) (hc : c ≠ 0) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L₁ c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L₁ c_min C_max A₂)
    (hA₁ : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A₁ x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hA₂ : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A₂ x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL₁ hc_min hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL₂ hc_min
      (isMeasurableAnisoElliptic_restrict hE₁ h.le)
      (isMeasurableAnisoElliptic_restrict hE₂ h.le) := by
  have hF₁ := isMeasurableAnisoElliptic_restrict hE₁ h.le
  have hF₂ := isMeasurableAnisoElliptic_restrict hE₂ h.le
  have hsymm : ∀ u v : H1Box3 L₂, h1AnisoBilin L₂ (fun x => A₁ x - A₂ x) u v =
      h1AnisoBilin L₂ (fun x => A₁ x - A₂ x) v u := fun u v => by
    rw [h1AnisoBilin_sub_mat_meas hL₂ hc_min hF₁ hF₂, h1AnisoBilin_sub_mat_meas hL₂ hc_min hF₁ hF₂,
      h1AnisoBilin_symm_meas (hF₁.2.mono fun x hx => hx.1),
      h1AnisoBilin_symm_meas (hF₂.2.mono fun x hx => hx.1)]
  have hcont : ∀ u : H1Box3 L₂, Continuous fun v : H1Box3 L₂ =>
      h1AnisoBilin L₂ (fun x => A₁ x - A₂ x) u v := fun u => by
    simp only [h1AnisoBilin_sub_mat_meas hL₂ hc_min hF₁ hF₂]
    exact (continuous_h1AnisoBilin_right_meas hL₂ hc_min hF₁ u).sub
      (continuous_h1AnisoBilin_right_meas hL₂ hc_min hF₂ u)
  -- Step 1: the difference form vanishes on pairs of restrictions.
  have h0 : ∀ v ∈ rungeSpace hL₁ hL₂ h.le hc_min hE₂, ∀ w ∈ rungeSpace hL₁ hL₂ h.le hc_min hE₁,
      h1AnisoBilin L₂ (fun x => A₁ x - A₂ x) v w = 0 := by
    rintro _ ⟨g₂, hg₂, rfl⟩ _ ⟨g₁, hg₁, rfl⟩
    have hal := weak_aniso_alessandrini_H1_meas hL₁ hc_min hE₁ hE₂
      (embH1 L₁ hL₁ g₁ (hg₁.of_le (by norm_num))) (embH1 L₁ hL₁ g₂ (hg₂.of_le (by norm_num)))
    rw [hdtn g₁ g₂ hg₁ hg₂, sub_self] at hal
    rw [hal]
    unfold h1AnisoBilin
    rw [setIntegral_box_eq_of_zero_off h.le]
    · refine integral_congr_ae ?_
      filter_upwards [restrH1_coeFn hL₂ h.le (weakAnisoDirichletLiftMeas hL₁ hc_min hE₂
          (embH1 L₁ hL₁ g₂ (hg₂.of_le (by norm_num)))),
        restrH1_coeFn hL₂ h.le (weakAnisoDirichletLiftMeas hL₁ hc_min hE₁
          (embH1 L₁ hL₁ g₁ (hg₁.of_le (by norm_num))))] with x h1 h2
      rw [h1, h2]
    · filter_upwards [hA₁, hA₂] with x h1 h2 hxn
      rw [h1 hxn, h2 hxn, sub_self, Matrix.zero_mulVec, dotProduct_zero]
  -- Step 2: extend to closures in each variable.
  have h1 : ∀ v ∈ rungeSpace hL₁ hL₂ h.le hc_min hE₂,
      ∀ w ∈ (rungeSpace hL₁ hL₂ h.le hc_min hE₁).topologicalClosure,
      h1AnisoBilin L₂ (fun x => A₁ x - A₂ x) v w = 0 := fun v hv w hw =>
    closure_minimal (fun w hw => h0 v hv w hw) (isClosed_eq (hcont v) continuous_const) hw
  have h2 : ∀ v ∈ (rungeSpace hL₁ hL₂ h.le hc_min hE₂).topologicalClosure,
      ∀ w ∈ (rungeSpace hL₁ hL₂ h.le hc_min hE₁).topologicalClosure,
      h1AnisoBilin L₂ (fun x => A₁ x - A₂ x) v w = 0 := fun v hv w hw => by
    rw [hsymm]
    exact closure_minimal (s := (rungeSpace hL₁ hL₂ h.le hc_min hE₂ : Set (H1Box3 L₂)))
      (t := {v | h1AnisoBilin L₂ (fun x => A₁ x - A₂ x) w v = 0})
      (fun v hv => (hsymm w v).trans (h1 v hv w hw)) (isClosed_eq (hcont w) continuous_const) hv
  -- Step 3: conclude with Runge density and Alessandrini on the inner cube.
  intro g k hg hk
  rw [← sub_eq_zero, weak_aniso_alessandrini_H1_meas hL₂ hc_min hF₁ hF₂]
  exact h2 _ (runge_density_harm_inner_cube_3D_H1 hL₁ hL₂ h hc_min hc hE₂ hA₂ k hk) _
    (runge_density_harm_inner_cube_3D_H1 hL₁ hL₂ h hc_min hc hE₁ hA₁ g hg)

end Runge

/-! ## Section 1: Boundary value determination for `L∞` coefficients -/

section BoundaryValue

/-- `A` has **essential limit** `M` at `p` relative to the cube `Q_L`: for every `ε > 0` the entries
of `A` are within `ε` of those of `M` a.e. on `Q_L ∩ B(p, δ)` for some `δ > 0`. This holds when `A`
equals `M` a.e. near `p`, and when `A` is Hölder or merely continuous at `p`; no regularity of `A`
away from `p` is required. -/
def HasEssBdryLimit (L : ℝ) (A : AnisoMatR 3) (p : R3) (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᵐ x ∂(μBox3 L), ‖x - p‖ < δ → ∀ i j : Fin 3, |A x i j - M i j| ≤ ε

theorem hasEssBdryLimit_of_ae_eq {L δ : ℝ} {A : AnisoMatR 3} {p : R3}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hδ : 0 < δ)
    (h : ∀ᵐ x ∂(μBox3 L), ‖x - p‖ < δ → A x = M) : HasEssBdryLimit L A p M := fun ε hε =>
  ⟨δ, hδ, h.mono fun x hx hxp i j => by rw [hx hxp, sub_self, abs_zero]; exact hε.le⟩

/-- A pointwise Hölder bound at `p` (a.e. near `p` only) gives an essential limit at `p`. -/
theorem hasEssBdryLimit_of_holder {L δ α H : ℝ} {A : AnisoMatR 3} {p : R3}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hδ : 0 < δ) (hα : 0 < α) (hH : 0 ≤ H)
    (h : ∀ᵐ x ∂(μBox3 L), ‖x - p‖ < δ → ∀ i j : Fin 3, |A x i j - M i j| ≤ H * ‖x - p‖ ^ α) :
    HasEssBdryLimit L A p M := fun ε hε => by
  have hH1 : 0 < H + 1 := by linarith
  refine ⟨min δ ((ε / (H + 1)) ^ (1 / α)), lt_min hδ (Real.rpow_pos_of_pos (by positivity) _),
    h.mono fun x hx hxp i j => (hx (lt_of_lt_of_le hxp (min_le_left _ _)) i j).trans ?_⟩
  have h1 : ‖x - p‖ ^ α ≤ ε / (H + 1) := by
    calc ‖x - p‖ ^ α ≤ ((ε / (H + 1)) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (hxp.le.trans (min_le_right _ _)) hα.le
      _ = ε / (H + 1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  calc H * ‖x - p‖ ^ α ≤ (H + 1) * (ε / (H + 1)) :=
        mul_le_mul (by linarith) h1 (Real.rpow_nonneg (norm_nonneg _) _) hH1.le
    _ = ε := by field_simp

/-- Pointwise bound for a small perturbation matrix. -/
theorem abs_dotProduct_mulVec_le_of_small {η : ℝ} (hη : 0 ≤ η) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : ∀ i j : Fin 3, |D i j| ≤ η) (a b : EuclideanSpace ℝ (Fin 3)) :
    |dotProduct a.ofLp (D.mulVec b.ofLp)| ≤ 3 * η * (‖a‖ * ‖b‖) := by
  have hcoord : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∑ i : Fin 3, |v i|) ^ 2 ≤ 3 * ‖v‖ ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 1| - |v 2|), sq_nonneg (|v 0| - |v 2|)]
  have hsn : ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ ∑ i : Fin 3, |v i| := fun v =>
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 : |dotProduct a.ofLp (D.mulVec b.ofLp)| ≤
      η * ((∑ i : Fin 3, |a i|) * ∑ j : Fin 3, |b j|) := by
    simp only [dotProduct, Matrix.mulVec]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    have h2 : |∑ j : Fin 3, D i j * b j| ≤ η * ∑ j : Fin 3, |b j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hD i j) (abs_nonneg _)
    calc |a i| * |∑ j : Fin 3, D i j * b j| ≤ |a i| * (η * ∑ j : Fin 3, |b j|) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = η * (|a i| * ∑ j : Fin 3, |b j|) := by ring
  have h3 : (∑ i : Fin 3, |a i|) * ∑ j : Fin 3, |b j| ≤ 3 * (‖a‖ * ‖b‖) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc ((∑ i : Fin 3, |a i|) * ∑ j : Fin 3, |b j|) ^ 2 =
          (∑ i : Fin 3, |a i|) ^ 2 * (∑ j : Fin 3, |b j|) ^ 2 := mul_pow _ _ _
      _ ≤ (3 * ‖a‖ ^ 2) * (3 * ‖b‖ ^ 2) :=
          mul_le_mul (hcoord a) (hcoord b) (sq_nonneg _) (by positivity)
      _ = (3 * (‖a‖ * ‖b‖)) ^ 2 := by ring
  calc |dotProduct a.ofLp (D.mulVec b.ofLp)| ≤
        η * ((∑ i : Fin 3, |a i|) * ∑ j : Fin 3, |b j|) := h1
    _ ≤ η * (3 * (‖a‖ * ‖b‖)) := mul_le_mul_of_nonneg_left h3 hη
    _ = 3 * η * (‖a‖ * ‖b‖) := by ring

theorem h1GradLp_ae (L : ℝ) (u : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), h1GradLp L u x = gradProjCLM (u.1 x) :=
  gradProjCLM.coeFn_compLp u.1

/-- `L²` bound for the energy form of a perturbation that is entrywise small wherever the first
gradient is nonzero. -/
theorem abs_h1AnisoBilin_le_of_small {L η : ℝ} (hη : 0 ≤ η) {D : AnisoMatR 3} {W e : H1Box3 L}
    (hD : ∀ᵐ x ∂(μBox3 L), (∀ i j : Fin 3, |D x i j| ≤ η) ∨
      ∀ j : Fin 3, (W.1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0) :
    |h1AnisoBilin L D W e| ≤
      3 * η * (Real.sqrt (h1GradNormSq L W) * Real.sqrt (h1GradNormSq L e)) := by
  have hf := (Lp.memLp (h1GradLp L W)).norm
  have hg := (Lp.memLp (h1GradLp L e)).norm
  have hint : Integrable (fun x => 3 * η * (‖h1GradLp L W x‖ * ‖h1GradLp L e x‖)) (μBox3 L) :=
    (hf.integrable_mul hg).const_mul _
  have hbound : ∀ᵐ x ∂(μBox3 L),
      ‖dotProduct (fun i : Fin 3 => (W.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((D x).mulVec (fun j : Fin 3 => (e.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))‖ ≤
        3 * η * (‖h1GradLp L W x‖ * ‖h1GradLp L e x‖) := by
    filter_upwards [hD, h1GradLp_ae L W, h1GradLp_ae L e] with x hx h1 h2
    rw [Real.norm_eq_abs]
    rcases hx with hx | hx
    · rw [h1, h2]
      exact abs_dotProduct_mulVec_le_of_small hη hx (gradProjCLM (W.1 x)) (gradProjCLM (e.1 x))
    · rw [show (fun i : Fin 3 => (W.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) = 0 from funext hx,
        zero_dotProduct, abs_zero]
      positivity
  have hCS : ∫ x, ‖h1GradLp L W x‖ * ‖h1GradLp L e x‖ ∂(μBox3 L) ≤
      ‖h1GradLp L W‖ * ‖h1GradLp L e‖ := by
    have h1 : ∫ x, ‖h1GradLp L W x‖ * ‖h1GradLp L e x‖ ∂(μBox3 L) = ⟪hf.toLp _, hg.toLp _⟫ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
      rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1]
    refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm, eLpNorm_norm, Lp.norm_def, Lp.norm_def]
    all_goals exact Lp.aestronglyMeasurable _
  have hsq : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) = ‖h1GradLp L u‖ := fun u =>
    Real.sqrt_sq (norm_nonneg _)
  rw [hsq, hsq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint hbound).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hCS (by positivity)

/-- The localized boundary quasimodes vanish outside a small neighbourhood of `(x₀, -L/2)`. -/
theorem roughWkbEnv_eq_zero_of_far {L r₀ s ρ : ℝ} (hr₀ : 0 < r₀) (hs : 0 < s) {x₀ : R2} {x : R3}
    (hx : s < |x 0 - x₀ 0| ∨ s < |x 1 - x₀ 1| ∨ r₀ < x 2 + L / 2) :
    roughWkbEnv L r₀ x₀ s ρ x = 0 := by
  unfold roughWkbEnv roughTanBump roughNormCut
  rcases hx with h | h | h
  · rw [polyMollifier1D_eq_zero_of_gt (t := (x 0 - x₀ 0) / s)
      (by rwa [abs_div, abs_of_pos hs, one_lt_div hs])]
    ring
  · rw [polyMollifier1D_eq_zero_of_gt (t := (x 1 - x₀ 1) / s)
      (by rwa [abs_div, abs_of_pos hs, one_lt_div hs])]
    ring
  · rw [smoothstep7_eq_zero_of_ge_one (v := 2 * (x 2 + L / 2) / r₀ - 1) (by
      rw [le_sub_iff_add_le, le_div_iff₀ hr₀]; linarith)]
    ring

theorem isOpen_quasimode_far (L r₀ s : ℝ) (x₀ : R2) :
    IsOpen {x : R3 | s < |x 0 - x₀ 0| ∨ s < |x 1 - x₀ 1| ∨ r₀ < x 2 + L / 2} := by
  have hc : ∀ k : Fin 3, Continuous fun x : R3 => x k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  exact (isOpen_lt continuous_const ((hc 0).sub continuous_const).abs).union
    ((isOpen_lt continuous_const ((hc 1).sub continuous_const).abs).union
      (isOpen_lt continuous_const ((hc 2).add continuous_const)))

/-- A `C¹` function vanishing on the far set has vanishing embedded gradient a.e. at distance at
least `δ > 2 s + r₀` from `(x₀, -L/2)`. -/
theorem embH1_grad_zero_of_far {L r₀ s δ : ℝ} (hL : 0 < L) {x₀ : R2} (hδ : 2 * s + r₀ < δ)
    {w : R3 → ℝ} (hw : ContDiff ℝ 1 w)
    (hw0 : ∀ x : R3, (s < |x 0 - x₀ 0| ∨ s < |x 1 - x₀ 1| ∨ r₀ < x 2 + L / 2) → w x = 0) :
    ∀ᵐ x ∂(μBox3 L), ‖x - pt3 x₀ (-L / 2)‖ < δ ∨
      ∀ j : Fin 3, ((embH1 L hL w hw).1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0 := by
  filter_upwards [embH1_coeFn hL hw, ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx hxb
  by_cases hfar : s < |x 0 - x₀ 0| ∨ s < |x 1 - x₀ 1| ∨ r₀ < x 2 + L / 2
  · right
    intro j
    rw [hx, jet4_succ_apply]
    have hev : w =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
      Filter.eventually_of_mem ((isOpen_quasimode_far L r₀ s x₀).mem_nhds hfar) hw0
    unfold gradVec
    rw [hev.fderiv_eq]; simp
  · left
    push Not at hfar
    obtain ⟨h0, h1, h2⟩ := hfar
    have hb2 := (mem_boxSetND_b3.1 hxb 2).1
    have hs0 : 0 ≤ s := (abs_nonneg _).trans h0
    have hr0 : 0 ≤ r₀ := by linarith
    refine lt_of_le_of_lt ?_ hδ
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, pt3_apply_0, pt3_apply_1, pt3_apply_2, Real.norm_eq_abs, sq_abs]
    have e0 : (x 0 - x₀ 0) ^ 2 ≤ s ^ 2 := by rw [← sq_abs]; gcongr
    have e1 : (x 1 - x₀ 1) ^ 2 ≤ s ^ 2 := by rw [← sq_abs]; gcongr
    have e2 : (x 2 - -L / 2) ^ 2 ≤ r₀ ^ 2 := by
      have : 0 ≤ x 2 - -L / 2 := by linarith
      have h' : x 2 - -L / 2 ≤ r₀ := by linarith
      gcongr
    nlinarith [mul_nonneg hs0 hr0, mul_nonneg hs0 hs0]

/-- Explicit error function in the boundary energy asymptotic. -/
noncomputable def bdryErr (c_min K C P ε s : ℝ) : ℝ :=
  C * s ^ 2 + 3 * ε * ((K + C * s ^ 2) / c_min) +
    (2 / c_min) * (3 * ε * Real.sqrt ((K + C * s ^ 2) / c_min) + P * s) ^ 2

/-- **Boundary energy asymptotic for measurable coefficients.** Only closeness of `A` to the
constant matrix `M` a.e. in a small ball around the boundary point is used. -/
theorem linf_bdry_energy_asymp_3D_H1 {L r₀ s δ ε c_min C_max : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hr₀L : r₀ < L) (hs : 0 < s) (hs1 : s ≤ 1) (hc_min : 0 < c_min)
    (hε : 0 ≤ ε) (hδ : 2 * s + r₀ < δ)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsAnisoElliptic c_min C_max (fun _ : R3 => M))
    {x₀ ξ : R2} (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2)
    (hclose : ∀ᵐ x ∂(μBox3 L), ‖x - pt3 x₀ (-L / 2)‖ < δ → ∀ i j : Fin 3, |A x i j - M i j| ≤ ε)
    (hM02 : M 0 2 = 0) (hM12 : M 1 2 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (heik : M 2 2 * ρ ^ 2 = M 0 0 * ξ 0 ^ 2 + 2 * M 0 1 * ξ 0 * ξ 1 + M 1 1 * ξ 1 ^ 2) :
    let Q₀ := M 0 0 * ξ 0 ^ 2 + 2 * M 0 1 * ξ 0 * ξ 1 + M 1 1 * ξ 1 ^ 2
    let gc := embH1 L hL (roughWkbCosBdry L r₀ x₀ ξ s)
      ((contDiff_roughWkbCosBdry L r₀ x₀ ξ s).of_le (by norm_num))
    let gs := embH1 L hL (roughWkbSinBdry L r₀ x₀ ξ s)
      ((contDiff_roughWkbSinBdry L r₀ x₀ ξ s).of_le (by norm_num))
    |weakAnisoDtNPairingMeas hL hc_min hE gc gc + weakAnisoDtNPairingMeas hL hc_min hE gs gs -
      roughTanMass * Real.sqrt (M 2 2 * Q₀)| ≤
      bdryErr c_min (roughTanMass * Real.sqrt (M 2 2 * Q₀)) (roughConstErrC r₀ C_max ρ)
        (roughPdeHinvC L r₀ C_max ρ ‖ξ‖) ε s := by
  intro Q₀ gc gs
  have hsym := (hM 0).1
  have hell := (hM 0).2
  have hEM : IsMeasurableAnisoElliptic L c_min C_max (fun _ => M) :=
    isMeasurableAnisoElliptic_const hsym hell
  have hC_nn : 0 ≤ C_max := hc_min.le.trans (c_min_le_C_max_of_measurable hL hE)
  let wc := roughWkbCos L r₀ x₀ ξ s ρ
  let ws := roughWkbSin L r₀ x₀ ξ s ρ
  have hwc1 : ContDiff ℝ 1 wc := (contDiff_roughWkbCos L r₀ x₀ ξ s ρ).of_le (by norm_num)
  have hws1 : ContDiff ℝ 1 ws := (contDiff_roughWkbSin L r₀ x₀ ξ s ρ).of_le (by norm_num)
  let Wc : H1Box3 L := embH1 L hL wc hwc1
  let Ws : H1Box3 L := embH1 L hL ws hws1
  obtain ⟨htr_wc, htr_ws⟩ := roughWkb_bdry_trace_indep hL hr₀ hr₀L hs hx0 hx1 (ξ := ξ) (ρ := ρ)
  have htr_c : Wc - gc ∈ H10Box3 L hL :=
    embH1_sub_mem_H10Box3_of_sameBdryTrace hL (contDiff_roughWkbCos L r₀ x₀ ξ s ρ)
      (contDiff_roughWkbCosBdry L r₀ x₀ ξ s) htr_wc
  have htr_s : Ws - gs ∈ H10Box3 L hL :=
    embH1_sub_mem_H10Box3_of_sameBdryTrace hL (contDiff_roughWkbSin L r₀ x₀ ξ s ρ)
      (contDiff_roughWkbSinBdry L r₀ x₀ ξ s) htr_ws
  let uc : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE gc
  let us : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE gs
  obtain ⟨hgap_c, hwe_c⟩ := weak_aniso_dirichlet_energy_gap_H1_meas hL hc_min hE htr_c
  obtain ⟨hgap_s, hwe_s⟩ := weak_aniso_dirichlet_energy_gap_H1_meas hL hc_min hE htr_s
  have hec_mem : Wc - uc ∈ H10Box3 L hL := by
    have : Wc - uc = (Wc - gc) - (uc - gc) := by abel
    rw [this]
    exact (H10Box3 L hL).sub_mem htr_c (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE gc)
  have hes_mem : Ws - us ∈ H10Box3 L hL := by
    have : Ws - us = (Ws - gs) - (us - gs) := by abel
    rw [this]
    exact (H10Box3 L hL).sub_mem htr_s (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE gs)
  set K : ℝ := roughTanMass * Real.sqrt (M 2 2 * Q₀)
  set C : ℝ := roughConstErrC r₀ C_max ρ
  set P : ℝ := roughPdeHinvC L r₀ C_max ρ ‖ξ‖
  have hP : 0 ≤ P := roughPdeHinvC_nonneg hL hr₀ hC_nn hρ (norm_nonneg ξ)
  have hconst : |h1AnisoBilin L (fun _ => M) Wc Wc + h1AnisoBilin L (fun _ => M) Ws Ws - K| ≤
      C * s ^ 2 := by
    rw [h1AnisoBilin_embH1 hL, h1AnisoBilin_embH1 hL]
    exact roughWkbPair_const_energy_asymp hL hr₀ hr₀L hs hs1 hc_min hsym hell hM02 hM12 hx0 hx1
      hρ heik
  set N : ℝ := (K + C * s ^ 2) / c_min
  have hN : h1GradNormSq L Wc + h1GradNormSq L Ws ≤ N := by
    have h1 := h1AnisoBilin_ge_elliptic_meas hL hc_min hEM Wc
    have h2 := h1AnisoBilin_ge_elliptic_meas hL hc_min hEM Ws
    have h3 := (abs_le.mp hconst).2
    rw [le_div_iff₀ hc_min]
    linarith
  have hnc : 0 ≤ h1GradNormSq L Wc := sq_nonneg _
  have hns : 0 ≤ h1GradNormSq L Ws := sq_nonneg _
  have hsmall : ∀ {w : R3 → ℝ} (hw : ContDiff ℝ 1 w),
      (∀ x : R3, (s < |x 0 - x₀ 0| ∨ s < |x 1 - x₀ 1| ∨ r₀ < x 2 + L / 2) → w x = 0) →
      ∀ e : H1Box3 L, |h1AnisoBilin L A (embH1 L hL w hw) e -
        h1AnisoBilin L (fun _ => M) (embH1 L hL w hw) e| ≤
        3 * ε * (Real.sqrt (h1GradNormSq L (embH1 L hL w hw)) *
          Real.sqrt (h1GradNormSq L e)) := fun {w} hw hw0 e => by
    rw [← h1AnisoBilin_sub_mat_meas hL hc_min hE hEM]
    refine abs_h1AnisoBilin_le_of_small hε ?_
    filter_upwards [hclose, embH1_grad_zero_of_far hL hδ hw hw0] with x h1 h2
    exact h2.imp (fun h i j => h1 h i j) id
  have hfar_c : ∀ x : R3, (s < |x 0 - x₀ 0| ∨ s < |x 1 - x₀ 1| ∨ r₀ < x 2 + L / 2) → wc x = 0 :=
    fun x hx => by
      change roughWkbEnv L r₀ x₀ s ρ x * _ = 0
      rw [roughWkbEnv_eq_zero_of_far hr₀ hs hx, zero_mul]
  have hfar_s : ∀ x : R3, (s < |x 0 - x₀ 0| ∨ s < |x 1 - x₀ 1| ∨ r₀ < x 2 + L / 2) → ws x = 0 :=
    fun x hx => by
      change roughWkbEnv L r₀ x₀ s ρ x * _ = 0
      rw [roughWkbEnv_eq_zero_of_far hr₀ hs hx, zero_mul]
  -- Energy of the lift defect.
  have hgap_bound : ∀ (W e : H1Box3 L), h1GradNormSq L W ≤ N →
      h1AnisoBilin L A e e = h1AnisoBilin L A W e →
      |h1AnisoBilin L A W e - h1AnisoBilin L (fun _ => M) W e| ≤
        3 * ε * (Real.sqrt (h1GradNormSq L W) * Real.sqrt (h1GradNormSq L e)) →
      |h1AnisoBilin L (fun _ => M) W e| ≤ P * s * Real.sqrt (h1GradNormSq L e) →
      0 ≤ h1AnisoBilin L A e e ∧
        h1AnisoBilin L A e e ≤ (1 / c_min) * (3 * ε * Real.sqrt N + P * s) ^ 2 := by
    intro W e hWN heq_we h1 h2
    set G := Real.sqrt (h1GradNormSq L e)
    have hG0 : 0 ≤ G := Real.sqrt_nonneg _
    have hcoer : c_min * G ^ 2 ≤ h1AnisoBilin L A e e := by
      rw [show G ^ 2 = h1GradNormSq L e from Real.sq_sqrt (sq_nonneg _)]
      exact h1AnisoBilin_ge_elliptic_meas hL hc_min hE e
    have hnn : 0 ≤ h1AnisoBilin L A e e := le_trans (by positivity) hcoer
    set B := 3 * ε * Real.sqrt N + P * s
    have hB : 0 ≤ B := by positivity
    have hWs : Real.sqrt (h1GradNormSq L W) ≤ Real.sqrt N := Real.sqrt_le_sqrt hWN
    have hle : h1AnisoBilin L A e e ≤ B * G := by
      have h3 := (abs_le.mp h1).2
      have h4 := (abs_le.mp h2).2
      have h5 : 3 * ε * (Real.sqrt (h1GradNormSq L W) * G) ≤ 3 * ε * (Real.sqrt N * G) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWs hG0) (by positivity)
      rw [heq_we]
      calc h1AnisoBilin L A W e ≤ 3 * ε * (Real.sqrt N * G) + P * s * G := by linarith
        _ = B * G := by ring
    have hG_le : G ≤ B / c_min := by
      rw [le_div_iff₀ hc_min]
      rcases hG0.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]; exact hB
      · nlinarith
    refine ⟨hnn, hle.trans ?_⟩
    calc B * G ≤ B * (B / c_min) := mul_le_mul_of_nonneg_left hG_le hB
      _ = (1 / c_min) * B ^ 2 := by ring
  have hbp_c := (roughWkb_const_pde_Hinv_bound_H10 (ξ := ξ) (wc := Wc) (ws := Ws)
    hL hr₀ hs hs1 hc_min hρ hsym hell hM02 hM12 hx0 hx1 heik rfl rfl hec_mem).1
  have hbp_s := (roughWkb_const_pde_Hinv_bound_H10 (ξ := ξ) (wc := Wc) (ws := Ws)
    hL hr₀ hs hs1 hc_min hρ hsym hell hM02 hM12 hx0 hx1 heik rfl rfl hes_mem).2
  obtain ⟨hgc_nn, hgc_le⟩ := hgap_bound Wc (Wc - uc) (by linarith) hwe_c
    (hsmall hwc1 hfar_c _) hbp_c
  obtain ⟨hgs_nn, hgs_le⟩ := hgap_bound Ws (Ws - us) (by linarith) hwe_s
    (hsmall hws1 hfar_s _) hbp_s
  have hdc := hsmall hwc1 hfar_c Wc
  have hds := hsmall hws1 hfar_s Ws
  rw [Real.mul_self_sqrt hnc] at hdc
  rw [Real.mul_self_sqrt hns] at hds
  have h3N : 3 * ε * h1GradNormSq L Wc + 3 * ε * h1GradNormSq L Ws ≤ 3 * ε * N := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hN (by positivity)
  have hdc' := abs_le.mp hdc
  have hds' := abs_le.mp hds
  have hco' := abs_le.mp hconst
  have hsq2 : (2 / c_min) * (3 * ε * Real.sqrt N + P * s) ^ 2 =
      (1 / c_min) * (3 * ε * Real.sqrt N + P * s) ^ 2 +
        (1 / c_min) * (3 * ε * Real.sqrt N + P * s) ^ 2 := by ring
  change _ ≤ C * s ^ 2 + 3 * ε * N + (2 / c_min) * (3 * ε * Real.sqrt N + P * s) ^ 2
  rw [hsq2, abs_le]
  have hsq_nn : 0 ≤ (1 / c_min) * (3 * ε * Real.sqrt N + P * s) ^ 2 := by positivity
  constructor
  · linarith [hdc'.1, hdc'.2, hds'.1, hds'.2, hco'.1, hco'.2]
  · linarith [hdc'.1, hdc'.2, hds'.1, hds'.2, hco'.1, hco'.2]

/-- **Boundary symbol determination for `L∞` coefficients.** If two measurable elliptic fields have
equal Dirichlet-to-Neumann forms and essential limits `M₁, M₂` at `(x₀, -L/2)` in boundary normal
form (`M 0 2 = M 1 2 = 0`), then the boundary symbols `M_{22} ⟨M' ξ, ξ⟩` agree. -/
theorem linf_bdry_symbol_determination_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₁ : IsAnisoElliptic c_min C_max (fun _ : R3 => M₁))
    (hM₂ : IsAnisoElliptic c_min C_max (fun _ : R3 => M₂))
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hlim₁ : HasEssBdryLimit L A₁ (pt3 x₀ (-L / 2)) M₁)
    (hlim₂ : HasEssBdryLimit L A₂ (pt3 x₀ (-L / 2)) M₂)
    (hn₁ : M₁ 0 2 = 0 ∧ M₁ 1 2 = 0) (hn₂ : M₂ 0 2 = 0 ∧ M₂ 1 2 = 0)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) {ξ : R2} (hξ : ξ ≠ 0) :
    M₁ 2 2 * (M₁ 0 0 * ξ 0 ^ 2 + 2 * M₁ 0 1 * ξ 0 * ξ 1 + M₁ 1 1 * ξ 1 ^ 2) =
      M₂ 2 2 * (M₂ 0 0 * ξ 0 ^ 2 + 2 * M₂ 0 1 * ξ 0 * ξ 1 + M₂ 1 1 * ξ 1 ^ 2) := by
  have h22_pos : ∀ {M : Matrix (Fin 3) (Fin 3) ℝ},
      IsAnisoElliptic c_min C_max (fun _ : R3 => M) → 0 < M 2 2 := fun hM => by
    have h := ((hM 0).2 ![0, 0, 1]).1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h; linarith
  have hQ_pos : ∀ {M : Matrix (Fin 3) (Fin 3) ℝ},
      IsAnisoElliptic c_min C_max (fun _ : R3 => M) →
      0 < M 0 0 * ξ 0 ^ 2 + 2 * M 0 1 * ξ 0 * ξ 1 + M 1 1 * ξ 1 ^ 2 := fun {M} hM => by
    have hsym10 : M 1 0 = M 0 1 := by
      have := congrFun (congrFun (hM 0).1 0) 1; simpa [Matrix.transpose_apply] using this
    have h := ((hM 0).2 ![ξ 0, ξ 1, 0]).1
    have hdot : dotProduct ![ξ 0, ξ 1, 0] (M.mulVec ![ξ 0, ξ 1, 0]) =
        M 0 0 * ξ 0 ^ 2 + 2 * M 0 1 * ξ 0 * ξ 1 + M 1 1 * ξ 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hsym10]; ring
    have hsum : 0 < ∑ i : Fin 3, (![ξ 0, ξ 1, 0] : Fin 3 → ℝ) i ^ 2 := by
      have heq : ∑ i : Fin 3, (![ξ 0, ξ 1, 0] : Fin 3 → ℝ) i ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
        simp [Fin.sum_univ_three]
      rw [heq]
      by_contra hle; push Not at hle
      have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      exact hξ (by ext j; fin_cases j; exacts [h0, h1])
    dsimp only at h
    rw [hdot] at h; nlinarith
  set Q₁ := M₁ 0 0 * ξ 0 ^ 2 + 2 * M₁ 0 1 * ξ 0 * ξ 1 + M₁ 1 1 * ξ 1 ^ 2
  set Q₂ := M₂ 0 0 * ξ 0 ^ 2 + 2 * M₂ 0 1 * ξ 0 * ξ 1 + M₂ 1 1 * ξ 1 ^ 2
  have hQ₁ : 0 < Q₁ := hQ_pos hM₁
  have hQ₂ : 0 < Q₂ := hQ_pos hM₂
  have h1_22 : 0 < M₁ 2 2 := h22_pos hM₁
  have h2_22 : 0 < M₂ 2 2 := h22_pos hM₂
  set ρ₁ := Real.sqrt (Q₁ / M₁ 2 2)
  set ρ₂ := Real.sqrt (Q₂ / M₂ 2 2)
  have hρ₁ : 0 < ρ₁ := Real.sqrt_pos.mpr (div_pos hQ₁ h1_22)
  have hρ₂ : 0 < ρ₂ := Real.sqrt_pos.mpr (div_pos hQ₂ h2_22)
  have heik₁ : M₁ 2 2 * ρ₁ ^ 2 = Q₁ := by
    rw [Real.sq_sqrt (div_nonneg hQ₁.le h1_22.le)]; field_simp
  have heik₂ : M₂ 2 2 * ρ₂ ^ 2 = Q₂ := by
    rw [Real.sq_sqrt (div_nonneg hQ₂.le h2_22.le)]; field_simp
  set K₁ := roughTanMass * Real.sqrt (M₁ 2 2 * Q₁)
  set K₂ := roughTanMass * Real.sqrt (M₂ 2 2 * Q₂)
  -- For fixed `ε`, let `s → 0`.
  have hε_bound : ∀ ε : ℝ, 0 < ε → |K₁ - K₂| ≤
      bdryErr c_min K₁ 0 0 ε 0 + bdryErr c_min K₂ 0 0 ε 0 := fun ε hε => by
    obtain ⟨δ₁, hδ₁, hcl₁⟩ := hlim₁ ε hε
    obtain ⟨δ₂, hδ₂, hcl₂⟩ := hlim₂ ε hε
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    set r₀ := min (L / 2) (δ / 2)
    have hr₀ : 0 < r₀ := lt_min (by linarith) (by linarith)
    have hr₀L : r₀ < L := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr₀δ : r₀ ≤ δ / 2 := min_le_right _ _
    set C₁ := roughConstErrC r₀ C_max ρ₁
    set C₂ := roughConstErrC r₀ C_max ρ₂
    set P₁ := roughPdeHinvC L r₀ C_max ρ₁ ‖ξ‖
    set P₂ := roughPdeHinvC L r₀ C_max ρ₂ ‖ξ‖
    set F : ℝ → ℝ := fun s => bdryErr c_min K₁ C₁ P₁ ε s + bdryErr c_min K₂ C₂ P₂ ε s
    have hFc : Continuous F := by
      dsimp only [F]; unfold bdryErr; fun_prop
    have hF0 : F 0 = bdryErr c_min K₁ 0 0 ε 0 + bdryErr c_min K₂ 0 0 ε 0 := by
      dsimp only [F]; unfold bdryErr; simp
    rw [← hF0]
    have htend : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hFc.continuousAt.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    have hsmall : ∀ t : ℝ, 0 < t → ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t := fun t ht =>
      nhdsWithin_le_nhds (Iio_mem_nhds ht)
    filter_upwards [self_mem_nhdsWithin, hsmall 1 one_pos, hsmall _ (sub_pos.mpr hx0),
      hsmall _ (sub_pos.mpr hx1), hsmall (δ / 4) (by linarith)] with s hs0 hs1 hsx0 hsx1 hsδ
    have hs : 0 < s := hs0
    have h1 := linf_bdry_energy_asymp_3D_H1 hL hr₀ hr₀L hs hs1.le hc_min hε.le
      (δ := δ₁) (by linarith [min_le_left δ₁ δ₂]) hE₁ hM₁ (ξ := ξ) (by linarith) (by linarith)
      hcl₁ hn₁.1 hn₁.2 hρ₁ heik₁
    have h2 := linf_bdry_energy_asymp_3D_H1 hL hr₀ hr₀L hs hs1.le hc_min hε.le
      (δ := δ₂) (by linarith [min_le_right δ₁ δ₂]) hE₂ hM₂ (ξ := ξ) (by linarith) (by linarith)
      hcl₂ hn₂.1 hn₂.2 hρ₂ heik₂
    have hc := hdtn _ _ (contDiff_roughWkbCosBdry L r₀ x₀ ξ s)
      (contDiff_roughWkbCosBdry L r₀ x₀ ξ s)
    have hs' := hdtn _ _ (contDiff_roughWkbSinBdry L r₀ x₀ ξ s)
      (contDiff_roughWkbSinBdry L r₀ x₀ ξ s)
    dsimp only at h1 h2
    rw [hc, hs'] at h1
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    change |K₁ - K₂| ≤ bdryErr c_min K₁ C₁ P₁ ε s + bdryErr c_min K₂ C₂ P₂ ε s
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  -- Now let `ε → 0`.
  have hK : |K₁ - K₂| ≤ 0 := by
    set F : ℝ → ℝ := fun ε => bdryErr c_min K₁ 0 0 ε 0 + bdryErr c_min K₂ 0 0 ε 0
    have hFc : Continuous F := by
      dsimp only [F]; unfold bdryErr; fun_prop
    have hF0 : F 0 = 0 := by dsimp only [F]; unfold bdryErr; simp
    rw [← hF0]
    exact ge_of_tendsto (hFc.continuousAt.mono_left nhdsWithin_le_nhds : Tendsto F (𝓝[>] 0) _)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using hε_bound ε hε)
  have hKeq : K₁ = K₂ := sub_eq_zero.mp (abs_nonpos_iff.mp hK)
  have hsqrt := mul_left_cancel₀ roughTanMass_pos.ne' hKeq
  have hsq : Real.sqrt (M₁ 2 2 * Q₁) ^ 2 = Real.sqrt (M₂ 2 2 * Q₂) ^ 2 := by rw [hsqrt]
  rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq

/-- **Isotropic boundary value determination for `L∞` conductivities.** If two bounded measurable
conductivities have equal Dirichlet-to-Neumann forms and essential limits `a₁, a₂` at the boundary
point `(x₀, -L/2)` (for instance, are a.e. equal to `a₁, a₂` near it), then `a₁ = a₂`. -/
theorem linf_local_bdry_value_determination_3D_H1 {L c_min C_max a₁ a₂ : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (ha₁ : c_min ≤ a₁ ∧ a₁ ≤ C_max) (ha₂ : c_min ≤ a₂ ∧ a₂ ≤ C_max)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hlim₁ : HasEssBdryLimit L A₁ (pt3 x₀ (-L / 2)) (a₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    (hlim₂ : HasEssBdryLimit L A₂ (pt3 x₀ (-L / 2)) (a₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) : a₁ = a₂ := by
  have hM : ∀ a : ℝ, c_min ≤ a ∧ a ≤ C_max →
      IsAnisoElliptic c_min C_max (fun _ : R3 => a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun a ha =>
    isAnisoElliptic_isoMat3 (γ := fun _ => a) fun _ => ha
  have h := linf_bdry_symbol_determination_3D_H1 hL hc_min hE₁ hE₂ (hM a₁ ha₁) (hM a₂ ha₂) hx0 hx1
    hlim₁ hlim₂ (by simp) (by simp) hdtn (ξ := WithLp.toLp 2 ![1, 0])
    (fun h => by have := congrArg (fun v : R2 => v 0) h; norm_num at this)
  have hsq : a₁ * a₁ = a₂ * a₂ := by simpa using h
  nlinarith [ha₁.1, ha₂.1]

/-- **Anisotropic boundary value determination in boundary normal gauge.** If moreover the
essential limits are normalised by `M 0 2 = M 1 2 = 0` and unit tangential determinant, the full
matrices agree. -/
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
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) : M₁ = M₂ := by
  have hQ := fun {ξ : R2} (hξ : ξ ≠ 0) => linf_bdry_symbol_determination_3D_H1 hL hc_min hE₁ hE₂
    hM₁ hM₂ hx0 hx1 hlim₁ hlim₂ ⟨hn₁.1, hn₁.2.1⟩ ⟨hn₂.1, hn₂.2.1⟩ hdtn hξ
  have h22_pos : ∀ {M : Matrix (Fin 3) (Fin 3) ℝ},
      IsAnisoElliptic c_min C_max (fun _ : R3 => M) → 0 < M 2 2 := fun hM => by
    have h := ((hM 0).2 ![0, 0, 1]).1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h; linarith
  have h1_22 := h22_pos hM₁
  have h2_22 := h22_pos hM₂
  have h00 : M₁ 2 2 * M₁ 0 0 = M₂ 2 2 * M₂ 0 0 := by
    simpa using hQ (ξ := WithLp.toLp 2 ![1, 0]) (fun h => by
      have := congrArg (fun v : R2 => v 0) h; norm_num at this)
  have h11 : M₁ 2 2 * M₁ 1 1 = M₂ 2 2 * M₂ 1 1 := by
    simpa using hQ (ξ := WithLp.toLp 2 ![0, 1]) (fun h => by
      have := congrArg (fun v : R2 => v 1) h; norm_num at this)
  have h01 : M₁ 2 2 * M₁ 0 1 = M₂ 2 2 * M₂ 0 1 := by
    have h := hQ (ξ := WithLp.toLp 2 ![1, 1]) (fun h => by
      have := congrArg (fun v : R2 => v 0) h; norm_num at this)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] at h
    linarith
  have h22_sq : M₁ 2 2 ^ 2 = M₂ 2 2 ^ 2 := by
    calc M₁ 2 2 ^ 2 = M₁ 2 2 ^ 2 * (M₁ 0 0 * M₁ 1 1 - M₁ 0 1 ^ 2) := by rw [hn₁.2.2, mul_one]
      _ = (M₁ 2 2 * M₁ 0 0) * (M₁ 2 2 * M₁ 1 1) - (M₁ 2 2 * M₁ 0 1) ^ 2 := by ring
      _ = (M₂ 2 2 * M₂ 0 0) * (M₂ 2 2 * M₂ 1 1) - (M₂ 2 2 * M₂ 0 1) ^ 2 := by rw [h00, h11, h01]
      _ = M₂ 2 2 ^ 2 * (M₂ 0 0 * M₂ 1 1 - M₂ 0 1 ^ 2) := by ring
      _ = M₂ 2 2 ^ 2 := by rw [hn₂.2.2, mul_one]
  have h22 : M₁ 2 2 = M₂ 2 2 := by nlinarith
  have he00 : M₁ 0 0 = M₂ 0 0 := mul_left_cancel₀ h1_22.ne' (h22 ▸ h00)
  have he11 : M₁ 1 1 = M₂ 1 1 := mul_left_cancel₀ h1_22.ne' (h22 ▸ h11)
  have he01 : M₁ 0 1 = M₂ 0 1 := mul_left_cancel₀ h1_22.ne' (h22 ▸ h01)
  have hs₁ : ∀ i j, M₁ j i = M₁ i j := fun i j => congrFun (congrFun (hM₁ 0).1 i) j
  have hs₂ : ∀ i j, M₂ j i = M₂ i j := fun i j => congrFun (congrFun (hM₂ 0).1 i) j
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact he00
  · exact he01
  · rw [hn₁.1, hn₂.1]
  · rw [hs₁ 0 1, hs₂ 0 1]; exact he01
  · exact he11
  · rw [hn₁.2.1, hn₂.2.1]
  · rw [hs₁ 0 2, hs₂ 0 2, hn₁.1, hn₂.1]
  · rw [hs₁ 1 2, hs₂ 1 2, hn₁.2.1, hn₂.2.1]
  · exact h22

end BoundaryValue

/-! ## Section 3: Layered discontinuous conductivities, `C¹` cores and smooth approximation -/

section Layered

theorem hasEqualWeakH1MeasurableAnisoDtN_congr_ae {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ B₁ B₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hF₁ : IsMeasurableAnisoElliptic L c_min C_max B₁)
    (hF₂ : IsMeasurableAnisoElliptic L c_min C_max B₂)
    (h₁ : A₁ =ᵐ[μBox3 L] B₁) (h₂ : A₂ =ᵐ[μBox3 L] B₂)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hF₁ hF₂ := fun g k hg hk => by
  have h := hdtn g k hg hk
  unfold weakAnisoDtNPairingMeas at h ⊢
  rwa [weakAnisoDirichletLiftMeas_congr_ae_mat hL hc_min hE₁ hF₁ h₁,
    weakAnisoDirichletLiftMeas_congr_ae_mat hL hc_min hE₂ hF₂ h₂,
    h1AnisoBilin_congr_ae_mat h₁, h1AnisoBilin_congr_ae_mat h₂] at h

/-- **Peeling one unknown isotropic shell.** On `Q_{L₁} \ Q_{L₂}` the two fields are the unknown
constants `a₁, a₂`; inside `Q_{L₂}` they are arbitrary bounded measurable elliptic fields. Equal
Dirichlet-to-Neumann forms on `Q_{L₁}` force `a₁ = a₂` and equal forms on `Q_{L₂}`. -/
theorem peel_unknown_shell_3D_H1 {L₁ L₂ a₁ a₂ c_min C_max : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (h : L₂ < L₁) (hc_min : 0 < c_min)
    (ha₁ : c_min ≤ a₁ ∧ a₁ ≤ C_max) (ha₂ : c_min ≤ a₂ ∧ a₂ ≤ C_max) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L₁ c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L₁ c_min C_max A₂)
    (hA₁ : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A₁ x = a₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hA₂ : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → A₂ x = a₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL₁ hc_min hE₁ hE₂) :
    a₁ = a₂ ∧ HasEqualWeakH1MeasurableAnisoDtN hL₂ hc_min
      (isMeasurableAnisoElliptic_restrict hE₁ h.le)
      (isMeasurableAnisoElliptic_restrict hE₂ h.le) := by
  have hfar : ∀ x : R3, ‖x - pt3 (0 : R2) (-L₁ / 2)‖ < (L₁ - L₂) / 2 → x ∉ boxSetND b3 L₂ := by
    intro x hx hxb
    have h1 := (mem_boxSetND_b3.1 hxb 2).1
    have h2 := (PiLp.norm_apply_le (x - pt3 (0 : R2) (-L₁ / 2)) 2).trans_lt hx
    rw [PiLp.sub_apply, pt3_apply_2, Real.norm_eq_abs] at h2
    linarith [(abs_lt.mp h2).2]
  have hδ : 0 < (L₁ - L₂) / 2 := by linarith
  have ha : a₁ = a₂ := linf_local_bdry_value_determination_3D_H1 hL₁ hc_min hE₁ hE₂ ha₁ ha₂
    (x₀ := 0) (by simpa using hL₁) (by simpa using hL₁)
    (hasEssBdryLimit_of_ae_eq hδ (hA₁.mono fun x hx hxp => hx (hfar x hxp)))
    (hasEssBdryLimit_of_ae_eq hδ (hA₂.mono fun x hx hxp => hx (hfar x hxp))) hdtn
  subst ha
  exact ⟨rfl, layer_peeling_dtn_reduction_3D_H1 hL₁ hL₂ h hc_min (by linarith [ha₁.1]) hE₁ hE₂
    hA₁ hA₂ hdtn⟩

open scoped Classical in
/-- The conductivity with value `a k` on the shell `Q_{ℓ k} \ Q_{ℓ (k+1)}` for `k < n` and equal to
`core` on the innermost cube `Q_{ℓ n}`. -/
noncomputable def layeredCond : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → (R3 → ℝ) → R3 → ℝ
  | 0, _, _, core => core
  | n + 1, a, ℓ, core => fun x =>
      if x ∈ boxSetND b3 (ℓ 1) then layeredCond n (fun k => a (k + 1)) (fun k => ℓ (k + 1)) core x
      else a 0

theorem layeredCond_succ_of_mem {n : ℕ} {a ℓ : ℕ → ℝ} {core : R3 → ℝ} {x : R3}
    (hx : x ∈ boxSetND b3 (ℓ 1)) : layeredCond (n + 1) a ℓ core x =
      layeredCond n (fun k => a (k + 1)) (fun k => ℓ (k + 1)) core x := by
  simp only [layeredCond, ite_eq_left hx]

theorem layeredCond_succ_of_notMem {n : ℕ} {a ℓ : ℕ → ℝ} {core : R3 → ℝ} {x : R3}
    (hx : x ∉ boxSetND b3 (ℓ 1)) : layeredCond (n + 1) a ℓ core x = a 0 := by
  simp only [layeredCond, ite_eq_right hx]

theorem layeredCond_congr {n : ℕ} {a b ℓ : ℕ → ℝ} {core : R3 → ℝ} (h : ∀ k < n, a k = b k) :
    layeredCond n a ℓ core = layeredCond n b ℓ core := by
  induction n generalizing a b ℓ with
  | zero => rfl
  | succ n ih =>
    simp only [layeredCond]
    rw [ih (a := fun k => a (k + 1)) (b := fun k => b (k + 1)) fun k hk => h _ (by omega),
      h 0 (by omega)]

theorem layeredCond_bounds {n : ℕ} {a ℓ : ℕ → ℝ} {core : R3 → ℝ} {c_min C_max : ℝ}
    (ha : ∀ k < n, c_min ≤ a k ∧ a k ≤ C_max) (hcore : ∀ x, c_min ≤ core x ∧ core x ≤ C_max)
    (x : R3) : c_min ≤ layeredCond n a ℓ core x ∧ layeredCond n a ℓ core x ≤ C_max := by
  induction n generalizing a ℓ with
  | zero => exact hcore x
  | succ n ih =>
    by_cases hx : x ∈ boxSetND b3 (ℓ 1)
    · rw [layeredCond_succ_of_mem hx]
      exact ih fun k hk => ha _ (by omega)
    · rw [layeredCond_succ_of_notMem hx]
      exact ha 0 (by omega)

theorem measurable_layeredCond {n : ℕ} {a ℓ : ℕ → ℝ} {core : R3 → ℝ} (hcore : Measurable core) :
    Measurable (layeredCond n a ℓ core) := by
  induction n generalizing a ℓ with
  | zero => exact hcore
  | succ n ih =>
    simp only [layeredCond]
    exact Measurable.ite (measurableSet_boxSetND b3 _) ih measurable_const

/-- Uniform ellipticity of a layered conductivity on any cube. -/
theorem isMeasurableAnisoElliptic_layeredCond {L : ℝ} {n : ℕ} {a ℓ : ℕ → ℝ} {core : R3 → ℝ}
    {c_min C_max : ℝ} (hmeas : Measurable core) (ha : ∀ k < n, c_min ≤ a k ∧ a k ≤ C_max)
    (hcore : ∀ x, c_min ≤ core x ∧ core x ≤ C_max) :
    IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (layeredCond n a ℓ core)) :=
  isMeasurableAnisoElliptic_isoMat3 (measurable_layeredCond hmeas).aestronglyMeasurable
    (Eventually.of_forall (layeredCond_bounds ha hcore))

/-- **Peeling all shells with arbitrary measurable cores.** Equal Dirichlet-to-Neumann forms on the
outer cube determine every shell value `a k`, `k < n`, in any order of sizes, and give equal forms
of the two (possibly different, merely bounded measurable) cores on the innermost cube. -/
theorem layered_shells_peeling_3D_H1 {n : ℕ} {a b ℓ : ℕ → ℝ} {core₁ core₂ : R3 → ℝ}
    {c_min C_max : ℝ} (hc_min : 0 < c_min) (hℓ : ∀ k, 0 < ℓ k)
    (hdec : ∀ k < n, ℓ (k + 1) < ℓ k)
    (ha : ∀ k < n, c_min ≤ a k ∧ a k ≤ C_max) (hb : ∀ k < n, c_min ≤ b k ∧ b k ≤ C_max)
    (hm₁ : Measurable core₁) (hm₂ : Measurable core₂)
    (hcore₁ : ∀ x, c_min ≤ core₁ x ∧ core₁ x ≤ C_max)
    (hcore₂ : ∀ x, c_min ≤ core₂ x ∧ core₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN (hℓ 0) hc_min
      (isMeasurableAnisoElliptic_layeredCond (n := n) (ℓ := ℓ) hm₁ ha hcore₁)
      (isMeasurableAnisoElliptic_layeredCond (n := n) (ℓ := ℓ) hm₂ hb hcore₂)) :
    (∀ k < n, a k = b k) ∧
      HasEqualWeakH1MeasurableAnisoDtN (hℓ n) hc_min
        (isMeasurableAnisoElliptic_isoMat3 hm₁.aestronglyMeasurable (Eventually.of_forall hcore₁))
        (isMeasurableAnisoElliptic_isoMat3 hm₂.aestronglyMeasurable
          (Eventually.of_forall hcore₂)) := by
  induction n generalizing a b ℓ with
  | zero => exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), hdtn⟩
  | succ n ih =>
    have hout : ∀ (a' : ℕ → ℝ) (core : R3 → ℝ), ∀ᵐ x ∂(μBox3 (ℓ 0)), x ∉ boxSetND b3 (ℓ 1) →
        isoMat3 (layeredCond (n + 1) a' ℓ core) x = a' 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
      fun a' core => Eventually.of_forall fun x hx => by
        unfold isoMat3; rw [layeredCond_succ_of_notMem hx]
    obtain ⟨h0, h1⟩ := peel_unknown_shell_3D_H1 (hℓ 0) (hℓ 1) (hdec 0 (by omega)) hc_min
      (ha 0 (by omega)) (hb 0 (by omega)) _ _ (hout a core₁) (hout b core₂) hdtn
    have hin : ∀ (a' : ℕ → ℝ) (core : R3 → ℝ),
        isoMat3 (layeredCond (n + 1) a' ℓ core) =ᵐ[μBox3 (ℓ 1)]
          isoMat3 (layeredCond n (fun k => a' (k + 1)) (fun k => ℓ (k + 1)) core) :=
      fun a' core => by
        filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 (ℓ 1))] with x hx
        unfold isoMat3; rw [layeredCond_succ_of_mem hx]
    have h2 := ih (a := fun k => a (k + 1)) (b := fun k => b (k + 1)) (ℓ := fun k => ℓ (k + 1))
      (fun k => hℓ _) (fun k hk => hdec _ (by omega)) (fun k hk => ha _ (by omega))
      (fun k hk => hb _ (by omega))
      (hasEqualWeakH1MeasurableAnisoDtN_congr_ae (hℓ 1) hc_min _ _ _ _ (hin a core₁) (hin b core₂)
        h1)
    refine ⟨fun k hk => ?_, h2.2⟩
    rcases k with _ | k
    · exact h0
    · exact h2.1 k (by omega)

/-- The piecewise constant conductivity on `n + 1` nested cubes: `a k` on `Q_{ℓ k} \ Q_{ℓ (k+1)}`
for `k < n` and `a n` on `Q_{ℓ n}`. -/
noncomputable def nestedCubeCond (n : ℕ) (a ℓ : ℕ → ℝ) : R3 → ℝ :=
  layeredCond n a ℓ fun _ => a n

theorem isMeasurableAnisoElliptic_nestedCubeCond {L : ℝ} {n : ℕ} {a ℓ : ℕ → ℝ} {c_min C_max : ℝ}
    (ha : ∀ k ≤ n, c_min ≤ a k ∧ a k ≤ C_max) :
    IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (nestedCubeCond n a ℓ)) :=
  isMeasurableAnisoElliptic_layeredCond measurable_const (fun k hk => ha k hk.le)
    fun _ => ha n le_rfl

/-- **Uniqueness for nonmonotone layered discontinuous conductivities.** Let `γ₁, γ₂` be piecewise
constant on the same nested cubes `Q_{ℓ 0} ⊃ ⋯ ⊃ Q_{ℓ n}` with arbitrary positive values `a k`,
`b k` (no ordering, no closeness to a background). If their weak `H¹` Dirichlet-to-Neumann forms on
`Q_{ℓ 0}` agree, then `a k = b k` for all `k ≤ n` and `γ₁ = γ₂`. -/
theorem nonmonotone_nested_cube_layered_calderon_3D_H1 {n : ℕ} {a b ℓ : ℕ → ℝ} {c_min C_max : ℝ}
    (hc_min : 0 < c_min) (hℓ : ∀ k, 0 < ℓ k) (hdec : ∀ k < n, ℓ (k + 1) < ℓ k)
    (ha : ∀ k ≤ n, c_min ≤ a k ∧ a k ≤ C_max) (hb : ∀ k ≤ n, c_min ≤ b k ∧ b k ≤ C_max)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN (hℓ 0) hc_min
      (isMeasurableAnisoElliptic_nestedCubeCond (n := n) (ℓ := ℓ) ha)
      (isMeasurableAnisoElliptic_nestedCubeCond (n := n) (ℓ := ℓ) hb)) :
    (∀ k ≤ n, a k = b k) ∧ nestedCubeCond n a ℓ = nestedCubeCond n b ℓ := by
  obtain ⟨h1, h2⟩ := layered_shells_peeling_3D_H1 hc_min hℓ hdec (fun k hk => ha k hk.le)
    (fun k hk => hb k hk.le) measurable_const measurable_const (fun _ => ha n le_rfl)
    (fun _ => hb n le_rfl) hdtn
  have hn : a n = b n := linf_local_bdry_value_determination_3D_H1 (hℓ n) hc_min _ _
    (ha n le_rfl) (hb n le_rfl) (x₀ := 0) (by simpa using hℓ n) (by simpa using hℓ n)
    (hasEssBdryLimit_of_ae_eq one_pos (Eventually.of_forall fun _ _ => rfl))
    (hasEssBdryLimit_of_ae_eq one_pos (Eventually.of_forall fun _ _ => rfl)) h2
  refine ⟨fun k hk => ?_, ?_⟩
  · rcases hk.lt_or_eq with h | rfl
    exacts [h1 k h, hn]
  · unfold nestedCubeCond
    rw [layeredCond_congr h1, hn]

/-! ### `C¹` cores -/

theorem h1AnisoBilin_const_smul_mat {L κ : ℝ} (A : AnisoMatR 3) (u v : H1Box3 L) :
    h1AnisoBilin L (fun x => κ • A x) u v = κ * h1AnisoBilin L A u v := by
  unfold h1AnisoBilin
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The weak Dirichlet-to-Neumann form is homogeneous of degree one in the conductivity. -/
theorem weakAnisoDtNPairingMeas_const_smul {L κ c_min C_max c_min' C_max' : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hc_min' : 0 < c_min') {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    (hE' : IsMeasurableAnisoElliptic L c_min' C_max' (fun x => κ • A x)) (g k : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc_min' hE' g k = κ * weakAnisoDtNPairingMeas hL hc_min hE g k := by
  have hu : weakAnisoDirichletLiftMeas hL hc_min hE g =
      weakAnisoDirichletLiftMeas hL hc_min' hE' g :=
    weakAnisoDirichletLiftMeas_unique hL hc_min' hE'
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g) fun e he => by
        rw [h1AnisoBilin_const_smul_mat, weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g e he,
          mul_zero]
  unfold weakAnisoDtNPairingMeas
  rw [← hu, h1AnisoBilin_const_smul_mat]

/-- **`C¹` conductivities constant near the boundary.** Haberman–Tataru uniqueness on a cube when
the two unknown boundary constants `κ₁, κ₂` are not assumed equal or normalised. -/
theorem c1_core_calderon_unknown_bdry_const_3D_H1 {R L κ₁ κ₂ c_min C_max : ℝ} (hL : 0 < L)
    (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - κ₁) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - κ₂) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) : γ₁ = γ₂ := by
  -- Outside the ball the conductivities are the constants `κ₁, κ₂`.
  have hout : ∀ {γ : R3 → ℝ} {κ : ℝ}, tsupport (fun x => γ x - κ) ⊆ Metric.closedBall (0 : R3) R →
      ∀ x : R3, ‖x - pt3 (0 : R2) (-L / 2)‖ < L / 2 - R → γ x = κ := fun {γ κ} hs x hx => by
    by_contra hne
    have h1 : x ∈ Metric.closedBall (0 : R3) R :=
      hs (subset_tsupport _ (by simpa [sub_eq_zero] using hne))
    rw [mem_closedBall_zero_iff] at h1
    have h2 := PiLp.norm_apply_le (x - pt3 (0 : R2) (-L / 2)) 2
    have h3 := PiLp.norm_apply_le x 2
    rw [PiLp.sub_apply, pt3_apply_2, Real.norm_eq_abs] at h2
    rw [Real.norm_eq_abs] at h3
    linarith [le_abs_self (x 2 - -L / 2), neg_abs_le (x 2)]
  have hp : ‖pt3 (0 : R2) (-L / 2) - pt3 (0 : R2) (-L / 2)‖ < L / 2 - R := by
    rw [sub_self, norm_zero]; linarith
  have hκ₁ : c_min ≤ κ₁ ∧ κ₁ ≤ C_max := hout hsupp₁ _ hp ▸ hbnd₁ _
  have hκ₂ : c_min ≤ κ₂ ∧ κ₂ ≤ C_max := hout hsupp₂ _ hp ▸ hbnd₂ _
  have hκ : κ₁ = κ₂ := linf_local_bdry_value_determination_3D_H1 hL hc_min hE₁ hE₂ hκ₁ hκ₂
    (x₀ := 0) (by simpa using hL) (by simpa using hL)
    (hasEssBdryLimit_of_ae_eq (δ := L / 2 - R) (by linarith) (Eventually.of_forall fun x hx => by
      unfold isoMat3; rw [hout hsupp₁ x hx]))
    (hasEssBdryLimit_of_ae_eq (δ := L / 2 - R) (by linarith) (Eventually.of_forall fun x hx => by
      unfold isoMat3; rw [hout hsupp₂ x hx])) hdtn
  subst hκ
  have hκpos : 0 < κ₁ := hc_min.trans_le hκ₁.1
  have hinv : 0 < κ₁⁻¹ := inv_pos.mpr hκpos
  have hc' : 0 < κ₁⁻¹ * c_min := mul_pos hinv hc_min
  have hb : ∀ {γ : R3 → ℝ}, (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) →
      ∀ x, κ₁⁻¹ * c_min ≤ κ₁⁻¹ * γ x ∧ κ₁⁻¹ * γ x ≤ κ₁⁻¹ * C_max := fun h x =>
    ⟨mul_le_mul_of_nonneg_left (h x).1 hinv.le, mul_le_mul_of_nonneg_left (h x).2 hinv.le⟩
  have hsupp : ∀ {γ : R3 → ℝ}, tsupport (fun x => γ x - κ₁) ⊆ Metric.closedBall (0 : R3) R →
      tsupport (fun x => κ₁⁻¹ * γ x - 1) ⊆ Metric.closedBall (0 : R3) R := fun {γ} h => by
    refine (closure_mono fun x hx => ?_).trans h
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by rw [sub_eq_zero.mp h0, inv_mul_cancel₀ hκpos.ne', sub_self])
  have hmat : ∀ γ : R3 → ℝ, isoMat3 (fun x => κ₁⁻¹ * γ x) = fun x => κ₁⁻¹ • isoMat3 γ x :=
    fun γ => by funext x; unfold isoMat3; rw [smul_smul]
  have hc₁ : ContDiff ℝ 1 (fun x => κ₁⁻¹ * γ₁ x) := contDiff_const.mul hγ₁
  have hc₂ : ContDiff ℝ 1 (fun x => κ₁⁻¹ * γ₂ x) := contDiff_const.mul hγ₂
  have hHT := haberman_tataru_c1_calderon_3D_H1 hL hR hRL hc' hc₁ hc₂ (hsupp hsupp₁)
    (hsupp hsupp₂) (hb hbnd₁) (hb hbnd₂) (by
      rw [← hasEqualWeakH1MeasurableAnisoDtN_iff_continuous]
      have key : ∀ {B₁ B₂ : AnisoMatR 3}
          (hF₁ : IsMeasurableAnisoElliptic L (κ₁⁻¹ * c_min) (κ₁⁻¹ * C_max) B₁)
          (hF₂ : IsMeasurableAnisoElliptic L (κ₁⁻¹ * c_min) (κ₁⁻¹ * C_max) B₂),
          (B₁ = fun x => κ₁⁻¹ • isoMat3 γ₁ x) → (B₂ = fun x => κ₁⁻¹ • isoMat3 γ₂ x) →
          HasEqualWeakH1MeasurableAnisoDtN hL hc' hF₁ hF₂ := by
        rintro _ _ hF₁ hF₂ rfl rfl g k hg hk
        rw [weakAnisoDtNPairingMeas_const_smul hL hc_min hc' hE₁ hF₁,
          weakAnisoDtNPairingMeas_const_smul hL hc_min hc' hE₂ hF₂, hdtn g k hg hk]
      exact key _ _ (hmat γ₁) (hmat γ₂))
  funext x
  exact mul_left_cancel₀ hinv.ne' (congrFun hHT x)

/-- **Discontinuous shells with an unknown `C¹` core.** The conductivities take unknown constant
values `a k`, `b k` on the shells `Q_{ℓ k} \ Q_{ℓ (k+1)}`, `k < n`, and are unknown `C¹` functions
on `Q_{ℓ n}`, constant (`κ₁`, `κ₂`, unknown) near `∂Q_{ℓ n}`. Jumps of any sign are allowed across
every interface. Equal Dirichlet-to-Neumann forms on `Q_{ℓ 0}` determine everything. -/
theorem discontinuous_shells_plus_c1_core_calderon_3D_H1 {n : ℕ} {a b ℓ : ℕ → ℝ}
    {γ₁ γ₂ : R3 → ℝ} {R κ₁ κ₂ c_min C_max : ℝ} (hc_min : 0 < c_min) (hℓ : ∀ k, 0 < ℓ k)
    (hdec : ∀ k < n, ℓ (k + 1) < ℓ k)
    (ha : ∀ k < n, c_min ≤ a k ∧ a k ≤ C_max) (hb : ∀ k < n, c_min ≤ b k ∧ b k ≤ C_max)
    (hR : 0 ≤ R) (hRL : 2 * R < ℓ n) (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - κ₁) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - κ₂) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN (hℓ 0) hc_min
      (isMeasurableAnisoElliptic_layeredCond (n := n) (ℓ := ℓ) hγ₁.continuous.measurable ha hbnd₁)
      (isMeasurableAnisoElliptic_layeredCond (n := n) (ℓ := ℓ) hγ₂.continuous.measurable hb
        hbnd₂)) :
    (∀ k < n, a k = b k) ∧ γ₁ = γ₂ ∧ layeredCond n a ℓ γ₁ = layeredCond n b ℓ γ₂ := by
  obtain ⟨h1, h2⟩ := layered_shells_peeling_3D_H1 hc_min hℓ hdec ha hb hγ₁.continuous.measurable
    hγ₂.continuous.measurable hbnd₁ hbnd₂ hdtn
  have h3 := c1_core_calderon_unknown_bdry_const_3D_H1 (hℓ n) hR hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂
    hbnd₁ hbnd₂ _ _ h2
  exact ⟨h1, h3, by rw [h3, layeredCond_congr h1]⟩

/-! ### Smooth approximation of the Dirichlet-to-Neumann form -/

theorem tendsto_isoMat3_apply {γn : ℕ → R3 → ℝ} {γ : R3 → ℝ} {x : R3}
    (h : Tendsto (fun n => γn n x) atTop (𝓝 (γ x))) (i j : Fin 3) :
    Tendsto (fun n => isoMat3 (γn n) x i j) atTop (𝓝 (isoMat3 γ x i j)) := by
  simp only [isoMat3_apply]
  split_ifs
  exacts [h, tendsto_const_nhds]

/-- **Mollification limit, Lipschitz case.** For a Lipschitz conductivity the explicit mollifiers
`mollify3D (1/(n+1)) γ` are `C²`, keep the bounds, converge uniformly at rate `√3 Λ/(n+1)`, and
their Dirichlet-to-Neumann forms converge to that of `γ`. -/
theorem lipschitz_mollification_dtn_convergence_3D_H1 {L Λ c_min C_max : ℝ} (hL : 0 < L)
    (hΛ : 0 ≤ Λ) (hc_min : 0 < c_min) {γ : R3 → ℝ}
    (hlip : ∀ x y : R3, |γ x - γ y| ≤ Λ * ‖x - y‖) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ)) :
    (∀ n : ℕ, ContDiff ℝ 2 (mollify3D (1 / ((n : ℝ) + 1)) γ)) ∧
    (∀ (n : ℕ) (x : R3), |mollify3D (1 / ((n : ℝ) + 1)) γ x - γ x| ≤
      Λ * (Real.sqrt 3 * (1 / ((n : ℝ) + 1)))) ∧
    ∃ hEn : ∀ n : ℕ, IsMeasurableAnisoElliptic L c_min C_max
        (isoMat3 (mollify3D (1 / ((n : ℝ) + 1)) γ)),
      ∀ g k : H1Box3 L, Tendsto (fun n => weakAnisoDtNPairingMeas hL hc_min (hEn n) g k) atTop
        (𝓝 (weakAnisoDtNPairingMeas hL hc_min hE g k)) := by
  have hcont : Continuous γ := (LipschitzWith.of_dist_le_mul (K := ⟨Λ, hΛ⟩) fun x y => by
    rw [Real.dist_eq, dist_eq_norm]; exact hlip x y).continuous
  have hmeas : AEStronglyMeasurable γ volume := hcont.aestronglyMeasurable
  have hh : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hsm : ∀ n : ℕ, ContDiff ℝ 2 (mollify3D (1 / ((n : ℝ) + 1)) γ) := fun n =>
    (contDiff_mollify3D_two (C_γ := C_max) (hh n) (hc_min.le.trans ((hbnd 0).1.trans (hbnd 0).2))
      hmeas fun z => abs_le.mpr ⟨by linarith [(hbnd z).1, (hbnd z).2], (hbnd z).2⟩).1
  have hrate : ∀ (n : ℕ) (x : R3), |mollify3D (1 / ((n : ℝ) + 1)) γ x - γ x| ≤
      Λ * (Real.sqrt 3 * (1 / ((n : ℝ) + 1))) := fun n x => by
    have h := abs_mollify3D_sub_le_holder (hh n) one_pos hΛ hmeas
      (fun x y => by rw [Real.rpow_one]; exact hlip x y) x
    rwa [Real.rpow_one] at h
  refine ⟨hsm, hrate, fun n => isMeasurableAnisoElliptic_isoMat3
    (hsm n).continuous.aestronglyMeasurable
    (Eventually.of_forall (mollify3D_bounds (hh n) hmeas hbnd)), fun g k => ?_⟩
  refine tendsto_weakAnisoDtNPairingMeas_of_ae_tendsto hL hc_min _ hE
    (Eventually.of_forall fun x => tendsto_isoMat3_apply ?_) g k
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => hrate n x) ?_
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (Real.sqrt 3)).const_mul Λ

/-- **Smooth approximation, `L∞` case.** Every bounded measurable uniformly positive conductivity
is the a.e. limit of `C^∞` conductivities with the same bounds whose Dirichlet-to-Neumann forms
converge to its own. This is a density statement for the forward map and carries no uniqueness. -/
theorem linf_smooth_dtn_approximation_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hmeas : AEStronglyMeasurable γ volume)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ)) :
    ∃ γn : ℕ → R3 → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (γn n)) ∧
      (∀ n x, c_min ≤ γn n x ∧ γn n x ≤ C_max) ∧
      (∀ᵐ x : R3, Tendsto (fun n => γn n x) atTop (𝓝 (γ x))) ∧
      ∃ hEn : ∀ n, IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (γn n)),
        ∀ g k : H1Box3 L, Tendsto (fun n => weakAnisoDtNPairingMeas hL hc_min (hEn n) g k) atTop
          (𝓝 (weakAnisoDtNPairingMeas hL hc_min hE g k)) := by
  have hC : ∀ x, ‖γ x‖ ≤ C_max := fun x => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hbnd x).1, (hbnd x).2]
  have hloc : LocallyIntegrable γ (volume : Measure R3) :=
    (memLp_top_of_bound hmeas C_max (Eventually.of_forall hC)).locallyIntegrable le_top
  let φ : ℕ → ContDiffBump (0 : R3) := fun n =>
    { rIn := 1 / ((n : ℝ) + 1), rOut := 2 * (1 / ((n : ℝ) + 1)), rIn_pos := by positivity,
      rIn_lt_rOut := by have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                        linarith }
  let γn : ℕ → R3 → ℝ := fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] γ
  have hsm : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (γn n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hloc
  have hb : ∀ n x, c_min ≤ γn n x ∧ γn n x ≤ C_max := fun n x => by
    have hφi : Integrable ((φ n).normed volume) (volume : Measure R3) := (φ n).integrable_normed
    have hφ1 : ∫ t, (φ n).normed volume t = 1 := (φ n).integral_normed
    have hφ0 : ∀ t, 0 ≤ (φ n).normed volume t := (φ n).nonneg_normed
    have hshift : AEStronglyMeasurable (fun t => γ (x - t)) (volume : Measure R3) :=
      hmeas.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have hprod : Integrable (fun t => (φ n).normed volume t * γ (x - t)) (volume : Measure R3) :=
      hφi.mul_bdd hshift (Eventually.of_forall fun t => hC (x - t))
    have heq : γn n x = ∫ t, (φ n).normed volume t * γ (x - t) := rfl
    rw [heq]
    constructor
    · calc c_min = ∫ t, (φ n).normed volume t * c_min := by rw [integral_mul_const, hφ1, one_mul]
        _ ≤ _ := integral_mono (hφi.mul_const _) hprod fun t =>
          mul_le_mul_of_nonneg_left (hbnd _).1 (hφ0 t)
    · calc _ ≤ ∫ t, (φ n).normed volume t * C_max :=
          integral_mono hprod (hφi.mul_const _) fun t =>
            mul_le_mul_of_nonneg_left (hbnd _).2 (hφ0 t)
        _ = C_max := by rw [integral_mul_const, hφ1, one_mul]
  have hlim : ∀ᵐ x : R3, Tendsto (fun n => γn n x) atTop (𝓝 (γ x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) (K := 2) ?_
      (Eventually.of_forall fun n => le_rfl) hloc
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  refine ⟨γn, hsm, hb, hlim, fun n => isMeasurableAnisoElliptic_isoMat3
    (hsm n).continuous.aestronglyMeasurable (Eventually.of_forall (hb n)), fun g k => ?_⟩
  exact tendsto_weakAnisoDtNPairingMeas_of_ae_tendsto hL hc_min _ hE
    ((ae_restrict_of_ae hlim).mono fun x hx => tendsto_isoMat3_apply hx) g k

end Layered

/-! ## Section 4: The discontinuous, nonmonotone three-layer witness and the capstone -/

section Witness

/-- Layer values `1, 3, 1/2`. -/
noncomputable def witnessVal (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 3 else 1 / 2

/-- Cube sides `L, L/2, L/4, …`. -/
noncomputable def dyadicSide (L : ℝ) (k : ℕ) : ℝ := L / 2 ^ k

/-- The three-layer conductivity: `1` on `Q_L \ Q_{L/2}`, `3` on `Q_{L/2} \ Q_{L/4}` and `1/2` on
`Q_{L/4}`. -/
noncomputable def threeLayerCond (L : ℝ) : R3 → ℝ := nestedCubeCond 2 witnessVal (dyadicSide L)

theorem dyadicSide_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < dyadicSide L k := by
  unfold dyadicSide; positivity

theorem dyadicSide_succ_lt {L : ℝ} (hL : 0 < L) (k : ℕ) :
    dyadicSide L (k + 1) < dyadicSide L k := by
  have h := dyadicSide_pos hL k
  have h2 : dyadicSide L (k + 1) = dyadicSide L k / 2 := by
    unfold dyadicSide; rw [pow_succ, div_mul_eq_div_div]
  linarith

theorem witnessVal_bounds (k : ℕ) : 1 / 2 ≤ witnessVal k ∧ witnessVal k ≤ 3 := by
  unfold witnessVal; split_ifs <;> norm_num

open scoped Classical in
theorem threeLayerCond_apply (L : ℝ) (x : R3) : threeLayerCond L x =
    if x ∈ boxSetND b3 (L / 2) then if x ∈ boxSetND b3 (L / 4) then 1 / 2 else 3 else 1 := by
  have h1 : dyadicSide L 1 = L / 2 := by unfold dyadicSide; norm_num
  have h2 : dyadicSide L 2 = L / 4 := by unfold dyadicSide; norm_num
  simp [threeLayerCond, nestedCubeCond, layeredCond, h1, h2, witnessVal]

theorem isMeasurableAnisoElliptic_threeLayerCond {L : ℝ} :
    IsMeasurableAnisoElliptic L (1 / 2) 3 (isoMat3 (threeLayerCond L)) :=
  isMeasurableAnisoElliptic_nestedCubeCond fun k _ => witnessVal_bounds k

theorem isMeasurableAnisoElliptic_one {L : ℝ} :
    IsMeasurableAnisoElliptic L (1 / 2) 3 (isoMat3 fun _ => 1) :=
  isMeasurableAnisoElliptic_isoMat3 aestronglyMeasurable_const
    (Eventually.of_forall fun _ => by norm_num)

theorem threeLayerCond_core {L : ℝ} {x : R3} (hx : ∀ k : Fin 3, |x k| < L / 8) :
    threeLayerCond L x = 1 / 2 := by
  have h : ∀ k, -(L / 8) < x k ∧ x k < L / 8 := fun k => abs_lt.mp (hx k)
  rw [threeLayerCond_apply, ite_eq_left (mem_boxSetND_b3.2 fun k => by
      constructor <;> linarith [(h k).1, (h k).2]),
    ite_eq_left (mem_boxSetND_b3.2 fun k => by constructor <;> linarith [(h k).1, (h k).2])]

theorem threeLayerCond_middle {L : ℝ} {x : R3} (hx : ∀ k : Fin 3, |x k| < L / 4)
    (hx0 : L / 8 < x 0) : threeLayerCond L x = 3 := by
  have h : ∀ k, -(L / 4) < x k ∧ x k < L / 4 := fun k => abs_lt.mp (hx k)
  rw [threeLayerCond_apply, ite_eq_left (mem_boxSetND_b3.2 fun k => by
      constructor <;> linarith [(h k).1, (h k).2]),
    ite_eq_right fun hb => by linarith [(mem_boxSetND_b3.1 hb 0).2]]

/-- The three-layer conductivity is not continuous: it takes the values `1/2` and `3` but never
`2`. -/
theorem not_continuous_threeLayerCond {L : ℝ} (hL : 0 < L) : ¬ Continuous (threeLayerCond L) := by
  intro hc
  have h1 : threeLayerCond L 0 = 1 / 2 := threeLayerCond_core fun k => by simpa using hL
  have h2 : threeLayerCond L (EuclideanSpace.single (0 : Fin 3) (3 * L / 16)) = 3 := by
    refine threeLayerCond_middle (fun k => ?_) ?_
    · fin_cases k
      · simp only [Fin.zero_eta, PiLp.single_apply, ite_true]
        rw [abs_of_pos (by positivity)]; linarith
      · simpa using hL
      · simpa using hL
    · simp; linarith
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc (c := (2 : ℝ))
    ⟨0, by rw [h1]; norm_num⟩ ⟨_, h2 ▸ (by norm_num : (2 : ℝ) ≤ 3)⟩
  rw [threeLayerCond_apply] at hx
  split_ifs at hx <;> norm_num at hx

theorem μBox3_pos_of_isOpen {L : ℝ} {U : Set R3} (hU : IsOpen U) (hne : U.Nonempty)
    (hsub : U ⊆ boxSetND b3 L) : μBox3 L U ≠ 0 := by
  rw [Measure.restrict_apply hU.measurableSet, Set.inter_eq_left.mpr hsub]
  exact (hU.measure_pos volume hne).ne'

/-- The three-layer conductivity is comparable with the background `1` in neither direction, so
monotonicity-based uniqueness does not apply to it. -/
theorem threeLayerCond_not_monotone {L : ℝ} (hL : 0 < L) :
    (¬ ∀ᵐ x ∂(μBox3 L), 1 ≤ threeLayerCond L x) ∧
      (¬ ∀ᵐ x ∂(μBox3 L), threeLayerCond L x ≤ 1) := by
  have hc : ∀ k : Fin 3, Continuous fun x : R3 => x k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hcube : ∀ r : ℝ, IsOpen {x : R3 | ∀ k : Fin 3, |x k| < r} := fun r => by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (hc k).abs continuous_const
  have hin : ∀ {r : ℝ} {x : R3}, r ≤ L / 4 → (∀ k : Fin 3, |x k| < r) → x ∈ boxSetND b3 L :=
    fun {r x} hr hx => mem_boxSetND_b3.2 fun k => by
      have := abs_lt.mp (hx k); constructor <;> linarith [this.1, this.2]
  constructor
  · intro h
    refine μBox3_pos_of_isOpen (L := L) (hcube (L / 8)) ⟨0, fun k => by simpa using hL⟩
      (fun x hx => hin (by linarith) hx) (measure_mono_null (fun x hx => ?_) (ae_iff.mp h))
    change ¬ 1 ≤ threeLayerCond L x
    rw [threeLayerCond_core hx]; norm_num
  · intro h
    refine μBox3_pos_of_isOpen (L := L)
      ((hcube (L / 4)).inter (isOpen_lt continuous_const (hc 0) : IsOpen {x : R3 | L / 8 < x 0}))
      ⟨EuclideanSpace.single (0 : Fin 3) (3 * L / 16), fun k => ?_, ?_⟩
      (fun x hx => hin le_rfl hx.1) (measure_mono_null (fun x hx => ?_) (ae_iff.mp h))
    · fin_cases k
      · simp only [Fin.zero_eta, PiLp.single_apply, ite_true]
        rw [abs_of_pos (by positivity)]; linarith
      · simpa using hL
      · simpa using hL
    · change L / 8 < (EuclideanSpace.single (0 : Fin 3) (3 * L / 16) : R3) 0
      simp; linarith
    · change ¬ threeLayerCond L x ≤ 1
      rw [threeLayerCond_middle hx.1 hx.2]; norm_num

/-- The constant conductivity `1` as a (trivially) layered one. -/
theorem nestedCubeCond_one (n : ℕ) (ℓ : ℕ → ℝ) : nestedCubeCond n (fun _ => 1) ℓ = fun _ => 1 := by
  funext x
  have h := layeredCond_bounds (n := n) (a := fun _ => (1 : ℝ)) (ℓ := ℓ) (core := fun _ => 1)
    (c_min := 1) (C_max := 1) (fun _ _ => ⟨le_rfl, le_rfl⟩) (fun _ => ⟨le_rfl, le_rfl⟩) x
  exact le_antisymm h.2 h.1

/-- The Dirichlet-to-Neumann form of the three-layer conductivity differs from that of `1`. -/
theorem threeLayerCond_dtn_ne_one {L : ℝ} (hL : 0 < L) :
    ¬ HasEqualWeakH1MeasurableAnisoDtN hL (by norm_num : (0 : ℝ) < 1 / 2)
      (isMeasurableAnisoElliptic_threeLayerCond (L := L)) isMeasurableAnisoElliptic_one := by
  intro hdtn
  have h0 : dyadicSide L 0 = L := by unfold dyadicSide; norm_num
  have h1 : ∀ k ≤ 2, (1 / 2 : ℝ) ≤ (fun _ : ℕ => (1 : ℝ)) k ∧ (fun _ : ℕ => (1 : ℝ)) k ≤ 3 :=
    fun _ _ => by norm_num
  have key : ∀ (L' : ℝ) (hL' : 0 < L'), L' = L →
      HasEqualWeakH1MeasurableAnisoDtN hL' (by norm_num : (0 : ℝ) < 1 / 2)
        (isMeasurableAnisoElliptic_nestedCubeCond (n := 2) (ℓ := dyadicSide L)
          fun k _ => witnessVal_bounds k)
        (isMeasurableAnisoElliptic_nestedCubeCond (n := 2) (ℓ := dyadicSide L) h1) := by
    rintro _ hL' rfl
    exact hasEqualWeakH1MeasurableAnisoDtN_congr_ae hL' _ _ _ _ _
      (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun x => by rw [nestedCubeCond_one]) hdtn
  have h := (nonmonotone_nested_cube_layered_calderon_3D_H1 (by norm_num) (dyadicSide_pos hL)
    (fun k _ => dyadicSide_succ_lt hL k) (fun k _ => witnessVal_bounds k) h1
    (key _ (dyadicSide_pos hL 0) h0)).1 1 (by norm_num)
  norm_num [witnessVal] at h

/-- **Three-layer witness.** The conductivity with values `1, 3, 1/2` on nested cubes is
discontinuous, comparable with `1` in neither direction, has a unique weak solution with the
Dirichlet data `cornerSqTrace L`, and is distinguished from `1` by its Dirichlet-to-Neumann form. -/
theorem threeLayerCond_witness {L : ℝ} (hL : 0 < L) :
    (¬ Continuous (threeLayerCond L)) ∧
    (¬ ∀ᵐ x ∂(μBox3 L), 1 ≤ threeLayerCond L x) ∧
    (¬ ∀ᵐ x ∂(μBox3 L), threeLayerCond L x ≤ 1) ∧
    (∃! u : H1Box3 L,
      u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)) ∈
        H10Box3 L hL ∧
      ∀ e ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 (threeLayerCond L)) u e = 0) ∧
    ¬ HasEqualWeakH1MeasurableAnisoDtN hL (by norm_num : (0 : ℝ) < 1 / 2)
      (isMeasurableAnisoElliptic_threeLayerCond (L := L)) isMeasurableAnisoElliptic_one :=
  ⟨not_continuous_threeLayerCond hL, (threeLayerCond_not_monotone hL).1,
    (threeLayerCond_not_monotone hL).2,
    exists_unique_weakAnisoDirichletLiftMeas hL (by norm_num : (0 : ℝ) < 1 / 2)
      isMeasurableAnisoElliptic_threeLayerCond _,
    threeLayerCond_dtn_ne_one hL⟩

/-- **AH68 capstone.** Local boundary determination for bounded measurable coefficients, Runge
density on an inner cube, uniqueness for nonmonotone layered conductivities, uniqueness for
discontinuous shells with an unknown `C¹` core, and the three-layer witness. -/
theorem linf_layered_calderon_and_runge_3D_capstone :
    type_of% @linf_local_bdry_value_determination_3D_H1 ∧
    type_of% @runge_density_harm_inner_cube_3D_H1 ∧
    type_of% @nonmonotone_nested_cube_layered_calderon_3D_H1 ∧
    type_of% @discontinuous_shells_plus_c1_core_calderon_3D_H1 ∧
    type_of% @linf_smooth_dtn_approximation_3D_H1 ∧
    type_of% @threeLayerCond_witness :=
  ⟨@linf_local_bdry_value_determination_3D_H1, @runge_density_harm_inner_cube_3D_H1,
    @nonmonotone_nested_cube_layered_calderon_3D_H1,
    @discontinuous_shells_plus_c1_core_calderon_3D_H1, @linf_smooth_dtn_approximation_3D_H1,
    @threeLayerCond_witness⟩

end Witness

end MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D
