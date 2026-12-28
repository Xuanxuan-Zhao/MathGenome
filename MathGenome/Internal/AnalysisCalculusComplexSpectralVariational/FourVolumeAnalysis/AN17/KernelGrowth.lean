import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.KernelGrowth
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_01

open Topology Filter Asymptotics
open Specs.D04.C03.HigherInterfaces.Model

namespace FourVolumeAnalysis.AN17

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem peano (L : X → ℝ) (u : X) (hL : ContDiffAt ℝ 2 L u)
    (hz : fderiv ℝ L u = 0) :
    (fun d => L (u + d) - (L u + (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ L) u d d))
      =o[𝓝 (0 : X)] fun d => ‖d‖ ^ 2 := by
  obtain ⟨s, hs, hd⟩ := hL.contDiffOn le_rfl (by simp)
  obtain ⟨U, hsub, ho, hu⟩ := mem_nhds_iff.mp hs
  have ht := AN02.pointwise_taylor_peano 2 (by decide) U L u
    (AN02.finite_pointwise 2 U L ho (hd.mono hsub) u hu)
  refine ht.congr_left fun d => ?_
  rw [AN02.taylor_expansion, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  change L (u + d) - (( _ • L u + _ • iteratedFDeriv ℝ 1 L u (fun _ => d)) +
    _ • iteratedFDeriv ℝ 2 L u (fun _ => d)) = _
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, hz]
  norm_num [Nat.factorial]

private theorem quadratic (B : X →L[ℝ] X →L[ℝ] ℝ) (r : X → X)
    (hr : r =o[𝓝 0] fun d => d) :
    (fun d => B (d + r d) (d + r d) - B d d) =o[𝓝 (0 : X)] fun d => ‖d‖ ^ 2 := by
  have hid := isBigO_refl (fun d : X => d) (𝓝 0)
  have h₁ := B.isBoundedBilinearMap.isBigO_comp (g := r) (h := fun d => d + r d)
    |>.trans_isLittleO (hr.norm_norm.mul_isBigO (hid.add hr.isBigO).norm_norm)
  have h₂ := B.isBoundedBilinearMap.isBigO_comp (g := fun d => d) (h := r)
    |>.trans_isLittleO (hid.norm_norm.mul_isLittleO hr.norm_norm)
  refine (h₁.add h₂).congr (fun d => ?_) (fun d => ?_)
  · simp [map_add]; ring
  · exact (sq _).symm

theorem kernelGrowth
    (J : X → ℝ) (G : X → Y) (u : X) (μ : Y →L[ℝ] ℝ) (R : Y →L[ℝ] X) (c : ℝ)
    (hJ : ContDiffAt ℝ 2 J u) (hG : ContDiffAt ℝ 2 G u) (hu : G u = 0)
    (hR : Function.RightInverse R (fderiv ℝ G u))
    (hs : fderiv ℝ J u = μ.comp (fderiv ℝ G u))
    (hc : 0 < c)
    (hB : ∀ h : X, fderiv ℝ G u h = 0 →
      c * ‖h‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun x => J x - μ (G x))) u h h) :
    ∀ᶠ v in 𝓝 u, G v = 0 → v ≠ u → J u < J v := by
  let L := fun x => J x - μ (G x)
  let B := fderiv ℝ (fderiv ℝ L) u
  have hL : ContDiffAt ℝ 2 L u := hJ.sub (μ.contDiff.contDiffAt.comp u hG)
  have dG := (hG.differentiableAt (by norm_num)).hasFDerivAt
  have dJ := (hJ.differentiableAt (by norm_num)).hasFDerivAt
  have hz : fderiv ℝ L u = 0 := by
    have he := (dJ.sub (μ.hasFDerivAt.comp u dG)).fderiv
    exact he.trans (sub_eq_zero.mpr hs)
  -- On feasible increments r d equals -R (DG(u) d).
  let r := fun d => R (G (u + d) - G u - fderiv ℝ G u d)
  have hr : r =o[𝓝 0] fun d => d :=
    (R.isBigO_comp _ _).trans_isLittleO (hasFDerivAt_iff_isLittleO_nhds_zero.mp dG)
  rw [← map_add_left_nhds_zero u, eventually_map]
  filter_upwards [hr.def (show (0 : ℝ) < 1/2 by norm_num),
    (quadratic B r hr).def (show 0 < c / 8 by positivity),
    (peano L u hL hz).def (show 0 < c / 32 by positivity)] with d hsmall hq hp
  intro hv hne
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (by intro h; simp [h] at hne)
  have ht : fderiv ℝ G u (d + r d) = 0 := by
    rw [map_add, show r d = R (G (u+d) - G u - fderiv ℝ G u d) from rfl, hR _]
    simp [hv, hu]
  have hn : ‖d‖ / 2 ≤ ‖d + r d‖ := by
    linarith [norm_sub_le (d + r d) (r d), show ‖d + r d - r d‖ = ‖d‖ by simp]
  have hb : c * (‖d‖ / 2) ^ 2 ≤ B (d + r d) (d + r d) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) hc.le).trans
      (hB _ ht)
  change ‖L (u+d) - (L u + (2 : ℝ)⁻¹ * B d d)‖ ≤ _ at hp
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs] at hq hp
  have hpos : L u < L (u+d) := by
    linarith only [hb, (abs_le.mp hq).2, (abs_le.mp hp).1,
      show 0 < c * ‖d‖ ^ 2 by positivity]
  simpa [L, hu, hv] using hpos

end FourVolumeAnalysis.AN17
