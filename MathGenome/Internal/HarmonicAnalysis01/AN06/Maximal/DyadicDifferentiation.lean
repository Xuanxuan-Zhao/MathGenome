import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Dyadic
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.BallDifferentiation
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.DyadicDifferentiation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Differentiation over shrinking dyadic cubes and approximate continuity. -/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace AN06.Maximal

open AN06.Geometry
open Specs.AN06.Geometry (CubeValue DyadicGridAxioms)
open Specs.AN06.Maximal (cubeAndDensityLimits)

variable {d : ℕ}

local notation "Point" => Fourier.Euclidean d

abbrev containingDyadicCubes (x : Point) : Filter (CubeValue d) :=
  Specs.AN06.Maximal.containingDyadicCubes x

/-- A family of half-open cubes containing the point eventually, with sides
tending to zero, converges along the cube filter. -/
theorem tendsto_along_containingDyadicCubes {ι : Type*} {l : Filter ι} {x : Point}
    (Q : ι → CubeValue d) (hside : Tendsto (fun i => ((Q i).2 : ℝ)) l (𝓝 0))
    (hx : ∀ᶠ i in l, x ∈ dyadicBox (Q i)) :
    Tendsto Q l (containingDyadicCubes x) := by
  refine tendsto_inf.mpr ⟨tendsto_principal.mpr hx, tendsto_comap_iff.mpr ?_⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨hside, .of_forall fun i => (Q i).2.property⟩

private theorem realVolume_cubeSet (Q : CubeValue d) :
    volume.real (cubeSet Q) = (Q.2 : ℝ) ^ d := by
  have hvol : volume (cubeSet Q) = (ENNReal.ofReal (Q.2 : ℝ)) ^ d := volume_cubeSet Q
  rw [measureReal_def, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal Q.2.property.le]

private theorem realVolume_dyadicBox (Q : CubeValue d) :
    volume.real (dyadicBox Q) = (Q.2 : ℝ) ^ d := by
  rw [measureReal_congr (dyadicBox_ae_eq Q), realVolume_cubeSet]

/-- A ball centered anywhere in the dyadic cube encloses it at radius
`(d + 1) * side`, with volume at most `(2 * (d + 1)) ^ d` times the cube volume. -/
theorem dyadicBox_ball_comparison (Q : CubeValue d) (x : Point) (hx : x ∈ dyadicBox Q) :
    dyadicBox Q ⊆ ball x (((d : ℝ) + 1) * (Q.2 : ℝ)) ∧
      volume.real (ball x (((d : ℝ) + 1) * (Q.2 : ℝ))) ≤
        (2 * ((d : ℝ) + 1)) ^ d * volume.real (dyadicBox Q) := by
  let r : ℝ := ((d : ℝ) + 1) * (Q.2 : ℝ)
  have hr : 0 < r := mul_pos (by positivity) Q.2.property
  refine ⟨?_, ?_⟩
  · intro y hy
    have hcoord (i : Fin d) : |(y - x) i| ≤ (Q.2 : ℝ) := by
      obtain ⟨hx₁, hx₂⟩ := (mem_dyadicBox Q x).mp hx i
      obtain ⟨hy₁, hy₂⟩ := (mem_dyadicBox Q y).mp hy i
      change |y i - x i| ≤ (Q.2 : ℝ)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [mem_ball, dist_eq_norm, Fourier.norm_eq_sqrt_sum, Real.sqrt_lt' hr]
    calc
      ∑ i : Fin d, ((y - x) i) ^ 2 ≤ ∑ _i : Fin d, (Q.2 : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) Q.2.property.le).mpr (hcoord i)
      _ = (d : ℝ) * (Q.2 : ℝ) ^ 2 := by simp
      _ < r ^ 2 := by
        rw [show r = ((d : ℝ) + 1) * (Q.2 : ℝ) from rfl, mul_pow]
        exact mul_lt_mul_of_pos_right
          (by nlinarith [sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d])
          (pow_pos Q.2.property 2)
  · let R : CubeValue d := (x, ⟨2 * r, by positivity⟩)
    have hsub : ball x r ⊆ cubeSet R := by
      intro y hy i
      have hdist : ‖y - x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hy
      have hcoord := PiLp.norm_apply_le (y - x) i
      change |y i - x i| ≤ 2 * r / 2
      rw [mul_div_cancel_left₀ r (by norm_num : (2 : ℝ) ≠ 0)]
      change |y i - x i| ≤ ‖y - x‖ at hcoord
      exact hcoord.trans hdist.le
    have hfinite : volume (cubeSet R) ≠ ⊤ := by
      rw [volume_cubeSet]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc
      volume.real (ball x r) ≤ volume.real (cubeSet R) := measureReal_mono hsub hfinite
      _ = (2 * ((d : ℝ) + 1)) ^ d * volume.real (dyadicBox Q) := by
        rw [realVolume_cubeSet, realVolume_dyadicBox]
        change (2 * (((d : ℝ) + 1) * (Q.2 : ℝ))) ^ d = _
        rw [← mul_assoc, mul_pow]

private theorem integrableOn_ball {F : Type} [NormedAddCommGroup F]
    {f : Point → F} (hf : LocallyIntegrable f volume) (x : Point) (r : ℝ) :
    IntegrableOn f (ball x r) volume :=
  (hf.integrableOn_isCompact (isCompact_closedBall x r)).mono_set ball_subset_closedBall

private theorem eventually_mem_dyadicBox (x : Point) :
    ∀ᶠ Q in containingDyadicCubes x, x ∈ dyadicBox Q :=
  (eventually_mem_principal _).filter_mono inf_le_left

private theorem cube_oscillation_tendsto [NeZero d] {F : Type} [NormedAddCommGroup F]
    (f : Point → F) (hf : LocallyIntegrable f volume) (x : Point)
    (hx : IsLebesguePoint f hf x) :
    Tendsto (dyadicAverage (fun y => ‖f y - f x‖)) (containingDyadicCubes x) (𝓝 0) := by
  let K : ℝ := (2 * ((d : ℝ) + 1)) ^ d
  let r (Q : CubeValue d) : ℝ := ((d : ℝ) + 1) * (Q.2 : ℝ)
  let oscillation (s : ℝ) : ℝ :=
    (volume.real (ball x s))⁻¹ * ∫ y in ball x s, ‖f y - f x‖ ∂volume
  have hside : Tendsto (fun Q : CubeValue d => (Q.2 : ℝ))
      (containingDyadicCubes x) (𝓝[>] (0 : ℝ)) :=
    tendsto_inf_right tendsto_comap
  have hrLim : Tendsto r (containingDyadicCubes x) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun Q => ?_⟩
    · simpa only [r, mul_zero] using
        (tendsto_nhds_of_tendsto_nhdsWithin hside).const_mul ((d : ℝ) + 1)
    · exact mul_pos (by positivity) Q.2.property
  have hosc : Tendsto oscillation (𝓝[>] (0 : ℝ)) (𝓝 0) := hx
  have hupper : Tendsto (fun Q => K * oscillation (r Q)) (containingDyadicCubes x) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hosc.comp hrLim).const_mul K
  refine squeeze_zero' (.of_forall fun Q => ?_) ?_ hupper
  · change 0 ≤ (volume.real (dyadicBox Q))⁻¹ * ∫ y in dyadicBox Q, ‖f y - f x‖ ∂volume
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ => norm_nonneg _)
  · filter_upwards [eventually_mem_dyadicBox x] with Q hQ
    obtain ⟨hsub, hratio⟩ := dyadicBox_ball_comparison Q x hQ
    let B := ball x (r Q)
    let C := dyadicBox Q
    have hfin : volume B ≠ ⊤ := measure_ball_ne_top
    have hB : 0 < volume.real B := ENNReal.toReal_pos
      (measure_ball_pos volume x (mul_pos (by positivity) Q.2.property)).ne' hfin
    have hC : 0 < volume.real C := by
      rw [show C = dyadicBox Q from rfl, realVolume_dyadicBox]
      exact pow_pos Q.2.property d
    have hi : IntegrableOn (fun y => ‖f y - f x‖) B volume :=
      ((integrableOn_ball hf x (r Q)).sub (integrableOn_const hfin)).norm
    have hmon : (∫ y in C, ‖f y - f x‖ ∂volume) ≤ ∫ y in B, ‖f y - f x‖ ∂volume :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (ae_of_all _ fun _ => norm_nonneg _) hi
    have hinv : (volume.real C)⁻¹ ≤ K * (volume.real B)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hB]
      calc
        (volume.real C)⁻¹ * volume.real B ≤ (volume.real C)⁻¹ * (K * volume.real C) :=
          mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hC.le)
        _ = K := by rw [mul_left_comm, inv_mul_cancel₀ hC.ne', mul_one]
    change (volume.real C)⁻¹ * (∫ y in C, ‖f y - f x‖ ∂volume) ≤
      K * ((volume.real B)⁻¹ * ∫ y in B, ‖f y - f x‖ ∂volume)
    rw [← mul_assoc]
    exact mul_le_mul hinv hmon (integral_nonneg fun _ => norm_nonneg _)
      (hinv.trans' (inv_nonneg.mpr hC.le))

private theorem cube_average_tendsto {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Point → F) (hf : LocallyIntegrable f volume) (x : Point)
    (hosc : Tendsto (dyadicAverage (fun y => ‖f y - f x‖)) (containingDyadicCubes x) (𝓝 0)) :
    Tendsto (dyadicAverage f) (containingDyadicCubes x) (𝓝 (f x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hosc
  filter_upwards [eventually_mem_dyadicBox x] with Q hQ
  let C := dyadicBox Q
  have hfin : volume C ≠ ⊤ := by
    rw [show C = dyadicBox Q from rfl, volume_dyadicBox]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hC : 0 < volume.real C := by
    rw [show C = dyadicBox Q from rfl, realVolume_dyadicBox]
    exact pow_pos Q.2.property d
  have hi : IntegrableOn f C volume :=
    (integrableOn_ball hf x _).mono_set (dyadicBox_ball_comparison Q x hQ).1
  have hsub : dyadicAverage (fun y => f y - f x) Q = dyadicAverage f Q - f x := by
    change (volume.real C)⁻¹ • (∫ y in C, f y - f x ∂volume) =
      (volume.real C)⁻¹ • (∫ y in C, f y ∂volume) - f x
    rw [integral_sub hi (integrableOn_const hfin), setIntegral_const,
      smul_sub, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  rw [dist_eq_norm, ← hsub]
  change ‖(volume.real C)⁻¹ • (∫ y in C, f y - f x ∂volume)‖ ≤
    (volume.real C)⁻¹ * ∫ y in C, ‖f y - f x‖ ∂volume
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hC.le)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hC.le)

private theorem density_tendsto [NeZero d] {F : Type} [NormedAddCommGroup F]
    (f : Point → F) (hf : LocallyIntegrable f volume) (x : Point)
    (hx : IsLebesguePoint f hf x) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun r : ℝ =>
      volume.real ({y | η < ‖f y - f x‖} ∩ ball x r) / volume.real (ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let oscillation (r : ℝ) : ℝ :=
    (volume.real (ball x r))⁻¹ * ∫ y in ball x r, ‖f y - f x‖ ∂volume
  have hosc : Tendsto oscillation (𝓝[>] (0 : ℝ)) (𝓝 0) := hx
  have hupper : Tendsto (fun r => η⁻¹ * oscillation r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hosc.const_mul η⁻¹
  refine squeeze_zero' (.of_forall fun _ => div_nonneg measureReal_nonneg measureReal_nonneg)
    ?_ hupper
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let B := ball x r
  let S := {y | η < ‖f y - f x‖} ∩ B
  let T := {y | η ≤ ‖f y - f x‖} ∩ B
  have hfin : volume B ≠ ⊤ := measure_ball_ne_top
  have hB : 0 < volume.real B := ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' hfin
  have hi : IntegrableOn (fun y => ‖f y - f x‖) B volume :=
    ((integrableOn_ball hf x r).sub (integrableOn_const hfin)).norm
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (volume.restrict B) fun y => norm_nonneg (f y - f x)) hi η
  rw [measureReal_restrict_apply' measurableSet_ball] at hmark
  have hST : volume.real S ≤ volume.real T :=
    measureReal_mono (fun y hy => ⟨le_of_lt (show η < ‖f y - f x‖ from hy.1), hy.2⟩)
      (measure_ne_top_of_subset inter_subset_right hfin)
  have hvol : volume.real S ≤ (∫ y in B, ‖f y - f x‖ ∂volume) / η := by
    apply (le_div_iff₀ hη).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hST hη.le).trans hmark
  calc
    volume.real S / volume.real B ≤
        ((∫ y in B, ‖f y - f x‖ ∂volume) / η) / volume.real B :=
      div_le_div_of_nonneg_right hvol hB.le
    _ = η⁻¹ * oscillation r := by unfold oscillation B; ring

/-- Both cube limits and approximate continuity hold at every Lebesgue point. -/
theorem dyadic_differentiation_at_lebesguePoint [NeZero d] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : Point → F) (hf : LocallyIntegrable f volume)
    (x : Point) (hx : IsLebesguePoint f hf x) : cubeAndDensityLimits f x := by
  have hosc := cube_oscillation_tendsto f hf x hx
  exact ⟨hosc, cube_average_tendsto f hf x hosc, density_tendsto f hf x hx⟩

/-- One conull set works for every shrinking cube family and every threshold. -/
theorem ae_dyadic_differentiation [NeZero d] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : Point → F) (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, IsLebesguePoint f hf x ∧ cubeAndDensityLimits f x := by
  filter_upwards [ae_differentiation_by_balls f hf] with x hx
  exact ⟨hx.1, dyadic_differentiation_at_lebesguePoint f hf x hx.1⟩

theorem dyadic_grid_differentiation_at_lebesguePoint :
    Specs.AN06.Maximal.dyadicGridDifferentiationAtLebesguePointType := by
  intro d _ F _ _ _ f hf x hx G hG
  let through (k : ℤ) (n : ℕ) := dyadicContaining G hG (k - (n : ℤ)) x
  refine ⟨fun k => ?_, fun q hq n => ?_⟩
  · let Q (n : ℕ) := G.cube (through k n)
    have hgeom : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hside (n : ℕ) : ((Q n).2 : ℝ) =
        ((G.baseSide : ℝ) * (2 : ℝ) ^ k) * ((2 : ℝ)⁻¹) ^ n := by
      have hl := (dyadicContaining_spec G hG (k - (n : ℤ)) x).1
      change G.level (through k n) = _ at hl
      rw [show Q n = G.cube (through k n) from rfl, hG.side_eq, hl,
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, mul_assoc, inv_pow]
    have hQ : Tendsto Q atTop (containingDyadicCubes x) := by
      apply tendsto_along_containingDyadicCubes
      · simp only [hside]
        simpa only [mul_zero] using hgeom.const_mul ((G.baseSide : ℝ) * (2 : ℝ) ^ k)
      · exact .of_forall fun n => (dyadicContaining_spec G hG (k - (n : ℤ)) x).2
    have h := dyadic_differentiation_at_lebesguePoint f hf x hx
    exact ⟨h.1.comp hQ, h.2.1.comp hQ⟩
  · obtain ⟨s, ⟨hs, hsx⟩, _⟩ := (dyadicDescendant_partition G hG q n x).mp hq
    have hl := (dyadicAncestor_spec G hG s n).1
    rw [hs] at hl
    have heq : s = through (G.level q) n :=
      dyadicContaining_unique G hG _ x s (by omega) hsx
    change dyadicAncestor G (through (G.level q) n) n = q
    rwa [← heq]

end AN06.Maximal
