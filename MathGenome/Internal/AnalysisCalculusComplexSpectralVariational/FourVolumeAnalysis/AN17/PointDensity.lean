import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LayerEstimate
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CubeDensity
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CubeCompact
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_AFFINE_COMPARISON
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PointDensity
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Set
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17
open CubeDensity
namespace PointDensity
variable {n m : ℕ}

private lemma limits {F K B a b p : ℝ} {U V E : ℝ → ℝ}
    (hu : Tendsto U (𝓝[>] 0) (𝓝 a)) (hv : Tendsto V (𝓝[>] 0) (𝓝 b))
    (he : Tendsto E (𝓝[>] 0) (𝓝 0))
    (h : ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ N : ℕ, 1 ≤ N →
      ∃ᶠ r in 𝓝[>] (0 : ℝ),
        F ≤ U r + K * (δ * B + V r / N + ((N : ℝ) / δ) ^ p * E r)) :
    F ≤ a := by
  have hδ : Tendsto (fun δ : ℝ => a + K * (δ * B)) (𝓝[>] 0) (𝓝 a) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((ht.mul_const B).const_mul K).const_add a
  apply ge_of_tendsto hδ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with δ hd hd'
  have hN : Tendsto (fun N : ℕ => a + K * (δ * B + b / N)) atTop (𝓝 (a + K * (δ * B))) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat b).const_add (δ * B)).const_mul K).const_add a
  apply ge_of_tendsto hN
  filter_upwards [eventually_ge_atTop 1] with N hn
  have hr := hu.add ((((hv.div_const (N : ℝ)).const_add (δ * B)).add
    (he.const_mul (((N : ℝ) / δ) ^ p))).const_mul K)
  rw [mul_zero, add_zero] at hr
  exact ge_of_tendsto_of_frequently hr (h δ hd hd' N hn)

private lemma ratio {μ : Measure (Domain n)} {x : Domain n} (h : densityAt μ x) :
    Tendsto (fun r => μ.real (cube x r) / volume.real (cube x r)) (𝓝[>] 0)
      (𝓝 (μ.rnDeriv volume x).toReal) := by
  simpa only [Function.comp_def, ENNReal.toReal_div, Measure.real] using
    (ENNReal.tendsto_toReal h.1.ne).comp h.2.1

private lemma admissible {Ω : Opens (Domain n)} {x : Domain n} (hx : x ∈ Ω)
    {S : Set ℝ} (hs : S.Countable) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ cube x r ⊆ Ω ∧ r ∉ S := by
  have ho := Ω.isOpen.preimage (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp ho x.ofLp hx
  apply (nhdsGT_basis _).frequently_iff.mpr
  intro t ht
  obtain ⟨r,hr,hr',hlt⟩ := (hs.dense_compl ℝ).exists_between (lt_min ht hδ)
  refine ⟨r, ⟨hr', hlt.trans_le (min_le_left _ _)⟩, hr', ?_, hr⟩
  exact fun y hy => hsub (Metric.ball_subset_ball
    (by have := hlt.trans_le (min_le_right _ _); linarith : r/2 ≤ δ) hy)

private lemma inside (x : Domain n) {r : ℝ} (hr : 0 < r) :
    Metric.ball x (r/2) ⊆ cube x r := by
  intro y hy
  unfold cube
  rw [ball_pi _ (half_pos hr)]
  intro i _
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  exact (PiLp.norm_apply_le (y-x) i).trans_lt hy

private def matrixMap (A : Gradient m n) : Domain n →L[ℝ] State m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j, A (i,j) • PiLp.proj 2 (fun _ : Fin n => ℝ) j)

private lemma matrix_apply (A : Gradient m n) (z : Domain n) :
    matrixMap A z = AffineComparison.linearPart A z := by
  apply PiLp.ext
  intro i
  change (∑ j, A (i,j) • PiLp.proj 2 (fun _ : Fin n => ℝ) j) z = _
  simp [AffineComparison.linearPart]

open private power from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_AFFINE_COMPARISON

private lemma error_limit {μ : Measure (Domain n)} (p : Exponent)
    {w : ℕ → Domain n → State m} {v L : Domain n → State m}
    (hw : ∀ j, MemLp (w j) p.ennreal μ) (hv : MemLp v p.ennreal μ)
    (hl : MemLp L p.ennreal μ)
    (h : Tendsto (fun j => eLpNorm (fun y => w j y - v y) p.ennreal μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y, ‖w j y - L y‖ ^ p.real ∂μ) atTop
      (𝓝 (∫ y, ‖v y - L y‖ ^ p.real ∂μ)) := by
  have h' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => w j - L)
    (fun j => (hw j).sub hl) (v - L) (hv.sub hl)).mpr (by
      simp only [sub_sub_sub_cancel_right]
      exact h)
  have t := h'.norm.rpow_const (Or.inr p.pos.le)
  simp only [Lp.norm_toLp] at t
  rw [power p (hv.sub hl).aestronglyMeasurable] at t
  refine t.congr' (Eventually.of_forall fun j => ?_)
  exact power p ((hw j).sub hl).aestronglyMeasurable

private lemma rescale {s : Set (Domain n)} {g : Domain n → ℝ}
    {δ r : ℝ} (hd : 0 < δ) (hr : 0 < r) (N : ℕ) (p : ℝ) :
    ((N : ℝ) / δ) ^ p * ((⨍ y in s, g y) / r ^ p) =
      ((N : ℝ) / (δ * r)) ^ p * ((∫ y in s, g y) / volume.real s) := by
  rw [setAverage_eq, smul_eq_mul, ← div_div, Real.div_rpow
    (by positivity : 0 ≤ (N:ℝ) / δ) hr.le]
  ring

end PointDensity
open PointDensity
open private cube_eq compact_cover from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_AFFINE_COMPARISON

set_option maxHeartbeats 1000000 in
theorem pointDensity : Specs.pointDensity := by
  intro m n _ _ Ω p hp f hf hq C hg u v hu μ ν _ _ hm
  obtain ⟨K, -, layer⟩ := layer_estimate (m := m) (n := n) p hp C
  obtain ⟨hd, -, hc⟩ := pairDensity μ ν
  filter_upwards [AffineComparison.comparison Ω p v, ae_restrict_of_ae hd,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hdens hxΩ
  obtain ⟨b, hb⟩ := hx
  let A := gradient Ω m p v x
  apply limits (K := K) (B := 1 + ‖A‖ ^ p.real) (p := p.real)
    (ratio hdens.1) (ratio hdens.2) hb
  intro δ hδ hδ' N hN
  refine (admissible hxΩ (hc x)).mono ?_
  rintro r ⟨hr, hs, hgood⟩
  obtain ⟨hμ, hν⟩ := hm x r hr hs
    (by by_contra h; exact hgood (.inl h))
    (by by_contra h; exact hgood (.inr (.inl h)))
  let a : Domain n := WithLp.toLp 2 (fun i => x i - r/2)
  let D := CubePoincare.cube a r
  have e : (D : Set (Domain n)) = cube x r := cube_eq x hr
  have hD : D ≤ Ω := show (D : Set (Domain n)) ⊆ Ω from e ▸ hs
  obtain ⟨S,hS,hsub⟩ := compact_cover x r
  have hsub' : (D : Set (Domain n)) ⊆ S := by rw [e]; exact hsub
  have hbd := hS.isBounded.subset hsub'
  have hcv : Convex ℝ (D : Set (Domain n)) := by
    rw [e]
    exact (convex_ball x.ofLp (r/2)).linear_preimage
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toLinearEquiv.toLinearMap
  have hi : Metric.ball x (r/2) ⊆ (D : Set (Domain n)) := by rw [e]; exact inside x hr
  let T := matrixMap A
  let L := fun y => AffineComparison.linearPart A (y - x) + b r
  have hL (y) : T y + (b r - T x) = L y := by
    unfold L
    rw [← matrix_apply, map_sub]
    unfold T
    abel
  have hT (i j) : T (P102.U4.coordinateVector n j) i = A (i,j) := by
    simp [T, matrix_apply, AffineComparison.linearPart, P102.U4.coordinateVector]
  let ρ := domainMeasure D
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  have hρ : ρ ≤ domainMeasure Ω := Measure.restrict_mono hD le_rfl
  have hl : MemLp L p.ennreal ρ := by
    have hcont : Continuous L := by unfold L AffineComparison.linearPart; fun_prop
    obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable M
      ((ae_restrict_mem D.isOpen.measurableSet).mono fun y hy => hM y (hsub' hy))
  have hv (w : W1p Ω m p) : MemLp (value Ω m p w) p.ennreal ρ :=
    (Lp.memLp _).mono_measure hρ
  have he := error_limit p (fun j => hv (u j)) (hv v) hl (cubeCompact p u v hu a r hr hD)
  obtain ⟨R, hvR, hgR, -⟩ := SobolevRestriction.exists_restriction (m := m)
    (Ω := Ω) (V := D) hD p
  let V := volume.real (D : Set (Domain n))
  rw [← e] at hμ hν
  have ht := (hμ.div_const V).add (((((hν.div_const V).div_const (N : ℝ)).const_add
    (δ * (1 + ‖A‖ ^ p.real))).add ((he.div_const V).const_mul
      (((N : ℝ) / (δ * r)) ^ p.real))).const_mul K)
  change f A ≤ μ.real (cube x r) / volume.real (cube x r) +
    K * (δ * (1 + ‖A‖ ^ p.real) + ν.real (cube x r) / volume.real (cube x r) / N +
      ((N : ℝ) / δ) ^ p.real * ((⨍ y in cube x r, ‖value Ω m p v y - L y‖ ^ p.real) /
        r ^ p.real))
  rw [← e, rescale hδ hr]
  apply ge_of_tendsto' ht
  intro j
  have hj := layer f hf hq hg D x r hr hbd hcv hi (R (u j)) A T (b r - T x)
    hT δ hδ hδ' N hN
  have eq1 : (∫ y, f (gradient D m p (R (u j)) y) ∂ρ) =
      ∫ y, f (gradient Ω m p (u j) y) ∂ρ := by
    apply integral_congr_ae
    filter_upwards [hgR (u j)] with y hy
    rw [hy]
  have eq2 : (∫ y, (1 + ‖gradient D m p (R (u j)) y‖ ^ p.real) ∂ρ) =
      ∫ y, (1 + ‖gradient Ω m p (u j) y‖ ^ p.real) ∂ρ := by
    apply integral_congr_ae
    filter_upwards [hgR (u j)] with y hy
    rw [hy]
  have eq3 : (∫ y, ‖value D m p (R (u j)) y - (T y + (b r - T x))‖ ^ p.real ∂ρ) =
      ∫ y, ‖value Ω m p (u j) y - L y‖ ^ p.real ∂ρ := by
    apply integral_congr_ae
    filter_upwards [hvR (u j)] with y hy
    rw [hy, hL]
  dsimp only at hj
  rw [eq1, eq2, eq3] at hj
  exact hj

end FourVolumeAnalysis.AN17
