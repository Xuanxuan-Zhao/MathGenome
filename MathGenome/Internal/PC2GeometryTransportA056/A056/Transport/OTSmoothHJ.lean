import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTHamiltonJacobi
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTSmoothHJ
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open MeasureTheory Filter Function ContinuousLinearMap
open scoped NNReal RealInnerProductSpace ContDiff Convolution
namespace A056
variable {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}
local instance : (volume : Measure (ℝ × E n)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (E n))

noncomputable section
namespace SmoothHJ

private def Q (f : E n → ℝ) (p : ℝ × E n) := hopfLax p.1 f p.2

private def U (f : E n → ℝ) (φ : ContDiffBump (0 : ℝ × E n)) :=
  Q f ⋆[(lsmul ℝ ℝ).flip, volume] φ.normed volume

/-- Transfer a directional upper bound by testing the weak derivative against
the translated and reflected kernel. -/
private theorem upper (hf : BddBelow (Set.range f)) (hl : LipschitzWith L f)
    (φ : ContDiffBump (0 : ℝ × E n)) (p v : ℝ × E n) (c : ℝ)
    (h : ∀ᵐ y, φ.normed volume (p-y) ≠ 0 → fderiv ℝ (Q f) y v ≤ c) :
    fderiv ℝ (U f φ) p v ≤ c := by
  let k := φ.normed volume
  have hd : ContDiff ℝ ∞ k := φ.contDiff_normed
  have hc : HasCompactSupport k := φ.hasCompactSupport_normed
  have hi : LocallyIntegrable (Q f) := (hopfLax_weak hf hl).1
  have hw := (hopfLax_weak hf hl).2 v
  have he : fderiv ℝ (U f φ) p v = ∫ y, fderiv ℝ (Q f) y v * k (p-y) := by
    unfold U
    rw [(hc.hasFDerivAt_convolution_right _ hi (hd.of_le (by simp)) p).fderiv,
      convolution_precompR_apply _ hi (hc.fderiv ℝ) (hd.continuous_fderiv (by simp))]
    have eq := hw.2 (k ∘ (fun y => p-y)) (hd.comp (contDiff_const.sub contDiff_id))
      (hc.comp_homeomorph (Homeomorph.subLeft p))
    refine Eq.trans ?_ eq.symm
    rw [convolution_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    rw [fderiv_comp (f := fun z => p-z) y (hd.differentiable (by simp) _) (by fun_prop)]
    erw [fderiv_const_sub (𝕜 := ℝ) (f := id) (x := y) p]
    simp [flip_apply, mul_comm, Q]
  rw [he]
  have hi' : Integrable (fun y => fderiv ℝ (Q f) y v * k (p-y)) :=
    hc.convolutionExists_right (lsmul ℝ ℝ) hw.1 hd.continuous p
  have hk : Integrable (fun y => k (p-y)) :=
    (hd.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_homeomorph (Homeomorph.subLeft p))
  calc
    _ ≤ ∫ y, c * k (p-y) := by
      apply integral_mono_ae hi' (hk.const_mul c)
      filter_upwards [h] with y hy
      by_cases hz : k (p-y) = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_right (hy hz) (φ.nonneg_normed _)
    _ = c := by rw [integral_const_mul, integral_sub_left_eq_self, φ.integral_normed, mul_one]

/-- Apply the supporting affine inequalities of the quadratic Hamiltonian
before averaging, so no exceptional set remains after convolution. -/
private theorem action (hf : BddBelow (Set.range f)) (hl : LipschitzWith L f)
    (φ : ContDiffBump (0 : ℝ × E n)) (p : ℝ × E n) (hp : φ.rOut ≤ p.1)
    (v : E n) : fderiv ℝ (U f φ) p (1,v) ≤ ‖v‖ ^ 2 / 2 := by
  apply upper hf hl
  filter_upwards [hopfLax_equation hf hl] with y hy
  intro hz
  change p-y ∈ support (φ.normed volume) at hz
  rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right, Prod.norm_def,
    Prod.fst_sub, Real.norm_eq_abs] at hz
  have pos : 0 < y.1 := by linarith [(abs_lt.mp (max_lt_iff.mp hz).1).2]
  obtain ⟨_, ht, hx, he⟩ := hy pos
  unfold Q
  rw [show ((1,v) : ℝ × E n) = (1,0) + (0,v) by simp, map_add, ht, hx]
  have hn := sq_nonneg ‖gradient (hopfLax y.1 f) y.2 - v‖
  rw [norm_sub_sq_real] at hn
  linarith

private theorem bound (hf : BddBelow (Set.range f)) (hl : LipschitzWith L f)
    (φ : ContDiffBump (0 : ℝ × E n)) (p : ℝ × E n) :
    ‖fderiv ℝ (U f φ) p‖ ≤ (↑(L^2/2 + L : ℝ≥0) : ℝ) := by
  let K := L^2/2 + L
  have hu (v : ℝ × E n) : fderiv ℝ (U f φ) p v ≤ (K : ℝ) * ‖v‖ := by
    apply upper hf hl
    filter_upwards with y _
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (Q f) y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hopfLax_joint hf hl))
        (norm_nonneg v))
  apply opNorm_le_bound _ K.coe_nonneg
  intro v
  rw [Real.norm_eq_abs, abs_le]
  have h := hu (-v)
  rw [map_neg, norm_neg] at h
  exact ⟨neg_le.mp h, hu v⟩

private theorem subsolution (D : (ℝ × E n) →L[ℝ] ℝ)
    (h : ∀ v : E n, D (1,v) ≤ ‖v‖ ^ 2 / 2) :
    ∃ g : E n, (∀ v : E n, D (0,v) = ⟪g, v⟫) ∧
      D (1,0) + ‖g‖ ^ 2 / 2 ≤ 0 := by
  let g := (InnerProductSpace.toDual ℝ (E n)).symm (D.comp (inr ℝ ℝ (E n)))
  have hg (v : E n) : D (0,v) = ⟪g, v⟫ := by
    unfold g
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨g, hg, ?_⟩
  have H := h g
  rw [show ((1,g) : ℝ × E n) = (1,0) + (0,g) by simp, map_add, hg,
    real_inner_self_eq_norm_sq] at H
  linarith

private theorem bounded (hf : BddBelow (Set.range f)) (hb : BddAbove (Set.range f)) :
    ∃ B : ℝ, ∀ p, |Q f p| ≤ B := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨max (-(⨅ z, f z)) b, fun p => ?_⟩
  have h : (⨅ z, f z) ≤ Q f p ∧ Q f p ≤ f p.2 := by
    by_cases hp : 0 < p.1
    · exact hopfLax_bounds hf hp.le _
    · simp only [Q, hopfLax, if_neg hp]
      exact ⟨ciInf_le hf _, le_rfl⟩
  exact abs_le.mpr ⟨by linarith [le_max_left (-(⨅ z, f z)) b],
    h.2.trans ((hb (Set.mem_range_self _)).trans (le_max_right _ _))⟩

end SmoothHJ
open SmoothHJ

theorem hopfLax_smooth :
  ∀ {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}, BddBelow (Set.range f) →
    BddAbove (Set.range f) → LipschitzWith L f →
    ∀ {s t : ℝ}, s < t → ∀ a b : ℝ, s < a → a ≤ b → b < t →
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ F : ℝ × E n → ℝ,
      ContDiff ℝ ∞ F ∧
      (∀ p, |F p| ≤ C ∧ ‖fderiv ℝ F p‖ ≤ C) ∧
      ∀ r ∈ Set.Icc a b, ∀ x : E n,
        |F (r,x) - hopfLax (r-s) f x| ≤ ε ∧
        ∃ g : E n, (∀ v : E n, fderiv ℝ F (r,x) (0,v) = ⟪g, v⟫) ∧
          fderiv ℝ F (r,x) (1,0) + ‖g‖ ^ 2 / 2 ≤ 0 := by
  intro n f L hf hb hl s t _ a b ha _ _
  obtain ⟨B,hB⟩ := bounded hf hb
  let K := L^2/2 + L
  refine ⟨max (1+B) (K : ℝ), ?_⟩
  intro ε hε
  have hQ : LipschitzWith K (Q f) := hopfLax_joint hf hl
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp hQ.uniformContinuous
    (min ε 1) (by positivity)
  let d := min δ (a-s)
  have hd : 0 < d := lt_min hδ (sub_pos.mpr ha)
  let φ : ContDiffBump (0 : ℝ × E n) := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  have hu : ContDiff ℝ ∞ (U f φ) :=
    φ.hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ).flip
      hQ.continuous.locallyIntegrable φ.contDiff_normed
  have approx (p : ℝ × E n) : |U f φ p - Q f p| ≤ min ε 1 := by
    rw [← Real.dist_eq, U, convolution_flip]
    apply ContDiffBump.dist_normed_convolution_le hQ.continuous.aestronglyMeasurable
    intro y hy
    exact (hclose (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left δ (a-s)))).le
  let z : ℝ × E n := (s,0)
  let F := fun p => U f φ (p-z)
  have hF (p : ℝ × E n) : fderiv ℝ F p = fderiv ℝ (U f φ) (p-z) := by
    exact (((hu.differentiable (by simp) (p-z)).hasFDerivAt).comp p
      ((hasFDerivAt_id p).sub_const z)).fderiv
  refine ⟨F, hu.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · intro p
    rw [hF]
    refine ⟨le_trans ?_ (le_max_left _ _), (bound hf hl φ _).trans (le_max_right _ _)⟩
    have h := (approx (p-z)).trans (min_le_right _ _)
    unfold F
    have htri := dist_triangle (U f φ (p-z)) (Q f (p-z)) 0
    simp only [Real.dist_eq, sub_zero] at htri
    exact htri.trans (add_le_add h (hB (p-z)))
  · intro r hr x
    refine ⟨?_, ?_⟩
    · simpa [Q, F, z] using (approx ((r,x)-z)).trans (min_le_left _ _)
    rw [hF]
    apply subsolution
    exact action hf hl φ _ ((min_le_right δ (a-s)).trans (sub_le_sub hr.1 (le_refl s)))

end
end A056
