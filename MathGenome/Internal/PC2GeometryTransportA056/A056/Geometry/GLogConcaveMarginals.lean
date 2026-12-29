import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLogConcaveMarginals
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLogConcaveLine
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOrthogonalSlices
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set Module
open scoped RealInnerProductSpace
noncomputable section
namespace A056.Geometry
namespace LogDensity
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {f g h : X → ℝ} {u : X} {l : ℝ}

private lemma radial (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun x : X => ‖x‖ ^ k * Real.exp (-c * ‖x‖)) := by
  rcases subsingleton_or_nontrivial X with h | h
  · rw [← integrableOn_univ, Set.univ_nonempty.eq_zero]
    exact integrableOn_singleton
  apply (integrable_fun_norm_addHaar volume
    (f := fun t => t ^ k * Real.exp (-c * t))).2
  simpa only [smul_eq_mul, ← mul_assoc, ← pow_add, Real.rpow_one, Real.rpow_natCast] using
    integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := ((finrank ℝ X - 1 + k : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ X - 1 + k)]) zero_lt_one hc

lemma moment (hf : LogDensity f) : Integrable (fun x => f x • x) := by
  obtain ⟨A,c,hA,hc,hb⟩ := hf.decay
  refine ((radial X hc 1).const_mul A).mono'
    (hf.integrable.aestronglyMeasurable.smul aestronglyMeasurable_id) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hf.nonneg _), pow_one]
  exact (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg x)).trans_eq (by ring)

lemma mass_pos (hf : LogDensity f) : 0 < ∫ x, f x := by
  apply (integral_pos_iff_support_of_nonneg hf.nonneg hf.integrable).2
  exact lt_of_lt_of_le (hf.isOpen.measure_pos volume hf.nonempty)
    (measure_mono fun x hx => (show 0 < f x from hx).ne')

private lemma splitMass (hu : ‖u‖ = 1) (hf : Integrable f) :
    Integrable (directionalMarginal f u) ∧ (∫ t, directionalMarginal f u t) = ∫ x, f x := by
  let v : ℝ ∙ u := ⟨u, Submodule.mem_span_singleton_self u⟩
  let e : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u) := LinearIsometryEquiv.ofSurjective
    (LinearIsometry.toSpanSingleton ℝ _ (show ‖v‖ = 1 from hu)) (by
      intro w
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp w.property
      exact ⟨a, Subtype.ext ha⟩)
  have hh := (OrthogonalVolumeSplit.fubini (ℝ ∙ u) _ rfl 0 f hf).2
  simp only [zero_add] at hh
  exact ⟨e.measurePreserving.integrable_comp_of_integrable hh.1,
    (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun y => ∫ w : (ℝ ∙ u)ᗮ, f ((y : X) + w))).trans hh.2.symm⟩

def slice (f : X → ℝ) (u : X) (t : ℝ) (w : (ℝ ∙ u)ᗮ) := f (t • u + (w : X))

private lemma bound (hu : ‖u‖ = 1) {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hb : ∀ x, f x ≤ A * Real.exp (-c * ‖x‖)) (t : ℝ) (w : (ℝ ∙ u)ᗮ) :
    slice f u t w ≤ A * Real.exp (-(c/2) * |t|) * Real.exp (-(c/2) * ‖w‖) := by
  have he : ‖t • u + (w : X)‖ ^ 2 = |t| ^ 2 + ‖w‖ ^ 2 := by
    have ho : ⟪t • u, (w : X)⟫ = 0 := by
      rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, mul_zero]
    simp only [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
      norm_smul, Real.norm_eq_abs, hu, mul_one, Submodule.coe_norm]
  have hle : |t| + ‖w‖ ≤ 2 * ‖t • u + (w : X)‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [sq_nonneg (|t| - ‖w‖), sq_nonneg ‖t • u + (w : X)‖]
  refine (hb _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hle hc.le]

private lemma expInt (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {c : ℝ} (hc : 0 < c) : Integrable (fun x : X => Real.exp (-c * ‖x‖)) := by
  simpa using radial X hc 0

private lemma mix (u : X) (a b l : ℝ) (w z : (ℝ ∙ u)ᗮ) :
    ((1-l)*a+l*b) • u + (((1-l) • w + l • z : (ℝ ∙ u)ᗮ) : X) =
      (1-l) • (a • u + (w : X)) + l • (b • u + (z : X)) := by
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add, add_smul, mul_smul]
  abel

lemma slice_density (hf : LogDensity f) (hu : ‖u‖ = 1) (t : ℝ)
    (ht : ∃ w, 0 < slice f u t w) : LogDensity (slice f u t) := by
  classical
  have hm : Measurable f := by
    have hp := hf.continuousOn.measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) hf.isOpen.measurableSet
    convert hp using 1
    funext x
    simp only [Set.piecewise, mem_setOf_eq]
    split
    · rfl
    · exact le_antisymm (by linarith) (hf.nonneg x)
  have hc : Continuous (fun w : (ℝ ∙ u)ᗮ => t • u + (w : X)) :=
    continuous_const.add continuous_subtype_val
  obtain ⟨A,c,hA,hc',hb⟩ := hf.decay
  refine ⟨?_, fun _ => hf.nonneg _, hf.isOpen.preimage hc, ht,
    hf.continuousOn.comp hc.continuousOn (fun _ h => h), ?_,
    A * Real.exp (-(c/2) * |t|), c/2, by positivity, by positivity, bound hu hA hc' hb t⟩
  · refine ((expInt (↥(ℝ ∙ u)ᗮ) (half_pos hc')).const_mul
      (A * Real.exp (-(c/2) * |t|))).mono' (hm.comp hc.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ slice f u t w from hf.nonneg _)]
    exact bound hu hA hc' hb t w
  · intro w z l hl hl'
    unfold slice
    have he := mix u t t l w z
    rw [show (1-l)*t+l*t = t by ring] at he
    rw [he]
    exact hf.concave _ _ _ hl hl'

lemma marginal_pos (hf : LogDensity f) (hu : ‖u‖ = 1) (t : ℝ) :
    0 < directionalMarginal f u t ↔ ∃ w, 0 < slice f u t w := by
  refine ⟨fun ht => ?_, fun h => (hf.slice_density hu t h).mass_pos⟩
  by_contra! hn
  exact ht.not_ge (integral_nonpos hn)

private def PL (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] : Prop :=
  ∀ (f g h : X → ℝ) (l : ℝ), LogDensity f → LogDensity g → LogDensity h →
    0 < l → l < 1 →
    (∀ x y, f x ^ (1-l) * g y ^ l ≤ h ((1-l) • x + l • y)) →
    (∫ x, f x) ^ (1-l) * (∫ x, g x) ^ l ≤ ∫ x, h x

lemma marginal_nonneg (hf : LogDensity f) (u : X) (t : ℝ) :
    0 ≤ directionalMarginal f u t := integral_nonneg fun _ => hf.nonneg _

private lemma compare (hu : ‖u‖ = 1) (ih : PL (↥(ℝ ∙ u)ᗮ))
    (hf : LogDensity f) (hg : LogDensity g) (hh : LogDensity h)
    (hl : 0 < l) (hl' : l < 1)
    (hfg : ∀ x y, f x ^ (1-l) * g y ^ l ≤ h ((1-l) • x + l • y)) (a b : ℝ) :
    directionalMarginal f u a ^ (1-l) * directionalMarginal g u b ^ l ≤
      directionalMarginal h u ((1-l)*a+l*b) := by
  rcases (hf.marginal_nonneg u a).eq_or_lt with ha | ha
  · rw [← ha, Real.zero_rpow (sub_pos.mpr hl').ne', zero_mul]
    exact hh.marginal_nonneg _ _
  rcases (hg.marginal_nonneg u b).eq_or_lt with hb | hb
  · rw [← hb, Real.zero_rpow hl.ne', mul_zero]
    exact hh.marginal_nonneg _ _
  have fa := (hf.marginal_pos hu a).mp ha
  have gb := (hg.marginal_pos hu b).mp hb
  have H : ∀ w z, slice f u a w ^ (1-l) * slice g u b z ^ l ≤
      slice h u ((1-l)*a+l*b) ((1-l) • w + l • z) := by
    intro w z
    unfold slice
    rw [mix]
    exact hfg _ _
  apply ih _ _ _ l (hf.slice_density hu a fa) (hg.slice_density hu b gb)
    (hh.slice_density hu _ ?_) hl hl' H
  obtain ⟨w,hw⟩ := fa
  obtain ⟨z,hz⟩ := gb
  exact ⟨_, lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hw _) (Real.rpow_pos_of_pos hz _)) (H w z)⟩

private lemma line (hu : ‖u‖ = 1) (ih : PL (↥(ℝ ∙ u)ᗮ)) (hf : LogDensity f) :
    LineDensity (directionalMarginal f u) := by
  let m := directionalMarginal f u
  have hm := splitMass hu hf.integrable
  have hop : IsOpen {t | 0 < m t} := by
    have he : {t | 0 < m t} = ⋃ w : (ℝ ∙ u)ᗮ, {t : ℝ | 0 < f (t • u + (w : X))} := by
      ext t
      simp only [mem_setOf_eq, mem_iUnion]
      exact hf.marginal_pos hu t
    rw [he]
    exact isOpen_iUnion fun w =>
      hf.isOpen.preimage ((continuous_id.smul continuous_const).add continuous_const)
  have hn : {t | 0 < m t}.Nonempty := by
    by_contra hn
    have hz : ∀ t, m t ≤ 0 := fun t => le_of_not_gt fun ht => hn ⟨t, ht⟩
    exact hf.mass_pos.not_ge (hm.2 ▸ (show (∫ t, directionalMarginal f u t) ≤ 0 from integral_nonpos hz))
  have hlc : ∀ x y t : ℝ, 0 < t → t < 1 →
      m x ^ (1-t) * m y ^ t ≤ m ((1-t)*x+t*y) :=
    fun x y t ht ht' => compare hu ih hf hf hf ht ht' (fun a b => hf.concave a b t ht ht') x y
  have hc : Convex ℝ {t | 0 < m t} := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb hab
    rw [show a = 1-b by linarith]
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _))
      (hlc x y b hb (by linarith))
  have logc : ConcaveOn ℝ {t | 0 < m t} (fun t => Real.log (m t)) := by
    refine concaveOn_iff_forall_pos.mpr ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _))
      (hlc x y b hb (by linarith))
    rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hy _).ne',
      Real.log_rpow hx, Real.log_rpow hy] at h
    rw [show a = 1-b by linarith]
    exact h
  refine ⟨hm.1, hf.marginal_nonneg u, hop, hc.ordConnected, hn,
    (Real.continuous_exp.comp_continuousOn (logc.continuousOn hop)).congr (fun x hx => (Real.exp_log hx).symm), hlc, ?_⟩
  obtain ⟨A,c,hA,hc',hb⟩ := hf.decay
  let p := fun w : (ℝ ∙ u)ᗮ => Real.exp (-(c/2) * ‖w‖)
  have hp : Integrable p := expInt _ (half_pos hc')
  have hp0 : 0 ≤ ∫ w, p w := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨A * (∫ w, p w) + 1, c/2, by positivity, by positivity, fun t => ?_⟩
  rcases (hf.marginal_nonneg u t).eq_or_lt with ht | ht
  · rw [← ht]; positivity
  have hs := hf.slice_density hu t ((hf.marginal_pos hu t).mp ht)
  refine (integral_mono hs.integrable (hp.const_mul (A * Real.exp (-(c/2) * |t|)))
    (bound hu hA hc' hb t)).trans ?_
  rw [integral_const_mul]
  nlinarith [Real.exp_pos (-(c/2) * |t|)]

private lemma projected (hu : ‖u‖ = 1) (hf : LogDensity f) :
    Integrable (fun t => t * directionalMarginal f u t) ∧
    ⟪u, densityMean f⟫ = (∫ t, t * directionalMarginal f u t) / (∫ x, f x) := by
  let L := innerSL ℝ u
  have hm := splitMass hu (L.integrable_comp hf.moment)
  have he : directionalMarginal (fun x => L (f x • x)) u =
      fun t => t * directionalMarginal f u t := by
    funext t
    unfold directionalMarginal
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    simp only [L, innerSL_apply_apply, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, hu, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property]
    ring
  rw [he, L.integral_comp_comm hf.moment] at hm
  refine ⟨hm.1, ?_⟩
  rw [hm.2, densityMean, real_inner_smul_right, div_eq_inv_mul]
  rfl

private lemma along (hu : ‖u‖ = 1) (ih : PL (↥(ℝ ∙ u)ᗮ))
    (hf : LogDensity f) (hg : LogDensity g) (hh : LogDensity h)
    (hl : 0 < l) (hl' : l < 1)
    (hfg : ∀ x y, f x ^ (1-l) * g y ^ l ≤ h ((1-l) • x + l • y)) :
    let F := ∫ x, f x
    let G := ∫ x, g x
    let H := ∫ x, h x
    F ^ (1-l) * G ^ l ≤ H ∧ (H = F ^ (1-l) * G ^ l →
      ∃ m : ℝ, ∀ t, directionalMarginal g u (t+m) / G = directionalMarginal f u t / F) := by
  have hr := logConcaveLine _ _ _ l (line hu ih hf) (line hu ih hg) (line hu ih hh)
    hl hl' (compare hu ih hf hg hh hl hl' hfg)
  simp only [(splitMass hu hf.integrable).2, (splitMass hu hg.integrable).2,
    (splitMass hu hh.integrable).2] at hr
  exact hr

private lemma point [Subsingleton X] : PL X := by
  intro f g h l hf hg hh hl hl' hfg
  let v := (volume : Measure X).real {0}
  have hv : 0 ≤ v := measureReal_nonneg
  have hi (p : X → ℝ) : (∫ x, p x) = v * p 0 := by
    rw [← setIntegral_univ, Set.univ_nonempty.eq_zero, integral_singleton]
    rfl
  have he := hfg 0 0
  simp only [smul_zero, add_zero] at he
  rw [hi, hi, hi, Real.mul_rpow hv (hf.nonneg _), Real.mul_rpow hv (hg.nonneg _),
    mul_mul_mul_comm, ← Real.rpow_add_of_nonneg hv (sub_pos.mpr hl').le hl.le,
    sub_add_cancel, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left he hv

private lemma lower (hu : ‖u‖ = 1) :
    finrank ℝ (↥(ℝ ∙ u)ᗮ) < finrank ℝ X := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (show u ≠ 0 by intro e; simp [e] at hu)] at h
  omega

private lemma allDim (n : ℕ) : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V], finrank ℝ V = n → PL V := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ _ _ hn
    rcases subsingleton_or_nontrivial V with hs | hs
    · exact point
    obtain ⟨u,hu⟩ := exists_norm_eq V zero_le_one
    intro f g h l hf hg hh hl hl' hfg
    exact (along hu (ih _ ((lower hu).trans_eq hn) rfl) hf hg hh hl hl' hfg).1

private lemma shift (hu : ‖u‖ = 1) (hf : LogDensity f) (hg : LogDensity g)
    (m : ℝ) (hm : ∀ t, directionalMarginal g u (t+m) / (∫ x, g x) =
      directionalMarginal f u t / (∫ x, f x)) :
    ⟪u, densityMean g - densityMean f⟫ = m := by
  obtain ⟨fi,fe⟩ := projected hu hf
  obtain ⟨_,ge⟩ := projected hu hg
  rw [inner_sub_right, ge, fe, ← integral_div, ← integral_add_right_eq_self
    (fun t => t * directionalMarginal g u t / (∫ x, g x)) m]
  have he (t : ℝ) : (t+m) * directionalMarginal g u (t+m) / (∫ x, g x) =
      t * directionalMarginal f u t / (∫ x, f x) +
      m * directionalMarginal f u t / (∫ x, f x) := by
    rw [mul_div_assoc, hm]
    ring
  simp_rw [he]
  have hi := splitMass hu hf.integrable
  rw [integral_add (fi.div_const _) ((hi.1.const_mul m).div_const _),
    integral_div, integral_div, integral_const_mul, hi.2, add_sub_cancel_left,
    mul_div_cancel_right₀ _ hf.mass_pos.ne']

end LogDensity
open LogDensity in
theorem logConcaveMarginals : LogConcaveMarginalsSpec := by
  intro V _ _ _ _ _ f g h l hf hg hh hl hl' hfg F G H
  refine ⟨allDim _ rfl f g h l hf hg hh hl hl' hfg,
    fun he => ⟨hf.moment, hg.moment, ?_⟩⟩
  intro u hu t
  obtain ⟨m,hm⟩ := (along hu (allDim _ rfl) hf hg hh hl hl' hfg).2 he
  rw [shift hu hf hg m hm]
  exact hm t

end A056.Geometry
