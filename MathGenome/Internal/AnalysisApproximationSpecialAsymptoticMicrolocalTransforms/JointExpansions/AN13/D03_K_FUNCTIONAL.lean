import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D03_K_FUNCTIONAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.KSampling
import Mathlib.Analysis.MeanInequalitiesPow

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace JointExpansions.AN13

theorem realMethod_comparisons.{u,v,w} : KFunctionalSpec.comparisons.{u,v,w} :=
  ⟨kFunctional_properties, realMethod_sampling, realMethod_allScales⟩

variable {𝕜 : Type*} [RCLike 𝕜]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (i : InterpolationInclusion 𝕜 Y X) (f : X)

private lemma costBound {a M t : ℝ} (hM : 0 ≤ M)
    (h : ∀ y, a ≤ M * (‖f - i.val y‖ + t * ‖y‖)) :
    a ≤ M * kFunctional i f t := by
  unfold kFunctional RealMethodSpec.kFunctional
  rw [Real.mul_iInf_of_nonneg hM]
  exact le_ciInf h

theorem kFunctional_laws.{u,v,w} : KFunctionalSpec.laws.{u,v,w} := by
  intro 𝕜 _ Y _ _ X _ _ i t ht
  constructor
  · intro f g
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro y
    rw [sub_le_iff_le_add, add_comm _ (RealMethodSpec.kFunctional i g t), ← sub_le_iff_le_add]
    apply le_ciInf
    intro z
    rw [sub_le_iff_le_add, add_comm (‖g - i.val z‖ + t * ‖z‖)]
    apply (kFunctional_le_cost i (f + g) ht.le (y + z)).trans
    rw [map_add, show f + g - (i.val y + i.val z) =
      (f - i.val y) + (g - i.val z) by abel]
    linarith [norm_add_le (f - i.val y) (g - i.val z),
      mul_le_mul_of_nonneg_left (norm_add_le y z) ht.le]
  · have bound (c : 𝕜) (f : X) : kFunctional i (c • f) t ≤ ‖c‖ * kFunctional i f t := by
      apply costBound i f (norm_nonneg _)
      intro y
      apply (kFunctional_le_cost i _ ht.le (c • y)).trans
      rw [map_smul, ← smul_sub, norm_smul, norm_smul]
      exact le_of_eq (by ring)
    intro c f
    refine le_antisymm (bound c f) ?_
    by_cases hc : c = 0
    · rw [hc, norm_zero, zero_mul]
      exact kFunctional_nonneg i _ ht.le
    have h := bound c⁻¹ (c • f)
    rw [inv_smul_smul₀ hc, norm_inv, inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.mpr hc),
      mul_comm] at h
    exact h

private lemma scaleMono (q : ScaleExponent) {a b : ℝ → ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → a t ≤ b t) :
    scaleIntegral q (Ioc 0 1) a ≤ scaleIntegral q (Ioc 0 1) b := by
  unfold scaleIntegral ScaleDataSpec.scaleIntegral
  split
  · exact iSup₂_mono fun t ht => h t ht.2
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    exact setLIntegral_mono' (measurableSet_Ioc.inter measurableSet_Ioi) fun t ht =>
      ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (h t ht.2) ENNReal.toReal_nonneg) _

private lemma scaleMul (q : ScaleExponent) (a : ℝ → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    scaleIntegral q (Ioc 0 1) (fun t => c * a t) = c * scaleIntegral q (Ioc 0 1) a := by
  unfold scaleIntegral ScaleDataSpec.scaleIntegral
  split
  · simp only [ENNReal.mul_iSup]
  next h =>
    have hp := ENNReal.toReal_pos q.property.ne' h
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_div_assoc,
      lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp.le hc).ne,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hp).le, ENNReal.rpow_rpow_inv hp.ne']

private def weight (θ : InterpolationTheta) (t : ℝ) :=
  ENNReal.ofReal (t ^ (-θ.val) * kFunctional i f t)

private lemma weightMeas (θ : InterpolationTheta) (p : ℝ) :
    AEMeasurable (fun t : ℝ => weight i f θ t ^ p / ENNReal.ofReal t)
      (volume.restrict (Ioc 0 1 ∩ Ioi 0)) := by
  have m : Monotone (fun t : ℝ => kFunctional i f (max 0 t)) := by
    intro s t h
    exact le_ciInf fun y => (kFunctional_le_cost i f (le_max_left 0 s) y).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (max_le_max le_rfl h) (norm_nonneg y)))
  have hm := m.measurable
  have mm : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-θ.val) *
      kFunctional i f (max 0 t)) ^ p / ENNReal.ofReal t) := by fun_prop
  apply mm.aemeasurable.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.inter measurableSet_Ioi)] with t ht
  simp only [weight, max_eq_right (le_of_lt (show 0 < t from ht.2))]

private lemma termAdd (θ : InterpolationTheta) (q : ScaleExponent) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f g : X, realMethodTerm i θ q (f + g) ≤
      C * (realMethodTerm i θ q f + realMethodTerm i θ q g) := by
  have add (f g : X) (t : ℝ) (ht : 0 < t) :
      weight i (f + g) θ t ≤ weight i f θ t + weight i g θ t := by
    unfold weight
    apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((kFunctional_laws i t ht).1 f g) (Real.rpow_nonneg ht.le (-θ.val)))).trans
    rw [mul_add]
    exact ENNReal.ofReal_add_le
  let S := Ioc (0 : ℝ) 1 ∩ Ioi 0
  by_cases hq : q.val = ∞
  · refine ⟨1, ENNReal.one_lt_top, fun f g => ?_⟩
    simp only [realMethodTerm, RealMethodSpec.realMethodTerm, ScaleDataSpec.scaleIntegral,
      hq, ite_true, one_mul]
    exact iSup₂_le fun t ht => (add f g t ht.2).trans
      (add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl))
  let p := q.val.toReal
  have hp : 0 < p := ENNReal.toReal_pos q.property.ne' hq
  have hi := (inv_pos.mpr hp).le
  let D (r : ℝ) := ENNReal.LpAddConst (ENNReal.ofReal r)⁻¹
  have df (r : ℝ) : D r < ∞ := ENNReal.LpAddConst_lt_top _
  refine ⟨D p ^ p⁻¹ * D p⁻¹, ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hi (df p).ne) (df _), fun f g => ?_⟩
  let A (x : X) (t : ℝ) := weight i x θ t ^ p / ENNReal.ofReal t
  let B (x : X) := ∫⁻ t in S, A x t
  have bound : B (f + g) ≤ D p * (B f + B g) := by
    unfold B
    rw [← lintegral_add_left' (show AEMeasurable (A f) (volume.restrict S)
      from weightMeas i f θ p), ← lintegral_const_mul' _ _ (df p).ne]
    apply setLIntegral_mono' (measurableSet_Ioc.inter measurableSet_Ioi)
    intro t ht
    unfold A
    rw [← ENNReal.add_div, ← mul_div_assoc]
    exact ENNReal.div_le_div_right ((ENNReal.rpow_le_rpow (add f g t ht.2) hp.le).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ hp.le)) _
  simp only [realMethodTerm, RealMethodSpec.realMethodTerm, ScaleDataSpec.scaleIntegral,
    hq, if_false]
  apply (ENNReal.rpow_le_rpow bound hi).trans
  rw [ENNReal.mul_rpow_of_nonneg _ _ hi, mul_assoc]
  exact mul_le_mul_right (ENNReal.rpow_add_le_mul_rpow_add_rpow' (B f) (B g) hi) _

private lemma normSmul (θ : InterpolationTheta) (q : ScaleExponent) (c : 𝕜) :
    realMethodNorm i θ q (c • f) = ENNReal.ofReal ‖c‖ * realMethodNorm i θ q f := by
  have e (t : ℝ) (ht : 0 < t) :
      weight i (c • f) θ t = ENNReal.ofReal ‖c‖ * weight i f θ t := by
    unfold weight kFunctional
    rw [(kFunctional_laws i t ht).2, mul_left_comm, ENNReal.ofReal_mul (norm_nonneg _)]
  change ENNReal.ofReal ‖c • f‖ + scaleIntegral q (Ioc 0 1) (weight i (c • f) θ) =
    ENNReal.ofReal ‖c‖ * (ENNReal.ofReal ‖f‖ + scaleIntegral q (Ioc 0 1) (weight i f θ))
  rw [norm_smul, ENNReal.ofReal_mul (norm_nonneg _), mul_add,
    ← scaleMul q _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact le_antisymm (scaleMono q fun t ht => (e t ht).le)
    (scaleMono q fun t ht => (e t ht).ge)

theorem realMethod_quasi.{u,v,w} : KFunctionalSpec.quasi.{u,v,w} := by
  intro 𝕜 _ Y _ _ X _ _ i θ q
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using normSmul i (0 : X) θ q (0 : 𝕜)
  · intro f _ hf
    have h : ENNReal.ofReal ‖f‖ ≤ 0 := le_self_add.trans hf.le
    simpa using h
  · intro c f hf
    refine ⟨?_, normSmul i f θ q c⟩
    change realMethodNorm i θ q (c • f) < ∞
    rw [normSmul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
  obtain ⟨C,hC,h⟩ := termAdd i θ q
  have cf := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hC⟩
  refine ⟨(1 + C).toNNReal, ENNReal.toNNReal_pos (by simp) cf.ne, ?_⟩
  intro f hf g hg
  rw [ENNReal.coe_toNNReal cf.ne]
  suffices b : realMethodNorm i θ q (f + g) ≤
      (1 + C) * (realMethodNorm i θ q f + realMethodNorm i θ q g) from
    ⟨b.trans_lt (ENNReal.mul_lt_top cf (ENNReal.add_lt_top.mpr ⟨hf,hg⟩)), b⟩
  unfold realMethodNorm RealMethodSpec.realMethodNorm
  rw [add_add_add_comm, mul_add]
  refine add_le_add ?_ ((h f g).trans (mul_le_mul_left le_add_self _))
  exact ((ENNReal.ofReal_le_ofReal (norm_add_le f g)).trans ENNReal.ofReal_add_le).trans
    (by rw [add_mul, one_mul]; exact le_self_add)

theorem realMethod_operator.{u,v,w,a,b} : KFunctionalSpec.operator.{u,v,w,a,b} := by
  intro 𝕜 _ Y _ _ X _ _ Y' _ _ X' _ _ i j T U compat θ q f
  let M := max ‖T‖ ‖U‖
  have hM : 0 ≤ M := (norm_nonneg T).trans (le_max_left _ _)
  have hx (x : X) : ‖T x‖ ≤ M * ‖x‖ :=
    (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hy (y : Y) : ‖U y‖ ≤ M * ‖y‖ :=
    (U.le_opNorm y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hk (t : ℝ) (ht : 0 < t) : kFunctional j (T f) t ≤ M * kFunctional i f t := by
    apply costBound i f hM
    intro y
    apply (kFunctional_le_cost j _ ht.le (U y)).trans
    rw [← compat, ← map_sub, mul_add, mul_left_comm M t]
    exact add_le_add (hx _) (mul_le_mul_of_nonneg_left (hy _) ht.le)
  have hn : realMethodNorm j θ q (T f) ≤ ENNReal.ofReal M * realMethodNorm i θ q f := by
    change ENNReal.ofReal ‖T f‖ + scaleIntegral q (Ioc 0 1) (weight j (T f) θ) ≤
      ENNReal.ofReal M * (ENNReal.ofReal ‖f‖ + scaleIntegral q (Ioc 0 1) (weight i f θ))
    rw [mul_add, ← ENNReal.ofReal_mul hM, ← scaleMul q _ _ ENNReal.ofReal_ne_top]
    refine add_le_add (ENNReal.ofReal_le_ofReal (hx f)) (scaleMono q ?_)
    intro t ht
    unfold weight
    rw [← ENNReal.ofReal_mul hM, mul_left_comm M]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hk t ht)
      (Real.rpow_nonneg ht.le _))
  exact ⟨hk, hn, fun hf => hn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)⟩

end JointExpansions.AN13
