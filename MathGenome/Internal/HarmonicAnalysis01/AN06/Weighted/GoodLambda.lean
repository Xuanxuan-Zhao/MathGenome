import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.GoodLambdaDistribution
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.GoodLambda
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AN06.Weighted

open AN06.Geometry
open Specs.AN06.Geometry (Point)

noncomputable section

private def tailMass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0∞) (t : ℝ≥0∞) : ℝ≥0∞ :=
  μ {x | t < f x}

private def truncatedTailIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0∞) (u L : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 L, ENNReal.ofReal (t ^ (u - 1)) * tailMass μ f (ENNReal.ofReal t)

private def truncatedMoment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0∞) (u L : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, min (f x) (ENNReal.ofReal L) ^ u ∂μ

private theorem measurable_tailMass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0∞) : Measurable (tailMass μ f) :=
  Antitone.measurable fun _ _ h => measure_mono (fun _ hx => h.trans_lt hx)

/-- Apply real-valued layer cake to the clipped function, even when the original
function can take the value infinity. -/
private theorem truncatedMoment_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ≥0∞} (hf : Measurable f) {u L : ℝ} (hu : 0 < u) :
    truncatedMoment μ f u L = ENNReal.ofReal u * truncatedTailIntegral μ f u L := by
  let F (x : X) := (min (f x) (ENNReal.ofReal L)).toReal
  have hF (x : X) : ENNReal.ofReal (F x) = min (f x) (ENNReal.ofReal L) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
  have hFm : Measurable F := (hf.min measurable_const).ennreal_toReal
  have hpow : -1 < u - 1 := by linarith
  have hprimitive (s : ℝ) :
      (∫ t in (0 : ℝ)..s, u * t ^ (u - 1)) = s ^ u := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hpow),
      sub_add_cancel, Real.zero_rpow hu.ne', sub_zero, mul_div_cancel₀ _ hu.ne']
  have htail (t : ℝ) (ht : 0 < t) :
      tailMass μ (fun x => ENNReal.ofReal (F x)) (ENNReal.ofReal t) =
        (Iio L).indicator (fun s => tailMass μ f (ENNReal.ofReal s)) t := by
    by_cases htL : t < L
    · rw [indicator_of_mem (show t ∈ Iio L from htL)]
      unfold tailMass
      congr 1
      ext x
      change ENNReal.ofReal t < ENNReal.ofReal (F x) ↔ ENNReal.ofReal t < f x
      rw [hF x, lt_min_iff]
      exact and_iff_left ((ENNReal.ofReal_lt_ofReal_iff (ht.trans htL)).mpr htL)
    · rw [indicator_of_notMem (show t ∉ Iio L from htL)]
      have hset : {x | ENNReal.ofReal t < ENNReal.ofReal (F x)} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        change ENNReal.ofReal t < ENNReal.ofReal (F x) at hx
        rw [hF x] at hx
        exact (not_lt_of_ge <| (min_le_right (f x) _).trans <|
          ENNReal.ofReal_le_ofReal (le_of_not_gt htL)) hx
      simp [tailMass, hset]
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (f := F) (g := fun t => u * t ^ (u - 1))
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hFm.aemeasurable
    (fun _ _ => (intervalIntegral.intervalIntegrable_rpow' hpow).const_mul u)
    ((ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun t ht =>
      mul_nonneg hu.le (Real.rpow_nonneg ht.le _))
  have hpowF (x : X) : ENNReal.ofReal (F x ^ u) = min (f x) (ENNReal.ofReal L) ^ u := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ F x from ENNReal.toReal_nonneg) hu.le, hF]
  simp only [hprimitive, hpowF] at hlayer
  calc
    truncatedMoment μ f u L =
        ∫⁻ t in Ioi (0 : ℝ), tailMass μ (fun x => ENNReal.ofReal (F x)) (ENNReal.ofReal t) *
          ENNReal.ofReal (u * t ^ (u - 1)) := by
      refine hlayer.trans (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
      have h : {x | t < F x} = {x | ENNReal.ofReal t < ENNReal.ofReal (F x)} := by
        ext x
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mem_Ioi.mp ht).le).symm
      simp only [tailMass, h]
    _ = ∫⁻ t in Ioi (0 : ℝ), (Iio L).indicator
          (fun s => ENNReal.ofReal u * (ENNReal.ofReal (s ^ (u - 1)) *
            tailMass μ f (ENNReal.ofReal s))) t := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [htail t ht, ENNReal.ofReal_mul hu.le]
      by_cases h : t ∈ Iio L
      · simp only [indicator_of_mem h]
        ac_rfl
      · simp [indicator_of_notMem h]
    _ = ENNReal.ofReal u * truncatedTailIntegral μ f u L := by
      have hinter : Iio L ∩ Ioi (0 : ℝ) = Ioo 0 L := by ext t; exact and_comm
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        hinter, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl

private theorem tailMass_inv_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0∞) {k : ℝ≥0∞} (hk : k ≠ 0) (hk' : k ≠ ⊤) (t : ℝ≥0∞) :
    tailMass μ (fun x => k⁻¹ * f x) t = tailMass μ f (k * t) := by
  unfold tailMass
  congr 1
  ext x
  change t < k⁻¹ * f x ↔ k * t < f x
  calc
    t < k⁻¹ * f x ↔ k * t < k * (k⁻¹ * f x) :=
      (ENNReal.mul_lt_mul_iff_right hk hk').symm
    _ ↔ _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hk hk', one_mul]

private theorem truncatedTailIntegral_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F f s : X → ℝ≥0∞} {b : ℝ≥0∞} (hb : b ≠ ⊤) {u L : ℝ}
    (h : ∀ t : ℝ, 0 < t →
      tailMass μ F (ENNReal.ofReal t) ≤ b * tailMass μ f (ENNReal.ofReal t) +
        tailMass μ s (ENNReal.ofReal t)) :
    truncatedTailIntegral μ F u L ≤
      b * truncatedTailIntegral μ f u L + truncatedTailIntegral μ s u L := by
  unfold truncatedTailIntegral
  have hs : Measurable (fun t : ℝ =>
      ENNReal.ofReal (t ^ (u - 1)) * tailMass μ s (ENNReal.ofReal t)) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((measurable_tailMass μ s).comp ENNReal.measurable_ofReal)
  rw [← lintegral_const_mul' b _ hb, ← lintegral_add_right _ hs]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  calc
    _ ≤ ENNReal.ofReal (t ^ (u - 1)) *
        (b * tailMass μ f (ENNReal.ofReal t) + tailMass μ s (ENNReal.ofReal t)) :=
      mul_le_mul_right (h t ht.1) _
    _ = _ := by rw [mul_add, mul_left_comm (ENNReal.ofReal _) b]

private theorem lintegral_rpow_eq_iSup_truncated {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) {u : ℝ} (hu : 0 < u) :
    (∫⁻ x, f x ^ u ∂μ) = ⨆ n : ℕ, truncatedMoment μ f u (n + 1 : ℕ) := by
  have htop : (⨆ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)) = ⊤ := by
    apply top_unique
    rw [← ENNReal.iSup_natCast]
    exact iSup_mono fun n => Nat.cast_le.mpr (Nat.le_succ n)
  have hpoint (x : X) :
      f x ^ u = ⨆ n : ℕ, min (f x) (((n + 1 : ℕ) : ℝ≥0∞)) ^ u := by
    have hx : f x = ⨆ n : ℕ, min (f x) (((n + 1 : ℕ) : ℝ≥0∞)) := by
      rw [← inf_iSup_eq, htop, inf_top_eq]
    simpa only [ENNReal.orderIsoRpow_apply, OrderIso.map_iSup] using
      congrArg (ENNReal.orderIsoRpow u hu) hx
  unfold truncatedMoment
  simp only [ENNReal.ofReal_natCast]
  simp_rw [hpoint]
  exact lintegral_iSup
    (fun n => (hf.min measurable_const).pow_const u)
    (fun m n h x => ENNReal.rpow_le_rpow
      (min_le_min_left _ (Nat.cast_le.mpr (Nat.succ_le_succ h))) hu.le)

/-- Integrate the distribution bound at finite levels, absorb the lower-level
term using finiteness, and pass to the full power integral. -/
private theorem lintegral_rpow_le_of_tailMass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f s : X → ℝ≥0∞} (hf : Measurable f) (hs : Measurable s)
    {u : ℝ} (hu : 0 < u) {k γ b : ℝ≥0∞}
    (hk : 1 ≤ k) (hk' : k ≠ ⊤) (hγ : γ ≠ 0) (hγ' : γ ≠ ⊤)
    (hb : b < (k ^ u)⁻¹)
    (h : ∀ t : ℝ, 0 < t → tailMass μ f (k * ENNReal.ofReal t) ≤
      b * tailMass μ f (ENNReal.ofReal t) + tailMass μ s (γ * ENNReal.ofReal t))
    (hfin : ∀ L > 0, truncatedTailIntegral μ f u L < ⊤) :
    (∫⁻ x, f x ^ u ∂μ) ≤ ((k ^ u)⁻¹ - b)⁻¹ * (γ ^ u)⁻¹ * (∫⁻ x, s x ^ u ∂μ) := by
  let a := (k ^ u)⁻¹
  let c := (γ ^ u)⁻¹
  have hk₀ : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have ha : a ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.rpow_pos_of_nonneg (zero_lt_one.trans_le hk) hu.le).ne'
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hγ) hu.le).ne'
  have hd : 0 < a - b := tsub_pos_of_lt hb
  let F : X → ℝ≥0∞ := fun x => k⁻¹ * f x
  let S : X → ℝ≥0∞ := fun x => γ⁻¹ * s x
  have hFm : Measurable F := measurable_const.mul hf
  have hSm : Measurable S := measurable_const.mul hs
  have hfinite (L : ℝ) (hL : 0 < L) : truncatedMoment μ f u L < ⊤ := by
    rw [truncatedMoment_eq μ hf hu]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin L hL)
  have habsorb (L : ℝ) (hL : 0 < L) :
      truncatedMoment μ f u L ≤ (a - b)⁻¹ * c * (∫⁻ x, s x ^ u ∂μ) := by
    have hint : truncatedMoment μ F u L ≤
        b * truncatedMoment μ f u L + truncatedMoment μ S u L := by
      rw [truncatedMoment_eq μ hFm hu, truncatedMoment_eq μ hf hu,
        truncatedMoment_eq μ hSm hu, mul_left_comm b, ← mul_add]
      refine mul_le_mul_right (truncatedTailIntegral_le μ (ne_top_of_lt (hb.trans_le le_top))
        (fun t ht => ?_)) _
      change tailMass μ (fun x => k⁻¹ * f x) (ENNReal.ofReal t) ≤
        b * tailMass μ f (ENNReal.ofReal t) +
          tailMass μ (fun x => γ⁻¹ * s x) (ENNReal.ofReal t)
      rw [tailMass_inv_mul μ f hk₀ hk', tailMass_inv_mul μ s hγ hγ']
      exact h t ht
    have hlow : a * truncatedMoment μ f u L ≤ truncatedMoment μ F u L := by
      unfold truncatedMoment
      rw [← lintegral_const_mul' _ _ ha]
      apply lintegral_mono
      intro x
      change (k ^ u)⁻¹ * min (f x) (ENNReal.ofReal L) ^ u ≤
        min (k⁻¹ * f x) (ENNReal.ofReal L) ^ u
      rw [← ENNReal.inv_rpow, ← ENNReal.mul_rpow_of_nonneg _ _ hu.le]
      refine ENNReal.rpow_le_rpow (le_min ?_ ?_) hu.le
      · exact mul_le_mul_right (min_le_left _ _) _
      · exact (mul_le_mul_left (ENNReal.inv_le_one.mpr hk) _).trans
          (by rw [one_mul]; exact min_le_right _ _)
    have hupp : truncatedMoment μ S u L ≤ c * ∫⁻ x, s x ^ u ∂μ := by
      unfold truncatedMoment
      rw [← lintegral_const_mul' _ _ hc]
      apply lintegral_mono
      intro x
      change min (γ⁻¹ * s x) (ENNReal.ofReal L) ^ u ≤ (γ ^ u)⁻¹ * s x ^ u
      rw [← ENNReal.inv_rpow, ← ENNReal.mul_rpow_of_nonneg _ _ hu.le]
      exact ENNReal.rpow_le_rpow (min_le_left _ _) hu.le
    have hab : (a - b) * truncatedMoment μ f u L ≤ c * ∫⁻ x, s x ^ u ∂μ := by
      rw [ENNReal.sub_mul (fun _ _ => (hfinite L hL).ne), tsub_le_iff_right, add_comm]
      exact (hlow.trans hint).trans (add_le_add_right hupp _)
    have heq : (a - b) ≤ a := tsub_le_self
    have hd' : a - b ≠ ⊤ := ne_top_of_le_ne_top ha heq
    have hmul := mul_le_mul_right hab (a - b)⁻¹
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hd.ne' hd', one_mul, ← mul_assoc] at hmul
  rw [lintegral_rpow_eq_iSup_truncated μ hf hu]
  exact iSup_le fun n => habsorb (n + 1 : ℕ) (Nat.cast_pos.mpr (Nat.succ_pos n))

open private measurable_dyadicSharpMaximal_real from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.GoodLambdaDistribution

/-- The weighted strong estimate with the subset bound on the fixed dyadic grid. -/
theorem goodLambdaNorm : Specs.AN06.Weighted.GoodLambdaNorm := by
  intro d C η hη u hu
  let k : ℝ≥0∞ := (2 : ℝ≥0∞) ^ d + 1
  have hk : 1 ≤ k := le_add_left le_rfl
  have hk' : k ≠ ⊤ := by finiteness
  let a := (k ^ u)⁻¹
  have ha₀ : a ≠ 0 := ENNReal.inv_ne_zero.mpr
    (ENNReal.rpow_lt_top_of_nonneg hu.le hk').ne
  obtain ⟨δ, hδ, hsmall⟩ := ENNReal.exists_pos_mul_lt (a := (C : ℝ≥0∞))
    ENNReal.coe_ne_top ha₀
  let e : ℝ≥0∞ := min δ 1
  have he₀ : 0 < e := lt_min hδ zero_lt_one
  have he' : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let γε := e ^ η⁻¹
  have hγε : 0 < γε := ENNReal.rpow_pos he₀ he'
  have hγε' : γε ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hη.le) he').ne
  let γ := γε.toNNReal
  have hγ : 0 < γ := ENNReal.toNNReal_pos hγε.ne' hγε'
  have hγeq : (γ : ℝ≥0∞) = γε := ENNReal.coe_toNNReal hγε'
  let b := (C : ℝ≥0∞) * (γ : ℝ≥0∞) ^ η
  have hb : b < a := by
    unfold b
    rw [hγeq, ENNReal.rpow_inv_rpow hη.ne']
    exact (mul_le_mul_right (min_le_left δ 1) _).trans_lt (by simpa [mul_comm] using hsmall)
  let A := (a - b)⁻¹ * ((γ : ℝ≥0∞) ^ u)⁻¹
  have hA : A ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hb).ne'
    · exact ENNReal.inv_ne_top.mpr
        (ENNReal.rpow_pos_of_nonneg (ENNReal.coe_pos.mpr hγ) hu.le).ne'
  let K := (A ^ (1 / u)).toNNReal
  have hK : (K : ℝ≥0∞) = A ^ (1 / u) :=
    ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hu).le hA).ne
  refine ⟨K, ?_⟩
  intro G hG g hg hn hdecay w hw hsubset hfin
  let μ := weightMeasure w
  let f := dyadicMaximal G g
  let s := dyadicSharpMaximal G g
  have hf : Measurable f := measurable_dyadicMaximal G hG g
  have hs : Measurable s := measurable_dyadicSharpMaximal_real G hG g
  have htail (t : ℝ) (ht : 0 < t) :
      tailMass μ f (k * ENNReal.ofReal t) ≤ b * tailMass μ f (ENNReal.ofReal t) +
        tailMass μ s ((γ : ℝ≥0∞) * ENNReal.ofReal t) := by
    let threshold : ℝ≥0 := t.toNNReal
    have hThreshold : 0 < threshold := Real.toNNReal_pos.mpr ht
    let B : Set _ := {x | k * ENNReal.ofReal t < f x ∧
      s x ≤ (γ : ℝ≥0∞) * ENNReal.ofReal t}
    let D : Set _ := {x | (γ : ℝ≥0∞) * ENNReal.ofReal t < s x}
    have hcover : {x | k * ENNReal.ofReal t < f x} ⊆ B ∪ D := by
      intro x hx
      by_cases hxs : s x ≤ (γ : ℝ≥0∞) * ENNReal.ofReal t
      · exact Or.inl ⟨hx, hxs⟩
      · exact Or.inr (lt_of_not_ge hxs)
    have hB : μ B ≤ b * tailMass μ f (ENNReal.ofReal t) :=
      goodLambdaDistribution G hG g hg hn hdecay w hw C η hη.le hsubset threshold γ hThreshold hγ
    exact ((measure_mono hcover).trans (measure_union_le B D)).trans (add_le_add_left hB _)
  have hmoment : (∫⁻ x, f x ^ u ∂μ) ≤ A * ∫⁻ x, s x ^ u ∂μ :=
    lintegral_rpow_le_of_tailMass μ hf hs hu hk hk' (ENNReal.coe_pos.mpr hγ).ne'
      ENNReal.coe_ne_top hb htail hfin
  change eLpNorm f (ENNReal.ofReal u) μ ≤ (K : ℝ≥0∞) * eLpNorm s (ENNReal.ofReal u) μ
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hu)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hu)
      ENNReal.ofReal_ne_top hs.aestronglyMeasurable, ENNReal.toReal_ofReal hu.le, hK]
  simp only [enorm_eq_self]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hu).le]
  exact ENNReal.rpow_le_rpow hmoment (one_div_pos.mpr hu).le

/-- The distribution and norm conclusions of the dyadic good-λ lemma. -/
theorem goodLambda : Specs.AN06.Weighted.GoodLambda :=
  ⟨goodLambdaDistribution, goodLambdaNorm⟩

/-- The norm estimate for a weight with the subset bound on all geometric cubes. -/
theorem goodLambdaNorm_of_all_cubes (d : ℕ) (C : ℝ≥0) {η u : ℝ} (hη : 0 < η)
    (hu : 0 < u) :
    ∃ K : ℝ≥0, ∀ (G : DyadicGrid d), IsDyadicGrid G →
      ∀ (g : Point d → ℝ), LocallyIntegrable g volume →
      (0 ≤ᵐ[(volume : Measure (Point d))] g) →
      (∀ q : G.Index, Tendsto
        (fun n : ℕ => dyadicAverage g (G.cube (dyadicAncestor G q n))) atTop (𝓝 0)) →
      ∀ (w : Point d → ℝ), IsWeight w →
      (∀ (Q : Cube d) (E : Set (Point d)), MeasurableSet E →
        E ⊆ cubeSet Q → 0 < volume E →
        weightMeasure w E / weightMeasure w (cubeSet Q) ≤
          (C : ℝ≥0∞) * (volume E / volume (cubeSet Q)) ^ η) →
      (∀ L : ℝ, 0 < L →
        (∫⁻ t in Ioo 0 L, ENNReal.ofReal (t ^ (u - 1)) *
          weightMeasure w {x | ENNReal.ofReal t < dyadicMaximal G g x}) < ⊤) →
      weightedLpNorm u w (dyadicMaximal G g) ≤
        (K : ℝ≥0∞) * weightedLpNorm u w (dyadicSharpMaximal G g) := by
  obtain ⟨K, hK⟩ := goodLambdaNorm d C η hη u hu
  refine ⟨K, ?_⟩
  intro G hG g hg hn hdecay w hw hsubset hfin
  exact hK G hG g hg hn hdecay w hw (fun q => hsubset (G.cube q)) hfin

end

end AN06.Weighted
