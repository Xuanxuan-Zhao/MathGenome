import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOExistence
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWpLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Topology
open scoped ENNReal
open private nonneg_bound from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC
open private finite from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_04
namespace A056.OT.JKO
variable {n : ℕ} {V : E n → ℝ} {τ : ℝ} {prev : Law n}
private lemma integrableSq (μ : Law n) :
    Integrable (fun x => ‖x‖ ^ 2) (μ.law : Measure (E n)) := by
  simpa only [Real.rpow_two] using (euclideanMomentIff (p := 2) one_le_two μ.law).mp μ.2

private lemma momentFinite (μ : Law n) : secondMoment μ.law < ∞ :=
  (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg ‖x‖)).mp
    (integrableSq μ).2

private lemma momentDirac (μ : Law n) :
    ∃ δ : Law n, (δ.law : Measure (E n)) = Measure.dirac 0 ∧
      Wp μ δ ^ 2 = (secondMoment μ.law).toReal := by
  obtain ⟨δ, hd, he⟩ := wp_dirac μ 0
  simp only [Real.rpow_two, dist_zero_left] at he
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg ‖x‖)
    (integrableSq μ).1] at he
  exact ⟨δ, hd, he⟩

lemma momentBound (μ ν : Law n) :
    (secondMoment ν.law).toReal ≤ 2 * Wp μ ν ^ 2 + 2 * (secondMoment μ.law).toReal := by
  obtain ⟨δ, hd, he⟩ := momentDirac μ
  obtain ⟨δ', hd', he'⟩ := momentDirac ν
  have : δ' = δ := Subtype.ext (Subtype.ext (hd'.trans hd.symm))
  subst δ'
  rw [← he, ← he', wp_symm μ ν]
  have h := pow_le_pow_left₀ (wp_nonneg ν δ) (wp_triangle ν μ δ) 2
  nlinarith [sq_nonneg (Wp ν μ - Wp μ δ)]

private lemma potNonneg (h : ∀ x, 0 ≤ V x) (ν : Law n) :
    0 ≤ potentialIntegral V ν.law := by
  unfold potentialIntegral
  rw [integral_nonneg_part (Eventually.of_forall fun x => EReal.coe_nonneg.mpr (h x))]
  exact EReal.coe_ennreal_nonneg _

theorem objective_lowerBound : Spec.objective_lowerBound := by
  intro n V τ prev h ν α
  have ht := h.2.2.1
  have ha : 0 < α := by unfold α; positivity
  have he := entropy_lowerBound ν.law ν.2 ha
  unfold objective freeEnergy penalty
  refine le_trans ?_ (add_le_add le_rfl (le_add_of_le_of_nonneg he (potNonneg h.1 ν)))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hid : Wp prev ν ^ 2 / (2 * τ) - Wp prev ν ^ 2 / (4 * τ) =
      α * (2 * Wp prev ν ^ 2) := by unfold α; field_simp; ring
  linarith [mul_le_mul_of_nonneg_left (momentBound prev ν) ha.le]

private lemma compactMoment (p : ℕ → Law n) {M : ℝ≥0∞} (hm : M < ∞)
    (hb : ∀ i, secondMoment (p i).law ≤ M) :
    ∃ q : Law n, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => (p (φ i)).law) atTop (𝓝 q.law) := by
  let s := Set.range (fun i => (p i).law)
  have hc : IsCompact (closure s) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    let R := (M / ε).toReal + 1
    have hr : 0 < R := by unfold R; positivity
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    let f := fun x : E n => ENNReal.ofReal (‖x‖ ^ 2)
    have hf : Continuous f := ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
    have hz := (ENNReal.ofReal_pos.mpr hr).ne'
    refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div
      (μ := ((p i).law : Measure (E n))) hf.aemeasurable hz ENNReal.ofReal_ne_top).trans ?_)
    · intro x hx
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ R := le_add_of_nonneg_left ENNReal.toReal_nonneg
      nlinarith
    · apply (ENNReal.div_le_iff hz ENNReal.ofReal_ne_top).mpr
      refine (hb i).trans ?_
      by_cases h : ε = ∞
      · simp [h, ENNReal.top_mul hz]
      rw [← ENNReal.div_le_iff' hε.ne' h]
      conv_lhs => rw [← ENNReal.ofReal_toReal (ENNReal.div_ne_top hm.ne hε.ne')]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  obtain ⟨q, _, φ, hφ, hq⟩ := hc.tendsto_subseq (x := fun i => (p i).law)
    (fun i => subset_closure (Set.mem_range_self i))
  have hfin : secondMoment q ≤ M := by
    have hc' : Continuous (fun x : E n => ENNReal.ofReal (‖x‖ ^ 2)) :=
      ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
    refine (nonneg_bound hq hc'.lowerSemicontinuous).trans ?_
    apply liminf_le_of_le (by isBoundedDefault)
    intro a ha
    obtain ⟨j, hj⟩ := ha.exists
    exact hj.trans (hb (φ j))
  exact ⟨⟨q, finite q (hfin.trans_lt hm)⟩, φ, hφ, hq⟩

private lemma objectiveLSC (h : Admissible V τ prev) {p : ℕ → Law n} {q : Law n}
    {M : ℝ≥0∞} (hm : M < ∞) (hb : ∀ i, secondMoment (p i).law ≤ M)
    (hq : Tendsto (fun i => (p i).law) atTop (𝓝 q.law)) :
    objective V τ prev q ≤ liminf (fun i => objective V τ prev (p i)) atTop := by
  have ht : 0 < 2 * τ := mul_pos two_pos h.2.2.1
  have hw := wp_le_liminf (μ := fun _ => prev) (ν := p) (a := prev) (b := q)
    tendsto_const_nhds hq
  have hp : (penalty τ prev q : EReal) ≤
      liminf (fun i => (penalty τ prev (p i) : EReal)) atTop := by
    apply (le_liminf_iff).mpr
    intro y hy
    obtain ⟨r, hyr, hr⟩ := EReal.exists_between_coe_real hy
    rcases lt_or_ge r 0 with hn | hn
    · exact Eventually.of_forall fun i => hyr.trans (EReal.coe_lt_coe_iff.mpr
        (hn.trans_le (div_nonneg (sq_nonneg _) ht.le)))
    have hs := Real.sqrt_lt (mul_nonneg hn ht.le) (wp_nonneg prev q)
    have hh := hs.mpr ((lt_div_iff₀ ht).mp (EReal.coe_lt_coe_iff.mp hr))
    filter_upwards [eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hh).trans_le hw)]
      with i hi
    exact hyr.trans (EReal.coe_lt_coe_iff.mpr ((lt_div_iff₀ ht).mpr
      ((Real.sqrt_lt (mul_nonneg hn ht.le) (wp_nonneg prev (p i))).mp
        (EReal.coe_lt_coe_iff.mp hi))))
  have hv : potentialIntegral V q.law ≤ liminf (fun i => potentialIntegral V (p i).law) atTop :=
    integral_le_liminf (b := 0) hq
      (continuous_coe_real_ereal.comp h.2.1.continuous).lowerSemicontinuous
      (fun x => EReal.coe_le_coe_iff.mpr (h.1 x))
  have he := C06_04.entropy_le_liminf hq hm hb
  have hf : freeEnergy V q.law ≤ liminf (fun i => freeEnergy V (p i).law) atTop :=
    (add_le_add he hv).trans EReal.le_liminf_add
  exact (add_le_add hp hf).trans EReal.le_liminf_add

private lemma boundedMoments (h : Admissible V τ prev) (p : ℕ → Law n)
    (B : ℝ) (hu : ∀ i, objective V τ prev (p i) ≤ (B : EReal)) :
    ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ i, secondMoment (p i).law ≤ M := by
  let α := 1 / (8 * τ)
  let m := (secondMoment prev.law).toReal
  let L := Real.log (gaussianMass n α).toReal
  let C := B + 2 * α * m + L
  refine ⟨ENNReal.ofReal (2 * (C * (4 * τ)) + 2 * m), ENNReal.ofReal_lt_top, ?_⟩
  intro i
  have hb : Wp prev (p i) ^ 2 / (4 * τ) - 2 * α * m - L ≤ B :=
    EReal.coe_le_coe_iff.mp ((objective_lowerBound h (p i)).trans (hu i))
  have ht := h.2.2.1
  have hd : Wp prev (p i) ^ 2 ≤ C * (4 * τ) := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * τ)).mp
    unfold C
    linarith
  rw [← ENNReal.ofReal_toReal (momentFinite (p i)).ne]
  exact ENNReal.ofReal_le_ofReal ((momentBound prev (p i)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hd two_pos.le) le_rfl))

theorem exists_step : Spec.exists_step := by
  intro n V τ prev h
  let F := objective V τ prev
  let S := Set.range F
  have ht : F prev < ⊤ :=
    lt_top_iff_ne_top.mpr (EReal.add_ne_top (EReal.coe_ne_top _) h.2.2.2.2)
  obtain ⟨B, hB, _⟩ := EReal.exists_between_coe_real ht
  have hi : sInf S < (B : EReal) := (sInf_le (Set.mem_range_self prev : F prev ∈ S)).trans_lt hB
  obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sInf
    (show S.Nonempty from ⟨F prev, Set.mem_range_self prev⟩) (OrderBot.bddBelow S)
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds hi))
  have hex : ∀ i : ℕ, ∃ ν, F ν = u (i + k) := fun i => hmem (i + k)
  choose p hp using hex
  obtain ⟨M, hm, hb⟩ := boundedMoments h p B (fun i => by
    change F (p i) ≤ _
    rw [hp]
    exact (hk _ (Nat.le_add_left k i)).le)
  obtain ⟨q, φ, hφ, hq⟩ := compactMoment p hm hb
  have hlim : Tendsto (fun i => F (p (φ i))) atTop (𝓝 (sInf S)) := by
    simp only [hp]
    exact (hu.comp (tendsto_add_atTop_nat k)).comp hφ.tendsto_atTop
  have hmin : F q ≤ sInf S :=
    (objectiveLSC h (p := p ∘ φ) hm (fun i => hb (φ i)) hq).trans hlim.liminf_eq.le
  refine ⟨q, fun ν => hmin.trans (sInf_le (Set.mem_range_self ν : F ν ∈ S)), ?_, ?_⟩
  · intro he
    have hlo := objective_lowerBound h q
    rw [objective, he, EReal.add_bot] at hlo
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hlo)
  · intro he
    have hu' : objective V τ prev q < ⊤ :=
      (hmin.trans (sInf_le (Set.mem_range_self prev : F prev ∈ S))).trans_lt ht
    rw [objective, he, EReal.coe_add_top] at hu'
    exact lt_irrefl _ hu'

end A056.OT.JKO
