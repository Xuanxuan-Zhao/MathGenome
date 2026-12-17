import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.LocalizedCode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCell
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingJoint
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDecode
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory OrdinaryV89 ProbabilityTheory
open scoped ENNReal Topology

namespace ComplexShiftLimits.Companion.LocalizedCode

open CodingDrawsSpec CodingDensitySpec CodingWeightSpec CodingSeedSpec

universe u

noncomputable section

private def cellInterval (H k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / (2 * logLogHeight H)) (((k : ℝ) + 1) / (2 * logLogHeight H))

private theorem logCell_mass {H k : ℕ} {C : ℝ} (hz : productLaw H C {0} = 0) :
    productLaw H C (logEvent (cellInterval H k)) =
      CodingCellSpec.productLaw H C (CodingCellSpec.logCell H k) := by
  let A := CodingCellSpec.logCell H k
  let B := logEvent (cellInterval H k)
  change productLaw H C B = productLaw H C A
  have hAB : A ⊆ B := fun _ ha => ha.2
  have hBA : B ⊆ A ∪ {0} := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | hp
    · exact Or.inr rfl
    · exact Or.inl ⟨hp, ha⟩
  exact le_antisymm ((measure_mono hBA).trans ((measure_union_le _ _).trans_eq
    (by rw [hz, add_zero]))) (measure_mono hAB)

private theorem conditional_atoms {H k : ℕ} {C : ℝ} {π : DivisorLaw}
    (hz : productLaw H C {0} = 0) (hπ : IsConditional H C (cellInterval H k) π) :
    ∀ a : ℕ+, π.mass a =
      (cond (CodingCellSpec.productLaw H C) (CodingCellSpec.logCell H k) {a.val}).toReal := by
  intro a
  have hinter : ({a.val} : Set ℕ) ∩ logEvent (cellInterval H k) =
      {a.val} ∩ CodingCellSpec.logCell H k := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, logEvent, Set.mem_ofPred_eq,
      CodingCellSpec.logCell, cellInterval]
    constructor
    · rintro ⟨rfl, hb⟩
      exact ⟨rfl, a.property, hb⟩
    · rintro ⟨rfl, _, hb⟩
      exact ⟨rfl, hb⟩
  rw [hπ a, hinter, logCell_mass hz, cond_apply' (measurableSet_singleton _) _,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, Set.inter_comm]
  rfl

open private productLaw_support from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCell

private theorem exists_cell_law {C D : ℝ} (hD : 1 < D) (hCD : D + 20 < C) :
    ∀ᶠ H : ℕ in atTop, ∀ k : ℕ,
      IsProbabilityMeasure (CodingCellSpec.productLaw H C) →
      ENNReal.ofReal ((logHeight H ^ 2)⁻¹) ≤
        CodingCellSpec.productLaw H C (CodingCellSpec.logCell H k) →
      ∃ π : DivisorLaw, substantial H C (cellInterval H k) ∧
        IsConditional H C (cellInterval H k) π ∧ π.usesPrimes (pool H C ∪ auxiliaryPrimes H) ∧
        ∀ a : ℕ+, π.mass a =
          (cond (CodingCellSpec.productLaw H C) (CodingCellSpec.logCell H k) {a.val}).toReal := by
  filter_upwards [CodingDensity.conditionalLaw C D hD hCD, CodingBins.validDraws C D hD hCD,
    CodingBins.multiplierSizes C D hD hCD] with H hcond hvalid hsize
  intro k hμ hprob
  let := hμ
  obtain ⟨hb, hp, _, _, hm, hd, _⟩ := hvalid
  let : IsProbabilityMeasure (multiplierLaw H C (walkLength H C)) := hm _
  let : IsProbabilityMeasure (auxiliaryLaw H) := hd
  have hz : productLaw H C {0} = 0 := by
    have ha := productLaw_support hb hp (fun b hb d hd => hsize.2.2 b hb d hd)
    have hpos : ∀ᵐ a : ℕ ∂CodingCellSpec.productLaw H C, a ∉ ({0} : Set ℕ) :=
      ha.mono fun a h => by simpa using h.1.ne'
    change CodingCellSpec.productLaw H C {0} = 0
    simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp hpos)
  have hs : substantial H C (cellInterval H k) := by
    unfold substantial
    rw [logCell_mass hz, inv_pow]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (logHeight H ^ 2)⁻¹)] using
      (ENNReal.toReal_mono (measure_ne_top _ _) hprob)
  obtain ⟨π, hπ, hprimes⟩ := hcond _ hs
  exact ⟨π, hs, hπ, hprimes, conditional_atoms hz hπ⟩

private theorem conditional_support {μ : Measure ℕ} {π : DivisorLaw}
    (hπ : ∀ a : ℕ+, π.mass a = (μ {a.val}).toReal)
    {p : ℕ → Prop} (hp : ∀ᵐ a ∂μ, p a) :
    ∀ a ∈ π.mass.support, p a.val := by
  intro a ha
  by_contra h
  have hz : μ {a.val} = 0 :=
    measure_mono_null (by simpa using h) (ae_iff.mp hp)
  exact Finsupp.mem_support_iff.mp ha (by simp [hπ a, hz])

private theorem log_seed_weight_ratio {H : ℕ → ℕ} {T M F : ℕ → ℝ}
    (hH : Tendsto H atTop atTop) (hT : ∀ n, 1 ≤ T n) (hM : ∀ n, 1 ≤ M n)
    (hg : Tendsto (fun n =>
      Real.log (2 + T n * M n * max 1 (F n)) / logHeight (H n)) atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (M n) / logHeight (H n)) atTop (𝓝 0) := by
  have hL : Tendsto (fun n => logHeight (H n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hH)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact div_nonneg (Real.log_nonneg (hM n)) hn.le
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    apply div_le_div_of_nonneg_right _ hn.le
    apply Real.log_le_log (zero_lt_one.trans_le (hM n))
    have hMT : M n ≤ T n * M n :=
      le_mul_of_one_le_left (zero_le_one.trans (hM n)) (hT n)
    have hMTF : T n * M n ≤ T n * M n * max 1 (F n) :=
      le_mul_of_one_le_right (le_trans (zero_le_one.trans (hM n)) hMT) (le_max_left _ _)
    linarith

private theorem score_indicator_bound {H : ℕ} {C t B : ℝ} {w : Marks H C}
    (hB : 0 ≤ B) (h : CodingScoresSpec.scoreTail H C w t ≤ ENNReal.ofReal B) :
    (∫ z, {z | t ≤ score H C w z}.indicator (fun _ => (1 : ℝ)) z ∂ProfiniteInt.haar) ≤ B := by
  have hprod : Measurable (fun z : ProfiniteInt => (w, z)) := measurable_prodMk_left
  have hscore : Measurable (fun z : ProfiniteInt => score H C w z) := by
    change Measurable ((fun x : Marks H C × ProfiniteInt => score H C x.1 x.2) ∘
      (fun z : ProfiniteInt => (w, z)))
    exact (CodingDraws.measurable_score H C).comp hprod
  have hmeas : MeasurableSet {z | t ≤ score H C w z} :=
    measurableSet_le measurable_const hscore
  rw [integral_indicator_const 1 hmeas, smul_eq_mul, mul_one]
  simpa only [CodingScoresSpec.scoreTail, measureReal_def, ENNReal.toReal_ofReal hB] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h)

set_option maxHeartbeats 1000000 in
/-- The diagonal localization and deterministic selection in the companion's
construction of one code for many divisors. -/
theorem localized : LocalizedCodeSpec.localizedStatement.{u} := by
  classical
  obtain ⟨c, hc, hc₁, hlocalize⟩ := CodingCell.localize.{u}
  obtain ⟨K, hK, hdensity⟩ := CodingDensity.density
  refine ⟨c, K, hc, hc₁, hK, ?_⟩
  intro Ω _ P O η seed hηanti hη hseedPrime τ D C hD hCD
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hDτ : 8 < D * τ := (div_lt_iff₀ hτ).mp hD
  have hD₁ : 1 < D := ((lt_div_iff₀ hτ).mpr (by dsimp [τ]; linarith : 1 * τ < 8)).trans hD
  obtain ⟨Q, O', H, k, hQ, hH, hgrowth, hmean, hcellRisk, hN, hcell⟩ :=
    hlocalize O seed hηanti hη hseedPrime D C hD hCD
  let L := fun n => logHeight (H n)
  let ℓ := fun n => logLogHeight (H n)
  let m := fun n => walkLength (H n) C
  let T₁ := fun n => CodingCellSpec.cellLeft (H n) (k n)
  let N := fun n => ⌈(H n : ℝ) * T₁ n⌉₊
  let μ := fun n => CodingCellSpec.productLaw (H n) C
  let E := fun n => CodingCellSpec.logCell (H n) (k n)
  let G := fun n => pool (H n) C ∪ auxiliaryPrimes (H n)
  let cell := fun n => cellInterval (H n) (k n)
  have hHN (n : ℕ) : H n ≤ N n := by
    have ht : 1 ≤ T₁ n := (hcell n).2.2.2.2.2.1
    exact Nat.cast_le.mp ((le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ H n) ht).trans
      (Nat.le_ceil _))
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hH)
  have hμpos : ∀ᶠ n in atTop, μ n (E n) ≠ 0 := by
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have hprob : ENNReal.ofReal ((L n ^ 2)⁻¹) ≤ μ n (E n) := (hcell n).2.2.2.1
    exact ne_of_gt ((ENNReal.ofReal_pos.mpr (by positivity : 0 < (L n ^ 2)⁻¹)).trans_le hprob)
  obtain ⟨w, ξ, hwξ, htail, hfixed, _⟩ :=
    CodingJoint.chooseMarksWindow Q O' (fun n => (seed n).primes)
      (fun n => (seed n).π₀) (fun n => (seed n).wIn) H k C D τ
      hD₁ hCD hτ hDτ hH hμpos hcellRisk
  let CellLaw (n : ℕ) (p : DivisorLaw) : Prop :=
    substantial (H n) C (cell n) ∧ IsConditional (H n) C (cell n) p ∧
      p.usesPrimes (G n) ∧ ∀ a : ℕ+, p.mass a = (cond (μ n) (E n) {a.val}).toReal
  have hex : ∀ᶠ n in atTop, ∃ p, CellLaw n p := by
    filter_upwards [hH.eventually (exists_cell_law hD₁ hCD)] with n hn
    exact hn (k n) (hcell n).2.2.1 (hcell n).2.2.2.1
  let π (n : ℕ) : DivisorLaw := if h : ∃ p, CellLaw n p then h.choose else (seed n).π₀
  have hπ : ∀ᶠ n in atTop, CellLaw n (π n) := by
    filter_upwards [hex] with n hn
    simpa only [π, dite_eq_left hn] using hn.choose_spec
  choose w₁ hw₁ using fun n => CodingDensity.cutoff (H n) C
  have hcutoff : Tendsto (fun n => ∫ z, (w₁ n).toFun z ∂ProfiniteInt.haar) atTop (𝓝 1) := by
    exact ((CodingDensity.cutoffLimit C D hD₁ hCD).comp hH).congr
      (fun n => congrArg (fun f : ProfiniteInt → ℝ => ∫ z, f z ∂ProfiniteInt.haar) (hw₁ n).symm)
  have hM₀ := log_seed_weight_ratio hH (fun n => (seed n).T₀_ge_one)
    (fun n => (seed n).M₀_ge_one) hgrowth
  refine ⟨Q, O', H, k, π, w₁, w, ξ, hQ, hH, hN, hgrowth, hmean, hcellRisk, ?_,
    ?_, ?_, hw₁, hcutoff, hwξ, ?_, ?_⟩
  · intro n
    obtain ⟨hℓ, hp, hμ, hprob, hcond, ht, hlo, hhi, _⟩ := hcell n
    exact ⟨hℓ, fun p hp' => (le_max_right 1 _).trans_lt (hp p hp'),
      hμ, hprob, hcond, ht, hlo, hhi⟩
  · filter_upwards [hπ, hH.eventually (hdensity C D hD₁ hCD 1 zero_lt_one),
      hH.eventually (CodingDensity.weightBound C D hD₁ hCD),
      CodingDensity.weightedBound_along hD₁ hCD hH hM₀] with n hlaw hden hwgt hweighted
    obtain ⟨hs, hcond, hprimes, hatoms⟩ := hlaw
    obtain ⟨hMlo, hMhi, hU⟩ :=
      hweighted (cell n) hs (π n) hcond (w₁ n) (hw₁ n) (N n)
        (seed n).M₀_ge_one (hHN n) (seed n).rho (seed n).weight_bounds
    have hsupport := conditional_support hatoms (hcell n).2.2.2.2.2.2.2.2
    refine ⟨hprimes, hatoms, hsupport,
      fun a => (hden (cell n) hs (π n) hcond a).1, hMlo, hMhi, ?_⟩
    intro z
    obtain ⟨hlo, hhi⟩ := hwgt (cell n) hs (π n) hcond (w₁ n) (hw₁ n) z
    exact ⟨hlo, hhi, hU z⟩
  · intro ε hε
    filter_upwards [hπ, hH.eventually (hdensity C D hD₁ hCD ε hε)] with n hlaw hden
    exact (hden (cell n) hlaw.1 (π n) hlaw.2.1 1).2
  · filter_upwards [htail] with n hn
    exact score_indicator_bound (Real.exp_pos _).le hn
  · apply hfixed.congr'
    filter_upwards [hπ] with n hn
    exact CodingDecode.cellMean (O' n) (seed n).π₀ (π n) (seed n).wIn
      (H n) C τ (k n) (w n) (ξ n) hn.2.2.2

end

end ComplexShiftLimits.Companion.LocalizedCode
