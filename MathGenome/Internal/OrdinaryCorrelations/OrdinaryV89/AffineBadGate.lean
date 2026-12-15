import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineBadGate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineConditionalHits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineGates
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal

namespace OrdinaryV89.AffineBadGate

open AffineCentreSpec AffineGroupsSpec AffineGatesSpec AffineConditionalHitsSpec AffineBadGateSpec

open private measurable_valuationTuple gate_mem_Icc from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineConditionalHits

noncomputable section

local notation "μ" => ProfiniteInt.haar

private theorem measurable_of_valuationFiber {P : Finset Nat.Primes}
    {α : Type*} [MeasurableSpace α] {f : ProfiniteInt → α}
    (hf : ∀ z t, t ∈ valuationFiber P z → f t = f z) :
    Measurable[valuationSpace P] f := by
  intro s _
  refine ⟨valuationTuple P '' (f ⁻¹' s), trivial, ?_⟩
  ext z
  constructor
  · rintro ⟨t, ht, heq⟩
    have hzt : z ∈ valuationFiber P t := by
      intro p hp
      exact (congrFun heq ⟨p, hp⟩).symm
    change f z ∈ s
    rw [hf t z hzt]
    exact ht
  · intro hz
    exact ⟨z, hz, rfl⟩

private theorem gateAverage_mem_Icc {P : Finset Nat.Primes} {r h : ℕ}
    (partition : PrimePartition P r h) (readings : Fin r → Reading)
    (E : Finset ℕ+) (b : ℕ) (z : ProfiniteInt) :
    gateAverage partition readings E b z ∈ Icc 0 1 := by
  unfold gateAverage eligibleCount
  let S := eligibleDivisors E P b z
  change (∑ e ∈ S, divisionGate partition readings e z) / (S.card : ℝ) ∈ Icc 0 1
  refine ⟨div_nonneg (Finset.sum_nonneg fun e _ => (gate_mem_Icc partition readings e z).1)
    (Nat.cast_nonneg _), ?_⟩
  by_cases hS : S.card = 0
  · simp [hS]
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS))).mpr
    simpa using Finset.sum_le_sum (s := S) (fun e _ => (gate_mem_Icc partition readings e z).2)

private theorem weightedBadGate {P : Finset Nat.Primes} {K b r h : ℕ}
    (partition : PrimePartition P r h) (readings : Fin r → Reading)
    (T₀ c τ lowBound : ℝ) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hmass : 0 < reciprocalMass (divisorSet P K T₀))
    (hmoment :
      let E := divisorSet P K T₀
      ∀ z, 0 < μ (valuationFiber P z) → 0 < eligibleCount E P b z →
        conditionalMean P z (fun t => (gateAverage partition readings E b t - c) ^ 2) ≤
          1 / (eligibleCount E P b z : ℝ) + τ)
    (hdenom :
      let E := divisorSet P K T₀
      (∫ z in {z | K + 4 ≤ divisibilityCount P z ∧ 0 < eligibleCount E P b z},
        centreWeight E P b z / (eligibleCount E P b z : ℝ) ∂μ) ≤ τ)
    (hlow : (∫ z in {z | divisibilityCount P z < K + 4},
      centreWeight (divisorSet P K T₀) P b z ∂μ) ≤ lowBound) :
    (∫ z in {z | gateAverage partition readings (divisorSet P K T₀) b z < c / 2},
      centreWeight (divisorSet P K T₀) P b z ∂μ) ≤ lowBound + (4 / c ^ 2) * (2 * τ) := by
  let E := divisorSet P K T₀
  let N := eligibleCount E P b
  let ρ := centreWeight E P b
  let L := gateAverage partition readings E b
  let f : ProfiniteInt → ℝ := fun z => (L z - c) ^ 2
  let A : Set ProfiniteInt := {z | L z < c / 2}
  let B : Set ProfiniteInt := {z | divisibilityCount P z < K + 4}
  let H : Set ProfiniteInt := {z | K + 4 ≤ divisibilityCount P z ∧ 0 < N z}
  let v := H.indicator ρ
  have hm : valuationSpace P ≤ (inferInstance : MeasurableSpace ProfiniteInt) :=
    (measurable_valuationTuple P).comap_le
  have hmN : Measurable[valuationSpace P] N := by
    apply measurable_of_valuationFiber
    intro z t ht
    exact congrArg Finset.card ((AffineMass.eligibility P K b T₀).2 z t
      (fun p hp => (ht p hp).symm)).symm
  have hmν : Measurable[valuationSpace P] (divisibilityCount P) := by
    apply measurable_of_valuationFiber
    intro z t ht
    unfold divisibilityCount dividingPrimes
    exact congrArg Finset.card (Finset.filter_congr fun p hp => by rw [ht p hp])
  have hmρ : Measurable[valuationSpace P] ρ := by
    apply measurable_of_valuationFiber
    intro z t ht
    have he := (AffineMass.eligibility P K b T₀).2 z t (fun p hp => (ht p hp).symm)
    unfold ρ centreWeight eligibleCount
    rw [he]
  have hmH : MeasurableSet[valuationSpace P] H :=
    (measurableSet_le measurable_const hmν).inter (measurableSet_lt measurable_const hmN)
  have hmv : Measurable[valuationSpace P] v := hmρ.indicator hmH
  have hmB : MeasurableSet B := hm _ (measurableSet_lt hmν measurable_const)
  have hmL : Measurable L := AffineGroups.measurable_gateAverage partition readings E b
  have hmA : MeasurableSet A := measurableSet_lt hmL measurable_const
  have hρ (z) : ρ z ∈ Icc 0 (weightCap E K b) := (AffineMass.centreCap P K b T₀ z).2.2
  have hv (z) : 0 ≤ v z ∧ v z ≤ ρ z := by
    by_cases hz : z ∈ H
    · simp [v, hz, (hρ z).1]
    · simp [v, hz, (hρ z).1]
  have hiρ : Integrable ρ μ :=
    Integrable.of_bound (hmρ.mono hm le_rfl).aestronglyMeasurable (weightCap E K b)
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (hρ z).1] using (hρ z).2)
  have hiv : Integrable v μ := hiρ.indicator (hm _ hmH)
  have hif : Integrable f μ := by
    refine Integrable.of_bound (f := f) ((hmL.sub measurable_const).pow_const 2).aestronglyMeasurable ((1 + c) ^ 2) ?_
    apply ae_of_all
    intro z
    have hz : L z ∈ Icc 0 1 := gateAverage_mem_Icc partition readings E b z
    change ‖(L z - c) ^ 2‖ ≤ (1 + c) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (L z - c)), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hz.1],
      by linarith [hz.2]⟩) _
  have hvf : Integrable (v * f) μ :=
    hif.bdd_mul (hmv.mono hm le_rfl).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hv z).1]
        exact (hv z).2.trans (hρ z).2)
  have hivOne : (∫ z, v z ∂μ) ≤ 1 := calc
    _ ≤ ∫ z, ρ z ∂μ := integral_mono hiv hiρ fun z => (hv z).2
    _ = ∫ z, (cutoff P b).toFun z ∂μ := (AffineMass.weightIntegral P K b T₀ hmass).2.2.2.2.2
    _ ≤ ∫ _ : ProfiniteInt, (1 : ℝ) ∂μ := by
      let hw := cutoff P b
      change (∫ z, hw.toFun z ∂μ) ≤ _
      exact integral_mono (Integrable.of_bound hw.measurable.aestronglyMeasurable 1
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (hw.bounds z).1]
          using (hw.bounds z).2)) (integrable_const _) fun z => (hw.bounds z).2
    _ = 1 := by simp
  have hdenomInt : Integrable (fun z => ρ z / (N z : ℝ)) μ := by
    let S : Set ProfiniteInt := {z | 0 < N z}
    have heq : (fun z => ρ z / (N z : ℝ)) =
        S.indicator (fun _ => (reciprocalMass E)⁻¹) := by
      funext z
      by_cases hz : z ∈ S
      · have hn : (N z : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < N z from hz)).ne'
        rw [indicator_of_mem hz]
        change ((N z : ℝ) / reciprocalMass E) / (N z : ℝ) = _
        field_simp
      · have hn : N z = 0 := Nat.eq_zero_of_not_pos hz
        rw [indicator_of_notMem hz]
        simp [hn]
    rw [heq]
    have hmS : MeasurableSet[valuationSpace P] S := measurableSet_lt measurable_const hmN
    exact (integrable_const _).indicator (hm _ hmS)
  have hce := AffineConditionalHits.conditionalMeanVersion P
  have hpull := condExp_mul_of_stronglyMeasurable_left hmv.stronglyMeasurable hvf hif
  have hvce : Integrable (v * μ[f | valuationSpace P]) μ :=
    (integrable_condExp (f := v * f)).congr hpull
  -- Pull the weight on the high-count set through conditional expectation.
  have hmomentInt : (∫ z, (v * f) z ∂μ) ≤ 2 * τ := by
    calc
      _ = ∫ z, (v * μ[f | valuationSpace P]) z ∂μ := by
        rw [← integral_condExp (f := v * f) hm]
        exact integral_congr_ae hpull
      _ ≤ ∫ z, H.indicator (fun t => ρ t / (N t : ℝ)) z + τ * v z ∂μ := by
        apply integral_mono_ae hvce ((hdenomInt.indicator (hm _ hmH)).add (hiv.const_mul τ))
        filter_upwards [hce.1, hce.2 f hif] with z hpos hmean
        change v z * μ[f | valuationSpace P] z ≤
          H.indicator (fun t => ρ t / (N t : ℝ)) z + τ * v z
        rw [← hmean]
        by_cases hz : z ∈ H
        · have hn : 0 < N z := hz.2
          simp only [v, indicator_of_mem hz]
          calc
            _ ≤ ρ z * (1 / (N z : ℝ) + τ) :=
              mul_le_mul_of_nonneg_left (hmoment z hpos hn) (hρ z).1
            _ = _ := by ring
        · simp [v, hz]
      _ = (∫ z in H, ρ z / (N z : ℝ) ∂μ) + τ * ∫ z, v z ∂μ := by
        rw [integral_add (hdenomInt.indicator (hm _ hmH)) (hiv.const_mul τ),
          integral_indicator (hm _ hmH), integral_const_mul]
      _ ≤ 2 * τ := by linarith [mul_le_mul_of_nonneg_left hivOne hτ]
  -- On the bad set the squared deviation is at least `c ^ 2 / 4`.
  let d : ℝ := 4 / c ^ 2
  have hd : 0 ≤ d := by unfold d; positivity
  change (∫ z in A, ρ z ∂μ) ≤ lowBound + d * (2 * τ)
  calc
    _ = ∫ z, A.indicator ρ z ∂μ := (integral_indicator hmA).symm
    _ ≤ ∫ z, B.indicator ρ z + d * (v * f) z ∂μ := by
      apply integral_mono (hiρ.indicator hmA) ((hiρ.indicator hmB).add (hvf.const_mul d))
      intro z
      change A.indicator ρ z ≤ B.indicator ρ z + d * (v * f) z
      have hp : 0 ≤ d * (v * f) z := mul_nonneg hd (mul_nonneg (hv z).1 (sq_nonneg _))
      by_cases hzA : z ∈ A
      · rw [indicator_of_mem hzA]
        by_cases hzB : z ∈ B
        · rw [indicator_of_mem hzB]
          exact le_add_of_nonneg_right hp
        · rw [indicator_of_notMem hzB, zero_add]
          by_cases hzN : 0 < N z
          · have hzH : z ∈ H := ⟨Nat.le_of_not_lt hzB, hzN⟩
            have hsq : c ^ 2 ≤ 4 * f z := by
              change L z < c / 2 at hzA
              change c ^ 2 ≤ 4 * (L z - c) ^ 2
              nlinarith [mul_nonneg (show 0 ≤ c - 2 * L z by linarith)
                (show 0 ≤ 3 * c - 2 * L z by linarith)]
            have hdf : 1 ≤ d * f z := by
              rw [show d * f z = (4 * f z) / c ^ 2 by unfold d; ring]
              exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by simpa using hsq)
            change ρ z ≤ d * (v z * f z)
            rw [show v z = ρ z from indicator_of_mem hzH _]
            calc
              _ ≤ ρ z * (d * f z) := le_mul_of_one_le_right (hρ z).1 hdf
              _ = _ := by ring
          · have hzZero : ρ z = 0 := by
              change (N z : ℝ) / reciprocalMass E = 0
              simp [Nat.eq_zero_of_not_pos hzN]
            rw [hzZero]
            exact hp
      · rw [indicator_of_notMem hzA]
        exact add_nonneg (indicator_nonneg (fun z _ => (hρ z).1) _) hp
    _ = (∫ z in B, ρ z ∂μ) + d * ∫ z, (v * f) z ∂μ := by
      rw [integral_add (hiρ.indicator hmB) (hvf.const_mul d),
        integral_indicator hmB, integral_const_mul]
    _ ≤ _ := add_le_add hlow (mul_le_mul_of_nonneg_left hmomentInt hd)

theorem badGate : badGateStatement := by
  intro η hη hη'
  obtain ⟨Λ, hΛ, hcount⟩ := AffineGates.countingEstimates η hη hη'
  refine ⟨Λ, hΛ, ?_⟩
  intro lam hlam massConstant hmassConstant r readings hr ε hε
  have hlam₁₀ := hΛ.trans_le hlam
  let c := gateConstant lam r
  have hc : 0 < c := AffineGroups.gateConstant_pos lam r (by linarith) hr
  let d : ℝ := 4 / c ^ 2
  have hd : 0 ≤ d := by unfold d; positivity
  let τ := ε / (1 + 2 * d)
  have hτ : 0 < τ := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hmom⟩ := AffineConditionalHits.uniformEstimates lam r readings hlam₁₀ hr τ hτ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hmom, hcount lam hlam massConstant hmassConstant τ hτ] with Y hmom hcount
  intro T₀ hT P K b E partition hgroups
  have hbounds := hcount T₀ hT
  have hmoment z hpos hN := (hmom partition hgroups T₀ z hpos hN).2.2
  have hbound := weightedBadGate partition readings T₀ c τ (η / 10 + τ) hc hτ.le hT.2.1
    hmoment hbounds.2.1 hbounds.2.2
  refine hbound.trans (le_of_eq ?_)
  change η / 10 + τ + d * (2 * τ) = η / 10 + ε
  have ht : τ * (1 + 2 * d) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end

end OrdinaryV89.AffineBadGate
