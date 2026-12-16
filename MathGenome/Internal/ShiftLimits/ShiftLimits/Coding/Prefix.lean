import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Prefix
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScale
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingObservable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal

namespace ShiftLimits.Coding.Prefix

open OrdinaryV89 OrdinaryV89.CodingModelSpec OrdinaryV89.CodingRawSpec
open OrdinaryV89.CodingInvariantSpec OrdinaryV89.CodingTransportSpec
open ShiftLimits.Coding.PrefixSpec

noncomputable section

universe v w k

theorem rawLaws : rawLawsStatement.{v, w} :=
  ⟨CodingRaw.restrictRaw, CodingRaw.uniqueRaw, CodingRaw.dilationLaw, CodingRaw.changeOfVariables⟩

theorem conditionalLaws : conditionalLawsStatement.{v} :=
  ⟨CodingInvariant.invariantTime, CodingInvariant.invariantHaar, CodingInvariant.remainingCoordinates⟩

theorem shiftStability : shiftStabilityStatement.{v} := CodingTransport.shiftInformation

theorem dilationTrace : dilationTraceStatement.{v} := by
  intro Ω mΩ P a R ha
  have h := CodingTransport.dilationInformation P a R
  exact ⟨CodingTransport.smoothPhase P.toPrefixData a R ha, h.2.1, h.2.2.2⟩

theorem rescaling : rescalingStatement.{v} := CodingScale.rescale

theorem readableVersions : readableVersionsStatement.{v, w, k} :=
  CodingObservable.simultaneous_versions

open private prefix_density prefix_probability prefix_ae cutoff_invariant
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant

variable {Ω : Type v} [mΩ : MeasurableSpace Ω]

private abbrev μ (P : PrefixData Ω) (t : Cutoff) : @Measure Ω P.completedSpace :=
  completedPrefix P t (CodingModel.prefix_absolutelyContinuous P t)

variable {E : Type k} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit mΩ in
private theorem condExp_smul {m₀ m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (ν : @Measure Ω m₀) [IsFiniteMeasure ν] (c : ℝ≥0∞) (hc : c ≠ ∞)
    {f : Ω → E} (hf : Integrable f ν) :
    ν[f | m] =ᵐ[c • ν] (c • ν)[f | m] := by
  let : IsFiniteMeasure (c • ν) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top ν _)⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hf.smul_measure hc)
    (fun _ _ _ => (integrable_condExp.smul_measure hc).integrableOn)
    (fun A hA _ => ?_) stronglyMeasurable_condExp.aestronglyMeasurable
  simp only [Measure.restrict_smul, integral_smul_measure]
  rw [setIntegral_condExp hm hf hA]

/-- Restriction by a known cutoff and division by its mass preserve the conditional expectation. -/
private theorem compareCutoffs (P : PrefixData Ω) (R : ℝ) (s t : Cutoff) (hst : s.val ≤ t.val)
    {f : Ω → E} (hf : Integrable f (μ P t)) :
    (μ P t)[f | P.lowPrimeInformation R] =ᵐ[P.M s] (μ P s)[f | P.lowPrimeInformation R] := by
  have hm := CodingModel.information_le_completed P R
  have hU : MeasurableSet[P.lowPrimeInformation R] (P.cutoffEvent s) :=
    (show P.invariant ≤ P.lowPrimeInformation R from le_sup_left) _ (cutoff_invariant P s)
  let := prefix_probability P t
  apply prefix_ae P s
  change (μ P t)[f | P.lowPrimeInformation R] =ᵐ[μ P s] (μ P s)[f | P.lowPrimeInformation R]
  have hDensity : μ P s = ENNReal.ofReal (t.val / s.val) • (μ P t).restrict (P.cutoffEvent s) :=
    prefix_density P s t hst
  rw [hDensity]
  refine Filter.EventuallyEq.trans
    (Measure.ae_smul_measure (condExp_restrict_ae_eq_restrict hm hU hf).symm
      (ENNReal.ofReal (t.val / s.val))) ?_
  exact condExp_smul hm ((μ P t).restrict (P.cutoffEvent s)) _ ENNReal.ofReal_ne_top hf.restrict

theorem commonVersions : PrefixSpec.commonVersionsStatement.{v, w, k} := by
  intro E _ _ _ _ _ Ω mΩ P R
  refine ⟨CodingModel.prefix_absolutelyContinuous P, ?_⟩
  intro ι hι f hf
  classical
  let L := P.lowPrimeInformation R
  let : MeasurableSpace Ω := mΩ
  let U (n : ℕ) := @PrefixData.cutoffEvent Ω mΩ P (integerCutoff n)
  let slab := disjointed U
  have hIL : @PrefixData.invariant Ω mΩ P ≤ L := le_sup_left
  have hU n : MeasurableSet[L] (U n) := hIL _ (cutoff_invariant P _)
  have hSlab n : MeasurableSet[L] (slab n) := MeasurableSet.disjointed hU n
  have hCover (x : Ω) : ∃ n, x ∈ slab n := by
    rw [← mem_iUnion, show (⋃ n, slab n) = ⋃ n, U n from iUnion_disjointed, mem_iUnion]
    obtain ⟨n, hn⟩ := exists_nat_gt (P.u x)
    exact ⟨n, hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))⟩
  let G (i : ι) (t : Cutoff) := (μ P t)[f i | L]
  have hG i t : Measurable[L] (G i t) := stronglyMeasurable_condExp.measurable
  let g (i : ι) (x : Ω) := G i (integerCutoff (Nat.find (hCover x))) x
  have hgOn (i : ι) (n : ℕ) (x : Ω) (hx : x ∈ slab n) :
      g i x = G i (integerCutoff n) x := by
    have hIndex : Nat.find (hCover x) = n := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_disjointed U hne) (Nat.find_spec (hCover x)) hx
    simp only [g, hIndex]
  refine ⟨g, ?_, ?_⟩
  · intro i B hB
    have hPreimage : g i ⁻¹' B = ⋃ n, slab n ∩ G i (integerCutoff n) ⁻¹' B := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := hCover x
        exact ⟨n, hn, hgOn i n x hn ▸ hx⟩
      · rintro ⟨n, hn, hx⟩
        rwa [hgOn i n x hn]
    rw [hPreimage]
    exact MeasurableSet.iUnion fun n => (hSlab n).inter (hG i (integerCutoff n) hB)
  · intro t
    rw [ae_all_iff]
    intro i
    have hAgree n : ∀ᵐ x ∂P.M t, x ∈ slab n → G i (integerCutoff n) x = G i t x := by
      rcases le_total t.val (integerCutoff n).val with h | h
      · exact (compareCutoffs P R t _ h (hf i _)).mono fun _ hx _ => hx
      · have hEq := compareCutoffs P R (integerCutoff n) t h (hf i t)
        rw [CodingRaw.prefixDensity P _ t h] at hEq
        have hPos : ENNReal.ofReal (t.val / (integerCutoff n).val) ≠ 0 :=
          ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos t.property (integerCutoff n).property))
        have hRest := (Measure.ae_ennreal_smul_measure_iff hPos).mp hEq
        have hBorel : MeasurableSet (U n) := P.measurable_u measurableSet_Iic
        exact ((ae_restrict_iff' hBorel).mp hRest).mono
          (fun x hx hxn => (hx (disjointed_subset U n hxn)).symm)
    filter_upwards [ae_all_iff.mpr hAgree] with x hx
    obtain ⟨n, hn⟩ := hCover x
    exact (hgOn i n x hn).trans (hx n hn)

theorem commonVersion : commonVersionStatement.{v, k} := by
  intro E _ _ _ _ _ Ω mΩ P R
  obtain ⟨h, hg⟩ := commonVersions.{v, 0, k} (E := E) P R
  refine ⟨h, ?_⟩
  intro f hf
  obtain ⟨g, hgMeasurable, hgAE⟩ := hg (fun _ : Unit => f) (fun _ => hf)
  exact ⟨g (), hgMeasurable (), fun t => (hgAE t).mono fun _ hx => hx ()⟩

end
end ShiftLimits.Coding.Prefix
