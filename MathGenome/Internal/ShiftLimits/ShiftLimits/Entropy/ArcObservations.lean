import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcObservations
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcConcavity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.IidJoining

import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcModulation
open MeasureTheory

namespace ShiftLimits.ArcObservations

open ArcObservationsSpec

theorem wordEntropyContinuous_conditional : wordEntropyContinuousStatement :=
  continuous_arc_word_entropy

theorem entropyRotate_conditional : entropyRotateStatement :=
  arc_entropy_rotate

theorem entropyStrictConcavity_conditional : entropyStrictConcavityStatement :=
  arcEntropy_strictConcave

theorem entropyBarycentreGap_conditional.{u} : entropyBarycentreGapStatement.{u} :=
  arcEntropy_barycentre_gap.{u}

theorem rateOneSiteBound_conditional : rateOneSiteBoundStatement := by
  intro α hα μ hμ
  exact ⟨(arcEntropyRate_bounds α hα μ hμ).2.1, arcEntropyRate_eq_iff α hα μ hμ⟩

theorem rateModulation_conditional
    (hmod : ArcModulationSpec.arcEntropyRateModulationDivStatement) :
    rateModulationStatement :=
  hmod

theorem iidJoiningIndependent_conditional.{u, v} : iidJoiningIndependentStatement.{u, v} :=
  iidZeroEntropyJoining.{u, v}

theorem backgroundTest_conditional
    (hmod : ArcModulationSpec.arcEntropyRateModulationDivStatement) :
    backgroundTestStatement := by
  intro α hα P hP hzero
  let q : Circle × Circle → Circle := fun z => z.1 / z.2
  let Z := symbolCoding q
  let μ := P.map Z
  let ν := marginal 0 μ
  let ρ := secondProcessMarginal P
  change arcEntropyRate α (firstProcessMarginal P) = arcEntropy α ν ↔
    μ = iid ν ∧
      (P : Measure (Path (Circle × Circle))).map (fun x => (Z x, fun i => (x i).2)) =
        (μ : Measure (Path Circle)).prod (ρ : Measure (Path Circle))
  have hq : Measurable q := measurable_fst.div measurable_snd
  have hμ : Stationary μ := stationary_symbolCoding hP hq
  have hrate : arcEntropyRate α μ = arcEntropyRate α (firstProcessMarginal P) :=
    hmod α hα P hP hzero
  rw [← hrate]
  constructor
  · intro heq
    have hiid : μ = iid ν := (arcEntropyRate_eq_iff α hα μ hμ).mp heq
    refine ⟨hiid, ?_⟩
    let R : Circle × Circle → Circle × Circle := fun z => (q z, z.2)
    let T := symbolCoding R
    let J := P.map T
    have hR : Measurable R := hq.prodMk measurable_snd
    have hT : Measurable T := measurable_symbolCoding hR
    have hfst : Measurable (fun x : Path (Circle × Circle) => fun i => (x i).1) :=
      measurable_symbolCoding measurable_fst
    have hsnd : Measurable (fun x : Path (Circle × Circle) => fun i => (x i).2) :=
      measurable_symbolCoding measurable_snd
    have hfirst : firstProcessMarginal J = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map hfst hT
    have hsecond : secondProcessMarginal J = ρ := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map hsnd hT
    have hjoin : IsStationaryJoining₂ J (iid ν) ρ :=
      ⟨stationary_symbolCoding hP hR, hfirst.trans hiid, hsecond⟩
    have hind := iidZeroEntropyJoining J ν ρ hjoin hzero
    change ((P : Measure (Path (Circle × Circle))).map T).map
        (fun x => ((fun i => (x i).1), (fun i => (x i).2))) =
      (iid ν : Measure (Path Circle)).prod (ρ : Measure (Path Circle)) at hind
    rw [Measure.map_map (hfst.prodMk hsnd) hT, ← hiid] at hind
    exact hind
  · intro h
    exact (arcEntropyRate_eq_iff α hα μ hμ).mpr h.1

end ShiftLimits.ArcObservations

universe v8_closure_e0ee3d12c9b4f1df_u0 v8_closure_e0ee3d12c9b4f1df_u1
theorem _root_.«ShiftLimits».«ArcObservations».«backgroundTest» : _root_.«ShiftLimits».«ArcObservationsSpec».«backgroundTestStatement» :=
  @_root_.«ShiftLimits».«ArcObservations».«backgroundTest_conditional» (@_root_.«ShiftLimits».«arcEntropyRateModulationDiv»)
theorem _root_.«ShiftLimits».«ArcObservations».«entropyBarycentreGap» : _root_.«ShiftLimits».«ArcObservationsSpec».«entropyBarycentreGapStatement».{v8_closure_e0ee3d12c9b4f1df_u0} :=
  @_root_.«ShiftLimits».«ArcObservations».«entropyBarycentreGap_conditional».{v8_closure_e0ee3d12c9b4f1df_u0}
theorem _root_.«ShiftLimits».«ArcObservations».«entropyRotate» : _root_.«ShiftLimits».«ArcObservationsSpec».«entropyRotateStatement» :=
  @_root_.«ShiftLimits».«ArcObservations».«entropyRotate_conditional»
theorem _root_.«ShiftLimits».«ArcObservations».«entropyStrictConcavity» : _root_.«ShiftLimits».«ArcObservationsSpec».«entropyStrictConcavityStatement» :=
  @_root_.«ShiftLimits».«ArcObservations».«entropyStrictConcavity_conditional»
theorem _root_.«ShiftLimits».«ArcObservations».«iidJoiningIndependent» : _root_.«ShiftLimits».«ArcObservationsSpec».«iidJoiningIndependentStatement».{v8_closure_e0ee3d12c9b4f1df_u0, v8_closure_e0ee3d12c9b4f1df_u1} :=
  @_root_.«ShiftLimits».«ArcObservations».«iidJoiningIndependent_conditional».{v8_closure_e0ee3d12c9b4f1df_u0, v8_closure_e0ee3d12c9b4f1df_u1}
theorem _root_.«ShiftLimits».«ArcObservations».«rateModulation» : _root_.«ShiftLimits».«ArcObservationsSpec».«rateModulationStatement» :=
  @_root_.«ShiftLimits».«ArcObservations».«rateModulation_conditional» (@_root_.«ShiftLimits».«arcEntropyRateModulationDiv»)
theorem _root_.«ShiftLimits».«ArcObservations».«rateOneSiteBound» : _root_.«ShiftLimits».«ArcObservationsSpec».«rateOneSiteBoundStatement» :=
  @_root_.«ShiftLimits».«ArcObservations».«rateOneSiteBound_conditional»
theorem _root_.«ShiftLimits».«ArcObservations».«wordEntropyContinuous» : _root_.«ShiftLimits».«ArcObservationsSpec».«wordEntropyContinuousStatement» :=
  @_root_.«ShiftLimits».«ArcObservations».«wordEntropyContinuous_conditional»
