import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.VaryingModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.VaryingActions
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.VaryingLimits
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.VaryingRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRealize
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ShiftLimits.Mixing.VaryingModel

open OrdinaryV89 OrdinaryV89.AffineRecords OrdinaryV89.CodingModelSpec
open OrdinaryV89.AffineModelSpec (compactLaw)
open VaryingRecordsSpec (factorsOfPhases oneFactors)
open private ae_reference_of_prefix recordPresentation measurable_time positiveShift
  positiveDilation measurable_positiveDilation positiveShift_iterate reverse_mem_positiveTime
  cond_eq_of_restrict makeInverse from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRealize

noncomputable section

/-- Conditioning on a preimage commutes with pushing the measure forward. -/
private theorem map_cond {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {i : α → β} (hi : Measurable i) (μ : Measure α) {E : Set β} (hE : MeasurableSet E) :
    (cond μ (i ⁻¹' E)).map i = cond (μ.map i) E := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hi.aemeasurable,
    Measure.map_apply hi hE, Measure.restrict_map hi hE]

theorem realization : VaryingModelSpec.realizationStatement := by
  intro k hk v N hN hNtop hv
  obtain ⟨φ, L, hφ, hL⟩ := VaryingLimits.weakLimits (fun l => factorsOfPhases hk (v l)) N hN hNtop
  let w := v ∘ φ
  let W : ℕ → Factors k := fun l => factorsOfPhases hk (w l)
  let n := N ∘ φ
  have hn (l : ℕ) : 0 < n l := hN (φ l)
  have hnTop : Tendsto n atTop atTop := hNtop.comp hφ.tendsto_atTop
  have hw (j : Fin k) : Phase.PrimeConvergence (fun l => w l j) := by
    intro p hp
    exact (hv j p hp).comp hφ.tendsto_atTop
  let ν (t : Cutoff) : ProbabilityMeasure (PositiveRecord k) :=
    (AffineWeak.positiveRecord_law t.property (L t.val) (hL.marginal t.val t.property)).choose
  have hν (t : Cutoff) :=
    (AffineWeak.positiveRecord_law t.property (L t.val) (hL.marginal t.val t.property)).choose_spec
  let M (t : Cutoff) : Measure (PositiveRecord k) := ν t
  let i : PositiveRecord k → Record k := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe positiveTime_measurable
  have hmap (t : Cutoff) : (M t).map i = (L t.val : Measure (Record k)) := (hν t).1
  have hprob (t : Cutoff) : IsProbabilityMeasure (M t) := inferInstanceAs
    (IsProbabilityMeasure (ν t : Measure (PositiveRecord k)))
  let g : PositiveRecord k → ℝ × ProfiniteInt × Phases k :=
    fun y => (time y.val, y.val.2.1, y.val.2.2.1)
  have hg : Measurable g := (measurable_time.comp hi.measurable).prodMk
    ((measurable_snd.fst.prodMk measurable_snd.snd.fst).comp hi.measurable)
  have hjoint (t : Cutoff) :
      (M t).map g = (uniformPrefix t).prod (ProfiniteInt.haar.prod (phaseLaw k)) := (hν t).2
  let F := oneFactors k hk
  let P : PrefixData (PositiveRecord k) :=
    { borelPresentation := ⟨recordPresentation⟩
      u := time ∘ i
      measurable_u := measurable_time.comp hi.measurable
      z := fun x => x.val.2.1
      measurable_z := measurable_snd.fst.comp hi.measurable
      M := M
      probability := hprob
      joint_law := by
        intro t
        let q : ℝ × ProfiniteInt × Phases k → ℝ × ProfiniteInt := Prod.map id Prod.fst
        change (M t).map (q ∘ g) = _
        rw [← Measure.map_map (measurable_id.prodMap measurable_fst) hg, hjoint,
          ← Measure.map_prod_map _ _ measurable_id measurable_fst]
        simp
      consistency := by
        intro s t hst
        let E : Set (PositiveRecord k) := {x | time x.val ≤ s.val}
        let B := AffineWeakSpec.cutoff (k := k) s.val
        have hB : MeasurableSet B := (isClosed_Iic.preimage continuous_fst).measurableSet
        have hE : i ⁻¹' B = E :=
          Set.ext fun x => AffineWeak.mem_cutoff_iff s.property x.val x.property
        have heq : (M t).restrict E = ENNReal.ofReal (s.val / t.val) • M s := by
          apply hi.map_injective
          rw [← hE, ← Measure.restrict_map hi.measurable hB,
            Measure.map_smul _ hi.measurable.aemeasurable, hmap t, hmap s]
          exact hL.restrict_eq s.val t.val s.property hst.le
        let := hprob s
        exact (cond_eq_of_restrict (hE ▸ hi.measurable hB)
          ((ENNReal.ofReal_pos.mpr (div_pos s.property t.property)).ne')
          ENNReal.ofReal_ne_top heq).symm
      S := positiveShift
      shift_preserves := by
        intro t
        refine ⟨positiveShift.measurable, hi.map_injective ?_⟩
        rw [Measure.map_map hi.measurable positiveShift.measurable]
        change (M t).map (shift ∘ i) = _
        have hshift : Measurable (shift : Record k → Record k) :=
          (AffineActions.continuousActions.1 k 1).measurable
        rw [← Measure.map_map hshift hi.measurable, hmap t]
        exact VaryingActions.shift_invariant W n L hn hnTop hL t.val t.property
      shift_u := fun x => (AffineActions.shiftCoordinates k).2.2 x.val |>.2.1
      shift_z := fun x => (AffineActions.shiftCoordinates k).2.2 x.val |>.2.2.1
      D := positiveDilation F
      measurable_D := measurable_positiveDilation F
      dilate_u := fun c x =>
        ((AffineActions.dilationCoordinates F).2.2.2 c x.val x.property).2.1
      dilate_z := fun c x =>
        ((AffineActions.dilationCoordinates F).2.2.2 c x.val x.property).2.2
      dilate_one := funext fun x => Subtype.ext
        (congrFun (AffineActions.dilationCoordinates F).1 x.val)
      dilate_mul := fun c d => funext fun x => Subtype.ext
        (congrFun ((AffineActions.dilationCoordinates F).2.1 c d) x.val)
      dilate_shift := fun c => funext fun x => Subtype.ext (by
        change dilate F c (shift x.val) =
          ((positiveShift : PositiveRecord k → PositiveRecord k)^[(c : ℕ)]
            (positiveDilation F c x)).val
        rw [positiveShift_iterate]
        exact congrFun (VaryingActions.dilation_shift hk c) x.val) }
  have hdiv (c : ℕ+) (x : PositiveRecord k) : P.D c x ∈ P.phase c :=
    AffineInverseReadings.dilate_mem_divisibility F c x.val
  have hLaw (c : ℕ+) (t : Cutoff) :
      (P.M t).map (P.D c) = cond (P.M (scaleCutoff c t)) (P.phase c) := by
    apply hi.map_injective
    let E := AffineActionsSpec.divisible (k := k) c
    have hE : MeasurableSet E := (VaryingActions.clopen_divisibility k c).1.measurableSet
    change ((M t).map (positiveDilation F c)).map i =
      (cond (M (scaleCutoff c t)) (i ⁻¹' E)).map i
    rw [Measure.map_map hi.measurable (P.measurable_D c), map_cond hi.measurable _ hE]
    change (M t).map (dilate F c ∘ i) = _
    rw [← Measure.map_map (AffineActions.continuousActions.2 F c).measurable hi.measurable,
      hmap t, hmap (scaleCutoff c t)]
    exact VaryingActions.dilation_conditioned hk w n L hn hnTop hL hw t.val c t.property
  let : StandardBorelSpace (PositiveRecord k) := CodingModel.standardBorel P
  let inv (c : ℕ+) : P.DilationInverse c := by
    let R : P.phase c → PositiveRecord k := fun y =>
      ⟨reverseDilation F c y.val.val, reverse_mem_positiveTime F c y.val⟩
    refine makeInverse P c (hdiv c) (hLaw c) R ?_ ?_
    · let j : P.phase c → AffineInverseReadingsSpec.divisibilityLocus (k := k) c :=
        fun y => ⟨y.val.val, y.property⟩
      have hj : Measurable j := (hi.measurable.comp measurable_subtype_coe).subtype_mk
      exact ((AffineInverseReadings.reverseDilation_regularity F c).2.comp hj).subtype_mk
    · apply ae_reference_of_prefix P
      intro t
      have h := (VaryingActions.inverse_on_prefixes hk w n L hn hnTop hL hw
        t.val c t.property).2.1
      rw [← hmap t, hi.ae_map_iff] at h
      exact h.mono fun y hy => Subtype.ext hy
  let A : VaryingRecordsSpec.Model k hk :=
    { prefixModel := { toPrefixData := P, dilationInverse := inv, dilation_law := hLaw }
      time_eq := fun _ => rfl
      residue_eq := fun _ => rfl
      shift_eq := fun _ => rfl
      dilate_eq := fun _ _ => rfl
      readings_ae := by
        apply ae_reference_of_prefix P
        intro t
        have h := VaryingActions.ae_readings W n L hnTop hL t.val t.property
        rw [← hmap t, hi.ae_map_iff] at h
        exact h }
  refine ⟨φ, L, A, hφ, hL, ⟨hn, hnTop, ?_⟩, hmap, hjoint⟩
  intro t
  change VaryingRecordsSpec.ConvergesAt W n t.val ((M t).map i)
  rw [hmap t]
  exact hL.converges t.val t.property

theorem phases_fixed : VaryingModelSpec.phasesFixedStatement := by
  intro k hk A y
  constructor
  · rw [A.shift_eq]
    rfl
  · intro c
    rw [A.dilate_eq]
    funext j
    change (phase (oneFactors k hk) j c)⁻¹ * y.val.2.2.1 j = y.val.2.2.1 j
    rw [VaryingRecords.oneFactors_phase, inv_one, one_mul]

theorem ae_centralReading : VaryingModelSpec.centralReadingStatement :=
  fun A => AffineRealize.ae_centralReading A

end

end ShiftLimits.Mixing.VaryingModel
