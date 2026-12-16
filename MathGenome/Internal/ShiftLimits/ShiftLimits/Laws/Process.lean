import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits

noncomputable section

-- The definitions are shared with independent downstream Specs.
abbrev Path := @ProcessSpec.Path
abbrev ProcessLaw := @ProcessSpec.ProcessLaw
abbrev shift := @ProcessSpec.shift
abbrev Stationary := @ProcessSpec.Stationary
abbrev word := @ProcessSpec.word
abbrev wordLaw := @ProcessSpec.wordLaw
abbrev finiteProjection := @ProcessSpec.finiteProjection
abbrev finiteMarginal := @ProcessSpec.finiteMarginal
abbrev marginal := @ProcessSpec.marginal
abbrev JointPath := @ProcessSpec.JointPath
abbrev JointLaw := @ProcessSpec.JointLaw
abbrev jointPath := @ProcessSpec.jointPath
abbrev componentPath := @ProcessSpec.componentPath
abbrev processMarginal := @ProcessSpec.processMarginal
abbrev IsStationaryJoining := @ProcessSpec.IsStationaryJoining
abbrev pairPaths := @ProcessSpec.pairPaths
abbrev firstProcessMarginal := @ProcessSpec.firstProcessMarginal
abbrev secondProcessMarginal := @ProcessSpec.secondProcessMarginal
abbrev IsStationaryJoining₂ := @ProcessSpec.IsStationaryJoining₂
abbrev iid := @ProcessSpec.iid
abbrev circleExp := @ProcessSpec.circleExp
abbrev rotateLaw := @ProcessSpec.rotateLaw
abbrev circleHaar := @ProcessSpec.circleHaar
abbrev uniformPrefix := @ProcessSpec.uniformPrefix
abbrev shiftedRow := @ProcessSpec.shiftedRow
abbrev empiricalLaw := @ProcessSpec.empiricalLaw
abbrev empiricalWordLaw := @ProcessSpec.empiricalWordLaw
abbrev circleRow := @ProcessSpec.circleRow
abbrev WeakConverges := @ProcessSpec.WeakConverges
abbrev IsShiftLimitAlong := @ProcessSpec.IsShiftLimitAlong
abbrev IsOrdinaryShiftLimit := @ProcessSpec.IsOrdinaryShiftLimit

@[fun_prop]
theorem measurable_shift {E : Type*} [MeasurableSpace E] :
    Measurable (shift : Path E → Path E) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i + 1)

@[fun_prop]
theorem continuous_shift {E : Type*} [TopologicalSpace E] :
    Continuous (shift : Path E → Path E) :=
  continuous_pi fun i => continuous_apply (i + 1)

theorem stationary_iff_measurePreserving {E : Type*} [MeasurableSpace E]
    (μ : ProcessLaw E) :
    Stationary μ ↔ MeasurePreserving shift (μ : Measure (Path E)) (μ : Measure (Path E)) :=
  ⟨fun h => ⟨measurable_shift, congrArg ProbabilityMeasure.toMeasure h⟩,
    fun h => Subtype.ext h.map_eq⟩

@[fun_prop]
theorem measurable_word {E : Type*} [MeasurableSpace E] (m : ℕ) :
    Measurable (word m : Path E → Fin m → E) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply ((i : ℕ) : ℤ)

@[fun_prop]
theorem measurable_finiteProjection {E : Type*} [MeasurableSpace E] (H : Finset ℤ) :
    Measurable (finiteProjection H : Path E → H → E) :=
  measurable_pi_iff.mpr fun h => measurable_pi_apply (h : ℤ)

@[fun_prop]
theorem measurable_jointPath {ι : Type*} {E : ι → Type*} [∀ a, MeasurableSpace (E a)] :
    Measurable (jointPath : (∀ a, Path (E a)) → JointPath E) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
    (measurable_pi_apply i).comp (measurable_pi_apply a)

@[fun_prop]
theorem measurable_componentPath {ι : Type*} {E : ι → Type*}
    [∀ a, MeasurableSpace (E a)] (a : ι) :
    Measurable (componentPath a : JointPath E → Path (E a)) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply a).comp (measurable_pi_apply i)

@[fun_prop]
theorem measurable_pairPaths {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] :
    Measurable (fun p : Path E × Path F => pairPaths p.1 p.2) :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

@[simp]
theorem marginal_iid {E : Type*} [MeasurableSpace E] (ν : ProbabilityMeasure E) (i : ℤ) :
    marginal i (iid ν) = ν :=
  Subtype.ext (Measure.infinitePi_map_eval (fun _ : ℤ => (ν : Measure E)) i)

theorem stationary_iid {E : Type*} [MeasurableSpace E] (ν : ProbabilityMeasure E) :
    Stationary (iid ν) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun i => i + 1
      invFun := fun i => i - 1
      left_inv := fun i => by
        change i + 1 - 1 = i
        omega
      right_inv := fun i => by
        change i - 1 + 1 = i
        omega }
  apply Subtype.ext
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => (ν : Measure E)) e.symm
  change (Measure.infinitePi (fun _ : ℤ => (ν : Measure E))).map shift =
    Measure.infinitePi (fun _ : ℤ => (ν : Measure E))
  have hreindex : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => E) e.symm :
      Path E → Path E) = shift := by
    funext x i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp [shift, ProcessSpec.shift, e]
  rwa [hreindex] at h

@[fun_prop]
theorem measurable_shiftedRow {E : Type*} [MeasurableSpace E] (a : Path E) :
    Measurable (shiftedRow a) :=
  measurable_of_countable _

theorem empiricalWordLaw_eq_map {E : Type*} [MeasurableSpace E] (a : Path E)
    (N : ℕ+) (m : ℕ) :
    empiricalWordLaw a N m = (uniformPrefix N).map (fun n (i : Fin m) => a ((n : ℤ) + (i : ℕ))) := by
  apply Subtype.ext
  exact Measure.map_map (measurable_word m) (measurable_shiftedRow a)

theorem weakConverges_iff : ProcessSpec.weakConvergesIffStatement :=
  fun _ _ _ => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

end

end ShiftLimits
