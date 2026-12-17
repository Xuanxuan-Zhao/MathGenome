import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LargeFactors

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.JointPartitionsSpec

open ShiftSpec NoiseSpec LargeFactorsSpec
open ShiftLimits.ListsSpec ShiftLimits.BinLawsSpec

noncomputable section

instance lengthSequenceSeparable : TopologicalSpace.SeparableSpace LengthSequence := by
  classical
  let trunc (s : Finset ℕ) (v : ℕ → ℝ) : LengthSequence :=
    ∑ i ∈ s, lp.single 1 i (v i)
  let A : Set LengthSequence := ⋃ s : Finset ℕ, Set.range (trunc s)
  have hA : TopologicalSpace.IsSeparable A := by
    apply TopologicalSpace.IsSeparable.iUnion
    intro s
    apply TopologicalSpace.isSeparable_range
    exact continuous_finsetSum s fun i _ =>
      (lp.singleContinuousAddMonoidHom (fun _ : ℕ => ℝ) 1 i).continuous.comp
        (continuous_apply i)
  have hD : Dense A := by
    intro a
    apply mem_closure_of_tendsto (lp.hasSum_single (by simp) a)
    exact Eventually.of_forall fun s => mem_iUnion.mpr ⟨s, a, rfl⟩
  exact TopologicalSpace.isSeparable_univ_iff.mp (hD.closure_eq ▸ hA.closure)


/-- A finite window is sampled at one common integer, with one copy of the
limiting marginal for each distinct site. -/
def windowLaw {E : Type*} [MeasurableSpace E] {k : ℕ}
    (F : Positive → ℤ → E) (N : Positive) (h : Fin k → ℤ) :
    ProbabilityMeasure (Fin k → E) :=
  (uniformPrefix N).map fun n : ℕ => fun i => F N ((n : ℤ) + h i)

/-- Independent copies indexed by the sites of the window. -/
def independentWindow {E : Type*} [MeasurableSpace E] (k : ℕ)
    (ν : ProbabilityMeasure E) : ProbabilityMeasure (Fin k → E) :=
  ⟨Measure.infinitePi (fun _ : Fin k => (ν : Measure E)), inferInstance⟩

def jointClosedLargeFactorsStatement : Prop :=
  ∀ {k : ℕ} (h : Fin k → ℤ), Function.Injective h →
    ∀ (multiplicities : Bool) (δ : ℝ), 0 < δ →
      Tendsto (fun N => windowLaw
        (fun M m => closedFactorLengths multiplicities δ M m.toNat) N h) atTop
        (𝓝 (independentWindow k (NoiseSpec.poissonDirichletOne.map
          (PartitionCountsSpec.truncateLengthsClosed δ))))

def jointLargeFactorCountsStatement : Prop :=
  ∀ {k : ℕ} (h : Fin k → ℤ), Function.Injective h →
    ∀ (multiplicities : Bool) (δ : ℝ) (r : ℕ) (B : Fin r → Set ℝ),
      0 < δ → δ < 1 → IsBinning δ B → ∀ x : Fin k → Fin r → ℕ,
        Tendsto (fun N => (windowLaw (fun M m => stickBinCounts B
          (factorLengths multiplicities M m.toNat)) N h : Measure (Fin k → Fin r → ℕ)).real {x})
          atTop (𝓝 (∏ i, stickPointMass B (x i)))

def scalarStepIidStatement : Prop :=
  ∀ (K : PartSize → Circle), IsIntervalStepMark K →
    Tendsto (fun N => empiricalLaw (stepPhase K N).circleExtend N) atTop
      (𝓝 (ShiftLimits.ProcessSpec.iid (stepNoiseLaw K)))

def vectorStepIidStatement : Prop :=
  ∀ (l : ℕ) (K : PartSize → Torus l), IsIntervalStepMark K →
    Tendsto (fun N => empiricalLaw
      (fun m i => (stepPhase (fun x => K x i) N).circleExtend m) N) atTop
      (𝓝 (ShiftLimits.ProcessSpec.iid (stepNoiseLaw K)))

abbrev windowLawType := type_of% @windowLaw
abbrev independentWindowType := type_of% @independentWindow

end

end ComplexShiftLimits.JointPartitionsSpec
