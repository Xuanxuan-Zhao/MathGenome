import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CharacterOrbits
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.IidErgodicProduct

open MeasureTheory

namespace ComplexShiftLimits.JointErgodicSpec

noncomputable section

open JointModelSpec TopLawSpec CharacterOrbitsSpec
local notation "Path" => ShiftSpec.Path
local notation "Torus" => NoiseSpec.Torus

variable {s b l : ℕ} (a : JointModelData s b l)

def row : Fin (b + l) → PhaseModel :=
  Fin.append (fun i => .fixed (a.t i) (a.η i)) (fun i => .moving (a.degree i) (a.β i))

def degrees (i : Fin (b + l)) : ℕ := (row a i).degree

abbrev FullDepth : ResidueFourierSpec.Depth := fun _ => none

abbrev Base := Background FullDepth (degrees a)

def topSeeds (_a : JointModelData s b l) : Measure (ℝ × Torus (b + l)) :=
  (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (Measure.pi fun _ => haar)

def sampleTops (x : ℝ × Torus (b + l)) : Torus (b + l) :=
  fun i => (row a i).sampleTop x.1 (x.2 i)

def topLaw : Measure (Torus (b + l)) := (topSeeds a).map (sampleTops a)

/-- The leading differences of the polynomial contribution in the original sampler. -/
def inputTops (x : JointModelSample a) : Torus (b + l) :=
  fun i => TopCoordinatesSpec.leadingDifference (degrees a i)
    (fun h => jointPhaseWord a x.2.1.1 x.2.1.2 h i)

abbrev Raw := Base a × Path (Torus (b + l))

def rawLaw : Measure (Raw a) :=
  IidErgodicProduct.Specs.law (backgroundMeasure FullDepth (degrees a))
    (jointNoiseLaw a : Measure (Torus (b + l)))

def rawShift (T : Torus (b + l)) : Raw a → Raw a :=
  IidErgodicProduct.Specs.shift (backgroundShift T)

/-- The base observed word from the frozen binomial coefficients. -/
def frozenWord (residue : ResidueFourierSpec.Residues FullDepth → ResidueSpec.ProfiniteInt)
    (T : Torus (b + l)) (x : Raw a) : Path (Torus (b + l)) :=
  fun h i => (ResidueSpec.localFactorPath (a.χ i) (a.w i) (residue x.1.1) h *
    TopCoordinatesSpec.binomialPhase (coefficients T x.1.2 i) h) * x.2 h i

def frozenProjectedLaw (residue : ResidueFourierSpec.Residues FullDepth → ResidueSpec.ProfiniteInt)
    (T : Torus (b + l)) : ShiftSpec.ProcessLaw (Torus (b + l)) := by
  letI : IsProbabilityMeasure (ResidueFourierSpec.haar FullDepth) :=
    (Measure.isProbabilityMeasure_map_iff
      ((continuous_pi fun q : ResidueFourierSpec.Modulus FullDepth =>
        OrdinaryV89.ProfiniteInt.continuous_residue q.val).subtype_mk _).measurable.aemeasurable).2
      inferInstance
  have : IsProbabilityMeasure (rawLaw a) := by
    unfold rawLaw IidErgodicProduct.Specs.law backgroundMeasure
    infer_instance
  exact ProbabilityMeasure.map (⟨rawLaw a, inferInstance⟩ : ProbabilityMeasure (Raw a)) (frozenWord a residue T)

abbrev Tag := LatticeSpec.torusKernel a.basis

def liftedRawLaw : Measure (Raw a × Path (Tag a)) :=
  IidErgodicProduct.Specs.law (rawLaw a) (LatticeKernelSpec.torusKernelHaar a.basis : Measure (Tag a))

def frozenLiftedLaw (residue : ResidueFourierSpec.Residues FullDepth → ResidueSpec.ProfiniteInt)
    (T : Torus (b + l)) : ShiftSpec.ProcessLaw (Torus s) :=
  LatticeKernelSpec.torusLiftLaw a.basis (frozenProjectedLaw a residue T)

def topIndependenceStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l), IsUnnormalizedJointModel a →
    ∀ᵐ T ∂topLaw a, IndependentTops (degrees a) T

def topDichotomyStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l),
    (l = 0 ∧ (∀ i, a.t i = 0) → ∃ T, topLaw a = Measure.dirac T) ∧
    (¬ (l = 0 ∧ (∀ i, a.t i = 0)) → NullSingletonClass (topLaw a))

/-- Joint law identity realizing the frozen model as the conditional law at the top.
The two sides retain the top but integrate out the position used to generate it. -/
def frozenWordLawStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l)
    (e : ResidueFourierSpec.Residues FullDepth ≃+ ResidueSpec.ProfiniteInt),
    MeasurePreserving e (ResidueFourierSpec.haar FullDepth) ResidueSpec.residueHaar →
    (∀ z, e (ResidueFourierSpec.project FullDepth z) = z) →
    ((jointModelInputLaw a : Measure (JointModelSample a)).map
      (fun x => (inputTops a x, (jointProjectedSample a x).2.2))) =
    ((topLaw a).prod (rawLaw a)).map (fun x => (x.1, frozenWord a e x.1 x.2))

def frozenErgodicityStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l), IsUnnormalizedJointModel a →
    ∀ (e : ResidueFourierSpec.Residues FullDepth ≃+ ResidueSpec.ProfiniteInt),
    MeasurePreserving e (ResidueFourierSpec.haar FullDepth) ResidueSpec.residueHaar →
    (∀ z, e (ResidueFourierSpec.project FullDepth z) = z) →
    ∀ᵐ T ∂topLaw a,
      Ergodic (backgroundShift (d := FullDepth) (k := degrees a) T)
        (backgroundMeasure FullDepth (degrees a)) ∧
      Ergodic (rawShift a T) (rawLaw a) ∧
      Ergodic (IidErgodicProduct.Specs.shift (A := Tag a) (rawShift a T)) (liftedRawLaw a) ∧
      Ergodic ShiftSpec.shift (frozenProjectedLaw a e T : Measure (Path (Torus (b + l)))) ∧
      Ergodic ShiftSpec.shift (frozenLiftedLaw a e T : Measure (Path (Torus s)))

end
end ComplexShiftLimits.JointErgodicSpec
