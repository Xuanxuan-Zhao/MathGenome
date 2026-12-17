import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TorusFibre

open MeasureTheory
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary iid secondProcessMarginal)
open ComplexShiftLimits.EntropySpec ComplexShiftLimits.NoiseSpec ComplexShiftLimits.LatticeSpec

namespace ComplexShiftLimits.VectorSupportSpec

noncomputable section

/-- The joint law of the signal and its observation after multiplication by an
independent iid noise path. -/
def signalObservationLaw {s : ℕ} (σ : ProcessLaw (Torus s))
    (ν : ProbabilityMeasure (Torus s)) : ProcessLaw (Torus s × Torus s) :=
  ProbabilityMeasure.map (⟨(σ : Measure (Path (Torus s))).prod (iid ν : Measure (Path (Torus s))),
      inferInstance⟩ : ProbabilityMeasure (Path (Torus s) × Path (Torus s)))
    (fun sg h => (sg.1 h, sg.1 h * sg.2 h))

abbrev signalObservationLawType := type_of% @signalObservationLaw

/-- Every nonvanishing Fourier index occurs at site zero in a nonzero moment
whose other sites are strictly negative. All surviving indices, at every site,
belong to the Fourier support. -/
def survivingExponents_eq_fourierSupport : Prop :=
  ∀ {s : ℕ} (σ : ProcessLaw (Torus s)) (ν : ProbabilityMeasure (Torus s)),
    Stationary σ → processEntropy σ = 0 →
    let W := secondProcessMarginal (signalObservationLaw σ ν)
    survivingExponents W = {u | torusFourierMoment ν u ≠ 0} ∧
    ∀ u, torusFourierMoment ν u ≠ 0 →
      ∃ (F : Finset ℤ) (v : ℤ → ExponentVector s),
        (∀ h ∈ F, h < 0) ∧ v 0 = u ∧ mixedTorusMoment W (insert 0 F) v ≠ 0

/-- For fixed noise law with trivial translation stabilizer, the orbit map has
a continuous inverse. The signal and the noise are determined by the observed
path, in its completed observation field. -/
def recoverSignalAndNoise : Prop :=
  ∀ {s : ℕ} (σ : ProcessLaw (Torus s)) (ν : ProbabilityMeasure (Torus s)),
    Stationary σ → processEntropy σ = 0 → torusStabilizer ν = {1} →
    let μ := signalObservationLaw σ ν
    let P : Measure (Path (Torus s × Torus s)) := μ
    let X : Path (Torus s × Torus s) → Path (Torus s) := fun x h => (x h).2
    (∃ e : Torus s ≃ₜ Set.range (fun a => rotateTorusLaw a ν),
      ∀ a, (e a : ProbabilityMeasure (Torus s)) = rotateTorusLaw a ν) ∧
    @Measurable _ _ (observedField P X Set.univ) _ (fun x h => (x h).1) ∧
    @Measurable _ _ (observedField P X Set.univ) _ (fun x h => ((x h).1)⁻¹ * (x h).2)

end
end ComplexShiftLimits.VectorSupportSpec
