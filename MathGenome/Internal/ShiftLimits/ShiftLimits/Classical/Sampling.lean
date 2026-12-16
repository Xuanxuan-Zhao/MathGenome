import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Sampling
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPadicRoots

open MeasureTheory ProbabilityTheory Set

namespace ShiftLimits.Classical.Sampling

open OrdinaryV89 LocalUniformity.Compatible

theorem uniformInput : Specs.ShiftLimits.Classical.Sampling.uniformInput := by
  constructor
  simp [Specs.OrdinaryV89.ApSampling.unitLaw]

theorem dyadicCells : Specs.ShiftLimits.Classical.Sampling.dyadicCells := ApSampling.dyadicCells

theorem dyadicConvention : Specs.ShiftLimits.Classical.Sampling.dyadicConvention := ApSampling.dyadicConvention

theorem independentFairDigits : Specs.ShiftLimits.Classical.Sampling.independentFairDigits :=
  ApSampling.independentFairDigits

theorem binaryReconstruction : Specs.ShiftLimits.Classical.Sampling.binaryReconstruction := ApSampling.binaryReconstruction

theorem independentUniformStreams : Specs.ShiftLimits.Classical.Sampling.independentUniformStreams :=
  ApSampling.independentUniformStreams

theorem countablyManyUniforms : Specs.ShiftLimits.Classical.Sampling.countablyManyUniforms := by
  obtain ⟨hmeas, hmem, _, hindep, hlaw⟩ :=
    independentUniformStreams Nat.pairEquiv Nat.pairEquiv.injective
  exact ⟨hmeas, hmem, hindep, hlaw⟩

theorem countableSampling : Specs.ShiftLimits.Classical.Sampling.countableSampling := ApSampling.countableSampling

theorem finiteSampling : Specs.ShiftLimits.Classical.Sampling.finiteSampling := ApSampling.finiteSampling

theorem independentSamples : Specs.ShiftLimits.Classical.Sampling.independentSamples := ApSampling.independentSamples

theorem independentFiniteSamples : Specs.ShiftLimits.Classical.Sampling.independentFiniteSamples := by
  intro ι positions hinj m w hw hsum
  open Specs.OrdinaryV89.ApSampling in
  let F (i : ι) : ℝ → Fin (m i + 1) := sampleFinite (w i)
  obtain ⟨hmeas, _, _, hindep, hlaw⟩ := independentUniformStreams positions hinj
  have hF (i : ι) : Measurable (F i) := (finiteSampling (w i) (hw i) (hsum i)).1
  refine ⟨fun i => (hF i).comp (hmeas i), hindep.comp F hF, ?_⟩
  intro i a
  change ((Specs.OrdinaryV89.ApSampling.unitLaw.map
    (F i ∘ Specs.OrdinaryV89.ApSampling.uniformStream positions i)) {a}) = _
  rw [← Measure.map_map (hF i) (hmeas i), hlaw]
  exact ((finiteSampling (w i) (hw i) (hsum i)).2 a).2

theorem independentPrimeDigits : Specs.ShiftLimits.Classical.Sampling.independentPrimeDigits :=
  ApSampling.independentPrimeDigits

theorem primeDigitSampling : Specs.ShiftLimits.Classical.Sampling.primeDigitSampling := ApResidueLaws.digitSampling

theorem primeHaarSamples : Specs.ShiftLimits.Classical.Sampling.primeHaarSamples := by
  obtain ⟨X, e, hmeas, hindep, hmass, hprefix, hpres⟩ := primeDigitSampling
  have hlaw := ApResidueLaws.coordinateLaws.2
  let μ := Specs.OrdinaryV89.ApSampling.unitLaw
  let Z (x : ℝ) (p : Nat.Primes) := e p (fun n => X (p, n) x)
  have hm (p : Nat.Primes) : Measurable (fun x => Z x p) :=
    (measurable_pi_apply p).comp hpres.measurable
  have hz (p : Nat.Primes) : μ.map (fun x => Z x p) = haar p.val := by
    change μ.map (Function.eval p ∘ Z) = haar p.val
    rw [← Measure.map_map (measurable_pi_apply p) hpres.measurable, hpres.map_eq]
    exact hlaw p
  refine ⟨X, e, hmeas, hindep, hmass, hprefix, hm, ?_, hz⟩
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hm).2
  calc
    μ.map Z = ProfiniteInt.haar := hpres.map_eq
    _ = Measure.infinitePi (fun p => μ.map (fun x => Z x p)) :=
      congrArg Measure.infinitePi (funext hz).symm

theorem digitLawHaar : Specs.ShiftLimits.Classical.Sampling.digitLawHaar := ApPadic.digitLawHaar

theorem prefixResidueBijective : Specs.ShiftLimits.Classical.Sampling.prefixResidueBijective := ApPadic.prefixResidueBijective

theorem haarProbability : Specs.ShiftLimits.Classical.Sampling.haarProbability := ApPadic.haarProbability

theorem cylinderMass : Specs.ShiftLimits.Classical.Sampling.cylinderMass := ApPadic.cylinderMass

theorem haarInvariance : Specs.ShiftLimits.Classical.Sampling.haarInvariance := ApResidueLaws.localInvariance

theorem compatibleResidues : Specs.ShiftLimits.Classical.Sampling.compatibleResidues :=
  ⟨ApPadic.residueCompatible, ApPadic.residueExistsUnique, ApPadic.residueOperations,
    ApPadic.integerEmbedding, fun p _ m z => map_intCast (residue p m) z, ApPadic.domain⟩

theorem unitDecomposition : Specs.ShiftLimits.Classical.Sampling.unitDecomposition := ApPadic.unitDecomposition

theorem localValuation : Specs.ShiftLimits.Classical.Sampling.localValuation :=
  ⟨ApPadic.valuationDigits, ApPadic.valuationResidue, ApPadic.valuationMul,
    ApPadic.valuationZero, ApPadic.fractionValuation, fun _ _ => Padic.addValuation.map_zero⟩

theorem singletonNull : Specs.ShiftLimits.Classical.Sampling.singletonNull := ApPadicRoots.singletonNull

theorem finiteRoots : Specs.ShiftLimits.Classical.Sampling.finiteRoots := ApPadicRoots.finiteRoots

theorem polynomialNull : Specs.ShiftLimits.Classical.Sampling.polynomialNull := ApPadicRoots.polynomialNull

theorem congruenceMass : Specs.ShiftLimits.Classical.Sampling.congruenceMass := ApPadicRoots.congruenceMass

theorem congruenceLimit : Specs.ShiftLimits.Classical.Sampling.congruenceLimit := by
  intro p _ d P hP
  have hlim := Results.rootProportionLimit p d P hP
  exact ⟨hlim.congr (fun m => (congruenceMass p d P m).symm), hlim,
    ApPadicRoots.rootProportionLimit p d P hP⟩

end ShiftLimits.Classical.Sampling
