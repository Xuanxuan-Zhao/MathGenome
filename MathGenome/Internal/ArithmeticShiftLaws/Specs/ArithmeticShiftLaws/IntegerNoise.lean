import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RotatedProduct
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LawOrbit
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimePowerTranslate
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.VectorRecovery
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelRecovery

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.IntegerNoiseSpec

open CoreSpec RetainedModuleSpec ShiftLawSpec RotatedProductSpec
open BackgroundSpec RotatedScaleSpec CharacterDataSpec ComponentFrequencySpec
open OrbitCoordinatesSpec PrimeIncrementsSpec LawOrbitSpec
open ResidueSpecs

noncomputable section

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

abbrev SiteIndex {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W) :=
  Fin (Fintype.card (Retained D G))

abbrev Sample (J : Type) (m r : ℕ) := RotatedProductSpec.Joint J m r

def vector {J : Type} {m r : ℕ} (x : Sample J m r) : Path (RotatedProductSpec.Coordinates m r) :=
  fun h => (x.2 h).2.1

def rotated {J : Type} {m r : ℕ} (x : Sample J m r) : Path (RotatedProductSpec.Coordinates m r) :=
  fun h => (x.2 h).2.2.2.1

def readings {J : Type} {m r : ℕ} (x : Sample J m r) : Path (RotatedProductSpec.Readings r) :=
  fun h => (x.2 h).2.2.2.2

/-- The observed path recovers the conditional laws given the whole background. -/
def ObservedConclusion {J : Type} {m r : ℕ} {F : Type*} [MeasurableSpace F]
    (P : ProbabilityMeasure (Sample J m r)) (X : Sample J m r → Path F) : Prop :=
  ∃ K : Sample J m r → Path (ProbabilityMeasure F),
    RecoveryBridgeSpecs.RealizationProduct P (expandBackground ∘ Prod.fst) X K ∧
    ∃ k : Path F → Path (ProbabilityMeasure F),
      KernelRecoverySpecs.RecoveredKernel (P.map X) k ∧
      K =ᵐ[P.toMeasure] k ∘ X ∧
      kernelField P K = remotePast P X ∧ kernelField P K = remoteFuture P X

/-- The range inherits commutativity from the source algebra. -/
@[instance_reducible]
def imageCommRing {B E : Type*} [CommRing B] [Algebra ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] (S : Submodule B E) : CommRing (imageAlgebra S) :=
  { (inferInstance : Ring (imageAlgebra S)) with
    mul_comm := fun x y => by
      obtain ⟨a, rfl⟩ := (actionHom S).rangeRestrict_surjective x
      obtain ⟨b, rfl⟩ := (actionHom S).rangeRestrict_surjective y
      rw [← map_mul, ← map_mul, mul_comm a b] }

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
  {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W) (V : ℕ → A)
  {m r : ℕ}

/-- The prime-power solution on the support module, with the rotations restored. -/
def CommonNoise (b : Module.Basis (Fin m) ℂ (M D G V))
    (C : Nat.Primes → Torus D G) (P : ProbabilityMeasure (Sample (SiteIndex D G) m r)) : Prop :=
  let E := RotatedProductSpec.Coordinates m r
  let J := SiteIndex D G
  let e : Retained D G ≃ J := Fintype.equivFin _
  let T : Sample J m r → ℤ → (B D G)ˣ :=
    fun x h => scalarUnits D G (fun j => x.1.2.2 h (e j))
  ∃ (act : B D G →+* Module.End ℂ (M D G V))
    (_ : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (M₀ : Module (B D G) E),
    letI := M₀
    ∃ tower : IsScalarTower ℂ (B D G) E,
      letI := tower
      (∀ (g : (B D G)ˣ) (y : E), (g : B D G) • y = ScaleEquationSpec.coordinateAction b act g y) ∧
      ∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
        (ρ : Base → ProbabilityMeasure E),
        HasLocalProduct P rotated ρ ∧
        ∃ S : Submodule (B D G) E,
          (∀ᵐ z ∂baseMeasure, SupportModuleSpec.supportModule (B D G) (ρ z : Measure E) = S) ∧
          (S = ⊥ → ∀ᵐ x ∂P.toMeasure, ∀ h : ℤ, vector x h = 0) ∧
          (S ≠ ⊥ →
            let D' := imageAlgebra S
            letI := imageCommRing S
            let A' : UnitCocycleSpec.PrimePowerLabels D' :=
              mapLabels (actionHom S).rangeRestrict.toRingHom (primePowerLabels D G hH hOne C)
            letI : MeasurableSpace D'ˣ := borel D'ˣ
            ∃ (ν : ProbabilityMeasure S) (K : Subgroup D'ˣ) (hK : K.Normal),
            letI := hK
            ∃ (a d : ℕ)
              (q : D'ˣ ⧸ K ≃ₜ* Multiplicative (GStar a d))
              (γ : ℝ →+ GStar a d)
              (ψ : profiniteIntValueˣ →* Multiplicative (GStar a d))
              (F : profiniteIntValue → GStar a d),
              (∀ g : D'ˣ, g ∈ K ↔ LawOrbitSpec.translate D' ν (g : D') = ν) ∧
              IsCompact (K : Set D'ˣ) ∧
              Continuous γ ∧ FactorsThroughResidue ψ ∧ energy q A' γ ψ < ⊤ ∧
              Measurable F ∧ TendstoInMeasure haarValue (compensatedSum q A' γ ψ) atTop F ∧
              let f := CompensatedSeriesSpec.translate γ ψ F
              SatisfiesAdditiveRescaling q A' f ∧
              (∃ g : Base → D'ˣ, Measurable g ∧
                ∀ᵐ z ∂baseMeasure, unitClass q (g z) = f z) ∧
              ∀ g : Base → D'ˣ, Measurable g →
                (∀ᵐ z ∂baseMeasure, unitClass q (g z) = f z) →
                (∀ᵐ z ∂baseMeasure, (ρ z : Measure E) =
                  Measure.map Subtype.val (LawOrbitSpec.translate D' ν (g z : D') : Measure S)) ∧
                ∃ noise : Sample J m r → Path S,
                  Measurable noise ∧
                  IndepFun noise (Prod.fst : Sample J m r → Point J) P.toMeasure ∧
                  iIndepFun (fun h x => noise x h) P.toMeasure ∧
                  (∀ h, P.map (fun x => noise x h) = ν) ∧
                  ∀ᵐ x ∂P.toMeasure, ∀ h : ℤ,
                    rotated x h = ((g (localBase x.1 h) : D') • noise x h : S).val ∧
                    vector x h =
                      (((imageUnit S (T x h) : D') * (g (localBase x.1 h) : D')) •
                        noise x h : S).val)

end Algebra

set_option synthInstance.maxSize 1024 in
/-- Common noise along a prescribed shift limit. Supplied frequencies are used
throughout. Concentration of the centred residuals suffices when all
characters are admissible. -/
def integerNoiseStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset Nat.Primes) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative V → StableSpanSpec.IsStablePrimeSet V (Q.image (fun p : Nat.Primes => p.val)) →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p : Nat.Primes => p.val)) →
    IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p : Nat.Primes => p.val)) n) →
    ∀ (r m : ℕ) (b : Module.Basis (Fin m) ℂ (M D G V))
      (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
    (hN : IsCutoffSequence (fun j => (N j : ℕ))) →
    PhaseClassSpec.IsTight _ hN (fun j => observe V (L j)) →
    ∀ (default : RotatedProductSpec.Readings r) (ν₀ : ProcessLaw (RotatedProductSpec.Readings r)),
    IsOrdinaryShiftLimitAlong default (ScaleReadingsSpec.linearScaleReadings V L) N ν₀ →
    let J := SiteIndex D G
    let e : Retained D G ≃ J := Fintype.equivFin _
    let v : J → CompletePhase := fun i => completePhase (RetainedModuleSpec.phase D G (e.symm i))
    ∀ (given : Option (ℕ → Retained D G → ℝ)),
    (match given with
      | none => APhaseEstimatesSpec.PhaseInverseEstimate
      | some t => HasPolynomialFrequencyGrowth N t ∧
        ∀ i : J, FixedCharacterDistance N (fun _ => v i) (fun j => t j (e.symm i))) →
    ∃ (φ : ℕ → ℕ) (t : ℕ → Retained D G → ℝ) (C : Nat.Primes → Torus D G)
      (Γ : Submodule ℤ (CharacterExponent J)) (a : ApproximationData m r)
      (d : {u : MixedExponent J // u.1 ∈ Γ} → CharacterComparison)
      (P : ProbabilityMeasure (Sample J m r)),
      StrictMono φ ∧ HasPolynomialFrequencyGrowth (N ∘ φ) t ∧
      (∀ t₀, given = some t₀ → t = t₀ ∘ φ ∧ Γ = ⊤) ∧
      (∀ p : Nat.Primes, Tendsto (fun j => rotationPhase D G t j p) atTop (𝓝 (C p))) ∧
      let tFin := fun j i => t j (e.symm i)
      let w := removeComponentFrequencies v tFin
      let X := fun j n k => RestrictedApproxSpec.rotatedXi D G V L (φ j) n (b k)
      let mixed := fun (u : MixedExponent J) j => mixedCharacter (w j)
        (fun i => completePhase (a.phase j i)) u
      a.Valid (fun j => (N (φ j) : ℕ)) X ∧
      (∀ u, IsCharacterComparisonAlong (N ∘ φ) (mixed u.val) (d u) ∧
        ∃ R : ℝ, ∀ j, |(d u).frequency j| ≤ R) ∧
      Tendsto (fun j => RotatedProductSpec.empirical (N (φ j)) (tFin j) (w j) (a.phase j)
        (fun n => ((fun k => xi D G V L (φ j) n (b k)), X j n,
          (fun k => rotatedObservation D G V (L ∘ φ) t j n (b k)),
          ScaleReadingsSpec.linearScaleReadings V L (φ j) n)) default) atTop (𝓝 P) ∧
      P.map readings = ν₀ ∧
      (∀ᵐ x ∂P.toMeasure, ∀ h : ℤ, ∀ c d : ℕ+,
        readings x h c d = ScaleDecodeSpec.decode D G V Q c d (localBase x.1 h).1
          (b.constr ℂ (vector x h))) ∧
      ((APhaseEstimatesSpec.PhaseResidualFactorization ∨
        (Γ = ⊤ ∧ ∀ u, ∃ c : Circle,
          RestrictedAdmissibleSpec.ConcentratesAt (N ∘ φ) (residualPhase (d u) (mixed u.val)) c)) →
        CommonNoise D G V b C P ∧ ObservedConclusion P readings)

end
end ArithmeticShiftLaws.IntegerNoiseSpec
