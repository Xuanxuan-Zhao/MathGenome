import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalProducts
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GroupDescent

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.RationalNoiseSpec

open CoreSpec ResidueSpecs RetainedModuleSpec ScaleReadingsSpec
open PartialDilationsSpec ExtendedOrbitSpec RotatedScaleSpec
open RationalProductsSpec OrbitCoordinatesSpec PrimeIncrementsSpec LawOrbitSpec

noncomputable section

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

abbrev Readings (r : ℕ) := ℕ+ → ℕ+ → Fin r → ℂ

abbrev Fraction := {s : ℚ // 0 ≤ s ∧ s < 1}

def site (j : ℤ) (s : Fraction) : ℚ := (j : ℚ) + s.val

def readingsEmpirical {A : Type*} [CommRing A] [Algebra ℂ A] {r : ℕ}
    (V : ℕ → A) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (N : ℕ → ℕ+) (i : ℕ) :
    ProbabilityMeasure (ℚ → Readings r) :=
  (uniformPrefix (N i : ℕ) (N i).pos).map fun n s c d =>
    primitiveReading 0 (observe V (L i)) s c d (n : ℤ)

variable {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
  {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ}

def readings (x : RationalSample D G m r) (s : ℚ) : Readings r := (x.2 s).1

def vector (x : RationalSample D G m r) (s : ℚ) : ScaleEquationSpec.Coordinates m r :=
  (x.2 s).2.1

def rotated (x : RationalSample D G m r) (s : ℚ) : ScaleEquationSpec.Coordinates m r :=
  (x.2 s).2.2.1

def observed (x : RationalSample D G m r) : Path (Fraction → Readings r) :=
  fun j s => readings x (site j s)

def background (x : RationalSample D G m r) : Path (Space × (Fraction → Torus D G)) :=
  fun j => ((translateValue j x.1.1, x.1.2), fun s => (x.2 (site j s)).2.2.2)

/-- The same positive-line translate gives the laws at integer and nonintegral
sites. The additive constant is kept explicit and is shared by all sites. -/
def CommonRationalNoise (V : ℕ → A) (b : Module.Basis (Fin m) ℂ (M D G V))
    (C : Nat.Primes → Torus D G) (P : ProbabilityMeasure (RationalSample D G m r))
    (ρ : Kernel Space (ScaleEquationSpec.Coordinates m r)) : Prop :=
  let E := ScaleEquationSpec.Coordinates m r
  ∃ (act : B D G →+* Module.End ℂ (M D G V))
    (_ : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (modE : Module (B D G) E),
    letI := modE
    ∃ tower : IsScalarTower ℂ (B D G) E,
      letI := tower
      (∀ (g : (B D G)ˣ) (y : E),
        (g : B D G) • y = ScaleEquationSpec.coordinateAction b act g y) ∧
      ∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
        (S : Submodule (B D G) E),
        let positive := ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))
        (∀ᵐ z ∂positive, SupportModuleSpec.supportModule (B D G) (ρ z) = S) ∧
        (S = ⊥ → (∀ᵐ z ∂positive, ρ z = Measure.dirac 0) ∧
          ∀ᵐ x ∂(P : Measure (RationalSample D G m r)), ∀ s : ℚ, vector x s = 0) ∧
        (S ≠ ⊥ →
          let D' := imageAlgebra S
          let labels :=
            mapLabels (actionHom S).rangeRestrict.toRingHom (primePowerLabels D G hH hOne C)
          letI : MeasurableSpace D'ˣ := borel D'ˣ
          ∃ (ν : ProbabilityMeasure S) (K : Subgroup D'ˣ) (hK : K.Normal),
            letI := hK
            ∃ (a d : ℕ) (q : D'ˣ ⧸ K ≃ₜ* Multiplicative (GStar a d))
              (γ : ℝ →+ GStar a d)
              (ψ : profiniteIntValueˣ →* Multiplicative (GStar a d))
              (F : profiniteIntValue → GStar a d) (k : GStar a d),
              (∀ g : D'ˣ, g ∈ K ↔ LawOrbitSpec.translate D' ν (g : D') = ν) ∧
              IsCompact (K : Set D'ˣ) ∧ Continuous γ ∧ FactorsThroughResidue ψ ∧
              energy q labels γ ψ < ⊤ ∧ Measurable F ∧
              TendstoInMeasure haarValue (compensatedSum q labels γ ψ) atTop F ∧
              let f := fun z => CompensatedSeriesSpec.translate γ ψ F z + k
              (∃ g : Space → D'ˣ, Measurable g ∧
                ∀ᵐ z ∂positive, unitClass q (g z) = f z) ∧
              ∀ g : Space → D'ˣ, Measurable g →
                (∀ᵐ z ∂positive, unitClass q (g z) = f z) →
                (∀ᵐ z ∂positive, ρ z =
                  Measure.map Subtype.val (LawOrbitSpec.translate D' ν (g z : D') : Measure S)) ∧
                ∃ noise : RationalSample D G m r → (ℚ → S),
                  Measurable noise ∧
                  IndepFun noise rationalBackground (P : Measure (RationalSample D G m r)) ∧
                  iIndepFun (fun s x => noise x s) (P : Measure (RationalSample D G m r)) ∧
                  (∀ s, P.map (fun x => noise x s) = ν) ∧
                  ∀ᵐ x ∂(P : Measure (RationalSample D G m r)), ∀ s : ℚ,
                    let u := g (localPrimitiveBase s x.1)
                    let T := scalarUnits D G (x.2 s).2.2.2
                    rotated x s = ((u : D') • noise x s : S).val ∧
                    vector x s = (((imageUnit S T : D') * (u : D')) • noise x s : S).val)

/-- Corollary 19.1 with all primitive readings, including the gates for
nonreduced pairs. Both arithmetic hypotheses are the quantitative input
statements used by the integer theorem. -/
def rationalNoiseStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset Nat.Primes) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative V →
    StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val)) →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val)) →
    IsMultiplicative G →
    (∀ n : ℕ, 0 < n →
      (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n) →
    ∀ {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
      (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (hN : IsCutoffSequence (fun i => (N i : ℕ))),
    PhaseClassSpec.IsTight _ hN (fun i => observe V (L i)) →
    APhaseEstimatesSpec.PhaseInverseEstimate →
    APhaseEstimatesSpec.PhaseResidualFactorization →
    ∀ ν₀ : ProbabilityMeasure (ℚ → Readings r),
    Tendsto (readingsEmpirical V L N) atTop (𝓝 ν₀) →
    ∃ (φ : ℕ → ℕ) (t : ℕ → Retained D G → ℝ) (C : Nat.Primes → Torus D G)
      (P : ProbabilityMeasure (RationalSample D G m r))
      (ρ : Kernel Space (ScaleEquationSpec.Coordinates m r)) (_ : IsMarkovKernel ρ),
      StrictMono φ ∧ BackgroundSpec.HasPolynomialFrequencyGrowth (N ∘ φ) t ∧
      (∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (C p))) ∧
      Tendsto (rationalEmpirical b (N ∘ φ) (L ∘ φ) t 1) atTop (𝓝 P) ∧
      P.map readings = ν₀ ∧
      (∀ᵐ x ∂(P : Measure (RationalSample D G m r)), 0 < x.1.2) ∧
      HasRationalProduct P ρ ∧ CommonRationalNoise V b C P ρ ∧
      (∃ recover : profiniteIntValue × Readings r → ScaleEquationSpec.Coordinates m r,
        Measurable recover ∧
        ∀ᵐ x ∂(P : Measure (RationalSample D G m r)), ∀ s : ℚ,
          (∀ c d : ℕ+, readings x s c d =
            ScaleDecodeSpec.decode D G V Q c d (primitiveResidue s x.1.1)
              (b.constr ℂ (vector x s))) ∧
          vector x s = recover (primitiveResidue s x.1.1, readings x s)) ∧
      Stationary (P.map (fun x => pairPaths (background x) (observed x))) ∧
      processEntropy (P.map background) = 0 ∧
      ∃ K : RationalSample D G m r → Path (ProbabilityMeasure (Fraction → Readings r)),
        RecoveryBridgeSpecs.RealizationProduct (P : Measure (RationalSample D G m r))
          background observed K ∧
        ∃ k : Path (Fraction → Readings r) → Path (ProbabilityMeasure (Fraction → Readings r)),
          KernelRecoverySpecs.RecoveredKernel (P.map observed) k ∧
          K =ᵐ[(P : Measure (RationalSample D G m r))] k ∘ observed ∧
          GroupDescentSpecs.GroupProduct (P.map observed) (fun s a => a s) k

end

end ArithmeticShiftLaws.RationalNoiseSpec
