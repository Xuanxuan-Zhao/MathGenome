import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LawOrbit
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimePowerTranslate
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EulerMeans
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ArithmeticShiftLaws.OrbitDataSpec

open CoreSpec PhaseClassSpec PartialDilationsSpec ResidueSpecs RetainedModuleSpec
  RotatedScaleSpec ScaleEquationSpec EulerMeansSpec

abbrev SampleBase := profiniteIntValue × Set.Icc (0 : ℝ) 1

noncomputable def sampleBase (N : ℕ) (n : ℕ) : SampleBase :=
  ((n : profiniteIntValue), ⟨min 1 ((n : ℝ) / (N : ℝ)),
    le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), min_le_left _ _⟩)

/-- The same bounded phase expansion approximates the row and, via its finite
Euler integrals, its one-site mean. -/
def HasEulerApproximation (N : ℕ → ℕ) (T : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (M : ℕ) (δ : ℝ) (w : ℝ → ℝ)
      (c : ℕ → Fin M → ℂ) (v : ℕ → Fin M → Phase),
      0 < δ ∧ δ < 1 / 4 ∧ IsWindow δ w ∧
      (∀ j a, ‖c j a‖ ≤ (M : ℝ)) ∧ (∀ j a, IsMultiplicative (v j a)) ∧
      limsup (fun j => prefixAverage (N j) (fun n =>
        ‖T j n - ∑ a, c j a * (v j a n : ℂ)‖)) atTop < ε ∧
      ∀ᶠ j in atTop, ‖prefixAverage (N j) (T j) -
        ∑ a, c j a * truncatedMean (N j) (v j a) w‖ < ε

/-- Joint one-site tests, allowing arbitrary row-dependent multiplicative scalar
rotations, of the retained observation on a single fixed basis. Using a continuous
rotation action as a parameter includes the action defining the rotated row. -/
def retainedTestsStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative G →
    ∀ (V : ℕ → A) {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
      (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
      IsTight N hN (fun j n k => xi D G V L j n (b k)) →
    ∀ (C : ℕ → Retained D G → Phase) (_ : ∀ j k, IsMultiplicative (C j k))
      {X : Type*} [TopologicalSpace X]
      (F : C(Torus D G × Coordinates m r, X))
      (ψ : BoundedContinuousFunction (SampleBase × X) ℂ),
      HasEulerApproximation N (fun j n => ψ
        (sampleBase (N j) n, F (fun k => C j k n, fun k => xi D G V L j n (b k))))

/-- The conditional test is reconstructed in L² from base cell readings. A refining
sequence of residue and position partitions is represented by its generated fields. -/
def conditionalReadingsStatement : Prop :=
  ∀ {m r : ℕ} (μ : ProbabilityMeasure (Space × Coordinates m r))
    (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ],
    let η := (μ : Measure (Space × Coordinates m r)).fst
    η ⊗ₘ ρ = (μ : Measure (Space × Coordinates m r)) →
    ∀ (F : ℕ → MeasurableSpace Space), (∀ n, F n ≤ (inferInstance : MeasurableSpace Space)) → Monotone F →
      (⨆ n, F n) = (inferInstance : MeasurableSpace Space) →
    ∀ ψ : BoundedContinuousFunction (Coordinates m r) ℂ,
      let g : Space → ℂ := fun x => ∫ y, ψ y ∂ρ x
      Tendsto (fun n => eLpNorm (η[g | F n] - g) 2 η) atTop (𝓝 0) ∧
      ∀ n (s : Set Space), MeasurableSet[F n] s →
        ∫ x in s, η[g | F n] x ∂η =
          ∫ p in s ×ˢ Set.univ, ψ p.2 ∂(μ : Measure (Space × Coordinates m r))


open LawOrbitSpec OrbitCoordinatesSpec PrimeIncrementsSpec UnitCocycleSpec

/-- The operator image is commutative because the acting algebra is commutative. -/
noncomputable abbrev commutativeImage {B E : Type*} [CommRing B] [Algebra ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] (S : Submodule B E) :
    CommRing (imageAlgebra S) := by
  let r : Ring (imageAlgebra S) := inferInstance
  exact { r with
    mul_comm := fun a b => by
      obtain ⟨x, hx⟩ := (actionHom S).rangeRestrict_surjective a
      obtain ⟨y, hy⟩ := (actionHom S).rangeRestrict_surjective b
      rw [← hx, ← hy, ← map_mul, mul_comm x y, map_mul] }

/-- Reconstruct the representative with zero additive constant. The law is read
from the original joint law by undoing the prime-series translate in the
prescribed quotient coordinates, using the principal lifts in `compensatedSum`. -/
def CanonicalRepresentative {B E : Type*} [CommRing B] [Algebra ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (A : PrimePowerLabels B) (ρ : Kernel Space E) [IsMarkovKernel ρ] : Prop :=
    let μ := baseMeasure ⊗ₘ ρ
    ∃ S : Submodule B E,
      (∀ᵐ x ∂baseMeasure, SupportModuleSpec.supportModule B (ρ x) = S) ∧
      (S = ⊥ → μ.snd = Measure.dirac 0) ∧
      (S ≠ ⊥ →
        let D := imageAlgebra S
        letI : CommRing D := commutativeImage S
        let A' := mapLabels (actionHom S).rangeRestrict.toRingHom A
        ∃ (K : Subgroup Dˣ) (hK : K.Normal),
        letI := hK
        letI : MeasurableSpace Dˣ := borel Dˣ
        IsCompact (K : Set Dˣ) ∧
        ∀ {a b : ℕ} (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b))
          (rep : GStar a b → Dˣ),
          Measurable rep → Function.RightInverse rep (unitClass (D := D) e) →
        ∃ (γ : ℝ →+ GStar a b) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b))
          (P : profiniteIntValue → GStar a b),
          Continuous γ ∧ FactorsThroughResidue ψ ∧ energy (D := D) e A' γ ψ < ⊤ ∧
          Measurable P ∧ TendstoInMeasure haarValue (compensatedSum (D := D) e A' γ ψ) atTop P ∧
        ∃ (ν : ProbabilityMeasure S) (pull : E → S),
          Measurable pull ∧ Function.LeftInverse pull Subtype.val ∧
          let g x := rep (CompensatedSeriesSpec.translate γ ψ P x)
          Generates D ν ∧ (∀ a : Dˣ, a ∈ K ↔ LawOrbitSpec.translate D ν (a : D) = ν) ∧
          (∀ᵐ x ∂baseMeasure, ρ x = Measure.map Subtype.val
            (LawOrbitSpec.translate D ν (g x : D) : Measure S)) ∧
          Measure.map (fun p : Space × E => (↑((g p.1)⁻¹) : D).val (pull p.2)) μ =
            (ν : Measure S) ∧
          ∀ ν' : ProbabilityMeasure S,
            (∀ᵐ x ∂baseMeasure, ∃ h : Dˣ,
              ρ x = Measure.map Subtype.val (LawOrbitSpec.translate D ν' (h : D) : Measure S)) →
            Set.range (fun h : Dˣ => LawOrbitSpec.translate D ν' (h : D)) =
              Set.range (fun h : Dˣ => LawOrbitSpec.translate D ν (h : D)) ∧
            ∀ h : Dˣ, h ∈ K ↔ LawOrbitSpec.translate D ν' (h : D) = ν')


def canonicalRepresentativeStatement : Prop :=
  ∀ {B E : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (A : PrimePowerLabels B) (ρ : Kernel Space E) [IsMarkovKernel ρ],
    FixedLawConclusion A ρ → CanonicalRepresentative A ρ

/-- Apply the one-site test evaluation to the rotated row used for weak limits. -/
def rotatedTestsStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (_ : IsMultiplicative G) (V : ℕ → A)
    {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V)),
    (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
      IsTight N hN (fun j n k => xi D G V L j n (b k)) →
    ∀ (t : ℕ → Retained D G → ℝ)
      (ψ : BoundedContinuousFunction (Space × Coordinates m r) ℂ),
      HasEulerApproximation N (fun j n => ψ
        (((n : profiniteIntValue), min 1 ((n : ℝ) / (N j : ℝ))),
          fun k => rotatedObservation D G V L t j n (b k)))


/-- Cylinder readings at finite moduli and rational position cuts. -/
def residuePositionEvents : Set (Set Space) :=
  Set.range (fun q : (d : ℕ+) × ZMod (d : ℕ) =>
    {x : Space | residueValue q.1 x.1 = q.2}) ∪
  Set.range (fun t : ℚ => {x : Space | x.2 < (t : ℝ)})

/-- The finite membership partitions of a sequence of cylinder and position tests
refine and generate the base field. -/
def residuePositionFieldsStatement : Prop :=
  ∃ t : ℕ → Set Space, Set.range t = residuePositionEvents ∧
    (∀ n, (memPartition t n).Finite) ∧
    Monotone (fun n => MeasurableSpace.generateFrom (memPartition t n)) ∧
    (⨆ n, MeasurableSpace.generateFrom (memPartition t n)) =
      (inferInstance : MeasurableSpace Space)

/-- All bounded continuous readings of the conditional law are recovered as
limits of readings on the finite residue and position cells. -/
def residuePositionReadingsStatement : Prop :=
  ∃ t : ℕ → Set Space, Set.range t = residuePositionEvents ∧
    ∀ {m r : ℕ} (μ : ProbabilityMeasure (Space × Coordinates m r))
      (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ],
      let η := (μ : Measure (Space × Coordinates m r)).fst
      η ⊗ₘ ρ = (μ : Measure (Space × Coordinates m r)) →
      ∀ φ : BoundedContinuousFunction (Coordinates m r) ℂ,
        let g : Space → ℂ := fun x => ∫ y, φ y ∂ρ x
        let F n := MeasurableSpace.generateFrom (memPartition t n)
        Tendsto (fun n => eLpNorm (η[g | F n] - g) 2 η) atTop (𝓝 0) ∧
        ∀ n (s : Set Space), s ∈ memPartition t n →
          ∫ x in s, η[g | F n] x ∂η =
            ∫ p in s ×ˢ Set.univ, φ p.2 ∂(μ : Measure (Space × Coordinates m r))

/-- On the fixed basis, the unrotated vector is a tight linear reading of the
single fixed multiplicative map of retained unit factors. -/
def retainedObservationStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (Q : Finset ℕ), StableSpanSpec.IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q →
    ∀ (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n) →
    ∀ {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
      (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
      IsTight N hN (fun j n => observe V (L j) n) →
      IsMultiplicative (H D G) ∧
        ∃ R : ℕ → B D G →ₗ[ℂ] Coordinates m r,
          (∀ j n k, R j (H D G n) k = xi D G V L j n (b k)) ∧
          IsTight N hN (fun j n => R j (H D G n))

/-- The finite Euler integrals evaluate each test against the extracted one-site
law to any prescribed limiting accuracy. -/
def eulerLimitStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative G → ∀ (V : ℕ → A)
    {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V)),
    (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    ∀ (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
      (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
      IsTight (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩
        (fun j n k => xi D G V L j n (b k)) →
    ∀ (t : ℕ → Retained D G → ℝ) (μ : ProbabilityMeasure (Space × Coordinates m r)),
      Tendsto (empirical b N L t) atTop (𝓝 μ) →
    ∀ (φ : BoundedContinuousFunction (Space × Coordinates m r) ℂ) (ε : ℝ), 0 < ε →
      ∃ (M : ℕ) (δ : ℝ) (w : ℝ → ℝ)
        (c : ℕ → Fin M → ℂ) (v : ℕ → Fin M → Phase),
        0 < δ ∧ δ < 1 / 4 ∧ IsWindow δ w ∧
        (∀ j a, ‖c j a‖ ≤ (M : ℝ)) ∧ (∀ j a, IsMultiplicative (v j a)) ∧
        ∀ᶠ j in atTop, ‖(∫ x, φ x ∂(μ : Measure (Space × Coordinates m r))) -
          ∑ a, c j a * truncatedMean (N j) (v j a) w‖ < ε

/-- Recover the zero-constant representative for an arbitrary extracted one-site
limit, using its marginal, conditional law and the limiting prime rotations.
The recovery accepts quotient coordinates and a measurable section once the
support module and its stabilizer have been identified. -/
def oneSiteOrbitStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (Q : Finset ℕ), StableSpanSpec.IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q →
    ∀ (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n) →
    ∀ {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
      (act : B D G →+* Module.End ℂ (M D G V)),
      (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    ∀ (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (t : ℕ → Retained D G → ℝ) (χ : Nat.Primes → Torus D G)
      (μ : ProbabilityMeasure (Space × Coordinates m r)),
      Tendsto (fun i => (N i : ℕ)) atTop atTop →
      (∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (χ p))) →
      Tendsto (empirical b N L t) atTop (𝓝 μ) →
      let η := (μ : Measure (Space × Coordinates m r)).fst
      η = baseMeasure ∧
      (∃ ρ : Kernel Space (Coordinates m r), IsMarkovKernel ρ ∧
        η ⊗ₘ ρ = (μ : Measure (Space × Coordinates m r))) ∧
      (∀ (ρ ρ' : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ] [IsMarkovKernel ρ'],
        η ⊗ₘ ρ = (μ : Measure (Space × Coordinates m r)) →
        η ⊗ₘ ρ' = (μ : Measure (Space × Coordinates m r)) →
        ∀ᵐ x ∂η, ρ x = ρ' x) ∧
      ∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
        (M₀ : Module (B D G) (Coordinates m r)),
        letI := M₀
        ∃ tower : IsScalarTower ℂ (B D G) (Coordinates m r),
          letI := tower
          (∀ (a : (B D G)ˣ) (y : Coordinates m r), (a : B D G) • y = coordinateAction b act a y) ∧
          ∀ (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ],
            η ⊗ₘ ρ = (μ : Measure (Space × Coordinates m r)) →
            CanonicalRepresentative (primePowerLabels D G hH hOne χ) ρ

/-- A single scalar observation row has two subsequential laws with identical
prime-series data. Here the fixed multiplicative map is one, the frequencies
are zero, and the linear readings multiply by one or two according to the cutoff. -/
noncomputable def primeSeriesNonidentificationStatement : Prop :=
  let V : ℕ → ℂ := fun _ => 1
  let L : ℕ → ℂ →ₗ[ℂ] ℂ := fun N =>
    (if N % 2 = 0 then (1 : ℂ) else 2) • LinearMap.id
  let row : ℕ+ → ProbabilityMeasure (Space × ℂ) := fun N =>
    (uniformPrefix N N.pos).map (fun n : ℕ =>
      (((n : profiniteIntValue), (n : ℝ) / (N : ℕ)), L N (V n)))
  let A : PrimePowerLabels ℂ := ⟨fun _ _ => 1, fun _ => rfl⟩
  let S : Submodule ℂ ℂ := ⊤
  let D := imageAlgebra S
  letI : CommRing D := commutativeImage S
  let K : Subgroup Dˣ := ⊥
  letI : MeasurableSpace Dˣ := borel Dˣ
  let A' := mapLabels (actionHom S).rangeRestrict.toRingHom A
  IsMultiplicative V ∧ (∀ p k, ((A.val p k : ℂˣ) : ℂ) = V (p.val ^ k)) ∧
  Nonempty (ℂ ≃ₐ[ℂ] D) ∧ IsCompact (K : Set Dˣ) ∧
  ∃ (a b : ℕ) (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b))
    (rep : GStar a b → Dˣ), Measurable rep ∧
    Function.RightInverse rep (unitClass (D := D) e) ∧
    let γ : ℝ →+ GStar a b := 0
    let ψ : profiniteIntValueˣ →* Multiplicative (GStar a b) := 1
    let P : profiniteIntValue → GStar a b := fun _ => 0
    Continuous γ ∧ FactorsThroughResidue ψ ∧ Measurable P ∧
    (∀ p k, primeIncrement (D := D) e A' γ ψ p k = 0) ∧
    energy (D := D) e A' γ ψ = 0 ∧
    (∀ y z, compensatedSum (D := D) e A' γ ψ y z = 0) ∧
    TendstoInMeasure haarValue (compensatedSum (D := D) e A' γ ψ) atTop P ∧
    let g x := rep (CompensatedSeriesSpec.translate γ ψ P x)
    (∀ x, g x = 1) ∧
    ∃ μ₁ μ₂ : ProbabilityMeasure (Space × ℂ),
      Tendsto (fun j : ℕ => row ⟨2 * (j + 1), by omega⟩) atTop (𝓝 μ₁) ∧
      Tendsto (fun j : ℕ => row ⟨2 * j + 1, by omega⟩) atTop (𝓝 μ₂) ∧
      (∀ (c : ℂ) (μ : ProbabilityMeasure (Space × ℂ)),
        (c = 1 ∧ μ = μ₁ ∨ c = 2 ∧ μ = μ₂) →
        let ρ := Kernel.const Space (Measure.dirac c)
        let point : S := ⟨c, Submodule.mem_top⟩
        let ν : ProbabilityMeasure S := ⟨Measure.dirac point, inferInstance⟩
        (μ : Measure (Space × ℂ)) = baseMeasure ⊗ₘ ρ ∧
        (∀ x, SupportModuleSpec.supportModule ℂ (ρ x) = S) ∧
        (∀ h : Dˣ, h ∈ K ↔ LawOrbitSpec.translate D ν (h : D) = ν) ∧
        Measure.map (fun p : Space × ℂ => (↑((g p.1)⁻¹) : D).val
          (⟨p.2, Submodule.mem_top⟩ : S)) (μ : Measure (Space × ℂ)) = (ν : Measure S)) ∧
      Measure.dirac (⟨1, Submodule.mem_top⟩ : S) ≠ Measure.dirac ⟨2, Submodule.mem_top⟩

end ArithmeticShiftLaws.OrbitDataSpec
