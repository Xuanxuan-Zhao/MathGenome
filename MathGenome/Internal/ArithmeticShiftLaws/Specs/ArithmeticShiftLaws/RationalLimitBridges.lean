import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalNoise

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
open ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.RationalLimitBridgesSpec

open RetainedModuleSpec ScaleEquationSpec RotatedScaleSpec
open ExtendedOrbitSpec RationalProductsSpec RationalNoiseSpec
open PartialDilationsSpec

noncomputable section

set_option synthInstance.maxSize 2048

def continuousRotationActionStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {V : ℕ → A} {m r : ℕ}
    (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V)),
    (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    Continuous (fun p : Torus D G × Coordinates m r =>
      coordinateAction b act (scalarUnits D G p.1) p.2)

def rotationGraphStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {V : ℕ → A} {m r : ℕ}
    (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V)),
    (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    ∀ (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
      (P : ProbabilityMeasure (RationalSample D G m r)),
      Tendsto (rationalEmpirical b N L t 1) atTop (𝓝 P) →
      ∀ᵐ x ∂(P : Measure (RationalSample D G m r)), ∀ s : ℚ,
        vector x s = coordinateAction b act (scalarUnits D G (x.2 s).2.2.2) (rotated x s)

def aeLocalBaseStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ}
    (P : Measure (RationalSample D G m r)),
    Measure.map Prod.fst P = ambientMeasure.restrict (window 1) →
    ∀ (s : ℚ) (p : Space → Prop),
      (∀ᵐ z ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))), p z) →
      ∀ᵐ x ∂P, p (localPrimitiveBase s x.1)

def conditionalRotatedPathStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ}
    (P : ProbabilityMeasure (RationalSample D G m r))
    (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ],
    HasRationalProduct P ρ →
    let μ : Measure (RationalSample D G m r) := P
    let field := completedField μ (MeasurableSpace.comap rationalBackground inferInstance)
    @IsConditionalLaw _ _ Prod.instMeasurableSpace _ μ field rotated
      (fun x => ⟨Measure.infinitePi (fun s : ℚ => ρ (localPrimitiveBase s x.1)), inferInstance⟩)

def wholeBackgroundFieldStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ}
    (P : Measure (RationalSample D G m r)),
    observedField P background univ =
      completedField P (MeasurableSpace.comap rationalBackground inferInstance)

def siteBijectiveStatement : Prop :=
  Function.Bijective (fun p : ℤ × Fraction => site p.1 p.2)

def conditionalMappedPiStatement : Prop :=
  ∀ {Ω I B : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace B]
    {E F : I → Type*} [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (F i)]
    (P : @ProbabilityMeasure Ω mΩ) (field : MeasurableSpace Ω),
    let μ := @ProbabilityMeasure.toMeasure Ω mΩ P
    field ≤ @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ →
    ∀ (b : Ω → B), Measurable[field] b →
    ∀ (Y : Ω → (i : I) → E i), Measurable[mΩ] Y →
    ∀ (k : (i : I) → Ω → ProbabilityMeasure (E i)),
    @IsConditionalLaw Ω _ mΩ _ μ field Y
      (fun x => ⟨Measure.infinitePi (fun i => (k i x : Measure (E i))), inferInstance⟩) →
    ∀ (f : (i : I) → B × E i → F i), (∀ i, Measurable (f i)) →
    @IsConditionalLaw Ω _ mΩ _ μ field (fun x i => f i (b x, Y x i))
      (fun x => ⟨Measure.infinitePi (fun i =>
        Measure.map (fun y => f i (b x, y)) (k i x : Measure (E i))), inferInstance⟩)

def conditionalLawCongrVarStatement : Prop :=
  ∀ {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E] {P : Measure Ω}
    {field : MeasurableSpace Ω} {Y Y' : Ω → E} {k : Ω → ProbabilityMeasure E},
    @IsConditionalLaw Ω E mΩ mE P field Y k → Y =ᵐ[P] Y' →
      @IsConditionalLaw Ω E mΩ mE P field Y' k

end

end ArithmeticShiftLaws.RationalLimitBridgesSpec
