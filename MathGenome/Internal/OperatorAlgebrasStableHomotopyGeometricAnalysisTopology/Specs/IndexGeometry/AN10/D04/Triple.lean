import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.UnboundedSpectral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceClass
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure FourVolumeAnalysis.AN09
open ExpandedFA.TraceIdeals.TraceClassDefinitions
namespace IndexGeometry.AN10.Triple.Spec
universe u v

abbrev BoundedCommutatorType := ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Operator ℂ H H → (H →L[ℂ] H) → (H →L[ℂ] H) → Prop

/-- C extends [D,T] on the whole domain, which T must preserve. -/
abbrev BoundedCommutator : BoundedCommutatorType.{v} :=
  @fun H _ _ _ D T C =>
    ∀ x : D.domain, ∃ hx : T x ∈ D.domain,
      D ⟨T x, hx⟩ - T (D x) = C x

abbrev SmoothType := ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Operator ℂ H H → (H →L[ℂ] H) → Prop

/-- Every iterate, starting at T, admits the next bounded commutator. -/
abbrev Smooth : SmoothType.{v} :=
  @fun H _ _ _ L T =>
    ∃ X : ℕ → (H →L[ℂ] H), X 0 = T ∧
      ∀ n, BoundedCommutator L (X n) (X (n + 1))

abbrev CompactResolventType := ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Operator ℂ H H → Prop

/-- Compact two-sided inverse of D − i, as used in the sign lemma. -/
abbrev CompactResolvent : CompactResolventType.{v} :=
  @fun H _ _ _ D =>
    ∃ R : H →L[ℂ] H, IsCompactOperator R ∧
      (∀ y : H, ∃ hy : R y ∈ D.domain, D ⟨R y, hy⟩ - Complex.I • R y = y) ∧
      ∀ x : D.domain, R (D x - Complex.I • (x : H)) = x

abbrev SpectralTripleType := ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (A →⋆ₐ[ℂ] (H →L[ℂ] H)) → Operator ℂ H H → Prop

/-- The representation is a unital complex star homomorphism. -/
abbrev SpectralTriple : SpectralTripleType.{u,v} :=
  @fun A _ _ _ _ H _ _ _ π D =>
    Function.Injective π ∧ SymmetricSpec.selfAdjoint D ∧ CompactResolvent D ∧
      ∀ a : A, ∃ C, BoundedCommutator D (π a) C

abbrev GradingType := ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (A →⋆ₐ[ℂ] (H →L[ℂ] H)) → Operator ℂ H H → (H →L[ℂ] H) → Prop

/-- Self-adjoint involution with the required commutation and domain laws. -/
abbrev Grading : GradingType.{u,v} :=
  @fun A _ _ _ _ H _ _ _ π D γ =>
    star γ = γ ∧ γ * γ = 1 ∧ (∀ a : A, γ * π a = π a * γ) ∧
      ∀ x : D.domain, ∃ hx : γ x ∈ D.domain, γ (D x) = -(D ⟨γ x, hx⟩)

abbrev EvenType := ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (A →⋆ₐ[ℂ] (H →L[ℂ] H)) → Operator ℂ H H → Prop

/-- Existence of a grading. -/
abbrev Even : EvenType.{u,v} :=
  @fun A _ _ _ _ H _ _ _ π D =>
    SpectralTriple π D ∧ ∃ γ, Grading π D γ

abbrev OddType := ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (A →⋆ₐ[ℂ] (H →L[ℂ] H)) → Operator ℂ H H → Prop

/-- Ungraded use, including when a grading could be chosen. -/
abbrev Odd : OddType.{u,v} :=
  @fun A _ _ _ _ H _ _ _ π D =>
    SpectralTriple π D

abbrev PSummableType := ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (A →⋆ₐ[ℂ] (H →L[ℂ] H)) → Operator ℂ H H → ℝ → Prop

/-- Trace class of the bounded negative power in the spectral calculus of D. -/
abbrev PSummable : PSummableType.{u,v} :=
  @fun A _ _ _ _ H _ _ _ π D p =>
    SpectralTriple π D ∧ 0 < p ∧
      ∃ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = D ∧
        IsTraceClass (E.spectralIntegral (fun t : ℝ =>
          Complex.ofReal ((1 + t ^ 2 : ℝ) ^ (-p / 2))))

abbrev RegularType := ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (A →⋆ₐ[ℂ] (H →L[ℂ] H)) → Operator ℂ H H → Prop

/-- Smoothness of both operators for the derivation given by |D|. -/
abbrev Regular : RegularType.{u,v} :=
  @fun A _ _ _ _ H _ _ _ π D =>
    SpectralTriple π D ∧
      ∃ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = D ∧
        let L := PVMSpec.pvmIntegralValue E (fun t : ℝ => Complex.ofReal |t|)
        ∀ a : A, Smooth L (π a) ∧ ∃ C, BoundedCommutator D (π a) C ∧ Smooth L C

abbrev BType := ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (A →⋆ₐ[ℂ] (H →L[ℂ] H)) → StarSubalgebra ℂ (H →L[ℂ] H)

/-- Operator norm closure of the represented algebra. -/
abbrev B : BType.{u,v} :=
  @fun A _ _ _ _ H _ _ _ π =>
    π.range.topologicalClosure

end IndexGeometry.AN10.Triple.Spec
