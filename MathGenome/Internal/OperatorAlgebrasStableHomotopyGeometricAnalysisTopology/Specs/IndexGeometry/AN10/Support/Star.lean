import MathGenome.FunctionalAnalysis.Topics.ExpandedFA.CStar

/-! AN-10, Chapters 2–3. The forced unitization retains the scalar coordinate
even for unital algebras. For positivity the additional spectral zero is harmless
by `ExpandedFA.CStar.Conventions.positive_unital_identification`. -/
noncomputable section
namespace IndexGeometry.AN10.Star.Spec
open ExpandedFA.CStar Filter Topology
universe u v w

def ForcedUnitizationType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  Type u
abbrev ForcedUnitization : ForcedUnitizationType.{u} :=
  Conventions.CStarUnitization

def inclusionType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  A →⋆ₙₐ[ℂ] Unitization ℂ A
abbrev inclusion : inclusionType.{u} :=
  Conventions.unitizationInclusion

def augmentationType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  Unitization ℂ A → ℂ
abbrev augmentation : augmentationType.{u} :=
  fun _ _ x => x.fst

def unitalSpectrumType := ∀ (A : Type u) [CStarAlgebra A],
  A → Set ℂ
abbrev unitalSpectrum : unitalSpectrumType.{u} :=
  Conventions.unitalSpectrum

def nonunitalSpectrumType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  A → Set ℂ
abbrev nonunitalSpectrum : nonunitalSpectrumType.{u} :=
  Conventions.nonunitalSpectrum

def PositiveType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  A → Prop
abbrev Positive : PositiveType.{u} :=
  Conventions.IsPositive

def orderRelationType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  A → A → Prop
abbrev orderRelation : orderRelationType.{u} :=
  Conventions.orderRelation

def ClosedTwoSidedIdealType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  Type u
abbrev ClosedTwoSidedIdeal : ClosedTwoSidedIdealType.{u} :=
  IdealApproximateIdentities.Spec.ClosedTwoSidedIdeal

def ApproximateUnitOnType := ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (ι : Type w) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι],
  Set A → (ι → A) → Prop
abbrev ApproximateUnitOn : ApproximateUnitOnType.{u,w} :=
  fun A _ _ _ _ _ S e =>
    (∀ j, e j ∈ S ∧ Positive A (e j) ∧ ‖e j‖ ≤ 1) ∧
    ∀ x ∈ S, Tendsto (fun j => e j * x) atTop (𝓝 x) ∧
      Tendsto (fun j => x * e j) atTop (𝓝 x)

def ApproximateUnitType := ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (ι : Type w) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι],
  (ι → A) → Prop
abbrev ApproximateUnit : ApproximateUnitType.{u,w} :=
  fun A _ ι _ _ _ => ApproximateUnitOn A ι Set.univ

def OperatorType := ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  Type v
abbrev Operator : OperatorType.{v} :=
  Conventions.Operator

def adjointType := ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  (H →L[ℂ] H) → (H →L[ℂ] H)
abbrev adjoint : adjointType.{v} :=
  fun _ _ _ _ T => star T

def commutantType := ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  Set (H →L[ℂ] H) → Set (H →L[ℂ] H)
abbrev commutant : commutantType.{v} :=
  fun _ _ _ _ S => {T | ∀ X ∈ S, T * X = X * T}

def RepresentationType := ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  Type (max u v)
abbrev Representation : RepresentationType.{u,v} :=
  fun A _ H _ _ _ => A →⋆ₙₐ[ℂ] (H →L[ℂ] H)

def NondegenerateType := ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  Representation A H → Prop
abbrev Nondegenerate : NondegenerateType.{u,v} :=
  fun A _ H _ _ _ π =>
    Dense (Submodule.span ℂ {y : H | ∃ (a : A) (x : H), π a x = y} : Set H)

def CyclicType := ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  Representation A H → H → Prop
abbrev Cyclic : CyclicType.{u,v} :=
  fun _ _ _ _ _ _ π ξ => DenseRange (fun a => π a ξ)

def IrreducibleType := ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  Representation A H → Prop
abbrev Irreducible : IrreducibleType.{u,v} :=
  fun A _ H _ _ _ π =>
    ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
      (∀ (a : A) (x : H), x ∈ M → π a x ∈ M) → M = ⊥ ∨ M = ⊤

end IndexGeometry.AN10.Star.Spec
