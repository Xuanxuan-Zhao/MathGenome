import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.States
import Mathlib.Analysis.InnerProductSpace.StarOrder

noncomputable section
namespace IndexGeometry.AN10.TraceData.Spec
open IndexGeometry.AN10.Star.Spec
open scoped ENNReal NNReal ComplexOrder
universe u v

/-- The nonnegative sum convention, including uncountable index sets. -/
def finiteSubsumSupType := ∀ (ι : Type v), (ι → ℝ≥0∞) → ℝ≥0∞
def finiteSubsumSup : finiteSubsumSupType.{v} :=
  fun _ f => ⨆ F : Finset _, ∑ i ∈ F, f i

def IsTracialStateType := ∀ (A : Type u) [CStarAlgebra A], (A →L[ℂ] ℂ) → Prop
def IsTracialState : IsTracialStateType.{u} := fun A _ φ =>
  C03.States.Spec.IsState A φ ∧ ∀ x y : A, φ (x * y) = φ (y * x)

/-- Use the ambient Loewner order. The definitions apply in particular when
`C05.Spec.isVonNeumann H M` holds. -/
def ConeType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : StarSubalgebra ℂ (Operator H)), Type u
abbrev Cone : ConeType.{u} := fun {H} _ _ _ M => {x : M // 0 ≤ (x.val : Operator H)}

def IsTraceType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : StarSubalgebra ℂ (Operator H)), (Cone M → ℝ≥0∞) → Prop
def IsTrace : IsTraceType.{u} := fun {_} _ _ _ M τ =>
  τ ⟨0, le_rfl⟩ = 0 ∧
  (∀ x y : Cone M, τ ⟨x.val + y.val, add_nonneg x.property y.property⟩ = τ x + τ y) ∧
  (∀ (r : ℝ≥0) (x : Cone M),
    τ ⟨(r.val : ℂ) • x.val, smul_nonneg (Complex.zero_le_real.mpr r.property) x.property⟩ =
      (r : ℝ≥0∞) * τ x) ∧
  ∀ x : M, τ ⟨star x * x, star_mul_self_nonneg x.val⟩ =
    τ ⟨x * star x, mul_star_self_nonneg x.val⟩

/-- The three properties are tested separately on the underlying cone map. -/
def IsFaithfulType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : StarSubalgebra ℂ (Operator H)), (Cone M → ℝ≥0∞) → Prop
def IsFaithful : IsFaithfulType.{u} := fun {_} _ _ _ M τ =>
  ∀ x : Cone M, τ x = 0 → x.val = 0

def IsSemifiniteType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : StarSubalgebra ℂ (Operator H)), (Cone M → ℝ≥0∞) → Prop
def IsSemifinite : IsSemifiniteType.{u} := fun {_} _ _ _ M τ =>
  ∀ x : Cone M, τ x = ⨆ (y : Cone M) (_ : y.val.val ≤ x.val.val) (_ : τ y < ⊤), τ y

def IsNormalType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : StarSubalgebra ℂ (Operator H)), (Cone M → ℝ≥0∞) → Prop
def IsNormal : IsNormalType.{u} := fun {_} _ _ _ M τ =>
  ∀ (ι : Type v) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] (a : ι → Cone M),
    Monotone (fun i => (a i).val.val) →
    (∃ C : ℝ, ∀ i, ‖(a i).val‖ ≤ C) →
    ∀ x : Cone M, IsLUB (Set.range fun i => (a i).val) x.val →
      τ x = ⨆ i, τ (a i)

end IndexGeometry.AN10.TraceData.Spec
