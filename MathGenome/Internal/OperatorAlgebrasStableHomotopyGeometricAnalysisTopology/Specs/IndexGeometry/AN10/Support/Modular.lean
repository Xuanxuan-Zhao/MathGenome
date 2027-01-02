import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Separating
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.States

noncomputable section
namespace IndexGeometry.AN10.Modular.Spec
open Star.Spec C05.Spec
open scoped InnerProductSpace ComplexOrder
universe u v

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def settingType := StarSubalgebra ℂ (Operator H) → H → Prop
def Setting : settingType H := fun M Ω =>
  isVonNeumann H M ∧ CyclicVector H M Ω ∧ Separating H M Ω ∧ ‖Ω‖ = 1

def stateType := (M : StarSubalgebra ℂ (Operator H)) → H → M → ℂ
def phi : stateType H := fun _ Ω x => ⟪Ω, x.val Ω⟫_ℂ

def graphType := StarSubalgebra ℂ (Operator H) → H → Set (H × H)
def S₀ : graphType H := fun M Ω =>
  Set.range (fun x : M => (x.val Ω, (star x.val) Ω))
def S : graphType H := fun M Ω => closure (S₀ H M Ω)
def Sadj : graphType H := fun M Ω =>
  {p | ∀ q ∈ S H M Ω, ⟪p.1, q.2⟫_ℂ = ⟪q.1, p.2⟫_ℂ}
def Delta : graphType H := fun M Ω =>
  {p | ∃ y, (p.1, y) ∈ S H M Ω ∧ (y, p.2) ∈ Sadj H M Ω}

def polarType := StarSubalgebra ℂ (Operator H) → H → (H → H) → Set (H × H) → Prop
/-- The graph R is the positive self-adjoint square root. Graph equalities
include equality of domains, even when neither factor nor inverse is bounded. -/
def IsPolar : polarType H := fun M Ω J R =>
  (∀ x y, J (x + y) = J x + J y) ∧ (∀ (c : ℂ) x, J (c • x) = star c • J x) ∧
  (∀ x, ‖J x‖ = ‖x‖) ∧ Function.Involutive J ∧
  Dense (Prod.fst '' R) ∧
  R = {p | ∀ q ∈ R, ⟪p.1, q.2⟫_ℂ = ⟪p.2, q.1⟫_ℂ} ∧
  (∀ p ∈ R, 0 ≤ ⟪p.1, p.2⟫_ℂ) ∧
  Delta H M Ω = {p | ∃ y, (p.1, y) ∈ R ∧ (y, p.2) ∈ R} ∧
  S H M Ω = (fun p : H × H => (p.1, J p.2)) '' R

def initialFormula : Prop :=
  ∀ (M : StarSubalgebra ℂ (Operator H)) (Ω : H), Setting H M Ω →
    ∀ (x : M) (y : H), (x.val Ω, y) ∈ S₀ H M Ω ↔ y = (star x.val) Ω

def closedFunctional : Prop :=
  ∀ (M : StarSubalgebra ℂ (Operator H)) (Ω : H), Setting H M Ω →
    ∀ x y z : H, (x,y) ∈ S H M Ω → (x,z) ∈ S H M Ω → y = z

/-- Apply to a cyclic realization on its von Neumann image. Even without
normality of the map, faithfulness of the state suffices for separation. -/
def cyclicTransport : Prop :=
  ∀ (A : Type v) [CStarAlgebra A] (f : A →L[ℂ] ℂ), C03.States.Spec.IsFaithful A f →
    ∀ (π : A →⋆ₐ[ℂ] Operator H) (M : StarSubalgebra ℂ (Operator H)) (Ω : H),
    Set.range π = (M : Set (Operator H)) → isVonNeumann H M →
    DenseRange (fun a => π a Ω) → ‖Ω‖ = 1 → (∀ a, f a = ⟪Ω, π a Ω⟫_ℂ) →
    Setting H M Ω ∧ Function.Injective π ∧
      ∀ (a : A) (x : M), π a = x.val → f a = phi H M Ω x

def SettingExpected := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K], settingType K
def phiExpected := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K], stateType K
def S₀Expected := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K], graphType K
def SExpected := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K], graphType K
def SadjExpected := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K], graphType K
def DeltaExpected := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K], graphType K
def IsPolarExpected := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K], polarType K
def initialFormulaExpected : Prop := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K], initialFormula K
def closedFunctionalExpected : Prop := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K], closedFunctional K
def cyclicTransportExpected : Prop := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K], cyclicTransport.{u,v} K

end IndexGeometry.AN10.Modular.Spec
