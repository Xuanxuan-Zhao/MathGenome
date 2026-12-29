import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry

def IsFullBody {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K : ConvexBody V) : Prop :=
  1 ≤ Module.finrank ℝ V ∧ (interior (K : Set V)).Nonempty

def IsEllipsoidAt {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (z : V) (Q : Set V) : Prop :=
  ∃ T : V ≃ₗ[ℝ] V, Q = (fun x => z + T x) '' (unitBody V : Set V)

def IsEllipsoid {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Q : Set V) : Prop :=
  ∃ z : V, IsEllipsoidAt z Q

def IsCenteredEllipsoid {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Q : Set V) : Prop :=
  ∃ T : V ≃ₗ[ℝ] V, Q = T '' (unitBody V : Set V)

def IsJohnEllipsoid {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V) (Q : Set V) : Prop :=
  IsFullBody K ∧ IsEllipsoid Q ∧ Q ⊆ (K : Set V) ∧
    ∀ F : Set V, IsEllipsoid F → F ⊆ (K : Set V) → volume F ≤ volume Q

def IsLoewnerEllipsoid {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V) (Q : Set V) : Prop :=
  IsFullBody K ∧ IsEllipsoid Q ∧ (K : Set V) ⊆ Q ∧
    ∀ F : Set V, IsEllipsoid F → (K : Set V) ⊆ F → volume Q ≤ volume F

def IsContact {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K : ConvexBody V) (x : V) : Prop :=
  ‖x‖ = 1 ∧ x ∈ frontier (K : Set V)

def HasMomentDecomposition {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (S : Set V) : Prop :=
  ∃ (m : ℕ) (u : Fin m → V) (c : Fin m → ℝ),
    (∀ i, u i ∈ S ∧ 0 < c i) ∧
    (∑ i, c i • u i) = 0 ∧
    ∀ x : V, (∑ i, (c i * ⟪u i, x⟫) • u i) = x

def HasContactDecomposition {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K : ConvexBody V) : Prop :=
  HasMomentDecomposition {x : V | IsContact K x}

namespace GEllipsoidsSpec

def IsFullBodyType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (_K : ConvexBody V), Prop
def IsFullBodyValue := @IsFullBody.{u}

def IsEllipsoidAtType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (_z : V) (_Q : Set V), Prop
def IsEllipsoidAtValue := @IsEllipsoidAt.{u}

def IsEllipsoidType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (_Q : Set V), Prop
def IsEllipsoidValue := @IsEllipsoid.{u}

def IsCenteredEllipsoidType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (_Q : Set V), Prop
def IsCenteredEllipsoidValue := @IsCenteredEllipsoid.{u}

def IsJohnEllipsoidType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (_K : ConvexBody V) (_Q : Set V), Prop
def IsJohnEllipsoidValue := @IsJohnEllipsoid.{u}

def IsLoewnerEllipsoidType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (_K : ConvexBody V) (_Q : Set V), Prop
def IsLoewnerEllipsoidValue := @IsLoewnerEllipsoid.{u}

def IsContactType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (_K : ConvexBody V) (_x : V), Prop
def IsContactValue := @IsContact.{u}

def HasMomentDecompositionType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (_S : Set V), Prop
def HasMomentDecompositionValue := @HasMomentDecomposition.{u}

def HasContactDecompositionType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (_K : ConvexBody V), Prop
def HasContactDecompositionValue := @HasContactDecomposition.{u}

end GEllipsoidsSpec
end A056.Geometry
