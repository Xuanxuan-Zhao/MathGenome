import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AffineDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.TensorFields
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped ContDiff Manifold
open Module

namespace Specs.GeoEleven.ConnectionDifference

open AffineDefs TensorFields

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The tensor's slots are in the order covector, direction, differentiated vector. -/
def arguments (l : Module.Dual ℝ V) (u v : V) :
    ∀ i : Fin 1 ⊕ Fin 2, TensorSlotValue 1 2 V i
  | .inl _ => l
  | .inr i => ![u, v] i

/-- Regard a tensor evaluated on two vectors as an element of the double dual. -/
def inDoubleDual (T : TensorValue 1 2 V) (u v : V) : Module.Dual ℝ (Module.Dual ℝ V) :=
  T.toLinearMap (arguments 0 u v) (Sum.inl 0)

/-- The vector obtained from the canonical finite-dimensional double dual identification. -/
def contractValue [FiniteDimensional ℝ V] (T : TensorValue 1 2 V) (u v : V) : V :=
  (Module.evalEquiv ℝ V).symm (inDoubleDual T u v)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Pointwise tensor representation of the difference of two affine connections. -/
def RepresentsDifferenceValue (A B : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (T : TensorFieldValue 1 2 E M) : Prop :=
  ∀ (X Y : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) (x : M)
    (l : Module.Dual ℝ (TangentSpace 𝓘(ℝ, E) x)),
    T x (arguments l (X x) (Y x)) = l (A.cov X Y x - B.cov X Y x)

def differenceType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A B : AffineConnectionValue (M := M) 𝓘(ℝ, E)),
    ∃! T : SmoothTensorFieldValue 1 2 E M, RepresentsDifferenceValue A B T.val

def contract_applyType : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : TensorValue 1 2 V) (l : Module.Dual ℝ V) (u v : V),
    l (contractValue T u v) = T (arguments l u v)

def addType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (B : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (T : SmoothTensorFieldValue 1 2 E M),
    ∃! A : AffineConnectionValue (M := M) 𝓘(ℝ, E),
      ∀ (X Y : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) (x : M),
      A.cov X Y x = B.cov X Y x + contractValue (V := TangentSpace 𝓘(ℝ, E) x) (T.val x) (X x) (Y x)

section Naturality

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- The difference of transported connections is represented by the pullback tensor. -/
def difference_naturalType : Prop :=
  ∀ {E M F N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (A B : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (A' B' : AffineConnectionValue (M := N) 𝓘(ℝ, F))
    (T : TensorFieldValue 1 2 E M) (T' : TensorFieldValue 1 2 F N),
    PreservesAffineConnectionValue φ A A' →
    PreservesAffineConnectionValue φ B B' →
    RepresentsDifferenceValue A B T → RepresentsDifferenceValue A' B' T' →
    tensorPullbackValue φ T' = T

/-- Adding corresponding tensors to corresponding connections commutes with transport. -/
def add_naturalType : Prop :=
  ∀ {E M F N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (A B : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (A' B' : AffineConnectionValue (M := N) 𝓘(ℝ, F))
    (T : TensorFieldValue 1 2 E M) (T' : TensorFieldValue 1 2 F N),
    PreservesAffineConnectionValue φ B B' →
    RepresentsDifferenceValue A B T → RepresentsDifferenceValue A' B' T' →
    tensorPullbackValue φ T' = T → PreservesAffineConnectionValue φ A A'

end Naturality
end
end Specs.GeoEleven.ConnectionDifference
