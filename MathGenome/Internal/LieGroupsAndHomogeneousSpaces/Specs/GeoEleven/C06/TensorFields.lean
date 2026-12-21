import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.BilinearForm

open Bundle FiberBundle Module
open scoped ContDiff Manifold Topology

namespace Specs.GeoEleven.TensorFields

universe u v w x

set_option linter.checkUnivs false

abbrev TensorSlotType :=
  (r s : ℕ) → (V : Type u) → [AddCommGroup V] → [Module ℝ V] →
    Fin r ⊕ Fin s → Type u

/-- Contravariant slots take covectors, and covariant slots take vectors. -/
def TensorSlotValue : TensorSlotType.{u}
  | _, _, V, _, _, .inl _ => Module.Dual ℝ V
  | _, _, V, _, _, .inr _ => V

instance {r s : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V] (i : Fin r ⊕ Fin s) :
    AddCommGroup (TensorSlotValue r s V i) := by
  cases i
  · exact inferInstanceAs (AddCommGroup (Module.Dual ℝ V))
  · exact inferInstanceAs (AddCommGroup V)

instance {r s : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V] (i : Fin r ⊕ Fin s) :
    Module ℝ (TensorSlotValue r s V i) := by
  cases i
  · exact inferInstanceAs (Module ℝ (Module.Dual ℝ V))
  · exact inferInstanceAs (Module ℝ V)

abbrev TensorType :=
  ℕ → ℕ → (V : Type u) → [AddCommGroup V] → [Module ℝ V] → Type u

/-- A tensor is multilinear in its covector and vector arguments separately. -/
abbrev TensorValue (r s : ℕ) (V : Type u) [AddCommGroup V] [Module ℝ V] :=
  MultilinearMap ℝ (TensorSlotValue r s V) ℝ

section Algebra

variable {V : Type u} {W : Type v} {Z : Type w}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
  {r s : ℕ}

abbrev tensorTransportType :=
  ∀ {V : Type u} {W : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {r s : ℕ},
    (V ≃ₗ[ℝ] W) → TensorValue r s V ≃ₗ[ℝ] TensorValue r s W

/-- The arguments of a transported tensor are carried back to its source. -/
def tensorTransportValue (e : V ≃ₗ[ℝ] W) :
    TensorValue r s V ≃ₗ[ℝ] TensorValue r s W :=
  LinearEquiv.multilinearMapCongrLeft fun
    | .inl _ => e.dualMap
    | .inr _ => e.symm

def tensorTransport_transType : Prop :=
  ∀ {r s : ℕ} {V : Type u} {W : Type v} {Z : Type w}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
    (e : V ≃ₗ[ℝ] W) (f : W ≃ₗ[ℝ] Z) (T : TensorValue r s V),
    tensorTransportValue f (tensorTransportValue e T) = tensorTransportValue (e.trans f) T

def tensorTransport_reflType : Prop :=
  ∀ {r s : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V] (T : TensorValue r s V),
    tensorTransportValue (LinearEquiv.refl ℝ V) T = T

end Algebra

section Fields

variable {E : Type u} {F : Type v} {M : Type w} {N : Type x}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

abbrev TensorFieldType :=
  ℕ → ℕ → (E : Type u) → [NormedAddCommGroup E] → [NormedSpace ℝ E] →
    (M : Type w) → [TopologicalSpace M] → [ChartedSpace E M] → Type (max u w)

abbrev TensorFieldValue (r s : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type w) [TopologicalSpace M] [ChartedSpace E M] :=
  ∀ x : M, TensorValue r s (TangentSpace 𝓘(ℝ, E) x)

abbrev tensorInTangentChartType :=
  ∀ {E : Type u} {M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {r s : ℕ} [IsManifold 𝓘(ℝ, E) ∞ M],
    TensorFieldValue r s E M → M → M → TensorValue r s E

/-- On the chart source the arguments use the dual of the tangent trivialization
and the inverse tangent trivialization, respectively. -/
noncomputable def tensorInTangentChartValue {r s : ℕ} [IsManifold 𝓘(ℝ, E) ∞ M]
    (T : TensorFieldValue r s E M) (a x : M) : TensorValue r s E :=
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) a
  (T x).compLinearMap fun
    | .inl _ => (e.linearMapAt ℝ x).dualMap
    | .inr _ => e.symmₗ ℝ x

abbrev TensorFieldSmoothType :=
  ∀ {E : Type u} {M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {r s : ℕ} [IsManifold 𝓘(ℝ, E) ∞ M],
    TensorFieldValue r s E M → Prop

/-- Smoothness is tested by scalar evaluations against fixed chart arguments. -/
def TensorFieldSmoothValue {r s : ℕ} [IsManifold 𝓘(ℝ, E) ∞ M]
    (T : TensorFieldValue r s E M) : Prop :=
  ∀ (a : M) (q : ∀ i : Fin r ⊕ Fin s, TensorSlotValue r s E i),
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => tensorInTangentChartValue T a x q)
      (chartAt E a).source

abbrev SmoothTensorFieldType :=
  (r s : ℕ) → (E : Type u) → [NormedAddCommGroup E] → [NormedSpace ℝ E] →
    (M : Type w) → [TopologicalSpace M] → [ChartedSpace E M] →
    [IsManifold 𝓘(ℝ, E) ∞ M] → Type (max u w)

abbrev SmoothTensorFieldValue (r s : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type w) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :=
  {T : TensorFieldValue r s E M // TensorFieldSmoothValue T}

/-- Choose the dual basis in the covector slots and the original basis in the vector slots. -/
noncomputable def tensorSlotBasis {ι : Type*} [Finite ι] {r s : ℕ} (b : Basis ι ℝ E) :
    (i : Fin r ⊕ Fin s) → Basis ι ℝ (TensorSlotValue r s E i) := by
  classical
  intro i
  cases i
  · exact b.dualBasis
  · exact b

def tensorFieldSmooth_iff_componentsType : Prop :=
  ∀ {r s : ℕ} {E : Type u} {M : Type w} {ι : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι] (b : Basis ι ℝ E)
    (T : TensorFieldValue r s E M),
    TensorFieldSmoothValue T ↔
      ∀ (a : M) (j : Fin r ⊕ Fin s → ι),
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (fun x => tensorInTangentChartValue T a x (fun i => tensorSlotBasis b i (j i)))
          (chartAt E a).source

abbrev tensorPullbackType :=
  ∀ {E : Type u} {F : Type v} {M : Type w} {N : Type x}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N] {r s : ℕ},
    (M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) → TensorFieldValue r s F N → TensorFieldValue r s E M

/-- Pullback by a diffeomorphism transports each value back by the inverse differential. -/
noncomputable def tensorPullbackValue {r s : ℕ} (f : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (T : TensorFieldValue r s F N) : TensorFieldValue r s E M :=
  fun x => tensorTransportValue (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.symm
    (T (f x))

abbrev TensorFieldInvariantUnderType :=
  ∀ {E : Type u} {M : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] {r s : ℕ},
    (M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) → TensorFieldValue r s E M → Prop

def TensorFieldInvariantUnderValue {r s : ℕ} (f : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (T : TensorFieldValue r s E M) : Prop :=
  tensorPullbackValue f T = T

def tensorFieldInvariantUnder_iff_transportType : Prop :=
  ∀ {r s : ℕ} {E : Type u} {M : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (f : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (T : TensorFieldValue r s E M),
    TensorFieldInvariantUnderValue f T ↔
      ∀ x, tensorTransportValue (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        (T x) = T (f x)

end Fields

section Inertia

abbrev InertiaIndex (p q z : ℕ) := Fin p ⊕ (Fin q ⊕ Fin z)

abbrev diagonalSignFormType :=
  (p q z : ℕ) → LinearMap.BilinForm ℝ (InertiaIndex p q z → ℝ)

/-- The model form with p positive, q negative and z zero entries. -/
noncomputable def diagonalSignFormValue (p q z : ℕ) :
    LinearMap.BilinForm ℝ (InertiaIndex p q z → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal (fun
    | .inl _ => 1
    | .inr (.inl _) => -1
    | .inr (.inr _) => 0))

abbrev HasTensorInertiaType :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V],
    LinearMap.BilinForm ℝ V → ℕ → ℕ → ℕ → Prop

/-- Congruence to the diagonal sign form. A nondegenerate signature has z = 0. -/
def HasTensorInertiaValue {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (p q z : ℕ) : Prop :=
  ∃ e : V ≃ₗ[ℝ] (InertiaIndex p q z → ℝ), LinearMap.BilinForm.congr e B =
    diagonalSignFormValue p q z

def hasTensorInertia_congrType : Prop :=
  ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (B : LinearMap.BilinForm ℝ V) (p q z : ℕ),
    HasTensorInertiaValue (LinearMap.BilinForm.congr e B) p q z ↔ HasTensorInertiaValue B p q z

end Inertia

end Specs.GeoEleven.TensorFields
