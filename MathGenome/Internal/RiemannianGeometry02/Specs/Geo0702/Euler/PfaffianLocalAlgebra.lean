import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.PfaffianAlgebra

/-! The local homogeneous-form interfaces used in the Euler form construction. -/

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Euler.PfaffianLocalAlgebra

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.PfaffianAlgebra
open scoped BigOperators

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

abbrev ExteriorAtValue (S : SmoothManifold n a M) (p : M) :=
  ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p))

def evalFormValue (p : M) (k : ℕ) : smoothFormValue S k →ₗ[ℝ] ExteriorAtValue S p where
  toFun := valueAt p
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def evalMatrixValue {r k : ℕ} (p : M) :
    SquareForms S r k →ₗ[ℝ] Matrix (Fin r) (Fin r) (ExteriorAtValue S p) where
  toFun A := Matrix.of fun i j => evalFormValue p k (A i j)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

abbrev ExteriorAtType := type_of% @ExteriorAtValue
abbrev evalFormType := type_of% @evalFormValue
abbrev evalMatrixType := type_of% @evalMatrixValue

def eval_injectiveType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {k : ℕ} {α β : smoothFormValue S k},
    (∀ q : M, evalFormValue q k α = evalFormValue q k β) → α = β

def evalMatrix_applyType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r k : ℕ} (p : M) (A : SquareForms S r k)
    (i j : Fin r), evalMatrixValue p A i j = evalFormValue p k (A i j)

def evalMatrix_wedgeType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r k l : ℕ} (p : M)
    (A : SquareForms S r k) (B : SquareForms S r l),
    evalMatrixValue p (matrixWedgeValue A B) = evalMatrixValue p A * evalMatrixValue p B

def eval_unitType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (p : M), evalFormValue (S := S) p 0 (unitFormValue S) = 1

def curvature_pullbackType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {l : ℕ} {b : ModelKind} {N : Type u}
    [TopologicalSpace N] {T : SmoothManifold l b N}
    (f : N → M) (hf : IsSmoothMap T S f) {r : ℕ} (A : SquareForms S r 1),
    (Matrix.of fun i j => pullbackValue f hf 2 (curvatureMatrixValue A i j)) =
      curvatureMatrixValue (Matrix.of fun i j => pullbackValue f hf 1 (A i j))

def eulerForm_pullbackType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {l : ℕ} {b : ModelKind} {N : Type u}
    [TopologicalSpace N] {T : SmoothManifold l b N}
    (f : N → M) (hf : IsSmoothMap T S f) {m : ℕ} (Ω : SquareForms S (2*m) 2),
    pullbackValue f hf (2*m) (eulerFormValue Ω) =
      eulerFormValue (Matrix.of fun i j => pullbackValue f hf 2 (Ω i j))

def eulerForm_invariantType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {m : ℕ} (Ω Λ : SquareForms S (2*m) 2),
    isSkewValue Ω →
    (∀ p : M, ∃ Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ,
      Q.transpose * Q = 1 ∧ Q.det = 1 ∧
      ∀ i j, valueAt p (Λ i j) =
        ∑ x, ∑ y, (Q x i * Q y j) • valueAt p (Ω x y)) →
    eulerFormValue Λ = eulerFormValue Ω

def polarized_overlapType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {l : ℕ} {b : ModelKind} {N : Type u}
    [TopologicalSpace N] {T : SmoothManifold l b N}
    (f : N → M) (hf : IsSmoothMap T S f) {m : ℕ} (k : Fin m → ℕ)
    (F : (i : Fin m) → SquareForms S (2*m) (k i))
    (G : (i : Fin m) → SquareForms T (2*m) (k i)),
    (∀ s, isSkewValue (F s)) →
    (∀ p : N, ∃ Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ,
      Q.transpose * Q = 1 ∧ Q.det = 1 ∧
      ∀ s i j, valueAt p (G s i j) =
        ∑ x, ∑ y, (Q x i * Q y j) • valueAt p (pullbackValue f hf (k s) (F s x y))) →
    pullbackValue f hf (∑ i, k i) (polarizedPfaffianValue k F) = polarizedPfaffianValue k G

def curvature_gauge_productType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} (A B : SquareForms S r 1) (Q : SquareForms S r 0),
    (matrixWedgeValue A Q + matrixDValue Q = matrixWedgeValue Q B) → ∀ p : M,
    evalMatrixValue p (curvatureMatrixValue A) * evalMatrixValue p Q =
      evalMatrixValue p Q * evalMatrixValue p (curvatureMatrixValue B)

end Specs.Geo0702.Euler.PfaffianLocalAlgebra
