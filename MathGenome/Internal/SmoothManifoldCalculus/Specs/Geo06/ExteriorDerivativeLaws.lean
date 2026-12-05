import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative

/-! The square, product rule, and characterization of the smooth exterior derivative. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.ExteriorDerivativeLaws

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
open ExteriorDerivative (exteriorDerivativeValue)

universe u

/-- A proposed family on the intrinsic exterior fields. Its axioms and its
uniqueness are evaluated on smooth sections. -/
abbrev OperatorFamily :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (_B : ∀ k, FormBundle C k)
    (k : ℕ), Field S k → Field S (k+1)

/-- Restriction to an open subset with its induced maximal smooth atlas is
pullback by the inclusion, using the actual differential of that inclusion. -/
def RestrictionCompatible (D : OperatorFamily.{u}) : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
    (s : Set M) (hs : IsOpen s) (R : SmoothManifold n a s)
    (hi : IsSmoothMap R S Subtype.val),
    R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val s hs) →
    ∀ (A : CotangentBundle R) (E : ∀ k, FormBundle A k) (k : ℕ) (ω : Field S k),
      IsForm (B k) ω →
      let res : ∀ {j : ℕ}, Field S j → Field R j :=
        @FormPullback.smoothPullbackValue n n a a s M _ _ R S Subtype.val hi
      res (D C B k ω) = D A E k (res ω)

def squareType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k : ℕ)
    (B : FormBundle C k) (ω : Field S k), IsForm B ω →
      exteriorDerivativeValue C (k+1) (exteriorDerivativeValue C k ω) = 0

/-- The degree conventions on the three terms agree in the full exterior
algebra, via the injective inclusions of the homogeneous fibers. -/
def leibnizType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k l : ℕ)
    (B : FormBundle C k) (E : FormBundle C l) (α : Field S k) (β : Field S l),
    IsForm B α → IsForm E β → ∀ p,
    (exteriorDerivativeValue C (k+l) (fieldWedge (k := k) (l := l) α β) p :
      ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p))) =
    (wedge (V := TangentSpace S p) (k := k+1) (l := l)
      (exteriorDerivativeValue C k α p) (β p) :
      ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p))) +
    (-1 : ℝ)^k • (wedge (V := TangentSpace S p) (k := k) (l := l+1)
      (α p) (exteriorDerivativeValue C l β p) :
      ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p)))

/-- The canonical family satisfies the local differential axioms and commutes
with restriction. Every family with those properties agrees on smooth forms. -/
def characterizationType : Prop :=
  (∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k),
    DerivativeAxioms C B (exteriorDerivativeValue C)) ∧
  RestrictionCompatible.{u} (fun C _ => exteriorDerivativeValue C) ∧
  ∀ (D : OperatorFamily.{u}), RestrictionCompatible.{u} D →
    (∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
      {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k),
      DerivativeAxioms C B (D C B)) →
    ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
      {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
      (k : ℕ) (ω : Field S k), IsForm (B k) ω →
      exteriorDerivativeValue C k ω = D C B k ω

end Specs.Geo06.ExteriorDerivativeLaws
