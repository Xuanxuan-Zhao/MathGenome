import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamComplex

/-! The real graded algebra of ordinary de Rham classes and its pullback laws. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Specs.Geo06.DeRhamAlgebra

open CategoryTheory
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.DeRhamData
open Specs.Geo06.DeRhamComplex

attribute [local irreducible] _root_.SmoothManifolds.TangentData.smoothGermAlgebra
  _root_.SmoothManifolds.TangentData.pointDerivations

universe u

section Manifold
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}

/-- The homogeneous real-bilinear multiplication and degree-zero unit. -/
structure CohomologyAlgebra (K : Calculus C B) where
  mul : ∀ i j : ℤ, cohomologyTerm K i →ₗ[ℝ] cohomologyTerm K j →ₗ[ℝ] cohomologyTerm K (i+j)
  one : cohomologyTerm K 0

def CohomologyAlgebra.wedgeClass {K : Calculus C B} (P : CohomologyAlgebra K) : Prop :=
  ∀ k l : ℕ, ∀ (α : K.closed k) (β : K.closed l),
    ∃ γ : K.closed (k+l),
      γ.val.val = fieldWedge α.val.val β.val.val ∧
      P.mul (.ofNat k) (.ofNat l) (K.classOf k α) (K.classOf l β) = K.classOf (k+l) γ

def CohomologyAlgebra.unitClass {K : Calculus C B} (P : CohomologyAlgebra K) : Prop :=
  ∃ ε : K.closed 0,
    ε.val.val = _root_.SmoothManifolds.FormPullbackData.scalarField S (fun _ => 1) ∧
    P.one = K.classOf 0 ε

def CohomologyAlgebra.assoc {K : Calculus C B} (P : CohomologyAlgebra K) : Prop :=
  ∀ i j k (x : cohomologyTerm K i) (y : cohomologyTerm K j) (z : cohomologyTerm K k),
    cast (congrArg (fun d => ↥(cohomologyTerm K d)) (add_assoc i j k))
      (P.mul (i+j) k (P.mul i j x y) z) = P.mul i (j+k) x (P.mul j k y z)

def CohomologyAlgebra.comm {K : Calculus C B} (P : CohomologyAlgebra K) : Prop :=
  ∀ i j (x : cohomologyTerm K i) (y : cohomologyTerm K j),
    P.mul i j x y = (-1 : ℝ) ^ (i*j) •
      cast (congrArg (fun d => ↥(cohomologyTerm K d)) (add_comm j i)) (P.mul j i y x)

def CohomologyAlgebra.oneMul {K : Calculus C B} (P : CohomologyAlgebra K) : Prop :=
  ∀ i (x : cohomologyTerm K i),
    cast (congrArg (fun d => ↥(cohomologyTerm K d)) (zero_add i)) (P.mul 0 i P.one x) = x

def CohomologyAlgebra.mulOne {K : Calculus C B} (P : CohomologyAlgebra K) : Prop :=
  ∀ i (x : cohomologyTerm K i),
    cast (congrArg (fun d => ↥(cohomologyTerm K d)) (add_zero i)) (P.mul i 0 x P.one) = x

/-- The degreewise laws of a unital graded-commutative real algebra, with
multiplication and unit identified on the actual closed representatives. -/
structure IsCohomologyAlgebra {K : Calculus C B} (P : CohomologyAlgebra K) : Prop where
  wedge_class : P.wedgeClass
  unit_class : P.unitClass
  assoc : P.assoc
  comm : P.comm
  one_mul : P.oneMul
  mul_one : P.mulOne

def algebra_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : Calculus C B), ∃ P : CohomologyAlgebra K, IsCohomologyAlgebra P

def manifold_algebra_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M),
    ∃ (C : CotangentBundle S) (B : ∀ k, FormBundle C k) (K : CanonicalCalculus C B)
      (P : CohomologyAlgebra K.val), IsCohomologyAlgebra P

end Manifold

/-- The induced pullback respects the product and the unit on the actual quotient,
in all integer degrees. -/
def pullback_productType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    {K : Calculus C B} {J : Calculus A E}
    (P : CohomologyAlgebra K) (R : CohomologyAlgebra J) {f : M → N} {hf : IsSmoothMap S T f}
    (F : Pullback K J f hf), IsCohomologyAlgebra P → IsCohomologyAlgebra R →
    (Pullback.cohomologyZValue F 0).hom R.one = P.one ∧
      ∀ i j (x : cohomologyTerm J i) (y : cohomologyTerm J j),
        (Pullback.cohomologyZValue F (i+j)).hom (R.mul i j x y) =
          P.mul i j ((Pullback.cohomologyZValue F i).hom x)
            ((Pullback.cohomologyZValue F j).hom y)

def pullback_idType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : Calculus C B} {hf : IsSmoothMap S S id} (F : Pullback K K id hf) (i : ℤ),
    Pullback.cohomologyZValue F i = 𝟙 (cohomologyTerm K i)

def pullback_compType : Prop :=
  ∀ {n m r : ℕ} {a b c : ModelKind} {M N Q : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {U : SmoothManifold r c Q}
    {C : CotangentBundle S} {A : CotangentBundle T} {V : CotangentBundle U}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k} {W : ∀ k, FormBundle V k}
    {K : Calculus C B} {J : Calculus A E} {L : Calculus V W}
    {f : M → N} {g : N → Q}
    {hf : IsSmoothMap S T f} {hg : IsSmoothMap T U g} {hgf : IsSmoothMap S U (g ∘ f)}
    (F : Pullback K J f hf) (G : Pullback J L g hg) (H : Pullback K L (g ∘ f) hgf)
    (i : ℤ),
    Pullback.cohomologyZValue H i = Pullback.cohomologyZValue G i ≫ Pullback.cohomologyZValue F i

end Specs.Geo06.DeRhamAlgebra
