import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientAlgebra
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs

universe s w u

namespace UniversalAlgebra

open Filter

variable {S : Signature.{s}} {I : Type w} {A : I → Type u}

namespace Algebra

variable (M : ∀ i, Algebra S (A i)) (U : Ultrafilter I)

/-- Agreement on a member of the ultrafilter is a congruence on the coordinatewise product. -/
def ultraproductCongruence : Congruence (Algebra.pi M) := by
  refine Congruence.ofSetoid ((U : Filter I).productSetoid A) ?_
  intro σ a b h
  change ∀ᶠ i in (U : Filter I),
    (M i).op σ (fun j => a j i) = (M i).op σ (fun j => b j i)
  -- The intersection over the argument positions is the whole index type when the arity is zero.
  have hAll : ∀ᶠ i in (U : Filter I), ∀ j : Fin (S.arity σ), a j i = b j i :=
    eventually_all.mpr h
  exact hAll.mono fun i hi => congrArg ((M i).op σ) (funext hi)

@[simp]
theorem ultraproductCongruence_iff (x y : ∀ i, A i) :
    ultraproductCongruence M U x y ↔ {i | x i = y i} ∈ U :=
  Iff.rfl

/-- The ultraproduct is the quotient of the coordinatewise product by agreement in the
ultrafilter. The existence of the ultrafilter ensures that the index type is nonempty. -/
def ultraproduct : Algebra S ((U : Filter I).Product A) :=
  (ultraproductCongruence M U).quotientAlgebra

/-- The class map from the product algebra to its ultraproduct. -/
def ultraproductProjection : Hom (Algebra.pi M) (ultraproduct M U) :=
  (ultraproductCongruence M U).quotientMap

theorem ultraproductProjection_surjective : Function.Surjective (ultraproductProjection M U) :=
  (ultraproductCongruence M U).quotientMap_surjective

@[simp]
theorem ultraproductProjection_eq_iff (x y : ∀ i, A i) :
    ultraproductProjection M U x = ultraproductProjection M U y ↔ {i | x i = y i} ∈ U :=
  (ultraproductCongruence M U).quotientMap_eq_iff x y

theorem ultraproduct_op_projection (σ : S.Symbol) (a : Fin (S.arity σ) → ∀ i, A i) :
    (ultraproduct M U).op σ (fun j => ultraproductProjection M U (a j)) =
      ultraproductProjection M U (fun i => (M i).op σ (fun j => a j i)) :=
  ((ultraproductProjection M U).map_op σ a).symm

end Algebra

theorem ultraproduct_nonempty (U : Ultrafilter I) (h : ∀ i, Nonempty (A i)) :
    Nonempty ((U : Filter I).Product A) :=
  ⟨(fun i => Classical.choice (h i) : ∀ i, A i)⟩

/-- A family of nonempty algebras has a nonempty ultraproduct. -/
def NonemptyAlg.ultraproduct (M : I → NonemptyAlg.{s, u} S) (U : Ultrafilter I) :
    NonemptyAlg.{s, max w u} S :=
  ⟨⟨(U : Filter I).Product (fun i => (M i).val.Carrier),
      Algebra.ultraproduct (fun i => (M i).val.algebra) U⟩,
    ultraproduct_nonempty U (fun i => (M i).property)⟩

end UniversalAlgebra
