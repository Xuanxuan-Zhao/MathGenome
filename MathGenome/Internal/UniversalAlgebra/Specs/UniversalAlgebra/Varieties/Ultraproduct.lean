import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs

universe s w u

namespace UniversalAlgebra.UltraproductSpec

open Filter

def CongruenceType :=
  {S : Signature.{s}} → {I : Type w} → {A : I → Type u} →
    (M : ∀ i, Algebra S (A i)) → Ultrafilter I →
      Congruence (ProductSpec.algebraValue M)

def congruenceValue : CongruenceType.{s, w, u} :=
  fun {S} {I} {A} M U =>
    { toSetoid := (U : Filter I).productSetoid A
      compatible := by
        intro σ a b h
        change ∀ᶠ i in (U : Filter I),
          (M i).op σ (fun j => a j i) = (M i).op σ (fun j => b j i)
        have hAll : ∀ᶠ i in (U : Filter I), ∀ j : Fin (S.arity σ), a j i = b j i :=
          eventually_all.mpr h
        exact hAll.mono fun i hi => congrArg ((M i).op σ) (funext hi) }

def CongruenceRel : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type u}
    (M : ∀ i, Algebra S (A i)) (U : Ultrafilter I) (x y : ∀ i, A i),
      congruenceValue M U x y ↔ {i | x i = y i} ∈ U

def AlgebraType :=
  {S : Signature.{s}} → {I : Type w} → {A : I → Type u} →
    (∀ i, Algebra S (A i)) → (U : Ultrafilter I) → Algebra S ((U : Filter I).Product A)

def algebraValue : AlgebraType.{s, w, u} :=
  fun M U => QuotientAlgebraSpec.quotientAlgebraValue (congruenceValue M U)

def ProjectionType :=
  {S : Signature.{s}} → {I : Type w} → {A : I → Type u} →
    (M : ∀ i, Algebra S (A i)) → (U : Ultrafilter I) →
      Hom (ProductSpec.algebraValue M) (algebraValue M U)

def projectionValue : ProjectionType.{s, w, u} :=
  fun M U => QuotientAlgebraSpec.quotientMapValue (congruenceValue M U)

def ProjectionSurjective : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type u}
    (M : ∀ i, Algebra S (A i)) (U : Ultrafilter I),
      Function.Surjective (projectionValue M U)

def ProjectionEqIff : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type u}
    (M : ∀ i, Algebra S (A i)) (U : Ultrafilter I) (x y : ∀ i, A i),
      projectionValue M U x = projectionValue M U y ↔ {i | x i = y i} ∈ U

def OperationOnRepresentatives : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type u}
    (M : ∀ i, Algebra S (A i)) (U : Ultrafilter I)
    (σ : S.Symbol) (a : Fin (S.arity σ) → ∀ i, A i),
      (algebraValue M U).op σ (fun j => projectionValue M U (a j)) =
        projectionValue M U (fun i => (M i).op σ (fun j => a j i))

def NonemptyCarrier : Prop :=
  ∀ {I : Type w} {A : I → Type u} (U : Ultrafilter I),
    (∀ i, Nonempty (A i)) → Nonempty ((U : Filter I).Product A)

def NonemptyAlgebraType :=
  {S : Signature.{s}} → {I : Type w} →
    (I → NonemptyAlg.{s, u} S) → Ultrafilter I → NonemptyAlg.{s, max w u} S

def nonemptyAlgebraValue : NonemptyAlgebraType.{s, w, u} :=
  fun M U =>
    let A i := (M i).val.Carrier
    let N i := (M i).val.algebra
    ⟨⟨(U : Filter _).Product A, algebraValue N U⟩,
      ⟨projectionValue N U (fun i => Classical.choice (M i).property)⟩⟩

end UniversalAlgebra.UltraproductSpec
