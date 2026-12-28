import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SetLos

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
universe i u v w b
namespace JointFoundations.FND03

theorem ultraproductClasses
    {I : Type i} [Nonempty I] (U : Ultrafilter I) (M : I → Type w)
    [∀ a, Nonempty (M a)] :
    Nonempty ((U : Filter I).Product M) ∧
    (∀ x y : ∀ a, M a, (x : (U : Filter I).Product M) = (y : (U : Filter I).Product M) ↔
      {a | x a = y a} ∈ U) := by
  refine ⟨inferInstance, fun x y => ?_⟩
  exact Quotient.eq''

theorem ultraproductSymbols
    {I : Type i} [Nonempty I] (U : Ultrafilter I) (L : Language.{u,v})
    {M : I → Type w} [∀ a, L.Structure (M a)] [∀ a, Nonempty (M a)]
    {n : ℕ} (x : Fin n → ∀ a, M a) :
    (∀ f : L.Functions n, (funMap f fun j => (x j : (U : Filter I).Product M)) =
      (fun a => funMap f fun j => x j a : (U : Filter I).Product M)) ∧
    (∀ r : L.Relations n, (RelMap r fun j => (x j : (U : Filter I).Product M)) ↔
      {a | RelMap r fun j => x j a} ∈ U) := by
  constructor
  · intro f
    exact Ultraproduct.funMap_cast (u := U) f x
  · intro r
    apply relMap_quotient_mk'

theorem ultraproductTruth
    {I : Type i} [Nonempty I] (U : Ultrafilter I) {L : Language.{u,v}}
    {M : I → Type w} [∀ a, L.Structure (M a)] [∀ a, Nonempty (M a)]
    {β : Type b} (φ : L.Formula β) (x : β → ∀ a, M a) :
    (φ.Realize fun j => (x j : (U : Filter I).Product M)) ↔
      {a | φ.Realize fun j => x j a} ∈ U := FND02.setLos U φ x

end JointFoundations.FND03
