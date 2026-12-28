import Mathlib.ModelTheory.Ultraproducts

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
universe i u v w b
namespace Specs.JointFoundations.FND03

def ultraproductClasses_type : Prop :=
  ∀ {I : Type i} [Nonempty I] (U : Ultrafilter I) (M : I → Type w)
    [∀ a, Nonempty (M a)],
    Nonempty ((U : Filter I).Product M) ∧
    (∀ x y : ∀ a, M a, (x : (U : Filter I).Product M) = (y : (U : Filter I).Product M) ↔
      {a | x a = y a} ∈ U)

def ultraproductSymbols_type : Prop :=
  ∀ {I : Type i} [Nonempty I] (U : Ultrafilter I) (L : Language.{u,v})
    {M : I → Type w} [∀ a, L.Structure (M a)] [∀ a, Nonempty (M a)]
    {n : ℕ} (x : Fin n → ∀ a, M a),
    (∀ f : L.Functions n, (funMap f fun j => (x j : (U : Filter I).Product M)) =
      (fun a => funMap f fun j => x j a : (U : Filter I).Product M)) ∧
    (∀ r : L.Relations n, (RelMap r fun j => (x j : (U : Filter I).Product M)) ↔
      {a | RelMap r fun j => x j a} ∈ U)

def ultraproductTruth_type : Prop :=
  ∀ {I : Type i} [Nonempty I] (U : Ultrafilter I) {L : Language.{u,v}}
    {M : I → Type w} [∀ a, L.Structure (M a)] [∀ a, Nonempty (M a)]
    {β : Type b} (φ : L.Formula β) (x : β → ∀ a, M a),
    (φ.Realize fun j => (x j : (U : Filter I).Product M)) ↔
      {a | φ.Realize fun j => x j a} ∈ U

end Specs.JointFoundations.FND03
