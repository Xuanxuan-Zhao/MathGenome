import Mathlib.ModelTheory.Ultraproducts

open FirstOrder Filter
universe i u v w b

namespace Specs.JointFoundations.FND02

def setLos_type : Prop :=
  ∀ {I : Type i} [Nonempty I] (U : Ultrafilter I) {L : Language.{u,v}}
    {M : I → Type w} [∀ a, L.Structure (M a)] [∀ a, Nonempty (M a)]
    {β : Type b} (φ : L.Formula β) (x : β → ∀ a, M a),
    (φ.Realize fun j => (x j : (U : Filter I).Product M)) ↔
      {a | φ.Realize fun j => x j a} ∈ U

def setLosTuple_type : Prop :=
  ∀ {I : Type i} [Nonempty I] (U : Ultrafilter I) {L : Language.{u,v}}
    {M : I → Type w} [∀ a, L.Structure (M a)] [∀ a, Nonempty (M a)]
    {β : Type b} (y : β → (U : Filter I).Product M),
    ∃ x : β → ∀ a, M a, (∀ j, (x j : (U : Filter I).Product M) = y j) ∧
      ∀ φ : L.Formula β, φ.Realize y ↔ {a | φ.Realize fun j => x j a} ∈ U

end Specs.JointFoundations.FND02
