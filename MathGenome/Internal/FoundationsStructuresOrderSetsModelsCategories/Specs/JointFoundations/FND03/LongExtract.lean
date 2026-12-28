import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Indisc
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Partition
import Mathlib.SetTheory.Cardinal.Aleph

open FirstOrder FirstOrder.Language Cardinal Order
universe u
namespace JointFoundations.FND03

noncomputable def bethFrom (κ : Cardinal.{u}) (o : Ordinal.{u}) : Cardinal.{u} :=
  max κ (⨆ a : Set.Iio o, 2 ^ bethFrom κ a)
termination_by o
decreasing_by exact a.2

noncomputable abbrev extractionLength (κ : Cardinal.{u}) := bethFrom κ (succ κ).ord

variable (L : Language.{u,u}) {M : Type u} [L.Structure M] [Nonempty M]
  (A : Set M) {α I : Type u} [LinearOrder I] (s : I → α → M)

def listColors (n : ℕ) :=
  Set.range fun x : {x : Fin n → I // StrictMono x} =>
    (namedTheory L A).typeOf (fun p : Fin n × α => s (x.val p.1) p.2)

def LongExtractSpec : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → extractionLength κ ≤ #I →
    (∀ n, #(listColors L A s n) ≤ κ) →
    ∃ (N : Type u) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (r : ℕ → α → N),
      letI := constantsOn.structure (fun b : A => e b.val)
      ∀ n : ℕ, ∃ x : Fin n → I, StrictMono x ∧
        ∀ y : Fin n → ℕ, StrictMono y → ∀ φ : L[[A]].Formula (Fin n × α),
          φ.Realize (fun p => r (y p.1) p.2) ↔
          φ.Realize (fun p => s (x p.1) p.2)

def ListBoundSpec : Prop :=
  ∀ η : Cardinal.{u}, #α ≤ η →
    let κ := 2 ^ (max L.card ℵ₀ + #A + η)
    ℵ₀ ≤ κ ∧ ∀ n, #(listColors L A s n) ≤ κ

end JointFoundations.FND03

namespace JointFoundations.FND03
def longExtract_type : Prop := ∀ (L : Language.{u,u}) {M : Type u} [L.Structure M] [Nonempty M]
    (A : Set M) {α I : Type u} [LinearOrder I] (s : I → α → M), LongExtractSpec L A s
def listBound_type : Prop := ∀ (L : Language.{u,u}) {M : Type u} [L.Structure M] [Nonempty M]
    (A : Set M) {α I : Type u} [LinearOrder I] (s : I → α → M), ListBoundSpec L A s
end JointFoundations.FND03
