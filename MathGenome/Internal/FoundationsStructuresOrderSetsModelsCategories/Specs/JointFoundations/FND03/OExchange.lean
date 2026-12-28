import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Unary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Bases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.AclLaws

open FirstOrder Set Cardinal JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def acl_eq_dcl_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M] [Nonempty M],
    OMinimal L M → ∀ A : Set M, acl_value L A = dcl L A

def dclGeometry_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
    OMinimal L M → IsPregeometryOn univ (dcl L (M := M))

def card_dcl_le_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
    OMinimal L M → ∀ A : Set M,
      lift.{max u v} #(dcl L A) ≤ max (lift.{max u v} #A) (max ℵ₀ (lift.{w} L.card))

def tupleRank_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M],
  Set M → {n : ℕ} → (Fin n → M) → ℕ

noncomputable def tupleRank_value : tupleRank_type.{u,v,w} :=
  fun L {M} _ A {_} t => sSup {k | ∃ I ⊆ range t,
    ClIndependent_value (fun X => dcl L (X ∪ A)) I ∧ I.ncard = k}

def tupleRank_spec_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
    OMinimal L M → ∀ (A : Set M) {n : ℕ} (t : Fin n → M),
    let P := fun I => I ⊆ range t ∧ ClIndependent_value (fun X => dcl L (X ∪ A)) I
    (∃ I, Maximal P I) ∧ ∀ I, Maximal P I →
      range t ⊆ dcl L (I ∪ A) ∧ tupleRank_value L A t = I.ncard

end Specs.JointFoundations.FND03
