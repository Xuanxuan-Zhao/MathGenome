import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Derivative
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RankTransport

open FirstOrder FirstOrder.Language Cardinal Set JointFoundations.FND03
universe u v w z i t
namespace Specs.JointFoundations.FND03

/-- Interpret each formula of p in the ambient N, sending its names along e.
Comparison at every ordinal includes types surviving all stages. -/
def saturatedRankComparison_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}},
    IsSaturated_value L M (ℵ₀ : Cardinal.{0}) → IsSaturated_value L N κ →
    ∀ (e : M ↪ₑ[L] N) {n : ℕ} (p : TypesOver L (univ : Set M) n) (a : Ordinal.{i}),
    p ∈ cbStage_value _ a ↔
      ∀ φ : L[[(univ : Set M)]].Formula (Fin n), Formula.equivSentence φ ∈ p.toTheory →
        rankGEOver_value L univ {x : Fin n → N |
          Formula.Realize (BoundedFormula.constantsVarsEquiv φ)
            (Sum.elim (fun m => e m.val) x)} a

/-- M is the common ambient structure for both parameter sets. -/
def rankSuccessorExtension_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {n : ℕ} (p : TypesOver L A n) (a : Ordinal.{w}),
    typeMorleyRankGE_value L p (a+1) ↔
      ∃ (B : Set M) (h : A ⊆ B) (q : TypesOver L B n),
        restrictParameters h q = p ∧
        q ∈ derivedSet {r : TypesOver L B n | typeMorleyRankGE_value L r a}

def equalityRankExample_type : Prop :=
  ∀ (M : Type w) [Language.empty.Structure M] [Infinite M],
    ∃ p : TypesOver Language.empty (∅ : Set M) 1,
      (∀ q : TypesOver Language.empty (∅ : Set M) 1, q = p) ∧
      IsIsolatedType_value p ∧ HasTypeMorleyRank_value Language.empty p 1

end Specs.JointFoundations.FND03
