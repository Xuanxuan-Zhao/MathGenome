import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Mansfield
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LevelCertificates
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CantorTransfer

namespace PC2D1.FND06.D01_05
open FND05.SequenceTrees Projective
universe u

def PerfectSetProperty {X : Type u} [TopologicalSpace X] (A : Set X) :=
  A.Countable ∨ ∃ f : Cantor → X, Topology.IsEmbedding f ∧ Set.range f ⊆ A

def SigmaPSP : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X),
    sigma 2 A → PerfectSetProperty A

def CoanalyticPSP : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X),
    Analytic.coanalytic A → PerfectSetProperty A

namespace Expected
def pointclasses : Prop := SigmaPSP.{u} ↔ CoanalyticPSP.{u}

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open Core.Absolute Codes Codes.Grid Mansfield RankSearch.Internal

/-- Internal interpretation of the effective dichotomy, with agreement of
the section tests on all represented pairs at standard omega. -/
def codedDichotomy : Prop :=
  ∃ P : Core.Truth.Programs,
    ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ o, leastInductive E o →
    (∃ B : Machine E o, B.Laws ∧ B.represents P ∧ B.codeSets) ∧
    ∀ r, setIncl E r o →
      let S := PC2D1.FND06.Constructible.relativeL E P r
      Core.Constructible.HierarchyLaws E P false true r ∧ r ∈ S ∧
      ∀ D : Machine E o, D.Laws → D.represents canonical → Function.Surjective D.ops.num →
      let ν := fun n => (D.ops.num n).val
      ∀ A, RankSearch.Sigma12 (some {n | E (ν n) r}) A →
        ∃ d ∈ S, (∀ x, x ∈ A ↔ ∃ y, WellFounded (RankSearch.Triggered {n | E (ν n) d} x y)) ∧
          (∀ X Y, Maps E X o o → Maps E Y o o → ∀ x y : Baire,
            (∀ i, graphValue E X (ν i) (ν (x i))) →
            (∀ i, graphValue E Y (ν i) (ν (y i))) →
            ∀ i j, Edge E o d X Y (ν i) (ν j) ↔ RankSearch.Triggered {n | E (ν n) d} x y i j) ∧
          ({x | Projection E o d x} ⊆ S ∨ CantorCopy E o {x | Projection E o d x})
end Expected

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Absolute
open LevelCertificates

abbrev memV (x y : V) := x ∈ y
noncomputable def naturals : V := ZFSet.range vn
noncomputable def inner (r : Set ℕ) : Set V :=
  PC2D1.FND06.Constructible.relativeL memV canonical (ZFSet.range fun i : r => vn i.val)

noncomputable def realGraph (x : Baire) : V :=
  ZFSet.range fun i => ZFSet.pair (vn i) (vn (x i))

def OmegaOneGap : Prop :=
  ∀ r : Set ℕ, ∃ (w l : inner r) (k : V), w.val = naturals ∧
    isSuccessorCardinal (sub memV (inner r)) w l ∧
    isSuccessorCardinal memV naturals k ∧ l.val ∈ k

namespace Expected
def dichotomy : Prop :=
  ∀ r A, RankSearch.Sigma12 (some r) A →
    (∀ x ∈ A, realGraph x ∈ inner r) ∨
    ∃ f : Cantor → Baire, Topology.IsEmbedding f ∧ Set.range f ⊆ A

def criterion : Prop := CoanalyticPSP.{u} ↔ OmegaOneGap
end Expected
end PC2D1.FND06.D01_05
