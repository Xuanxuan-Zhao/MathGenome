import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RankSearch
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Constructible

universe u
namespace PC2D1.FND06.Mansfield
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Recursion
open RankSearch.Internal
variable {M : Type u} (E : M → M → Prop)

/-- RankSearch normal form with comparison code d. -/
def Projection (o d x : M) : Prop :=
  Maps E x o o ∧ ∃ y, Maps E y o o ∧ ∃ R, SectionRel E o d x y R ∧ minimalProperty E o R

/-- Binary sequences are subsets of omega. Agreement through input length
n suffices for agreement through output length n. -/
def CantorCopy (o : M) (A : Set M) : Prop :=
  ∃ B f, (∀ c, E c B ↔ setIncl E c o) ∧ graphOn E f B ∧
    (∀ c x, graphValue E f c x → x ∈ A) ∧
    (∀ c b x, graphValue E f c x → graphValue E f b x → c = b) ∧
    ∀ c b x y, graphValue E f c x → graphValue E f b y →
      ∀ n, E n o → (∀ i, E i n → (E i c ↔ E i b)) →
        ∀ i, E i n → ∀ j, graphValue E x i j → graphValue E y i j

def Dichotomy (o : M) (S : Set M) : Prop :=
  ∀ d ∈ S, ∀ A : Set M, (∀ x, x ∈ A ↔ Projection E o d x) →
    A ⊆ S ∨ CantorCopy E o A

/-- Allow the comparison table to be computed from r. The formula has
access to the integers and their finite sequences (in particular, finite
computation histories). No membership of the table in the inner model
is stipulated. -/
def RelativeProjection (o r : M) (A : Set M) : Prop :=
  ∃ seq d, (∀ f, E f seq ↔ ∃ n, E n o ∧ finiteSeq E o n f) ∧
    (∃ φ : Form (Option (Fin 3)), DeltaZero φ ∧
      ∀ i, E i d ↔ E i o ∧ Core.truth E φ (fun j => j.elim i ![o,seq,r])) ∧
    ∀ x, x ∈ A ↔ Projection E o d x

namespace Expected
def inner : Prop :=
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
  ∀ o, leastInductive F o → ∀ S, Core.innerModel F Core.ZFC S → Dichotomy F o S

def mansfield : Prop :=
  ∃ P : Core.Truth.Programs,
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
  ∀ o, leastInductive F o →
  (∃ D : Codes.Machine F o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
  ∀ r, setIncl F r o →
    Core.Constructible.HierarchyLaws F P false true r ∧
    r ∈ PC2D1.FND06.Constructible.relativeL F P r ∧
    Dichotomy F o (PC2D1.FND06.Constructible.relativeL F P r) ∧
    ∀ A, RelativeProjection F o r A →
      A ⊆ PC2D1.FND06.Constructible.relativeL F P r ∨ CantorCopy F o A

open FND05 FND05.SequenceTrees Codes Codes.Grid Core.Absolute
/-- Compile each oracle program once, independently of the universe and real.
The internal table and dichotomy apply even at nonstandard omega. At standard
omega we check the program semantics and specialize to every Sigma12 set,
including agreement of the section relation on represented arguments. -/
def recursive : Prop :=
  ∃ (P : Core.Truth.Programs) (compile : ℕ → Form (Option (Fin 2))),
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
  ∀ o, leastInductive F o →
  (∃ D : Machine F o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
  ∀ r, setIncl F r o →
    let S := PC2D1.FND06.Constructible.relativeL F P r
    let table := fun (e : ℕ) (d : N) => ∀ i, F i d ↔ F i o ∧
      Core.satisfies F (compile e) (fun j => j.elim i ![o,r])
    Core.Constructible.HierarchyLaws F P false true r ∧ r ∈ S ∧
    (∀ e, ∃ d ∈ S, table e d ∧
      ∀ A : Set N, (∀ x, x ∈ A ↔ Projection F o d x) → A ⊆ S ∨ CantorCopy F o A) ∧
    ∀ D : Machine F o, D.Laws → D.represents canonical → Function.Surjective D.ops.num →
      let trace := fun d => {i | F (D.ops.num i).val d}
      (∀ e d, table e d → ∀ i, i ∈ trace d ↔ 1 ∈ Oracle.phi e (trace r) i) ∧
      ∀ A, RankSearch.Sigma12 (some (trace r)) A →
        ∃ e d, table e d ∧ d ∈ S ∧
          (∀ x, x ∈ A ↔ ∃ y, WellFounded (RankSearch.Triggered (trace d) x y)) ∧
          (∀ X Y, Maps F X o o → Maps F Y o o → ∀ x y : Baire,
            (∀ i, graphValue F X (D.ops.num i).val (D.ops.num (x i)).val) →
            (∀ i, graphValue F Y (D.ops.num i).val (D.ops.num (y i)).val) →
            ∀ i j, Edge F o d X Y (D.ops.num i).val (D.ops.num j).val ↔
              RankSearch.Triggered (trace d) x y i j) ∧
          ({x | Projection F o d x} ⊆ S ∨ CantorCopy F o {x | Projection F o d x})
end Expected
end PC2D1.FND06.Mansfield
