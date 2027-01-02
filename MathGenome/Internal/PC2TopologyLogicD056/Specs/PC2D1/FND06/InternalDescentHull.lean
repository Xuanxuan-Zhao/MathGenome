import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentCopy

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.InternalDescentHull
open InternalIteration InternalCuts InternalDescentDiagram InternalDescentCopy
variable {M : Type u} (E : M → M → Prop)

/-- Both the indexing bijection and the binary relation are in S.
The subset code can be read with the ordinal pairing in either model. -/
structure Transfer (S N H φ B : M) : Prop where
  room : CollapseRoom E N φ
  code : ∃ a e p q c f, E a S ∧ graphOn E a φ ∧ isRange E a H ∧
    (∀ x y z, graphValue E a x z → graphValue E a y z → x = y) ∧
    E e S ∧ CopyCut.RelationOn E φ φ e ∧
    (∀ i j x y, graphValue E a i x → graphValue E a j y →
      (graphValue E e i j ↔ E x y)) ∧
    E p S ∧ Coding E p φ ∧ E q N ∧ Coding E q φ ∧
    E c S ∧ setIncl E c φ ∧ Binary E p φ c (graphValue E e) ∧
    E c N ∧ Binary E q φ c (graphValue E e) ∧ E e N ∧
    Core.Recursion.minimalProperty E φ e ∧
    Core.Collapse.extensional (fun x => E x φ) (graphValue E e) ∧
    E B N ∧ E f N ∧ Core.Collapse.setIso E φ e B f ∧
    ∀ D g, Core.Collapse.setIso E φ e D g → D = B ∧ g = f

variable [Nonempty M]

structure Shrink {o : M} (I : Machine E o) (p : Programs) (N S φ Q R u B s : M) : Prop where
  hull : ∃ H X h a b f, E H S ∧ setIncl E H R ∧ Closed E o H ∧
    Level E (fun x => E x S) φ X ∧ setIncl E X H ∧ E φ H ∧ E u H ∧
    E h H ∧ Into E h o u ∧ (∀ x, E x u → ∃ i, graphValue E h i x) ∧
    Membership E R a ∧ Hull.Elementary I p H R a ∧
    Membership E H b ∧ Core.Collapse.setIso E H b B f ∧
    Core.Collapse.equation E (fun x => E x H) (graphValue E b) (graphValue E f) ∧
    (∀ x, E x X → graphValue E f x x) ∧ graphValue E f φ φ ∧
    (∀ x, E x Q → graphValue E f x x) ∧ graphValue E f u s ∧
    (∀ x y, graphValue E u x y → ∃ z, graphValue E f y z ∧ graphValue E s x z) ∧
    (∃ h', graphValue E f h h' ∧ E h' B ∧ Into E h' o s ∧
      ∀ x, E x s → ∃ i, graphValue E h' i x) ∧
    Transfer E S N H φ B
  target : Target E I Q B s
  descent : E B N

/-- A formula with set parameters for the invariant. Extension then
only needs graph inclusion and a membership test on the new entry. -/
def DefinableHistory {o : M} (I : Machine E o) (t D : M) :=
  ∃ (n : ℕ) (F : TupleForm (3 + n)) (a : Fin n → M), ∀ i P σ,
    Core.satisfies E F (Fin.append ![i,P,σ] a) ↔ History E I t D i P σ

namespace Expected

/-- In the bounded hull construction (paper.tex 17782–17791), derive
binary intersections in S for DescentHullClosure from Copied.parent
and Copied.square.lower. Transfer the closed Separation instance for
membership in a parameter using Instances at arity zero, then use
Copied.range for transitivity. Copied.segment only gives Separation
in R. Apply closure to the size witnesses and the same Skolem operation
whose stability yields elementarity. -/
def extend : Prop :=
  ∀ {V : Type u} [Nonempty V] (e : V → V → Prop), SetTheory.models e Core.ZFC →
  ∀ o, leastInductive e o → ∀ tree rows, OmegaTree e o tree → Diagram e o tree rows →
  ∀ (I : Machine e o) (p : Programs), I.Laws → I.represents p →
  (∀ A B f, Embedding e I A B f → Instances e A B f) →
  ∀ v H T q t D, Reduction e I p tree rows v H T q t D →
  DefinableHistory e I t D ∧
  ∀ i j P σ, e i o → Next e i j → History e I t D i P σ →
    ∃ N B s P' σ', graphValue e P i N ∧ e B N ∧
      setIncl e P P' ∧ setIncl e σ σ' ∧ graphValue e P' j B ∧ graphValue e σ' j s ∧
      History e I t D j P' σ' ∧
      ∃ b k r g β A C U J γ A' Y Z O d Q G X M N' f π l φ F W S L K δ R u,
        Active e t i b k r g ∧ Row e D i β A C U J ∧ Row e D b γ A' Y Z O ∧
        Row e D j d Q G X M ∧ graphValue e P b N' ∧ graphValue e σ i f ∧
        graphValue e σ b π ∧
        Copied e I A A' Q C U J k r g d N N' f π l φ F W S L K δ R u ∧
        Shrink e I p N S φ Q R u B s
end Expected
end PC2D1.FND06.InternalDescentHull
