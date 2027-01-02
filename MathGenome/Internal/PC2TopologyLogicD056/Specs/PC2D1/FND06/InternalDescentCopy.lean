import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentDiagram

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.InternalDescentCopy
open InternalIteration InternalCuts InternalDescentDiagram
variable {M : Type u} (E : M → M → Prop)

def Common (A B r X : M) :=
  Level E (fun x => E x A) r X ∧ Level E (fun x => E x B) r X

def Agree (f g X : M) :=
  ∀ x, E x X → ∀ y, graphValue E f x y ↔ graphValue E g x y

/-- The two tables have domain i+1. No chronological membership
condition is needed to perform the copy. -/
structure History {o : M} (I : Machine E o) (t D i P σ : M) : Prop where
  tables : ∃ j, Next E i j ∧ graphOn E P j ∧ graphOn E σ j
  targets : ∀ l β A C U J N f, Le E l i → Row E D l β A C U J →
    graphValue E P l N → graphValue E σ l f → Target E I A N f
  coherence : ∀ h l b k r g β A C U J N B f s φ,
    E h l → Le E l i → Active E t h b k r g → Row E D h β A C U J →
    graphValue E P h N → graphValue E P l B → graphValue E σ h f →
    graphValue E σ l s → graphValue E f r φ →
    graphValue E s r φ ∧ (∃ X, Common E N B φ X) ∧
      ∃ X, Level E (fun x => E x A) r X ∧ Agree E f s X

/-- J and L are the two constant-name embeddings. K copies all names
before restriction to the indicated levels. -/
structure Square {o : M} (I : Machine E o)
    (B P C U J W S L π σ K : M) : Prop where
  lower : Embedding E I P S L
  copy : Embedding E I U S K
  names : ∀ f a x h b, Name E C f a x → graphValue E π f h →
    graphValue E σ a b → ∃ y, Name E W h b y ∧ graphValue E K x y
  commutes : ∀ x y z, E x B → graphValue E J x y → graphValue E π x z →
    ∃ w, graphValue E K y w ∧ graphValue E L z w

structure Copied {o : M} (I : Machine E o)
    (A B Q C U J k r g d N P σ π l φ F W S L K δ R u : M) : Prop where
  images : graphValue E σ k l ∧ graphValue E π k l ∧ graphValue E σ r φ ∧
    graphValue E σ g F
  supplier : Fragment E (fun x => E x N) N l
  parent : Fragment E (fun x => E x P) P l
  legal : Legal E (fun x => E x N) (fun x => E x P) o l φ F
  quotient : InternalIteration.Collapse E P l φ F W
  range : Core.transSet E S ∧ ∀ x, E x S ↔ ∃ f a, Name E W f a x
  constants : ∀ x y, graphValue E L x y ↔ E x P ∧
    ∃ f, Name E W f l y ∧ ∀ i, E i l → graphValue E f i x
  closed : Closed E o S
  common : ∃ X, Common E N S φ X
  square : Square E I B P C U J W S L π σ K
  cut : graphValue E K d δ ∧ E φ δ ∧ Regular E (fun x => E x S) o δ ∧
    Level E (fun x => E x S) δ R
  restriction : ∀ x y, graphValue E u x y ↔ E x Q ∧ graphValue E K x y
  target : Target E I Q R u
  agreement : (∃ X, Common E A Q r X ∧ Agree E σ u X) ∧ graphValue E u r φ
  subsets : ∀ x, E x S → setIncl E x φ → E x N
  inaccessible : Inaccessible E (fun x => E x S) o φ
  segment : Fragment E (fun x => E x S) R φ

namespace Expected
def copy : Prop :=
  ∀ {V : Type u} [Nonempty V] (e : V → V → Prop), SetTheory.models e Core.ZFC →
  ∀ o, leastInductive e o → ∀ tree rows, OmegaTree e o tree → Diagram e o tree rows →
  ∀ (I : Machine e o) (p : Programs), I.Laws → I.represents p →
  (∀ A B f, Embedding e I A B f → Instances e A B f) →
  ∀ v H T q t D, Reduction e I p tree rows v H T q t D →
  ∀ i j P σ, e i o → Next e i j → History e I t D i P σ →
  ∀ b k r g β A C U J γ B Y Z O d Q G X M N P' s π,
    Active e t i b k r g → Row e D i β A C U J → Row e D b γ B Y Z O →
    Row e D j d Q G X M → graphValue e P i N → graphValue e P b P' →
    graphValue e σ i s → graphValue e σ b π →
    ∃ l φ F W S L K δ R u, Copied e I A B Q C U J k r g d N P' s π l φ F W S L K δ R u
end Expected
end PC2D1.FND06.InternalDescentCopy
