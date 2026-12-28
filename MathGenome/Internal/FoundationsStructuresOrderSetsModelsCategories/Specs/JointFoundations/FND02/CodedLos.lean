import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SetSatisfaction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Ultrafilter

universe w
namespace JointFoundations.FND02.Core.Los
open Omega
variable {M : Type w} (E : M → M → Prop)
noncomputable section
open Classical

-- Total notation for graph evaluation and graph formation. The fallback
-- is immaterial on functions and on internally representable families.
def atG (f i : M) : M :=
  if h : ∃! y, graphValue E f i y then h.exists.choose else i

def Tabulates (a : M) (f : M → M) (g : M) :=
  graphOn E g a ∧ ∀ i, E i a → atG E g i = f i

def tab (a : M) (f : M → M) : M :=
  if h : ∃ g, Tabulates E a f g then h.choose else a

def Large (I U : M) (P : M → Prop) :=
  ∃ b, E b U ∧ ∀ i, E i b ↔ E i I ∧ P i

def Section (I D f : M) :=
  graphOn E f I ∧ ∀ i, E i I → E (atG E f i) (atG E D i)

def Agree (I U f g : M) := Large E I U fun i => atG E f i = atG E g i

def QuotientData (I U D S Q π : M) :=
  (∀ f, E f S ↔ Section E I D f) ∧ graphOn E π S ∧
  (∀ f, E f S → ∀ g, E g (atG E π f) ↔ E g S ∧ Agree E I U f g) ∧
  isRange E π Q ∧ ¬ voidSet E Q

-- Function and relation alphabets have separate arity maps.
def Signature (o F R a b : M) := finiteSeq E o F a ∧ finiteSeq E o R b

def Structure (F R a b d h r : M) :=
  ¬ voidSet E d ∧ graphOn E h F ∧ graphOn E r R ∧
  (∀ l, E l F → ∃ t, (∀ s, E s t ↔ finiteSeq E d (atG E a l) s) ∧
    finiteSeq E d t (atG E h l)) ∧
  (∀ l, E l R → ∀ s, E s (atG E r l) → finiteSeq E d (atG E b l) s)

def Family (I F R a b D H T : M) :=
  graphOn E D I ∧ graphOn E H I ∧ graphOn E T I ∧
  ∀ i, E i I → Structure E F R a b (atG E D i) (atG E H i) (atG E T i)

def project (π n u : M) := tab E n fun j => atG E π (atG E u j)
def row (n u i : M) := tab E n fun j => atG E (atG E u j) i
def app (h l s : M) := atG E (atG E h l) s
def test (r l s : M) := E s (atG E r l)

def Lift (I U H T F R a b S π h r : M) :=
  (∀ l, E l F → let n := atG E a l
    ∀ u, finiteSeq E S n u →
      let f := tab E I fun i => app E (atG E H i) l (row E n u i)
      E f S ∧ app E h l (project E π n u) = atG E π f) ∧
  (∀ l, E l R → let n := atG E b l
    ∀ u, finiteSeq E S n u →
      (test E r l (project E π n u) ↔
        Large E I U fun i => test E (atG E T i) l (row E n u i)))

-- Internally finite straight-line syntax. The variable context is k.
-- Terms are numbered below m, formulas below n. Operand maps are read
-- only in the indicated cases. Arbitrary sharing of earlier nodes is allowed.
structure Code (M : Type w) where
  k : M
  m : M
  n : M
  vars : M
  sym : M
  args : M
  equal : M
  rel : M
  neg : M
  conj : M
  x : M
  y : M

def Valid (o F R a b : M) (c : Code M) :=
  E c.k o ∧ E c.m o ∧ E c.n o ∧
  graphOn E c.sym c.m ∧ graphOn E c.args c.m ∧
  graphOn E c.x c.n ∧ graphOn E c.y c.n ∧
  (∀ j, E j c.m →
    let l := atG E c.sym j
    if E j c.vars then E l c.k
    else E l F ∧ finiteSeq E j (atG E a l) (atG E c.args j)) ∧
  (∀ j, E j c.n →
    let x := atG E c.x j
    let y := atG E c.y j
    if E j c.equal then E x c.m ∧ E y c.m
    else if E j c.rel then E x R ∧ finiteSeq E c.m (atG E b x) y
    else if E j c.neg then E x j
    else if E j c.conj then E x j ∧ E y j
    else E x c.k ∧ E y j)

def value (V j s : M) := atG E (atG E V j) s
def holds (W j s : M) := E s (atG E W j)
def arguments (V s p n : M) := tab E n fun i => value E V (atG E p i) s
def update (k s x v : M) := tab E k fun i => if i = x then v else atG E s i

def termStep (a h : M) (c : Code M) (V j s : M) :=
  let l := atG E c.sym j
  if E j c.vars then atG E s l
  else app E h l (arguments E V s (atG E c.args j) (atG E a l))

def formulaStep (b d r : M) (c : Code M) (V W j s : M) : Prop :=
  let x := atG E c.x j
  let y := atG E c.y j
  if E j c.equal then value E V x s = value E V y s
  else if E j c.rel then test E r x (arguments E V s y (atG E b x))
  else if E j c.neg then ¬ holds E W x s
  else if E j c.conj then holds E W x s ∧ holds E W y s
  else ∃ v, E v d ∧ holds E W y (update E c.k s x v)

def Eval (a b d h r : M) (c : Code M) (V W : M) :=
  graphOn E V c.m ∧ graphOn E W c.n ∧
  (∀ j, E j c.m → ∃ A, (∀ s, E s A ↔ finiteSeq E d c.k s) ∧
    finiteSeq E d A (atG E V j) ∧
    ∀ s, E s A → value E V j s = termStep E a h c V j s) ∧
  (∀ j, E j c.n → ∀ s, holds E W j s ↔
    finiteSeq E d c.k s ∧ formulaStep E b d r c V W j s)

def Transfer (I U S π : M) (c : Code M) (V W vs ws : M) :=
  ∀ u, finiteSeq E S c.k u →
    (∀ j, E j c.m →
      let f := tab E I fun i => value E (atG E vs i) j (row E c.k u i)
      E f S ∧ value E V j (project E π c.k u) = atG E π f) ∧
    (∀ j, E j c.n → (holds E W j (project E π c.k u) ↔
      Large E I U fun i => holds E (atG E ws i) j (row E c.k u i)))

end
end JointFoundations.FND02.Core.Los

namespace Specs.JointFoundations.FND02
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Core.Los

def codedLos_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  (∀ σ ∈ ZFC, satisfies E σ default) →
  ∀ o, leastInductive E o → ∀ I U, ¬ voidSet E I → powerUltrafilter E I U →
  ∀ F R a b, Signature E o F R a b → ∀ D H T, Family E I F R a b D H T →
  ∃ S Q π h r, QuotientData E I U D S Q π ∧ Structure E F R a b Q h r ∧
    Lift E I U H T F R a b S π h r ∧
    (∀ k, E k o → ∀ q, finiteSeq E Q k q →
      ∃ u, finiteSeq E S k u ∧ project E π k u = q) ∧
    ∀ c, Valid E o F R a b c →
      ∃ V W vs ws, Eval E a b Q h r c V W ∧ graphOn E vs I ∧ graphOn E ws I ∧
        (∀ i, E i I → Eval E a b (atG E D i) (atG E H i) (atG E T i) c
          (atG E vs i) (atG E ws i)) ∧ Transfer E I U S π c V W vs ws

end Specs.JointFoundations.FND02
