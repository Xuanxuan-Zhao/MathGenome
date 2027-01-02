import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.AbsoluteTree
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_03
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_02

namespace PC2D1.FND06.RankSearch
open FND05 Lightface SequenceTrees C05_01 StringCodes
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute Core.Recursion
noncomputable section
universe u

def Sigma12 (z : Base) (A : Set Baire) :=
  ∃ P : Lightface.Relation 0 2, Pi11 z P ∧
    ∀ x, x ∈ A ↔ ∃ y, P Fin.elim0 ![y,x]

abbrev Test := Trees 0 2
def triple (x y w : Baire) : Stream (Numbers 3) :=
  rows (Fin.cons w ![y,x] : Reals 3)

def sectionSet (T : Test) (x y : Baire) : Set (Word ℕ) :=
  {s | ∃ w, initial w s.length = s ∧ initial (triple x y w) s.length ∈ (T Fin.elim0).val}

def NoPath (T : Test) (x y : Baire) :=
  ¬ ∃ w, ∀ n, initial w n ∈ sectionSet T x y

abbrev Label (a : Ordinal.{0}) := Set.Iio a
def Decreases (D : Set (Word ℕ)) {a : Ordinal.{0}} (l : ℕ → Label a) :=
  ∀ s ∈ D, ∀ t ∈ D, List.IsPrefix s t → s.length < t.length → l (code t) < l (code s)

/-- At stage n inspect only tests and labels available by n. -/
def search (T : Test) (a : Ordinal.{0}) (fixed : Option Baire) :
    Set (Word ((ℕ × ℕ) × Label a)) :=
  {p | ∃ (x y : Baire) (l : ℕ → Label a),
    p = initial (sync (sync x y) l) p.length ∧
    (∀ z, fixed = some z → initial x p.length = initial z p.length) ∧
    ∀ s ∈ sectionSet T x y, ∀ t ∈ sectionSet T x y,
      List.IsPrefix s t → s.length < t.length → t.length ≤ p.length →
      code s < p.length → code t < p.length → l (code t) < l (code s)}

def address5 (t n b i j : ℕ) := Nat.pair (Nat.pair t n) (Nat.pair b (Nat.pair i j))

/-- Row n marks the comparison, rows b < n give the required digits. -/
def Triggered (d : Set ℕ) (x y : Baire) (i j : ℕ) :=
  ∃ n t, address5 t n n i j ∈ d ∧ ∀ b < n, address5 t n b (x b) (y b) ∈ d

namespace Internal
variable {M : Type u} (E : M → M → Prop)
def Maps (f d b : M) := graphOn E f d ∧ ∀ i j, graphValue E f i j → E j b
def PairN (o i j k : M) : Prop :=
  letI : Nonempty M := ⟨o⟩
  Core.satisfies E (Codes.Grid.pairingForms .pair) ![o,i,j,i,k]

def Bit5 (o r t n b i j : M) :=
  ∃ p, E p o ∧ ∃ q, E q o ∧ ∃ s, E s o ∧ ∃ z, E z o ∧
    PairN E o t n p ∧ PairN E o i j q ∧ PairN E o b q s ∧ PairN E o p s z ∧ E z r

def Entry (o r n u v i j : M) :=
  ∃ t, E t o ∧ Bit5 E o r t n n i j ∧ ∀ b, E b n →
    ∃ d, E d o ∧ ∃ e, E e o ∧ graphValue E u b d ∧ graphValue E v b e ∧ Bit5 E o r t n b d e

def Edge (o r x y i j : M) :=
  ∃ n, E n o ∧ ∃ u v, Maps E u n o ∧ Maps E v n o ∧ incl E u x ∧ incl E v y ∧
    Entry E o r n u v i j

def SectionRel (o r x y R : M) :=
  ∀ i j, graphValue E R i j ↔ E i o ∧ E j o ∧ Edge E o r x y i j

def Certified (o r x y a l : M) :=
  Maps E l o a ∧ ∀ i j, Edge E o r x y i j →
    ∀ b c, graphValue E l i b → graphValue E l j c → E b c

def Node (o r a : M) (fixed : Option M) (p n x y l : M) :=
  E n o ∧ Maps E x n o ∧ Maps E y n o ∧ Maps E l n a ∧
  (∃ q, kuratowski E y l q ∧ kuratowski E x q p) ∧
  (∀ z, fixed = some z → incl E x z) ∧
  ∀ i j, Edge E o r x y i j →
    ∀ b c, graphValue E l i b → graphValue E l j c → E b c

def SearchTree (o r a : M) (fixed : Option M) (A R : M) :=
  (∀ p, E p A ↔ ∃ n x y l, Node E o r a fixed p n x y l) ∧
  ∀ p q, graphValue E R p q ↔
    ∃ n x y l m u v k, Node E o r a fixed p n x y l ∧
      Node E o r a fixed q m u v k ∧ E m n ∧ incl E u x ∧ incl E v y ∧ incl E k l

def Witness (o r a : M) (fixed : Option M) :=
  ∃ x y l, Maps E x o o ∧ Maps E y o o ∧ (∀ z, fixed = some z → x = z) ∧
    Certified E o r x y a l

def CountableIn (o a : M) :=
  ∃ f, Maps E f a o ∧ ∀ i j k, graphValue E f i k → graphValue E f j k → i = j
end Internal

namespace Expected
open Internal
def effective : Prop := ∀ z A, Sigma12 z A ↔ ∃ T : Test, RecursiveFamily z T ∧
  ∀ x, x ∈ A ↔ ∃ y, NoPath T x y

def bold : Prop := ∀ A : Set Baire, Projective.sigma 2 A ↔ ∃ r : Set ℕ, Sigma12 (some r) A

local instance boolPolish : PolishSpace Bool :=
  (Continuous.isClosedEmbedding (continuous_of_discreteTopology (f := Bool.toNat))
    (by intro a b h; cases a <;> cases b <;> simp_all)).polishSpace

def cantor : Prop := ∀ A : Set Cantor, Projective.sigma 2 A ↔
  ∃ B : Set Baire, (∃ r : Set ℕ, Sigma12 (some r) B) ∧
    ∀ x, x ∈ A ↔ (fun i => (x i).toNat) ∈ B

def synchronous : Prop := ∀ T x y, IsTree (sectionSet T x y) ∧
  ∀ s x' y', initial x s.length = initial x' s.length →
    initial y s.length = initial y' s.length →
    (s ∈ sectionSet T x y ↔ s ∈ sectionSet T x' y')

def branches : Prop := ∀ T a, 0 < a → ∀ fixed, IsTree (search T a fixed) ∧
  ∀ x y (l : ℕ → Label a), (∀ n, initial (sync (sync x y) l) n ∈ search T a fixed) ↔
    (∀ z, fixed = some z → x = z) ∧ Decreases (sectionSet T x y) l

def bound : Prop := ∀ T x y, NoPath T x y ↔
  ∃ a : Ordinal.{0}, 0 < a ∧ (Set.Iio a).Countable ∧
    ∃ l : ℕ → Label a, Decreases (sectionSet T x y) l

def internalBound : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
  ∀ o, leastInductive E o → ∀ r x y, Maps E x o o → Maps E y o o →
  ∃ R, SectionRel E o r x y R ∧ (minimalProperty E o R ↔
    ∃ a, isOrdSet E a ∧ (∃ b, E b a) ∧ CountableIn E o a ∧ ∃ l, Certified E o r x y a l)

def internalSearch : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
  ∀ o, leastInductive E o → ∀ r a, isOrdSet E a → (∃ b, E b a) →
  ∀ fixed, (∀ z, fixed = some z → Maps E z o o) →
    (∃ A R, SearchTree E o r a fixed A R) ∧
    ∀ A R, SearchTree E o r a fixed A R →
      ((∃ f, AbsoluteTree.Branch E A R f) ↔ Witness E o r a fixed)

def relative : Prop :=
  (PrimrecPred (fun p : ℕ × ℕ × ℕ × List TreeNormalForm.InputRow =>
    p.2.2.2 ∈ TreeNormalForm.synchronized p.1 p.2.1 p.2.2.1)) ∧
  ∀ z A, Sigma12 z A ↔ ∃ e : ℕ, ∀ x, x ∈ A ↔ ∃ y : Baire, ¬ ∃ w : Baire, ∀ n,
    initial (TreeNormalForm.inputs (oracle z) (![y,x] : Reals 2) w) n ∈
      TreeNormalForm.synchronized 2 e (num (m := 0) Fin.elim0)

def encode : Prop := ∀ T : Test, ∃ d : Set ℕ, ∀ x y,
  (∀ i j, Triggered d x y i j ↔ ∃ s ∈ sectionSet T x y, ∃ t ∈ sectionSet T x y,
    List.IsPrefix s t ∧ s.length < t.length ∧ i = code t ∧ j = code s) ∧
  (NoPath T x y ↔ WellFounded (Triggered d x y))

def faithful : Prop := ∀ z A, Sigma12 z A ↔ ∃ d : Set ℕ, Oracle.turingLE d (oracle z) ∧
  ∀ x, x ∈ A ↔ ∃ y, WellFounded (Triggered d x y)

def decode : Prop := ∀ d : Set ℕ, Projective.sigma 2 {x | ∃ y, WellFounded (Triggered d x y)}

/-- Comparison with host digits when the model has standard omega.
The search and transfer theorems themselves do not require this. -/
def agreement : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
  ∀ o, leastInductive E o → ∀ D : Codes.Machine E o, D.Laws → D.represents canonical →
  Function.Surjective D.ops.num →
  ∀ r X Y, Maps E X o o → Maps E Y o o → ∀ x y : Baire,
    (∀ i, graphValue E X (D.ops.num i).val (D.ops.num (x i)).val) →
    (∀ i, graphValue E Y (D.ops.num i).val (D.ops.num (y i)).val) →
    ∀ i j, Edge E o r X Y (D.ops.num i).val (D.ops.num j).val ↔
      Triggered {k | E (D.ops.num k).val r} x y i j

def transfer : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
  ∀ S : Set M, SetTheory.transitiveModel E S Core.ZFC →
  ∀ o : S, leastInductive (sub E S) o → ∀ r a : S, isOrdSet (sub E S) a →
  (∃ b, sub E S b a) → ∀ fixed : Option S, (∀ z, fixed = some z → Maps (sub E S) z o o) →
  ∀ A R : S, SearchTree (sub E S) o r a fixed A R →
    SearchTree E o.val r.val a.val (fixed.map Subtype.val) A.val R.val ∧
    ((∃ f, AbsoluteTree.Branch (sub E S) A R f) ↔ ∃ f, AbsoluteTree.Branch E A.val R.val f)
end Expected
end
end PC2D1.FND06.RankSearch
