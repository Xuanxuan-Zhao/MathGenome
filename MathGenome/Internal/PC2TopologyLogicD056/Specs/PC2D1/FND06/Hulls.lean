import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Relativize
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Mostowski
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_05
import Mathlib.ModelTheory.Skolem

open FirstOrder FirstOrder.Language Cardinal
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Absolute Core.Omega Codes
open PC2D1.FND06.SetTheory PC2D1.FND06.Mostowski
universe u v
namespace PC2D1.FND06.Hulls

/-- One round of the expansion by the witness functions, including the old operations. -/
def step (K : Language.{0,0}) {M : Type u} [K.Structure M] [Nonempty M]
    (s : Set M) : Set M :=
  s ∪ {x | ∃ n, ∃ f : (K.sum K.skolem₁).Functions n, ∃ t : Fin n → M,
    (∀ i, t i ∈ s) ∧ Structure.funMap f t = x}

local notation "up" x:max => some (some x)

/-- Agreement on all accepted codes and assignments in the smaller structure. -/
def agrees {α : Type} (P : Programs) (o z a f m e : α) : Form α :=
  Core.ball o ((acceptForm P false (some o) (some z) (some z) none).imp
    (Core.univ ((seqForm (up a) (up o) none).imp
      ((satForm P false (up a) (up f) (up a) (some none) none).iff
       (satForm P false (up m) (up e) (up m) (some none) none)))))

def hullFormula (P : Programs) : TupleForm 6 :=
  Core.exist (Core.exist (Core.subset (up 5) (some none) ⊓
    (Hull.injectionF (some none) (up 4) ⊓
    (substructureForm false (some none) none (some none) (up 2) (up 3) (up 2) ⊓
      agrees P (up 0) (up 1) (some none) none (up 2) (up 3)))))

def Coded {M : Type u} [Nonempty M] (E : M → M → Prop) (P : Programs)
    (o z m e k p : M) : Prop :=
  Core.satisfies E (hullFormula P) ![o,z,m,e,k,p]

namespace Expected

def meaning : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (o : M)
    (I : Machine E o) (P : Programs), I.represents P →
  ∀ m e k p, Coded E P o I.ops.zero.val m e k p ↔
    ∃ a f, incl E p a ∧ injectsInto E a k ∧ Sub E false a f a m e m ∧
      TotalAgreement I P false a f a m e m

def rounds : Prop :=
  ∀ (K : Language.{0,0}) (M : Type u) [K.Structure M] [Nonempty M], K.card ≤ ℵ₀ →
  ∀ s : Set M, ∃ H : K.ElementarySubstructure M,
    (H : Set M) = ⋃ n : ℕ, (step K)^[n] s ∧ s ⊆ H ∧
    #H ≤ max ℵ₀ #s ∧ (ℵ₀ ≤ #s → #H = #s)

def membershipHull : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (s : Set M),
  ∃ (H : Set M) (_ : Nonempty H), s ⊆ H ∧ #H ≤ max ℵ₀ #s ∧
    (ℵ₀ ≤ #s → #H = #s) ∧ SetTheory.elementary (sub E H) E Subtype.val

def collapse : Prop :=
  ∀ {A : Type u} {M : Type v} [Nonempty A] [Nonempty M]
    (r : A → A → Prop) (E : M → M → Prop) (j : A → M),
    SetTheory.elementary r E j → WellFounded r →
    (∀ x y, (∀ t, r t x ↔ r t y) → x = y) →
    ∃ (B : ZFSet.{u}) (c : A → ZFSet.{u}), TransitiveIso r B c ∧ Images r c ∧
      ∃ (i : {z // z ∈ B} ≃ A) (_ : Nonempty {z // z ∈ B}),
        (∀ z, c (i z) = z.val) ∧
        SetTheory.elementary (fun x y : {z // z ∈ B} => x.val ∈ y.val) E (j ∘ i)

def fixes : Prop := Mostowski.Expected.fixes.{u}

/-- Use the very same small carrier and collapse as in collapse, even
when the ambient ZFSet type lies in a larger universe. -/
def fixesImage : Prop :=
  ∀ {A : Type u} (r : A → A → Prop), WellFounded r →
  ∀ (j c : A → ZFSet.{u}), (∀ x y, r x y ↔ j x ∈ j y) → Images r c →
  ∀ T : Set ZFSet.{u}, T ⊆ Set.range j → (∀ x ∈ T, ∀ y ∈ x, y ∈ T) →
  ∀ x, j x ∈ T → c x = j x

def inherited : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), WellFounded E →
  (∀ x y, (∀ t, E t x ↔ E t y) → x = y) →
  ∀ (H : Set M) [Nonempty H], SetTheory.elementary (sub E H) E Subtype.val →
    WellFounded (sub E H) ∧
      ∀ x y : H, (∀ t : H, E t.val x.val ↔ E t.val y.val) → x = y

def internalHull : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), models E Core.ZFC →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ m e, StructureOK E false m e m → ∀ p, incl E p m →
  ∃ a, incl E p a ∧ Hull.Elementary D P a m e ∧
    (injectsInto E p o → injectsInto E a o) ∧
    (injectsInto E o p → sameSize E a p)

/-- The fragment is fixed independently of the model. Only subsets of
the domain, edges and the product with the size bound are needed here. -/
def rankHull : Prop :=
  ∃ (P : Programs) (T : Finset L.Sentence), (T : L.Theory) ⊆ Core.ZF ∧
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), models E Core.ZFC →
  ∀ (S : Set M) [Nonempty S], Core.transitiveClass E S → Models (sub E S) T →
  ∃ o : S, leastInductive (sub E S) o ∧ leastInductive E o.val ∧
  ∃ I : Machine (sub E S) o, I.Laws ∧ I.represents P ∧
  ∀ (m e k p : S), StructureOK E false m.val e.val m.val →
  isInitial E k.val → incl E o.val k.val → incl E p.val m.val → injectsInto E p.val k.val →
  (∀ x, incl E x m.val → x ∈ S) → (∀ x, incl E x e.val → x ∈ S) →
  (∀ g, (∀ z, E z g → ∃ x, E x m.val ∧ ∃ y, E y k.val ∧ kuratowski E x y z) → g ∈ S) →
  Coded (sub E S) P o I.ops.zero.val m e k p

def transfer : Prop :=
  ∀ {M : Type u} {N : Type v} [Nonempty M] [Nonempty N]
    (E : M → M → Prop) (F : N → N → Prop) (j : M → N), SetTheory.elementary E F j →
  ∀ P o z m e k p, Coded E P o z m e k p ↔ Coded F P (j o) (j z) (j m) (j e) (j k) (j p)

end Expected
end PC2D1.FND06.Hulls
