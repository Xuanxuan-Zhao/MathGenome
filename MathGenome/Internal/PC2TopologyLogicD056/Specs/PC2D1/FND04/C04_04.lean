import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SetOperations

universe u
namespace PC2D1.FND04.C04_04
open SetFamilies SetOperations
noncomputable section

variable {G H : ZFSet.{u}}

-- An open argument is stored in curried coordinates.
def atPair (A : Family G) (B : Family (extend A)) (g : G) (x : A g) :=
  B (tag A g x)

def onPairs (A : Family G) (B : ∀ g : G, Family (A g)) : Family (extend A) :=
  fun z => B (components A z).1 (components A z).2

def piSet (X : ZFSet.{u}) (Y : Family X) : ZFSet.{u} := ZFSet.range (@termGraph X Y)

def encode (X : ZFSet.{u}) (Y : Family X) (b : Term Y) : piSet X Y :=
  ⟨termGraph (A := Y) b, ZFSet.mem_range_self b⟩

def eval (X : ZFSet.{u}) (Y : Family X) (f : piSet X Y) : Term Y :=
  Classical.choose (ZFSet.mem_range.mp f.property :
    ∃ b : Term Y, termGraph (A := Y) b = f.val)

def unpack (X : ZFSet.{u}) (Y : Family X) (D : Family (extend Y))
    (d : ∀ x : X, ∀ y : Y x, ↥(D (tag Y x y))) (v : extend Y) : D v :=
  (Classical.choose_spec (exists_tag Y v)) ▸
    d (components Y v).1 (components Y v).2

def nilSet : ZFSet.{u} := ∅
def oneSet : ZFSet.{u} := {∅}
def point : oneSet.{u} := ⟨∅, ZFSet.mem_singleton.mpr rfl⟩
def absurdAt (D : Family nilSet.{u}) (v : nilSet.{u}) : D v :=
  (ZFSet.notMem_empty _ v.property).elim

def only (D : Family oneSet.{u}) (d : D point) (v : oneSet.{u}) : D v :=
  (show point = v from Subtype.ext (ZFSet.mem_singleton.mp v.property).symm) ▸ d

def code (X Y : ZFSet.{u}) : (↥X ⊕ ↥Y) → ZFSet.{u}
  | .inl x => ZFSet.pair ∅ x.val
  | .inr y => ZFSet.pair oneSet y.val

def plusSet (X Y : ZFSet.{u}) := ZFSet.range (code X Y)
def inject (X Y : ZFSet.{u}) (i : ↥X ⊕ ↥Y) : plusSet X Y :=
  ⟨code X Y i, ZFSet.mem_range_self i⟩

def branch (X Y : ZFSet.{u}) (D : Family (plusSet X Y))
    (l : ∀ x : X, ↥(D (inject X Y (.inl x))))
    (r : ∀ y : Y, ↥(D (inject X Y (.inr y))))
    (i : ↥X ⊕ ↥Y) : D (inject X Y i) :=
  match i with
  | .inl x => l x
  | .inr y => r y

def copair (X Y : ZFSet.{u}) (D : Family (plusSet X Y))
    (l : ∀ x : X, ↥(D (inject X Y (.inl x))))
    (r : ∀ y : Y, ↥(D (inject X Y (.inr y))))
    (v : plusSet X Y) : D v :=
  let h : ∃ i, code X Y i = v.val := ZFSet.mem_range.mp v.property
  (show inject X Y h.choose = v from Subtype.ext h.choose_spec) ▸
    branch X Y D l r h.choose

open Classical in
def idSet (X : ZFSet.{u}) (a b : X) : ZFSet.{u} := if a = b then oneSet else nilSet
def reflex (X : ZFSet.{u}) (a : X) : idSet X a a :=
  ⟨∅, by simp [idSet, oneSet]⟩

def based (X : ZFSet.{u}) (a : X) (D : ∀ b : X, Family (idSet X a b))
    (d : D a (reflex X a)) (b : X) (q : idSet X a b) : D b q := by
  have e : a = b := by
    by_contra h
    have m := q.property
    simp [idSet,h,nilSet] at m
  subst b
  have eq : reflex X a = q := by
    apply Subtype.ext
    have m := q.property
    simp [idSet,oneSet] at m
    exact m.symm
  exact eq ▸ d
-- Section operations
def prodF (A : Family G) (B : ∀ g : G, Family (A g)) : Family G :=
  fun g => piSet (A g) (B g)

def abstractF (A : Family G) (B : ∀ g : G, Family (A g)) (t : ∀ g : G, Term (B g)) : Term (prodF A B) :=
  fun g => encode (A g) (B g) (t g)

def applyF (A : Family G) (B : ∀ g : G, Family (A g)) (f : Term (prodF A B)) (a : Term A) : Term (fun g => B g (a g)) :=
  fun g => eval (A g) (B g) (f g) (a g)

def sigmaF (A : Family G) (B : ∀ g : G, Family (A g)) : Family G :=
  fun g => extend (B g)

def pairF (A : Family G) (B : ∀ g : G, Family (A g)) (a : Term A) (b : Term (fun g => B g (a g))) : Term (sigmaF A B) :=
  fun g => tag (B g) (a g) (b g)

def firstF (A : Family G) (B : ∀ g : G, Family (A g)) (v : Term (sigmaF A B)) : Term A :=
  fun g => (components (B g) (v g)).1

def secondF (A : Family G) (B : ∀ g : G, Family (A g)) (v : Term (sigmaF A B)) : Term (fun g => B g (firstF A B v g)) :=
  fun g => (components (B g) (v g)).2

def splitF (A : Family G) (B : ∀ g : G, Family (A g)) (D : ∀ g : G, Family (sigmaF A B g)) (d : ∀ g : G, ∀ x : A g, ∀ y : B g x, ↥(D g (tag (B g) x y))) (v : Term (sigmaF A B)) : Term (fun g => D g (v g)) :=
  fun g => unpack (A g) (B g) (D g) (d g) (v g)

def emptyF  : Family G :=
  fun _ => nilSet

def unitF  : Family G :=
  fun _ => oneSet

def starF  : Term (unitF (G := G)) :=
  fun _ => point

def abortF (D : ∀ g : G, Family (emptyF g)) (v : Term (emptyF (G := G))) : Term (fun g => D g (v g)) :=
  fun g => absurdAt (D g) (v g)

def unitRecF (D : ∀ g : G, Family (unitF g)) (d : Term (fun g => D g point)) (v : Term (unitF (G := G))) : Term (fun g => D g (v g)) :=
  fun g => only (D g) (d g) (v g)

def plusF (A : Family G) (B : Family G) : Family G :=
  fun g => plusSet (A g) (B g)

def leftF (A : Family G) (B : Family G) (a : Term A) : Term (plusF A B) :=
  fun g => inject (A g) (B g) (.inl (a g))

def rightF (A : Family G) (B : Family G) (b : Term B) : Term (plusF A B) :=
  fun g => inject (A g) (B g) (.inr (b g))

def caseF (A : Family G) (B : Family G) (D : ∀ g : G, Family (plusF A B g)) (l : ∀ g : G, ∀ x : A g, ↥(D g (inject (A g) (B g) (.inl x)))) (r : ∀ g : G, ∀ y : B g, ↥(D g (inject (A g) (B g) (.inr y)))) (v : Term (plusF A B)) : Term (fun g => D g (v g)) :=
  fun g => copair (A g) (B g) (D g) (l g) (r g) (v g)

def idF (A : Family G) (a : Term A) (b : Term A) : Family G :=
  fun g => idSet (A g) (a g) (b g)

def reflF (A : Family G) (a : Term A) : Term (idF A a a) :=
  fun g => reflex (A g) (a g)

def jF (A : Family G) (a : Term A) (D : ∀ g : G, ∀ y : A g, Family (idSet (A g) (a g) y)) (d : Term (fun g => D g (a g) (reflF A a g))) (b : Term A) (q : Term (idF A a b)) : Term (fun g => D g (b g) (q g)) :=
  fun g => based (A g) (a g) (D g) (d g) (b g) (q g)

namespace Expected

def stable : Prop := ∀ {G H : ZFSet.{u}} (ρ : H → G),
  (∀ (A : Family G) (B : ∀ g : G, Family (A g)),
    prodF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) = (fun h => prodF (G := G) A B (ρ h))) ∧
  (∀ (A : Family G) (B : ∀ g : G, Family (A g)) (t : ∀ g : G, Term (B g)),
    abstractF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) (fun h => t (ρ h)) = (fun h => abstractF (G := G) A B t (ρ h))) ∧
  (∀ (A : Family G) (B : ∀ g : G, Family (A g)) (f : Term (prodF A B)) (a : Term A),
    applyF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) (fun h => f (ρ h)) (fun h => a (ρ h)) = (fun h => applyF (G := G) A B f a (ρ h))) ∧
  (∀ (A : Family G) (B : ∀ g : G, Family (A g)),
    sigmaF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) = (fun h => sigmaF (G := G) A B (ρ h))) ∧
  (∀ (A : Family G) (B : ∀ g : G, Family (A g)) (a : Term A) (b : Term (fun g => B g (a g))),
    pairF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) (fun h => a (ρ h)) (fun h => b (ρ h)) = (fun h => pairF (G := G) A B a b (ρ h))) ∧
  (∀ (A : Family G) (B : ∀ g : G, Family (A g)) (v : Term (sigmaF A B)),
    firstF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) (fun h => v (ρ h)) = (fun h => firstF (G := G) A B v (ρ h))) ∧
  (∀ (A : Family G) (B : ∀ g : G, Family (A g)) (v : Term (sigmaF A B)),
    secondF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) (fun h => v (ρ h)) = (fun h => secondF (G := G) A B v (ρ h))) ∧
  (∀ (A : Family G) (B : ∀ g : G, Family (A g)) (D : ∀ g : G, Family (sigmaF A B g)) (d : ∀ g : G, ∀ x : A g, ∀ y : B g x, ↥(D g (tag (B g) x y))) (v : Term (sigmaF A B)),
    splitF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) (fun h => D (ρ h)) (fun h => d (ρ h)) (fun h => v (ρ h)) = (fun h => splitF (G := G) A B D d v (ρ h))) ∧
  (emptyF (G := H) = (fun h => emptyF (G := G) (ρ h))) ∧
  (unitF (G := H) = (fun h => unitF (G := G) (ρ h))) ∧
  (starF (G := H) = (fun h => starF (G := G) (ρ h))) ∧
  (∀ (D : ∀ g : G, Family (emptyF g)) (v : Term (emptyF (G := G))),
    abortF (G := H) (fun h => D (ρ h)) (fun h => v (ρ h)) = (fun h => abortF (G := G) D v (ρ h))) ∧
  (∀ (D : ∀ g : G, Family (unitF g)) (d : Term (fun g => D g point)) (v : Term (unitF (G := G))),
    unitRecF (G := H) (fun h => D (ρ h)) (fun h => d (ρ h)) (fun h => v (ρ h)) = (fun h => unitRecF (G := G) D d v (ρ h))) ∧
  (∀ (A : Family G) (B : Family G),
    plusF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) = (fun h => plusF (G := G) A B (ρ h))) ∧
  (∀ (A : Family G) (B : Family G) (a : Term A),
    leftF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) (fun h => a (ρ h)) = (fun h => leftF (G := G) A B a (ρ h))) ∧
  (∀ (A : Family G) (B : Family G) (b : Term B),
    rightF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) (fun h => b (ρ h)) = (fun h => rightF (G := G) A B b (ρ h))) ∧
  (∀ (A : Family G) (B : Family G) (D : ∀ g : G, Family (plusF A B g)) (l : ∀ g : G, ∀ x : A g, ↥(D g (inject (A g) (B g) (.inl x)))) (r : ∀ g : G, ∀ y : B g, ↥(D g (inject (A g) (B g) (.inr y)))) (v : Term (plusF A B)),
    caseF (G := H) (fun h => A (ρ h)) (fun h => B (ρ h)) (fun h => D (ρ h)) (fun h => l (ρ h)) (fun h => r (ρ h)) (fun h => v (ρ h)) = (fun h => caseF (G := G) A B D l r v (ρ h))) ∧
  (∀ (A : Family G) (a : Term A) (b : Term A),
    idF (G := H) (fun h => A (ρ h)) (fun h => a (ρ h)) (fun h => b (ρ h)) = (fun h => idF (G := G) A a b (ρ h))) ∧
  (∀ (A : Family G) (a : Term A),
    reflF (G := H) (fun h => A (ρ h)) (fun h => a (ρ h)) = (fun h => reflF (G := G) A a (ρ h))) ∧
  (∀ (A : Family G) (a : Term A) (D : ∀ g : G, ∀ y : A g, Family (idSet (A g) (a g) y)) (d : Term (fun g => D g (a g) (reflF A a g))) (b : Term A) (q : Term (idF A a b)),
    jF (G := H) (fun h => A (ρ h)) (fun h => a (ρ h)) (fun h => D (ρ h)) (fun h => d (ρ h)) (fun h => b (ρ h)) (fun h => q (ρ h)) = (fun h => jF (G := G) A a D d b q (ρ h)))

def contexts : Prop :=
  SetOperations.Expected.correspondence.{u} ∧
  ∀ {G H : ZFSet.{u}} (A : Family G),
    (∀ B : Family (extend A), onPairs A (atPair A B) = B ∧
      sigmaF A (atPair A B) = sumFamily A B ∧
      Function.Bijective (fun t : Term B => fun (g : G) (x : A g) => t (tag A g x))) ∧
    (∀ B : ∀ g : G, Family (A g), atPair A (onPairs A B) = B) ∧
    ∀ (ρ : H → G) (h : H) (x : A (ρ h)),
      lift A ρ (tag (reindex A ρ) h x) = tag A (ρ h) x ∧
      (∀ B : Family (extend A),
        atPair (reindex A ρ) (reindex B (lift A ρ)) h x = atPair A B (ρ h) x) ∧
      ∀ (B : Family (extend A)) (t : Term B),
        (reindexTerm (A := B) t (lift A ρ) (tag (reindex A ρ) h x)).val =
          (t (tag A (ρ h) x)).val

def products : Prop := ∀ {G : ZFSet.{u}} (A : Family G) (B : ∀ g : G, Family (A g)),
  (∀ (t : ∀ g : G, Term (B g)) (a : Term A),
    applyF A B (abstractF A B t) a = fun g => t g (a g)) ∧
  (∀ f : Term (prodF A B),
    abstractF A B (fun g => eval (A g) (B g) (f g)) = f) ∧
  ∀ (g : G) (t : Term (B g)), eval (A g) (B g) (encode (A g) (B g) t) = t

def sums : Prop := ∀ {G : ZFSet.{u}} (A : Family G) (B : ∀ g : G, Family (A g)),
  (∀ (a : Term A) (b : Term (fun g => B g (a g))),
    firstF A B (pairF A B a b) = a ∧
    (∀ g, (secondF A B (pairF A B a b) g).val = (b g).val) ∧
    ∀ (D : ∀ g : G, Family (sigmaF A B g))
      (d : ∀ g : G, ∀ x : A g, ∀ y : B g x, ↥(D g (tag (B g) x y))),
      splitF A B D d (pairF A B a b) = fun g => d g (a g) (b g)) ∧
  ∀ v : Term (sigmaF A B), pairF A B (firstF A B v) (secondF A B v) = v

def finiteData : Prop := ∀ {G : ZFSet.{u}},
  (∀ _z : extend (emptyF (G := G)), False) ∧
  (∀ (D : ∀ g : G, Family (unitF g)) (d : Term (fun g => D g point)),
    unitRecF D d starF = d) ∧
  ∀ (A B : Family G) (D : ∀ g : G, Family (plusF A B g))
    (l : ∀ g : G, ∀ x : A g, ↥(D g (inject (A g) (B g) (.inl x))))
    (r : ∀ g : G, ∀ y : B g, ↥(D g (inject (A g) (B g) (.inr y)))),
    (∀ a : Term A, caseF A B D l r (leftF A B a) = fun g => l g (a g)) ∧
    (∀ b : Term B, caseF A B D l r (rightF A B b) = fun g => r g (b g))

def identity : Prop := ∀ {G : ZFSet.{u}} (A : Family G) (a : Term A)
    (D : ∀ g : G, ∀ y : A g, Family (idSet (A g) (a g) y))
    (d : Term (fun g => D g (a g) (reflF A a g))),
    jF A a D d a (reflF A a) = d
end Expected
end
end PC2D1.FND04.C04_04
