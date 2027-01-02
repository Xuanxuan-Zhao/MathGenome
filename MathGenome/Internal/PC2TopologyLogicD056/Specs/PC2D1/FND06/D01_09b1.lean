import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FiniteClosure
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CopyCut

open JointFoundations.FND02 Cardinal
namespace PC2D1.FND06.D01_09b1
open FiniteClosure PreExtender ExtenderTruth ChangeBase CopyCut
universe u v t w z l m

/-- A sufficient closure condition for arbitrary roots. Any external set
of at most continuum many elements of the collapsed universe belongs to it. -/
def SmallSets (S : Iteration.Stage.{u}) :=
  ∀ c : S.X → ZFSet.{u}, Mostowski.Images S.r c →
    ∀ z : ZFSet.{u}, z.card ≤ 𝔠 → (∀ y ∈ z, ∃ x, c x = y) → ∃ x, c x = z

def stagesExpected : Prop :=
  ∀ {D : ℕ → Prop} (t : Iteration.Tree.{u} D), t.Nice → t.Marked →
    SetTheory.models (t.M 0).r Core.ZFC → WellFounded (t.M 0).r → SmallSets (t.M 0) →
    ∀ n, (∀ i, i < n → D i) →
      SetTheory.models (t.M n).r Core.ZFC ∧ Good (t.M n) ∧ ThroughContinuum (t.M n)

/-- The whole ambient membership universe. -/
def V : Iteration.Stage.{u+1} :=
  ⟨ZFSet.{u}, inferInstance, fun x y => x ∈ y⟩

/-- A graph in V whose values belong to the transitive iterate is itself
in that iterate. The two image maps compare sets in one common universe. -/
def AmbientGraphs (S : Iteration.Stage.{u+1}) : Prop :=
  ∀ (d : ZFSet.{u} → ZFSet.{u+1}) (c : S.X → ZFSet.{u+1}),
    Mostowski.Images (fun x y => x ∈ y) d → Mostowski.Images S.r c →
    ∀ α : Ordinal.{u}, α ≤ (𝔠 : Cardinal.{u}).ord →
      ∀ g : ZFSet.{u}, Core.graphOn (fun x y => x ∈ y) g α.toZFSet →
        (∀ i y, i ∈ α.toZFSet → Core.graphValue (fun x y => x ∈ y) g i y →
          ∃ x, c x = d y) → ∃ h, c h = d g

def ambientExpected : Prop :=
  ∀ {D : ℕ → Prop} (t : Iteration.Tree.{u+1} D), t.Nice → t.Marked →
    t.M 0 = V.{u} → ∀ n, (∀ i, i < n → D i) →
      SetTheory.models (t.M n).r Core.ZFC ∧ Good (t.M n) ∧
      ThroughContinuum (t.M n) ∧ AmbientGraphs.{u} (t.M n)

/-- Agreement in the common collapse, including the image of the support
and every identification of an element of smaller rank. -/
def copyingExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} {P : Type l} {U : Type m}
    {B : Base M Q} {C : Base N P} {π : Q → P} {σ : M → N},
    Square B C π σ →
    ∀ {F : Short B} {E : Short (supplier B)} {ρ : Rep B → Ordinal.{w}}
      {G : Short C} {I : Short (supplier C)} {δ : Rep C → Ordinal.{z}}
      (D : Step F E ρ) (D' : Step G I δ) {g},
    Graph E g → Graph I (σ g) → σ (D.W 1) = D'.W 1 →
    (∀ x y, D.R x y → B.s x (D.V 4) → D'.R (π x) (σ y)) →
    (∀ a b, (∀ z, C.r z a ↔ C.r z b) → a = b) →
    ∀ {t : U → U → Prop} {i : M → U} {c : Ult F ρ → U}
      {i' : N → U} {c' : Ult G δ → U},
    Collapses B.r (edge F ρ) t i c → Collapses C.r (edge G δ) t i' c' →
    ∀ (f : Fn B → Fn C) (a : B.Lg → C.Lg) (k : Ult F ρ → Ult G δ),
    (∀ x, (f x).val = π x.val) → (∀ b, (a b).val = σ b.val) →
    (∀ x b, k (name F ρ (x,b)) = name G δ (f x,a b)) →
    ((letI : Nonempty M := ⟨B.κ⟩
      SetTheory.models B.r Core.ZF) ∨ Available E (D.W 1)) →
    Levels B.s B.cut (D.V 0) → Function.Injective i →
    letI := D.wf
    ∃ cut, c cut = i B.support ∧ c' (k cut) = i' (σ B.support) ∧
      (cut = D.j B.cut ∨ edge F ρ cut (D.j B.cut)) ∧
      ∀ x, WellFounded.rank (edge F ρ) x < WellFounded.rank (edge F ρ) cut →
        (∃ y, c x = i y) ∧ ∀ y, c x = i y → c' (k x) = i' (σ y)

namespace Internal
open Core Reflection DomainCopy
noncomputable section
variable {M : Type u} {Q : Type v} {B : Base M Q}

/-- Data of a comparison before any external well-foundedness test. -/
structure Data (F : Short B) (E : Short (supplier B))
    (ρ : Rep B → Ordinal.{w}) where
  R : Q → M → Prop
  shared : Shared F E R
  seed : ∀ a, (shared.l a).val = a.val
  groundFragment : Fragment B
  supplierFragment : Fragment (supplier B)
  V : ℕ → Q
  W : ℕ → M
  left : Tower B V
  right : Tower (supplier B) W
  common : ∀ i, Segment B (supplier B) R (V i) (W i)
  c : Q → Fn B
  j : Q → Ult F ρ
  constant : ∀ q i, value (c q) i = q
  image : ∀ q a, j q = name F ρ (c q,a)

/-- In an interpreted copy, evaluation of the raw names in the shared
segment and the map on seeds are classes of the ambient universe. -/
structure Coded {U : Type m} [Nonempty U] {F : Short B} {E : Short (supplier B)}
    {ρ : Rep B → Ordinal.{w}} (d : Data F E ρ) (t : U → U → Prop)
    (i : M → U) (c : Ult F ρ → U) : Prop where
  raw : ∀ A e, Raw E (d.W 1) A e → ∀ n : Below B.r A → Ult F ρ,
    (∀ (f : Fn B) (a : B.Lg) (p : Below B.r A) y, d.R f.val y →
      kuratowski B.r y (d.shared.l a).val p.val → n p = name F ρ (f,a)) →
    Def₂ t (fun x y => ∃ p, i p.val = x ∧ c (n p) = y)
  seeds : ∀ I : Fn B, (∀ a, value I a = ground a) →
    Def₂ t (fun x y => ∃ a : B.Lg, i a.val = x ∧ c (name F ρ (I,a)) = y)

/-- The comparison covers the whole moved V_{κ+1}, including the
support and in particular every element of the moved V_κ. -/
def copyExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} {P : Type l} {U : Type m}
    {B : Base M Q} {C : Base N P} {π : Q → P} {σ : M → N},
    Square B C π σ →
    ∀ {F : Short B} {E : Short (supplier B)} {ρ : Rep B → Ordinal.{w}}
      {G : Short C} {I : Short (supplier C)} {δ : Rep C → Ordinal.{z}}
      (D : Data F E ρ) (D' : Data G I δ) {g},
    Graph E g → Graph I (σ g) → σ (D.W 1) = D'.W 1 →
    (∀ x y, D.R x y → B.s x (D.V 4) → D'.R (π x) (σ y)) →
    (∀ a b, (∀ z, C.r z a ↔ C.r z b) → a = b) →
    ∀ {t : U → U → Prop} {i : M → U} {c : Ult F ρ → U}
      {i' : N → U} {c' : Ult G δ → U},
    letI : Nonempty U := ⟨i B.κ⟩
    SetTheory.models t Core.ZFC →
    Collapses B.r (edge F ρ) t i c → Collapses C.r (edge G δ) t i' c' →
    Function.Injective i → Function.Injective i' →
    Coded D t i c → Coded D' t i' c' →
    ∀ (f : Fn B → Fn C) (a : B.Lg → C.Lg) (k : Ult F ρ → Ult G δ),
    (∀ x, (f x).val = π x.val) → (∀ b, (a b).val = σ b.val) →
    (∀ x b, k (name F ρ (x,b)) = name G δ (f x,a b)) →
    ((letI : Nonempty M := ⟨B.κ⟩
      SetTheory.models B.r Core.ZF) ∨ Available E (D.W 1)) →
    ∃ cut, c cut = i B.support ∧ c' (k cut) = i' (σ B.support) ∧
      (cut = D.j B.cut ∨ edge F ρ cut (D.j B.cut)) ∧
      ∀ x, edge F ρ x (D.j (D.V 1)) →
        (∃ y, c x = i y) ∧ ∀ y, c x = i y → c' (k x) = i' (σ y)

/-- Interpret the rank bound of the copy theorem inside the ambient
universe. In the transitive class presentation the image of the quotient
is definable. Only the local level table on the ground side is needed. -/
def rankBridgeExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {U : Type m} [Nonempty U] {B : Base M Q}
    {F : Short B} {E : Short (supplier B)} {ρ : Rep B → Ordinal.{w}}
    (d : Data F E ρ) {t : U → U → Prop} {i : M → U} {c : Ult F ρ → U},
    SetTheory.models t Core.ZF → Collapses B.r (edge F ρ) t i c →
    Function.Injective c → D t (fun v : Unit → U => ∃ x, c x = v ()) →
    Levels B.s B.cut (d.V 0) →
    ∃ R, Rank.ranks t R ∧ Def₂ t R ∧
      ∀ cut, (cut = d.j B.cut ∨ edge F ρ cut (d.j B.cut)) →
        ∀ x α, R (c x) α → t α (c cut) → edge F ρ x (d.j (d.V 1))

end

open Iteration
variable {U : Type u} [Nonempty U] (E : U → U → Prop)

/-- A stage may still be an uncollapsed class of names. -/
structure Chart (S : Stage.{u}) where
  code : S.X → U
  inj : Function.Injective code
  domain : D E (fun s : Unit → U => ∃ x, code x = s ())
  mem : Def₂ E (fun x y => ∃ a b, code a = x ∧ code b = y ∧ S.r a b)
  setLike : ∀ b, ∃ a, ∀ z, E z a ↔ ∃ y, S.r y b ∧ code y = z

variable {E} {S P T : Stage.{u}}
def Founded (p : Chart E S) :=
  ∀ d, (∀ z, E z d → ∃ x, p.code x = z) → (∃ x, E (p.code x) d) →
    ∃ x, E (p.code x) d ∧ ∀ y, E (p.code y) d → ¬ S.r y x

def Length (E : U → U → Prop) (a : U) :=
  isOrdSet E a ∧ ∃ w b k, Omega.leastInductive E w ∧
    (∀ x, E x b ↔ setIncl E x w) ∧ isCardOf E b k ∧ (a = k ∨ E a k)

/-- Identify the actual ordinal domain by a set-coded isomorphism.
The input graph belongs to V and need not belong to the iterate. -/
def Closed (p : Chart E S) :=
  ∀ a, Length E a → ∃ b, Core.transSet S.r b ∧ ∃ e : Below E a ≃ Below S.r b,
    (∀ x y, E x.val y.val ↔ S.r (e x).val (e y).val) ∧
    (∃ h, graphOn E h a ∧ ∀ x, graphValue E h x.val (p.code (e x).val)) ∧
    ∀ g, graphOn E g a → ∀ f : Below E a → S.X,
      (∀ x, graphValue E g x.val (p.code (f x))) →
        ∃ h, graphOn S.r h b ∧ ∀ x, graphValue S.r h (e x).val (f x)

def Earlier (p : Chart E S) (q : Chart E T) (a : S.X) (b : T.X) :=
  ∃ c, T.r c b ∧ ∃ e : Below S.r a ≃ Below T.r c,
    (∀ x y, S.r x.val y.val ↔ T.r (e x).val (e y).val) ∧
    Def₂ E (fun x y => ∃ i, p.code i.val = x ∧ q.code (e i).val = y)

structure Presented {D : ℕ → Prop} (t : Tree.{u} D) (p : ∀ i, Chart E (t.M i)) : Prop where
  root : Function.Surjective (p 0).code
  relation : ∀ x y, (t.M 0).r x y ↔ E ((p 0).code x) ((p 0).code y)
  pads : ∀ i h, (t.step i h).data = none →
    Def₂ E (fun x y => ∃ a, (p (t.parent i)).code a = x ∧
      (p (i+1)).code ((t.step i h).map a) = y)
  names : ∀ i a, t.At i a →
    Def₂ E (fun x y => ∃ f : Fn a.B, ∃ b : a.B.Lg,
      kuratowski E ((p (t.parent i)).code f.val) ((p i).code b.val) x ∧
      (p (i+1)).code (a.repr (name a.F a.rank (f,b))) = y)
  coordinates : ∀ i a, t.At i a →
    Def₂ E (fun x y => ∃ b : a.B.K, (p i).code b.val = x ∧
      (p (t.parent i)).code (ground (B := a.B) b) = y)
  increasing : ∀ i j, i < j → ∀ a b, t.At i a → t.At j b →
    Earlier (p i) (p j) a.B.support b.B.support
  jump : ∀ j b, t.At j b → t.parent j < j →
    ∃ i, t.parent j ≤ i ∧ i < j ∧ ∃ a, t.At i a ∧
      (∀ l, t.parent j ≤ l → l < i → ∀ c, ¬ t.At l c) ∧
      Earlier (p j) (p i) b.B.κ a.B.support

def stagesExpected : Prop :=
  ∀ {U : Type u} [Nonempty U] {E : U → U → Prop}, SetTheory.models E Core.ZFC →
    ∀ {D : ℕ → Prop} (t : Tree.{u} D) (p : ∀ i, Chart E (t.M i)),
      Presented t p → t.Nice → t.Marked →
      ∀ n, (∀ i, i < n → D i) → Founded (p n) ∧ Closed (p n)

/-- A local transition, independent of the choice of time indices. -/
inductive Transition : {S P T : Stage.{u}} →
    Chart E S → Chart E P → Chart E T → Prop
  | pad {S : Stage.{u}} (p q : Chart E S)
      (d : Def₂ E (fun x y => ∃ a, p.code a = x ∧ q.code a = y)) :
      Transition p p q
  | active {S P T : Stage.{u}} (s : Chart E S) (p : Chart E P) (t : Chart E T)
      (A : Active S P T) (nice : A.Nice)
      (names : Def₂ E (fun x y => ∃ f : Fn A.B, ∃ b : A.B.Lg,
        kuratowski E (p.code f.val) (s.code b.val) x ∧
        t.code (A.repr (name A.F A.rank (f,b))) = y))
      (coord : Def₂ E (fun x y => ∃ b : A.B.K, s.code b.val = x ∧
        p.code (ground (B := A.B) b) = y)) : Transition s p t

variable {M : U → Stage.{u}} (p : ∀ i, Chart E (M i))

def InStage (i x : U) := ∃ a, (p i).code a = x
def MemberAt (i x y : U) := ∃ a b, (p i).code a = x ∧ (p i).code b = y ∧ (M i).r a b
def FunctionAt (i x y : U) := ∃ a b, (p i).code a = x ∧ (p i).code b = y ∧
  graphOn (M i).r a b
def ValueAt (i x y z : U) := ∃ a b c, (p i).code a = x ∧ (p i).code b = y ∧
  (p i).code c = z ∧ graphValue (M i).r a b c

/-- Formula-by-formula presentation in V with the time as a free variable.
No uniform satisfaction predicate over formula codes is involved. -/
structure Uniform : Prop where
  dom : Def₂ E (InStage p)
  mem : ∀ {α : Type} (i x y : α), D E (fun s => MemberAt p (s i) (s x) (s y))
  fn : ∀ {α : Type} (i x y : α), D E (fun s => FunctionAt p (s i) (s x) (s y))
  val : ∀ {α : Type} (i x y z : α), D E (fun s => ValueAt p (s i) (s x) (s y) (s z))
  sentence : ∀ φ : L.Sentence, D E (fun s : Unit → U => Core.satisfies (M (s ())).r φ default)

/-- The nodes form an initial segment of the ambient omega, possibly all of it.
Only the local niceness and shared-coordinate laws are needed once the
transitions have been presented. -/
def indexedExpected : Prop :=
  ∀ {U : Type u} [Nonempty U] {E : U → U → Prop}, SetTheory.models E Core.ZFC →
    ∀ o nodes, Omega.leastInductive E o → setIncl E nodes o → transSet E nodes →
    ∀ (M : U → Stage.{u}) (p : ∀ i, Chart E (M i)), Uniform p →
      (∀ i, E i nodes →
        ((∀ j, ¬ E j i) ∧ Function.Surjective (p i).code ∧
          ∀ x y, (M i).r x y ↔ E ((p i).code x) ((p i).code y)) ∨
        ∃ j k, (∀ x, E x i ↔ E x j ∨ x = j) ∧ E k i ∧ Transition (p j) (p k) (p i)) →
      ∀ i, E i nodes → SetTheory.models (M i).r Core.ZFC ∧ Founded (p i) ∧ Closed (p i)

end Internal
end PC2D1.FND06.D01_09b1
