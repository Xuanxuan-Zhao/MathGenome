import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ChangeBase
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09a1

open JointFoundations.FND02 FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth PC2D1.FND06.DomainCopy
universe u v t w z
namespace PC2D1.FND06.CopyCut
noncomputable section

/-- The left model presents exactly the predecessors of V in the right one. -/
def Presents {Q : Type v} {N : Type t} (R : Q → N → Prop) (s : N → N → Prop) (V : N) :=
  (∀ x, ∃ y, R x y) ∧ ∀ y, s y V ↔ ∃ x, R x y

def restrictionExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} {B : Base M Q} {C : Base M N}
    {E : Short B} {F : Short C} {R : Q → N → Prop} (S : Shared E F R),
    Fragment B → Fragment C → ∀ β V, LimitRank C β V → Presents R C.s V →
    ∀ (ρ : Rep B → Ordinal.{w}) (δ : Rep C → Ordinal.{z})
      (c : Q → Fn B) (d : N → Fn C) (j : Q → Ult E ρ) (h : N → Ult F δ),
    (∀ q i, value (c q) i = q) → (∀ q a, j q = name E ρ (c q,a)) →
    (∀ q i, value (d q) i = q) → (∀ q a, h q = name F δ (d q,a)) →
    ∃ D, Diagram (edge E ρ) (edge F δ) D ∧ Presents D (edge F δ) (h V) ∧
      (∀ x y, R x y → D (j x) (h y)) ∧
      ∀ (f : Fn B) (g : Fn C), (∀ i, R (value f i) (value g (S.k i))) →
        ∀ a, D (name E ρ (f,a)) (name F δ (g,S.l a))

def Instances {Q : Type v} [Nonempty Q] (r : Q → Q → Prop) (a : Q) :=
  ∀ n (p : BinaryForm (Fin n)) (s : Fin n → Q),
    SetTheory.collectsAt r p s a ∧ SetTheory.choosesAt r p s a

def reflectExpected : Prop :=
  ∀ {Q : Type v} {N : Type t} [Nonempty Q] [Nonempty N]
    {r : Q → Q → Prop} {s : N → N → Prop} {i : Q → N},
    SetTheory.elementary r s i → ∀ a, Instances s (i a) → Instances r a
end

def regularExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {B : Base M Q}, Fragment B →
    ∀ β V (L : LimitRank B β V), (∀ i, Trans B.s (L.stage i)) →
    let a : Below B.s V := ⟨B.cut,L.ordinals _ L.above⟩
    letI : Nonempty (Below B.s V) := ⟨a⟩
    Instances (fun x y => B.s x.val y.val) a

/-- Calculation on j(V_{κ+1}), retaining the matching graph objects
so the maps on graphs can subsequently be applied. -/
def smallExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} {B : Base M Q} {C : Base M N}
    {E : Short B} {F : Short C} {R : Q → N → Prop} (S : Shared E F R),
    Fragment B → Fragment C →
    ∀ V W, Tower B V → Tower C W → (∀ n, Segment B C R (V n) (W n)) →
    ∀ (ρ : Rep B → Ordinal.{w}) (δ : Rep C → Ordinal.{z})
      (c : Q → Fn B) (d : N → Fn C) (j : Q → Ult E ρ) (h : N → Ult F δ),
    (∀ q i, value (c q) i = q) → (∀ q a, j q = name E ρ (c q,a)) →
    (∀ q i, value (d q) i = q) → (∀ q a, h q = name F δ (d q,a)) →
    (∃ index : Below (edge E ρ) (j (V 1)) → (B.K → Below B.s (V 1)) × B.Lg,
      Function.Injective index) ∧
    ∃ D, Diagram (edge E ρ) (edge F δ) D ∧ D (j (V 1)) (h (W 1)) ∧
      D (j B.cut) (h C.cut) ∧ edge E ρ (j B.cut) (j (V 1)) ∧
      ∀ x, edge E ρ x (j (V 1)) → ∃ (f : Fn B) (g : Fn C) (a : B.Lg),
        Within f (V 1) ∧ Within g (W 1) ∧ R f.val g.val ∧
        x = name E ρ (f,a) ∧ D x (name F δ (g,S.l a))

/-- A set graph on representatives. Equivalent names may have the same value. -/
def Computes {M : Type u} (r : M → M → Prop) (A e g : M) :=
  Core.graphOn r g A ∧ ∀ x, r x A → ∀ y, Core.graphValue r g x y →
    ∀ z, r z y ↔ ∃ p, r p A ∧ Core.graphValue r e p x ∧ Core.graphValue r g p z

/-- Transport of a computed collapse, even at a discontinuity of σ. -/
def transportExpected : Prop :=
  ∀ {M : Type u} {N : Type t} [Nonempty M] [Nonempty N]
    {r : M → M → Prop} {s : N → N → Prop} {σ : M → N},
    SetTheory.elementary r s σ → (∀ a b, (∀ z, s z a ↔ s z b) → a = b) →
    ∀ A e g, Computes r A e g →
    Computes s (σ A) (σ e) (σ g) ∧
    ∀ (d : Below s (σ A) → N),
      (∀ x z, s z (d x) ↔ ∃ p, Core.graphValue s (σ e) p.val x.val ∧ d p = z) →
      ∀ x (_hx : r x A) y, Core.graphValue r g x y →
        ∀ h : s (σ x) (σ A),
          Acc (fun a b : Below s (σ A) => Core.graphValue s (σ e) a.val b.val) ⟨σ x,h⟩ →
          d ⟨σ x,h⟩ = σ y


def recursionExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {r : M → M → Prop}, SetTheory.models r Core.ZF →
    ∀ A e, Core.Recursion.minimalProperty r A e → ∃ g, Computes r A e g

def reflectsCalculationExpected : Prop :=
  ∀ {M : Type u} {N : Type t} [Nonempty M] [Nonempty N]
    {r : M → M → Prop} {s : N → N → Prop} {σ : M → N},
    SetTheory.elementary r s σ → ∀ A e,
      (∃ g, Computes r A e g) ↔ ∃ g, Computes s (σ A) (σ e) g

/-- Raw codes in the supplier, without first quotienting the names. -/
structure Raw {M : Type u} {B : Base M M} (E : Short B) (V A e : M) : Prop where
  domain : ∀ p, B.r p A ↔ ∃ x : Rep B, pairCode x p ∧ Within x.1 V
  relation : ∀ x y : Rep B, Within x.1 V → Within y.1 V → ∀ p q,
    pairCode x p → pairCode y q → (Core.graphValue B.r e p q ↔ atom E B.s x y)

def rawExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {B : Base M M}, UniverseBase B →
    SetTheory.models B.r Core.ZF → ∀ (E : Short B) g, Graph E g →
      ∀ V, ∃ A e, Raw E V A e

open ChangeBase
noncomputable section

structure Evaluation {M : Type u} {X : Type v} (r : M → M → Prop) (A e : M)
    (s : X → X → Prop) (b : X) (n : Below r A → X) : Prop where
  edges : ∀ p q, Core.graphValue r e p.val q.val ↔ s (n p) (n q)
  range : ∀ x, s x b ↔ ∃ p, n p = x
  closed : ∀ p y, s y (n p) → ∃ q, n q = y

def evaluateExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {B : Base M Q}
    {F : Short B} {E : Short (supplier B)} {R : Q → M → Prop}
    (S : Shared F E R), Fragment B → Fragment (supplier B) →
    ∀ V W, Tower B V → Tower (supplier B) W →
    (∀ i, Segment B (supplier B) R (V i) (W i)) →
    (∀ x y, ∃ z, Core.kuratowski B.r x y z) →
    ∀ A e, Raw E (W 1) A e →
    ∀ (ρ : Rep B → Ordinal.{w}) (c : Q → Fn B) (j : Q → Ult F ρ),
    (∀ q i, value (c q) i = q) → (∀ q a, j q = name F ρ (c q,a)) →
    ∃ n, Evaluation B.r A e (edge F ρ) (j (V 1)) n ∧
      ∀ (f : Fn B) (a : B.Lg),
        ∀ (p : Below B.r A) y, R f.val y → Core.kuratowski B.r y (S.l a).val p.val →
          n p = name F ρ (f,a)

def computeExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {X : Type v} {r : M → M → Prop} {A e : M}
    {s : X → X → Prop} {b : X} {n : Below r A → X},
    Evaluation r A e s b n → WellFounded s →
    WellFounded (fun x y : Below r A => Core.graphValue r e x.val y.val) ∧
    Core.Recursion.minimalProperty r A e ∧
    (SetTheory.models r Core.ZF → ∃ g, Computes r A e g)
end

universe l m
/-- The two transitive presentations in one ambient membership universe. -/
structure Collapses {M : Type u} {X : Type v} {W : Type m}
    (r : M → M → Prop) (s : X → X → Prop)
    (t : W → W → Prop) (i : M → W) (c : X → W) : Prop where
  ext : ∀ a b, (∀ z, t z a ↔ t z b) → a = b
  supplier : ∀ x z, t z (i x) ↔ ∃ y, r y x ∧ i y = z
  quotient : ∀ x z, t z (c x) ↔ ∃ y, s y x ∧ c y = z

def identifyExpected : Prop :=
  ∀ {M : Type u} {X : Type v} {W : Type m} {r : M → M → Prop} {A e g : M}
    {s : X → X → Prop} {b : X} {n : Below r A → X}
    {t : W → W → Prop} {i : M → W} {c : X → W},
    Evaluation r A e s b n → WellFounded s → Computes r A e g → Collapses r s t i c →
    ∀ p y, Core.graphValue r g p.val y → c (n p) = i y

def agreementExpected : Prop :=
  ∀ {M : Type u} {X : Type v} {N : Type t} {Y : Type l} {W : Type m}
    [Nonempty M] [Nonempty N]
    {r : M → M → Prop} {r' : N → N → Prop} {σ : M → N}
    {s : X → X → Prop} {s' : Y → Y → Prop} {b : X} {b' : Y}
    {t : W → W → Prop} {i : M → W} {c : X → W} {i' : N → W} {c' : Y → W},
    SetTheory.elementary r r' σ → (∀ a b, (∀ z, r' z a ↔ r' z b) → a = b) →
    WellFounded s → WellFounded s' → Collapses r s t i c → Collapses r' s' t i' c' →
    ∀ {A e} {n : Below r A → X} {n' : Below r' (σ A) → Y},
    Evaluation r A e s b n → Evaluation r' (σ A) (σ e) s' b' n' →
    (∃ g, Computes r A e g) →
    ∀ k : X → Y, (∀ p h, k (n p) = n' ⟨σ p.val,h⟩) →
    ∀ x, s x b → ∃ y, c x = i y ∧ c' (k x) = i' (σ y)


def moveRawExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} {P : Type l}
    {B : Base M Q} {C : Base N P} {π : Q → P} {σ : M → N},
    Square B C π σ → ∀ {E : Short (supplier B)} {G : Short (supplier C)}
      {g}, Graph E g → Graph G (σ g) → ∀ V A e,
        Raw E V A e ↔ Raw G (σ V) (σ A) (σ e)

noncomputable section
variable {M : Type u} {Q : Type v} {B : Base M Q}

def Available (E : Short (supplier B)) (V : M) :=
  ∃ A e, Raw E V A e ∧ ∃ g, Computes B.r A e g

structure Step (F : Short B) (E : Short (supplier B))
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
  wf : WellFounded (edge F ρ)

def availableExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {Q : Type v} {B : Base M Q}
    {F : Short B} {E : Short (supplier B)} {ρ : Rep B → Ordinal.{w}}
    (D : Step F E ρ), SetTheory.models B.r Core.ZF →
    ∀ g, Graph E g → Available E (D.W 1)

def reflectAvailableExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} {P : Type l}
    {B : Base M Q} {C : Base N P} {σ : M → N},
    (letI : Nonempty M := ⟨B.κ⟩
     letI : Nonempty N := ⟨C.κ⟩
     SetTheory.elementary B.r C.r σ) → σ B.κ = C.κ → σ B.support = C.support →
    SupportFragment B → SupportFragment C →
    ∀ {E : Short (supplier B)} {G : Short (supplier C)}
      {g}, Graph E g → Graph G (σ g) → ∀ V, Available E V ↔ Available G (σ V)

def copyExpected : Prop :=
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
    ∀ x, edge F ρ x (D.j (D.V 1)) → ∃ y, c x = i y ∧ c' (k x) = i' (σ y)
end
section
open Core Core.ClassRec

/-- Smallness via inclusion in Vρ. V is the rank set used as codomain. -/
def sizeExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {B : Base M M}, UniverseBase B →
    SetTheory.models B.r Core.ZF → Core.satisfies B.r Core.choiceAx default →
    Core.satisfies B.r (Core.stronglyInaccessible ()) (fun _ => B.support) →
    ∀ (r q : Rel 0), hierarchy B.r (instanceRel B.r r Fin.elim0)
      (instanceRel B.r q Fin.elim0) →
    ∀ K, instanceRel B.r q Fin.elim0 B.support K →
    ∀ {E : Short B} {V A e}, Raw E V A e → B.r V K →
      setIncl B.r A K ∧ isCardOf B.r K B.support ∧ injectsInto B.r A B.support

/-- Every ordinal strictly below an output rank occurs as a rank of an
output, so even the set of predecessors of the rank injects into ρ. -/
def rankExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {r : M → M → Prop}, SetTheory.models r Core.ZF →
    Core.satisfies r Core.choiceAx default →
    ∀ {A e g}, Computes r A e g →
    WellFounded (fun x y : Below r A => Core.graphValue r e x.val y.val) →
    ∀ κ δ, isSuccessorCardinal r κ δ → injectsInto r A κ →
    ∀ (q : Rel 0), Rank.ranks r (instanceRel r q Fin.elim0) →
    ∀ x y z, graphValue r g x y → instanceRel r q Fin.elim0 y z → r z δ
end


/-- A binary formula for rank, used only in the direction saying that
rank below κ implies membership in the indicated stage. -/
def rankTest {X : Type v} (s : X → X → Prop) (p : TupleForm 2) (x y : X) :=
  Core.truth s p ![x,y]

def cutExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {B : Base M Q} {F : Short B} {E : Short (supplier B)}
    {ρ : Rep B → Ordinal.{w}} (D : Step F E ρ)
    {N : Type t} {Y : Type l} {U : Type m} {σ : M → N}
    {r : U → U → Prop} {i : M → U} {c : Ult F ρ → U} {i' : N → U} {c' : Y → U}
    {k : Ult F ρ → Y},
    Collapses B.r (edge F ρ) r i c → Function.Injective i →
    (∀ x, edge F ρ x (D.j (D.V 1)) → ∃ y, c x = i y ∧ c' (k x) = i' (σ y)) →
    ∃ cut, c cut = i B.support ∧ c' (k cut) = i' (σ B.support) ∧
      (cut = D.j B.cut ∨ edge F ρ cut (D.j B.cut)) ∧
      ∀ p, (∀ x y, rankTest B.s p x y → B.s y B.cut → B.s x (D.V 1)) →
      ∀ x z, rankTest (edge F ρ) p x z → edge F ρ z cut →
        ∀ y, c x = i y → c' (k x) = i' (σ y)

section
open Core Core.ClassRec
def RelationOn {M : Type u} (r : M → M → Prop) (A B e : M) :=
  ∀ p, r p e → ∃ x, r x A ∧ ∃ y, r y B ∧ kuratowski r x y p

def boundedRawExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {B : Base M M}, UniverseBase B →
    SetTheory.models B.r Core.ZF → ∀ (E : Short B) g, Graph E g →
      ∀ V, ∃ A e, Raw E V A e ∧ RelationOn B.r A A e

def boundedExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {Q : Type v} {B : Base M Q}
    {F : Short B} {E : Short (supplier B)} {ρ : Rep B → Ordinal.{w}}
    (D : Step F E ρ), SetTheory.models B.r Core.ZF →
    Core.satisfies B.r Core.choiceAx default →
    Core.satisfies B.r (Core.stronglyInaccessible ()) (fun _ => B.support) →
    ∀ g, Graph E g →
    ∀ (r q : Rel 0), hierarchy B.r (instanceRel B.r r Fin.elim0)
      (instanceRel B.r q Fin.elim0) →
    ∀ K L δ, isSuccessorCardinal B.r B.support δ →
    instanceRel B.r q Fin.elim0 B.support K → instanceRel B.r q Fin.elim0 δ L →
    B.r (D.W 1) K →
    ∃ A e h, Raw E (D.W 1) A e ∧ Computes B.r A e h ∧
      setIncl B.r A K ∧ RelationOn B.r A A e ∧ RelationOn B.r A L h

def roomExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {B : Base M Q} {β V}, IsOrdinal B.s β →
    ∀ L : LimitRank B β V, (∀ i, Trans B.s (L.stage i)) →
    (∀ a b, B.s a V → Sub B.s b a → B.s b V) ∧
    (∀ a b e, B.s a V → B.s b V → RelationOn B.s a b e → B.s e V)
end

/-- Inclusion of a transitive segment using the same ordinal pair codes. -/
structure Inclusion {M : Type u} {Q : Type v} {N : Type t} {P : Type l}
    (B : Base M Q) (C : Base N P) (i : M → N) where
  diagram : Diagram B.r C.r (fun x y => i x = y)
  critical : i B.κ = C.κ
  support : i B.support = C.support
  k : B.K ≃ C.K
  a : B.Lg ≃ C.Lg
  small : ∀ b, i b.val = (k b).val
  large : ∀ b, i b.val = (a b).val
  pairs : ∀ x y, a (B.large.pair x y) = C.large.pair (a x) (a y)

def restrictCalculationExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} {P : Type l}
    {B : Base M Q} {C : Base N P} {i : M → N}, Inclusion B C i →
    Fragment (supplier B) →
    ∀ {E : Short (supplier B)} {F : Short (supplier C)} {g},
    Graph E g → Graph F (i g) → ∀ V A e h,
    Raw F (i V) (i A) (i e) → Computes C.r (i A) (i e) (i h) →
      Raw E V A e ∧ Computes B.r A e h


open Core Core.ClassRec in
def segmentExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} [Nonempty N] {P : Type l}
    {B : Base M Q} {C : Base N P} {i : M → N}, Inclusion B C i →
    Fragment (supplier B) →
    ∀ {E : Short (supplier B)} {G : Short (supplier C)} {F : Short C}
      {ρ : Rep C → Ordinal.{w}} (D : Step F G ρ) {g},
    Graph E g → Graph G (i g) → SetTheory.models C.r Core.ZF →
    Core.satisfies C.r Core.choiceAx default →
    Core.satisfies C.r (Core.stronglyInaccessible ()) (fun _ => C.support) →
    ∀ (r q : Rel 0), hierarchy C.r (instanceRel C.r r Fin.elim0)
      (instanceRel C.r q Fin.elim0) →
    ∀ α V, C.r α C.support → instanceRel C.r q Fin.elim0 α (D.W 1) → i V = D.W 1 →
    ∀ δ β T, isSuccessorCardinal C.r C.support δ → C.r δ β →
    instanceRel C.r q Fin.elim0 β T →
    ∀ L : LimitRank (supplier C) β T, (∀ j, Trans C.r (L.stage j)) →
    (∀ x, C.r x T ↔ ∃ y, i y = x) → Available E V

/-- Applies to the segment by identity and to a collapsed hull by its
elementary map into the segment. -/
def fragmentExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} [Nonempty Q] {B : Base M Q}
    {N : Type t} {P : Type l} {C : Base N P},
    SetTheory.models B.s Core.ZF → Fragment B →
    ∀ β V, IsOrdinal B.s β → ∀ L : LimitRank B β V, (∀ j, Trans B.s (L.stage j)) →
    let a : Below B.s V := ⟨B.cut,L.ordinals _ L.above⟩
    letI : Nonempty (Below B.s V) := ⟨a⟩
    letI : Nonempty P := ⟨C.cut⟩
    ∀ i : P → Below B.s V, i C.cut = a →
      SetTheory.elementary C.s (fun x y => B.s x.val y.val) i →
      WellFounded C.s → Fragment C ∧ Instances C.s C.cut ∧
        (∀ n (p : Form (Option (Fin n))), Core.satisfies C.s (Core.separation p) default)


def stepExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {B : Base M Q}
    {F : Short B} {E : Short (supplier B)} {g}, Graph F g → Graph E g →
    ∀ {R}, Diagram B.s B.r R → R B.cut B.κ → (∀ i : B.K, R (ground i) i.val) →
    Fragment B → Fragment (supplier B) →
    ∀ V W, Tower B V → Tower (supplier B) W →
      (∀ n, Segment B (supplier B) R (V n) (W n)) →
    ∀ ρ : Rep B → Ordinal.{w}, WellFounded (edge F ρ) →
    ∀ (c : Q → Fn B) (j : Q → Ult F ρ), (∀ q i, value (c q) i = q) →
    (∀ q a, j q = name F ρ (c q,a)) →
    ∃ D : Step F E ρ, D.R = R ∧ D.V = V ∧ D.W = W ∧ D.j = j

/- The rank graph and the cumulative hierarchy graph are standard binary
formulas, and the same formulas are used on both sides. -/
open Core Core.ClassRec in
def rankFormulasExpected : Prop :=
  ∀ (r q : Rel 0), ∃ p : TupleForm 2,
    ∀ {M : Type u} {Q : Type v} [Nonempty Q] {B : Base M Q},
    hierarchy B.s (instanceRel B.s r Fin.elim0) (instanceRel B.s q Fin.elim0) →
    (∀ x z, rankTest B.s p x z ↔ instanceRel B.s r Fin.elim0 x z) ∧
    (∀ a V, instanceRel B.s q Fin.elim0 a V →
      ∀ x y, rankTest B.s p x y → B.s y a → B.s x V) ∧
    ∀ {F : Short B} {ρ : Rep B → Ordinal.{w}} (j : Q → Ult F ρ),
    letI : Nonempty (Ult F ρ) := ⟨j B.cut⟩
    SetTheory.elementary B.s (edge F ρ) j →
    ∀ a V, instanceRel B.s q Fin.elim0 a V →
      instanceRel (edge F ρ) q Fin.elim0 (j a) (j V) ∧
      ∀ x y, rankTest (edge F ρ) p x y → (edge F ρ x (j V) ↔ edge F ρ y (j a))


open Core Core.ClassRec in
def hierarchyExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} [Nonempty Q] {B : Base M Q},
    SetTheory.models B.s Core.ZF → Core.satisfies B.s Core.choiceAx default →
    ∀ β o, isInitial B.s β → Omega.leastInductive B.s o → setIncl B.s o β →
    isCofinality B.s β β → B.s B.cut β →
    ∀ (r q : Rel 0), hierarchy B.s (instanceRel B.s r Fin.elim0)
      (instanceRel B.s q Fin.elim0) →
    ∀ V, instanceRel B.s q Fin.elim0 β V →
    ∃ L : LimitRank B β V, (∀ i, Trans B.s (L.stage i)) ∧
      ∀ i, instanceRel B.s q Fin.elim0 i.val (L.stage i)

def supportExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} [Nonempty Q] {B : Base M Q}
    {N : Type t} {P : Type l} {C : Base N P},
    SetTheory.models B.s Core.ZF → Fragment B →
    ∀ β V, IsOrdinal B.s β → ∀ L : LimitRank B β V, (∀ j, Trans B.s (L.stage j)) →
    let a : Below B.s V := ⟨B.cut,L.ordinals _ L.above⟩
    letI : Nonempty (Below B.s V) := ⟨a⟩
    letI : Nonempty N := ⟨C.κ⟩
    ∀ i : N → Below B.s V, i C.κ = a →
      SetTheory.elementary C.r (fun x y => B.s x.val y.val) i →
      WellFounded C.r → SupportFragment C ∧ Fragment (supplier C)
/-- Upward closure properties of the table α ↦ Vα on κ.
Stated without full Replacement for use in elementary hulls. -/
def Levels {X : Type v} (s : X → X → Prop) (κ V : X) :=
  ∃ f, Core.graphOn s f κ ∧ ∀ a, s a κ → ∀ A, Core.graphValue s f a A →
    ∀ x, Sub s x A → s x V ∧
      ∀ b, s b κ → s a b → ∀ T, Core.graphValue s f b T → s x T

open Core Core.ClassRec in
def levelsExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} [Nonempty Q] {B : Base M Q},
    SetTheory.models B.s Core.ZF → ∀ (r q : Rel 0),
    hierarchy B.s (instanceRel B.s r Fin.elim0) (instanceRel B.s q Fin.elim0) →
    ∀ K, instanceRel B.s q Fin.elim0 B.cut K →
    Levels B.s B.cut K ∧
    (Fragment B → ∀ β V (L : LimitRank B β V), (∀ j, Trans B.s (L.stage j)) →
      ∀ h : B.s K V, Levels (fun x y : Below B.s V => B.s x.val y.val)
        ⟨B.cut,L.ordinals _ L.above⟩ ⟨K,h⟩)

def moveLevelsExpected : Prop :=
  ∀ {M : Type u} {N : Type t} [Nonempty M] [Nonempty N] {s : M → M → Prop}
    {t : N → N → Prop} {i : M → N}, SetTheory.elementary s t i →
    ∀ a V, Levels s a V ↔ Levels t (i a) (i V)

def belowExpected : Prop :=
  ∀ {X : Type v} {s : X → X → Prop} (wf : WellFounded s) {κ V},
    Levels s κ V → Trans s κ →
    letI := wf
    ∀ x, WellFounded.rank s x < WellFounded.rank s κ → s x V

def throughExpected : Prop :=
  ∀ {Q : Type v} {X : Type w} [Nonempty Q] [Nonempty X]
    {s : Q → Q → Prop} {t : X → X → Prop} {j : Q → X},
    SetTheory.elementary s t j → ∀ κ V W, Levels s κ V →
    (∀ x, Sub s x V → s x W) → Trans t (j κ) → ∀ wf : WellFounded t,
    letI := wf
    ∀ x, WellFounded.rank t x ≤ WellFounded.rank t (j κ) → t x (j W)

def copyCutExpected : Prop :=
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
        ∃ y, c x = i y ∧ c' (k x) = i' (σ y)

end PC2D1.FND06.CopyCut
