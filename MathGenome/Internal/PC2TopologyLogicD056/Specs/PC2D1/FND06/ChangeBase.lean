import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DomainCopy

open JointFoundations.FND02 FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth PC2D1.FND06.DomainCopy
universe u v w z t l
namespace PC2D1.FND06.ChangeBase
noncomputable section
variable {M : Type u} {Q : Type v} {B : Base M Q}

/-- The supplying model with exactly the same κ, support and ordinal coding. -/
def supplier (B : Base M Q) : Base M M where
  r := B.r
  s := B.r
  κ := B.κ
  cut := B.κ
  support := B.support
  lt := B.lt
  small := B.small
  large := B.large
  ground := B.small
  ambientCode := B.ambientCode
  incl := B.incl
  identify := Equiv.refl _
  sameOrder := fun _ _ => Iff.rfl
  samePair := fun _ _ => rfl
  restrictPair := B.restrictPair

def Agree (B : Base M Q) := ∀ A, B.represented A ↔ (supplier B).represented A

def Uses (E : Short (supplier B)) (F : Short B) :=
  ∀ X : B.Input, ∀ Y : (supplier B).Input, X.val = Y.val → F.image X = E.image Y

def transferExpected : Prop := ∀ {M : Type u} {Q : Type v} {B : Base M Q},
  Agree B → ∀ E : Short (supplier B), ∃ F : Short B, Uses E F ∧
    ∀ g, Graph E g → Graph F g

/-- All further restrictions of corresponding images, including intersections
with V_(τ+ω) under a common transitive collapse. -/
def Traces {X : Type w} {Y : Type z} (s : X → X → Prop) (r : Y → Y → Prop)
    (D : X → Y → Prop) :=
  ∀ (e : M → M → Prop) (c : X → M) (d : Y → M),
    (∀ x y, (∀ z, e z x ↔ e z y) → x = y) →
    (∀ x, Acc s x → ∀ z, e z (c x) ↔ ∃ a, s a x ∧ c a = z) →
    (∀ y, Acc r y → ∀ z, e z (d y) ↔ ∃ b, r b y ∧ d b = z) →
    ∀ x y, D x y → Acc r y → Acc s x ∧ c x = d y ∧ ∀ A : Set M,
      {a | a ∈ A ∧ ∃ b, s b x ∧ c b = a} = {a | a ∈ A ∧ ∃ b, r b y ∧ d b = a}

def ranksExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {B : Base M Q}
    {E : Short (supplier B)} {F : Short B}, Uses E F →
    ∀ {R : Q → M → Prop}, Diagram B.s B.r R → R B.cut B.κ →
    (∀ i : B.K, R (ground i) i.val) →
    Fragment B → Fragment (supplier B) →
    ∀ (ρ : Rep B → Ordinal.{w}) (δ : Rep (supplier B) → Ordinal.{z})
      (c : Q → Fn B) (d : M → Fn (supplier B)) (j : Q → Ult F ρ) (h : M → Ult E δ),
    (∀ q i, value (c q) i = q) → (∀ q a, j q = name F ρ (c q,a)) →
    (∀ q i, value (d q) i = q) → (∀ q a, h q = name E δ (d q,a)) →
    ∃ S : Shared F E R, S.k = Equiv.refl _ ∧ S.l = Equiv.refl _ ∧
    (∀ V W, Segment B (supplier B) R V W → Common (B := B) (C := supplier B) S.k R V →
      Common (B := supplier B) (C := B) S.k.symm (flip R) W → Compared S V W ρ δ j h) ∧
    (∀ V W, Tower B V → Tower (supplier B) W →
      (∀ n, Segment B (supplier B) R (V n) (W n)) →
      (∀ n, Compared S (V n) (W n) ρ δ j h) ∧
      ∃ D, Diagram (edge F ρ) (edge E δ) D ∧ D (j (V 2)) (h (W 2)) ∧
        D (j B.cut) (h B.κ) ∧
        (∀ x y, R x y → Sub B.s x (V 0) → Sub B.r y (W 0) → D (j x) (h y)) ∧
        Traces (M := M) (edge F ρ) (edge E δ) D) ∧
    (∀ α β V W, LimitRank B α V → LimitRank (supplier B) β W → R α β →
      Segment B (supplier B) R V W →
      ∃ D, Diagram (edge F ρ) (edge E δ) D ∧ D (j V) (h W) ∧ D (j α) (h β) ∧
        ∀ x y, R x y → B.s x V → D (j x) (h y))

/-- Pairing and Separation at the support in the supplying models. -/
def SupportFragment (B : Base M Q) :=
  letI : Nonempty M := ⟨B.κ⟩
  Core.satisfies B.r Core.pairingAx default ∧
  ∀ n (p : Form (Option (Fin n))) (v : Fin n → M),
    ∃ d, ∀ x, B.r x d ↔ B.r x B.support ∧ Core.truth B.r p (fun i => i.elim x v)

def SubsetName (B : Base M Q) (x : Q) (y : M) :=
  Sub B.s x B.cut ∧ Sub B.r y B.κ ∧ ∀ i : B.K, B.s (ground i) x ↔ B.r i.val y

variable {N : Type t} {P : Type l} {C : Base N P}
structure Square (B : Base M Q) (C : Base N P)
    (π : Q → P) (σ : M → N) : Prop where
  source : Agree B
  target : Agree C
  left : letI : Nonempty Q := ⟨B.cut⟩
         letI : Nonempty P := ⟨C.cut⟩
         SetTheory.elementary B.s C.s π
  right : letI : Nonempty M := ⟨B.κ⟩
          letI : Nonempty N := ⟨C.κ⟩
          SetTheory.elementary B.r C.r σ
  cut : π B.cut = C.cut
  critical : σ B.κ = C.κ
  support : σ B.support = C.support
  subsets : ∀ x y, SubsetName B x y → SubsetName C (π x) (σ y)
  supply : SupportFragment B
  supply' : SupportFragment C

def squareExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} {P : Type l} {B : Base M Q} {C : Base N P}
    {π : Q → P} {σ : M → N}, Square B C π σ →
    Fragment B → Fragment C →
    ∀ (E : Extender (supplier B)),
    ∀ (ρ : Rep B → Ordinal.{w}) (δ : Rep C → Ordinal.{z}),
    ∃ (F : Short B) (G : Short C), Uses E.toShort F ∧ Graph G (σ E.graph) ∧
    ∃ (f : Fn B → Fn C) (a : B.Lg → C.Lg) (k : Ult F ρ → Ult G δ),
      (∀ x, (f x).val = π x.val) ∧ (∀ b, (a b).val = σ b.val) ∧
      (∀ x b, k (name F ρ (x,b)) = name G δ (f x,a b)) ∧
      (∀ {n} (p : TupleForm n) s, Core.truth (edge F ρ) p s ↔
        Core.truth (edge G δ) p (k ∘ s)) ∧
      (∀ (c : Q → Fn B) (d : P → Fn C), (∀ x i, value (c x) i = x) →
        (∀ x i, value (d x) i = x) → ∀ x b e,
          k (name F ρ (c x,b)) = name G δ (d (π x),e)) ∧
      (∀ (I : Fn B) (J : Fn C), (∀ i, value I i = ground i) →
        (∀ i, value J i = ground i) → ∀ b,
          k (name F ρ (I,b)) = name G δ (J,a b)) ∧
      ∀ A : Set (Ult F ρ), ∃ g : Set (Set (Rep B) × Set (Rep C)),
        ∀ (x : Ult F ρ) (y : Ult G δ), (x.val,y.val) ∈ g ↔ x ∈ A ∧ y = k x

def ambientExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {Q : Type v} {B : Base M Q},
    Agree B → ∀ E : Extender (supplier B), ∀ P : Presentation B,
    SetTheory.models B.r Core.ZF → Fragment B → ∃ F : Short B,
    Uses E.toShort F ∧ ∀ ρ : Rep B → Ordinal.{w}, Laws F ρ ∧ AmbientCodes P F ρ
/-- Internal restrictions in a common ambient universe, with possibly
different representations for the source and target models. -/
def Restrictions {W : Type t} {X : Type v} (r : W → W → Prop) (i j : X → W) :=
  ∀ A, (∀ p, r p A → ∃ x, i x = p) →
    ∃ g, Core.graphOn r g A ∧ ∀ p y, Core.graphValue r g p y ↔
      r p A ∧ ∃ x, i x = p ∧ y = j x

universe m
def codesExpected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} {P : Type l} {B : Base M Q} {C : Base N P}
    {F : Short B} {G : Short C} {ρ : Rep B → Ordinal.{w}} {δ : Rep C → Ordinal.{z}}
    (f : Fn B → Fn C) (a : B.Lg → C.Lg) (k : Ult F ρ → Ult G δ),
    (∀ x b, k (name F ρ (x,b)) = name G δ (f x,a b)) →
    ∀ {W : Type m} [Nonempty W] (r : W → W → Prop), SetTheory.models r Core.ZF →
    ∀ (i : Fn B → W) (j : B.Lg → W) (i' : Fn C → W) (j' : C.Lg → W)
      (c : Ult F ρ → W) (d : Ult G δ → W),
    (∀ x, (∃ p, r p (c x)) ∧ ∀ p, r p (c x) →
      ∃ u b, Core.kuratowski r (i u) (j b) p ∧ x = name F ρ (u,b)) →
    Restrictions r i (i' ∘ f) → Restrictions r j (j' ∘ a) →
    (∀ A, (∀ p, r p A → ∃ u b, Core.kuratowski r (i' u) (j' b) p) →
      ∃ g, Core.graphOn r g A ∧ ∀ p y, Core.graphValue r g p y ↔
        r p A ∧ ∃ u b, Core.kuratowski r (i' u) (j' b) p ∧ y = d (name G δ (u,b))) →
    Restrictions r c (d ∘ k)
end
end PC2D1.FND06.ChangeBase
