import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ForcingConventions

universe w u
namespace JointFoundations.FND02.Core.Symmetry
open Names Forcing ClassRec Reduction
variable {A : Type w} (E : A → A → Prop)

structure Auto (P R f : A) : Prop where
  fn : graphOn E f P
  onto : isRange E f P
  inj : ∀ {p q a}, graphValue E f p a → graphValue E f q a → p = q
  order : ∀ {p q a b}, graphValue E f p a → graphValue E f q b →
    (stronger E R p q ↔ stronger E R a b)

def comp (f g h : A) := ∀ p q r, graphValue E g p q → graphValue E f q r → graphValue E h p r
def inv (f g : A) := ∀ p q, graphValue E f p q → graphValue E g q p
def subgroup (D : A) := (∃ f, E f D) ∧
  (∀ f, E f D → ∃ g, E g D ∧ inv E f g) ∧
  ∀ f, E f D → ∀ g, E g D → ∃ h, E h D ∧ comp E f g h

/-- h f = f g on conditions. -/
def conjugate (f g h : A) := ∀ p q a b, graphValue E g p q →
  graphValue E f p a → graphValue E f q b → graphValue E h a b

structure System (P R o D F : A) : Prop where
  pos : isForcing E P R o
  auto : ∀ f, E f D → Auto E P R f
  group : subgroup E D
  nonempty : ∃ U, E U F
  valid : ∀ U, E U F → setIncl E U D ∧ subgroup E U
  up : ∀ U V, E U F → setIncl E U V → setIncl E V D → subgroup E V → E V F
  inter : ∀ U V, E U F → E V F → ∃ W, E W F ∧ ∀ f, E f W ↔ E f U ∧ E f V
  normal : ∀ f, E f D → ∀ U, E U F → ∃ V, E V F ∧
    ∀ h, E h V ↔ E h D ∧ ∃ g, E g U ∧ conjugate E f g h

structure PreSystem (P R o D F : A) : Prop where
  pos : isPreorder E P R ∧ greatest E P R o
  fixed : ∀ f, E f D → graphValue E f o o
  auto : ∀ f, E f D → Auto E P R f
  group : subgroup E D
  nonempty : ∃ U, E U F
  valid : ∀ U, E U F → setIncl E U D ∧ subgroup E U
  up : ∀ U V, E U F → setIncl E U V → setIncl E V D → subgroup E V → E V F
  inter : ∀ U V, E U F → E V F → ∃ W, E W F ∧ ∀ f, E f W ↔ E f U ∧ E f V
  normal : ∀ f, E f D → ∀ U, E U F → ∃ V, E V F ∧
    ∀ h, E h V ↔ E h D ∧ ∃ g, E g U ∧ conjugate E f g h

variable [Nonempty A] (c : Rel 1)
def symmetric (D F x : A) := ∃ U, E U F ∧ ∀ f, E f U ↔ E f D ∧ trName E c f x x
def HS (P D F x : A) := isName E P x ∧ ∃ W, E x W ∧ ∀ t, E t W →
  symmetric E c D F t ∧ ∀ s p, graphValue E t s p → E s W

def level (N : Names.Codes) (P a x : A) :=
  isName E P x ∧ ∃ r, E r a ∧ nameRank E N x r

def ground (N : Names.Codes) (P R o D F : A) :=
  (∀ f, E f D → translates E P P (graphValue E f) (trName E c f)) ∧
  (∀ f, E f D → ∀ g, E g D → ∀ h, E h D → comp E f g h →
    ∀ x y z, isName E P x → trName E c g x y → trName E c f y z → trName E c h x z) ∧
  (∀ x, HS E c P D F x ↔ isName E P x ∧ symmetric E c D F x ∧
    ∀ s p, graphValue E x s p → HS E c P D F s) ∧
  (∀ f, E f D → ∀ x y, isName E P x → trName E c f x y →
    (∀ r, nameRank E N x r ↔ nameRank E N y r) ∧
    (HS E c P D F x ↔ HS E c P D F y) ∧
    ∀ G K, elts E K = direct E f (elts E G) → ∀ z, val E N G x z ↔ val E N K y z) ∧
  (∀ a, (∃ B, ∀ x, E x B ↔ level E N P a x) ∧
    ∃ B, ∀ x, E x B ↔ level E N P a x ∧ HS E c P D F x) ∧
  (∀ x y, check E N o x y → HS E c P D F y ∧ ∀ f, E f D → trName E c f y y) ∧
  ∀ G, isFilter E P R G →
    let T := fun z => ∃ x, HS E c P D F x ∧ val E N G x z
    (∀ z, T z) ∧ (∀ z, T z → ∀ t, E t z → T t) ∧
    ∀ z, T z → ∃ x, isName E P x ∧ val E N G x z

end JointFoundations.FND02.Core.Symmetry

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Symmetry JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Reduction
namespace Specs.JointFoundations.FND02.Symmetry

def ground_type : Prop :=
  ∃ c : ClassRec.Rel 1, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ N, laws E N → ∀ P R o D F, System E P R o D F → ground E c N P R o D F

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

def actual_type : Prop :=
  Reduction.local_type.{u} ∧
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
  ∀ {α : Type} (φ : Form α), ∃ (code : Form (Params α)) (T : Finset L.Sentence),
    (T : L.Theory) ⊆ ZF ∧
    (∀ M : ZFSet.{u}, LocalTest.Ground T M → ∀ [Nonempty ↥M],
      forcingConclusion C N φ code M) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
    ∀ P R o D F : ↥M, System (B M) P R o D F →
    ∀ c, (∀ f, (B M) f D → translates (B M) P P (graphValue (B M) f) (trName (B M) c f)) →
    ∀ G : ZFSet.{u}, isGeneric Vmem M P.val R.val G →
    (∀ f, (B M) f D → ∃ K : ZFSet.{u}, isGeneric Vmem M P.val R.val K ∧
      {a : ↥M | a.val ∈ K} = direct (B M) f {p | p.val ∈ G} ∧
      ∀ x y : ↥M, isName (B M) P x → trName (B M) c f x y →
        ∀ z, val Vmem N G x.val z ↔ val Vmem N K y.val z) ∧
    ∃ W U : ZFSet.{u}, (∀ z, z ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x z) ∧
      (∀ z, z ∈ W ↔ ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z) ∧
      transSet Vmem W ∧ M ⊆ W ∧ W ⊆ U

def preGround_type : Prop :=
  ∃ c : ClassRec.Rel 1, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ N, laws E N → ∀ P R o D F, PreSystem E P R o D F → ground E c N P R o D F

def preActual_type : Prop :=
  Reduction.local_type.{u} ∧
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
  ∀ {α : Type} (φ : Form α), ∃ (code : Form (Params α)) (T : Finset L.Sentence),
    (T : L.Theory) ⊆ ZF ∧
    (∀ M : ZFSet.{u}, LocalTest.Ground T M → ∀ [Nonempty ↥M],
      forcingConclusion C N φ code M) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
    ∀ P R o D F : ↥M, PreSystem (B M) P R o D F →
    ∀ c, (∀ f, (B M) f D → translates (B M) P P (graphValue (B M) f) (trName (B M) c f)) →
    ∀ G : ZFSet.{u}, isGeneric Vmem M P.val R.val G →
    (∀ f, (B M) f D → ∃ K : ZFSet.{u}, isGeneric Vmem M P.val R.val K ∧
      {a : ↥M | a.val ∈ K} = direct (B M) f {p | p.val ∈ G} ∧
      ∀ x y : ↥M, isName (B M) P x → trName (B M) c f x y →
        ∀ z, val Vmem N G x.val z ↔ val Vmem N K y.val z) ∧
    ∃ W U : ZFSet.{u}, (∀ z, z ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x z) ∧
      (∀ z, z ∈ W ↔ ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z) ∧
      transSet Vmem W ∧ M ⊆ W ∧ W ⊆ U

end Specs.JointFoundations.FND02.Symmetry
