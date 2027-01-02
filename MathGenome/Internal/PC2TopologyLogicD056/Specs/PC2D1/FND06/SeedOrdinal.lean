import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ExtenderTruth

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u v w
namespace PC2D1.FND06.SeedOrdinal
noncomputable section
variable {M : Type u} {Q : Type v} {B : Base M Q}

def lower (a b : B.Lg) := B.r a.val b.val

def bound (f : Fn B) (d : Q) : Set Q :=
  {z | z = d ∨ ∃ i, B.s z (value f i)}

structure Conclusions (E : Short B) (rank : Rep B → Ordinal.{w})
    (j : Q → Ult E rank) (I : Fn B) : Prop where
  identity : ∀ i, value I i = ground i
  fixed : ∀ i, j (ground i) = name E rank (I,B.lift i)
  injective : Function.Injective (fun b => name E rank (I,b))
  initial : ∀ b x, edge E rank x (name E rank (I,b)) ↔
    ∃ a, lower (B := B) a b ∧ x = name E rank (I,a)
  height : IsOrdinal (edge E rank) (j B.cut) ∧
    ∀ b, edge E rank (name E rank (I,b)) (j B.cut)
  accessible : ∀ b, Acc (edge E rank) (name E rank (I,b)) ↔ Acc (lower (B := B)) b
  /-- On the accessible part any collapse back into the ambient universe
  fixes the seeds. A total collapse uses the same equation everywhere. -/
  collapse : ∀ c : Ult E rank → M,
    (∀ x y, (∀ z, B.r z x ↔ B.r z y) → x = y) →
    (∀ x, Acc (edge E rank) x → ∀ z, B.r z (c x) ↔ ∃ y, edge E rank y x ∧ c y = z) →
    ∀ b, Acc (lower (B := B)) b → c (name E rank (I,b)) = b.val
  trace : ∀ (X : B.Input) (q : Q), (∀ i, i ∈ X.val ↔ B.s (ground i) q) →
    ∀ n (t : Fin (n+1) → B.Lg),
    edge E rank (name E rank (I,tuple B.large.pair n t)) (j q) ↔
      tuple B.large.pair n t ∈ E.image X
  evaluation : ∀ (f : Fn B) b y,
    Core.graphValue (edge E rank) (j f.val) (name E rank (I,b)) y ↔
      y = name E rank (f,b)
  generated : ∀ y, ∃ (f : Fn B), ∃ b,
    Core.graphValue (edge E rank) (j f.val) (name E rank (I,b)) y
  bounded : ∀ (f : Fn B) b x, edge E rank x (name E rank (f,b)) →
    ∀ d : Q, ∃ (g : Fn B), ∃ a, x = name E rank (g,a) ∧ ∀ i, value g i ∈ bound f d
  setLike : ∀ (f : Fn B) b d,
    ∃ index : {x // edge E rank x (name E rank (f,b))} →
      (B.K → ↥(bound f d)) × B.Lg, Function.Injective index

def expected : Prop := ∀ {M : Type u} {Q : Type v} {B : Base M Q},
  Fragment B → ∀ (E : Short B) (rank : Rep B → Ordinal.{w})
  (c : Q → Fn B) (j : Q → Ult E rank),
  (∀ q i, value (c q) i = q) → (∀ q a, j q = name E rank (c q,a)) →
  ∃ I, Conclusions E rank j I
end
end PC2D1.FND06.SeedOrdinal

namespace PC2D1.FND06.SeedOrdinal
/-- Applies to every naming map with the restriction graphs supplied by
ClassCodes, in particular to its internal least-rank naming map. -/
def classSetLikeExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {B : Base M M}, UniverseBase B →
    SetTheory.models B.r Core.ZFC → ∀ (E : Short B) (g : M), Graph E g →
    ∀ rank : Rep B → Ordinal.{w}, ClassCodes E rank ∧
    ∀ code : Ult E rank → M,
      (∀ A, (∀ p, B.r p A → ∃ x : Rep B, pairCode x p) →
        ∃ h, Core.graphOn B.r h A ∧ ∀ p y, Core.graphValue B.r h p y ↔
          B.r p A ∧ ∃ x : Rep B, pairCode x p ∧ y = code (name E rank x)) →
      ∀ u, ∃ s, ∀ z, B.r z s ↔ ∃ v, edge E rank v u ∧ code v = z
end PC2D1.FND06.SeedOrdinal

namespace PC2D1.FND06.SeedOrdinal
/-- The presentation identifies Q with a transitive class of the ambient
model. The extender graph need only belong to the ambient model. -/
def ambientSetLikeExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {Q : Type v} {B : Base M Q} (P : Presentation B),
    (∀ q z, B.r z (P.enc q) ↔ ∃ y, B.s y q ∧ P.enc y = z) →
    SetTheory.models B.r Core.ZF → Fragment B → ∀ (E : Short B) (g : M), Graph E g →
    ∀ rank : Rep B → Ordinal.{w}, AmbientCodes P E rank ∧
    ∀ code : Ult E rank → M,
      (∀ A, (∀ p, B.r p A → ∃ x : Rep B, ambientPair P x p) →
        ∃ h, Core.graphOn B.r h A ∧ ∀ p y, Core.graphValue B.r h p y ↔
          B.r p A ∧ ∃ x : Rep B, ambientPair P x p ∧ y = code (name E rank x)) →
      ∀ u, ∃ s, ∀ z, B.r z s ↔ ∃ v, edge E rank v u ∧ code v = z
end PC2D1.FND06.SeedOrdinal
