import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakLimits

namespace PC2D1.FND06.WeakComposites
open JointFoundations.FND02 FirstOrder.Language WeakOpen WeakBounds WeakLimits
open JointFoundations.FND02.Core (graphOn graphValue setIncl)
local notation "G" => graphValue
local notation "Sat" => Core.satisfies

/-- Exact relational composition, required to be a function on all of dom u. -/
def Composite {M : Type} (E : M → M → Prop) (u v f : M) :=
  (∃ d, graphOn E f d ∧ ∀ x, E x d ↔ ∃ y, G E u x y) ∧
  Commutes E u v f ∧ ∀ x z, G E f x z → ∃ y, G E u x y ∧ G E v y z

variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))

def commutesForm (u v f : α) :=
  Core.univ (Core.univ (Core.univ ((Core.eval (u3 u) v2 v1).imp
    ((Core.eval (u3 v) v1 v0).imp (Core.eval (u3 f) v2 v0)))))

def chainForm (u v x z : α) :=
  Core.exist (Core.eval (u1 u) (u1 x) v0 ⊓ Core.eval (u1 v) v0 (u1 z))

def compositeForm (u v f : α) :=
  Core.exist (Core.functionGraph (u1 f) v0 ⊓ Core.univ ((Core.mem v0 v1).iff
    (Core.exist (Core.eval (u3 u) v1 v0)))) ⊓ commutesForm u v f ⊓
  Core.univ (Core.univ ((Core.eval (u2 f) v1 v0).imp (chainForm (u2 u) (u2 v) v1 v0)))

def projectsForm (s p x y : α) :=
  Core.ball s ((Core.subset v0 (u1 x)).imp (Core.exist
    (Core.eval (u2 p) v1 v0 ⊓ Core.subset v0 (u2 y))))

def depthForm (x m : α) := Core.exist (Core.domain (u1 x) v0 ⊓ Core.subset v0 (u1 m))
def agreeForm (m x y : α) := Core.univ ((depthForm v0 (u1 m)).imp
  ((Core.mem v0 (u1 x)).iff (Core.mem v0 (u1 y))))
def preservedForm (m f : α) := Core.univ (Core.univ
  ((Core.eval (u2 f) v1 v0).imp (agreeForm (u2 m) v1 v0)))

def fixedForm (m s t p f g : α) :=
  agreeForm m s t ⊓ Core.univ (Core.univ ((Core.eval (u2 p) v1 v0).imp
    ((depthForm v1 (u2 m)).imp (Core.eq v1 v0)))) ⊓ preservedForm m f ⊓ preservedForm m g

def transferForm (P : GameRules.Player) (w a t b s p d f : α) :=
  Core.exist (Core.functionGraph (u1 f) v0 ⊓ Core.univ ((Core.mem v0 v1).iff
    (WeakTheory.strategy P (u2 w) (u2 b) (u2 s) v0))) ⊓
  Core.univ (Core.univ ((Core.eval (u2 f) v1 v0).imp
    (WeakTheory.strategy P (u2 w) (u2 a) (u2 t) v0 ⊓ agreeForm (u2 d) v1 v0 ⊓
      Core.univ ((WeakTheory.play (u3 w) (u3 a) v1 v0).imp (Core.exist
        (WeakTheory.play (u4 w) (u4 b) v3 v0 ⊓ projectsForm (u4 s) (u4 p) v0 v1)))))) ⊓
  Core.ball w (Core.univ (Core.univ (Core.univ (Core.univ
    ((Core.eval (u5 f) v3 v2).imp ((Core.eval (u5 f) v1 v0).imp
    ((agreeForm (u4 v0) v3 v1).imp (agreeForm (u4 v0) v2 v0))))))))

def coverForm (w a t b s p d f g : α) :=
  WeakTheory.pruned w b s ⊓ agreeForm d s t ⊓ Core.functionGraph p s ⊓
  Core.univ (Core.univ ((Core.eval (u2 p) v1 v0).imp
    (Core.mem v0 (u2 t) ⊓ ((depthForm v1 (u2 d)).imp (Core.eq v1 v0)) ⊓
      Core.univ ((Core.domain v2 v0).iff (Core.domain v1 v0)) ⊓
      Core.univ (Core.univ ((Core.eval (u4 p) v1 v0).imp
        ((Core.subset v1 v3).imp (Core.subset v0 v2))))))) ⊓
  transferForm .I w a t b s p d f ⊓ transferForm .II w a t b s p d g

namespace Expected
def project : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w a t b s p d f g, Sat E (WeakTheory.omega w) id → Sat E (WeakTheory.pruned w a t) id →
    Cover E w a t b s p d f g → ∀ x, Branch E w b s x →
    ∃! y, Branch E w a t y ∧ Projects E s p x y

def compose : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w a t b s c u p i f g q j h k z,
    Cover E w b s c u p i f g → Cover E w a t b s q j h k → (∀ x, ¬ E x z) →
    ∃ P F U, Composite E p q P ∧ Composite E f h F ∧ Composite E g k U ∧
      Cover E w a t c u P z F U ∧
      (∀ m, E m w → Fixed E m u s p f g → Fixed E m s t q h k → Fixed E m u t P F U) ∧
      (Sat E (WeakTheory.omega w) id → Sat E (WeakTheory.pruned w a t) id →
        ∀ x y, Branch E w c u x → Branch E w a t y →
        (Projects E u P x y ↔ ∃ v, Branch E w b s v ∧ Projects E u p x v ∧ Projects E s q v y)) ∧
      ∀ d r, Block E d r → setIncl E u d → setIncl E s d → setIncl E t d →
        E P r ∧ E F r ∧ E U r

def family : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ d r h u V, Block E d r → setIncl E h d → graphOn E V h →
    (∀ i v, G E V i v → ∃ f, E f d ∧ Composite E u v f) →
    ∃ F, WeakLimits.Family E h r F ∧ ∀ i v f, G E V i v → G E F i f → E f d ∧ Composite E u v f

def satCommutes : Prop :=
  ∀ {α M : Type} [Nonempty M] {E : M → M → Prop} (u v f : α) (l : α → M),
    Sat E (commutesForm u v f) l ↔ Commutes E (l u) (l v) (l f)

def satComposite : Prop :=
  ∀ {α M : Type} [Nonempty M] {E : M → M → Prop} (u v f : α) (l : α → M),
    Sat E (compositeForm u v f) l ↔ Composite E (l u) (l v) (l f)

def satProjects : Prop :=
  ∀ {α M : Type} [Nonempty M] {E : M → M → Prop} (s p x y : α) (l : α → M),
    Sat E (projectsForm s p x y) l ↔ Projects E (l s) (l p) (l x) (l y)

def satFixed : Prop :=
  ∀ {α M : Type} [Nonempty M] {E : M → M → Prop} (m s t p f g : α) (l : α → M),
    Sat E (fixedForm m s t p f g) l ↔ Fixed E (l m) (l s) (l t) (l p) (l f) (l g)

def satCover : Prop :=
  ∀ {α M : Type} [Nonempty M] {E : M → M → Prop} (w a t b s p d f g : α) (l : α → M),
    Sat E (coverForm w a t b s p d f g) l ↔ Cover E (l w) (l a) (l t) (l b) (l s) (l p) (l d) (l f) (l g)

end Expected
end PC2D1.FND06.WeakComposites
