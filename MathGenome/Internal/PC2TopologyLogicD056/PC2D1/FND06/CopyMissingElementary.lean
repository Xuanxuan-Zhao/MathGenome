import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CopyMissingElementary
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 FirstOrder.Language
namespace PC2D1.FND06.CopyMissingElementary
open PreExtender ExtenderTruth DomainCopy ChangeBase ChangeBase.OrdCode ChangeBase.Image
open Iteration FiniteClosure CopyCut.Tests
open private fnReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
universe u
noncomputable section
variable {M Q : Type u} {B : Base M Q} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "up2" x:max => some (some x)
local notation "up3" x:max => some (some (some x))
local notation "up4" x:max => some (some (some (some x)))

/-- Against an identity representative the equality relation on inputs
is just evaluation of the first graph at the first coordinate. -/
def seedF (κ l g f a b : α) : Form α :=
  Core.exist (Core.exist (Core.eval (up2 g) v1 v0 ⊓
    (hitF (up2 l) v0 (up2 a) (up2 b) ⊓
      Core.ball (up2 κ) (Core.ball (up3 κ)
        ((hitF (up4 l) v3 v1 v0).iff (Core.eval (up4 f) v1 v0))))))

def seed (r : M → M → Prop) (κ l g f a b : M) :=
  ∃ x d, Core.graphValue r g x d ∧ hit r l d a b ∧
    ∀ i, r i κ → ∀ j, r j κ → (hit r l x i j ↔ Core.graphValue r f i j)

theorem seedR (r : M → M → Prop) [Nonempty M] (κ l g f a b : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (seedF κ l g f a b) s ↔
      seed r (s κ) (s l) (s g) (s f) (s a) (s b) := by
  let _ := Core.interpret r
  simp only [seedF,seed,Core.ball,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_iff,evalReal,hitR,memR,Option.elim]

theorem seedIff (Z : SupportFragment B) {E : Short (supplier B)} {g}
    (G : Graph E g) (a : Rep (supplier B)) (b : B.Lg)
    (I : Fn (supplier B)) (hi : ∀ i, value I i = ground i) :
    seed B.r B.κ B.support g a.1.val a.2.val b.val ↔ atom E Eq a (I,b) := by
  have U : UniverseBase (supplier B) := ⟨rfl,rfl,fun _ => rfl⟩
  have input (x : M) (X : (supplier B).Input) (hx : Names x X.val)
      (i j : B.K) :
      hit B.r B.support x i.val j.val ↔ B.small.pair i j ∈ X.val := by
    exact (hitIff Z x (B.lift i) (B.lift j)).trans
      ((iff_of_eq (congrArg (fun z => B.r z x) (B.restrictPair i j).symm)).trans (hx.2 _))
  have ev (i j : (supplier B).K) : Core.graphValue B.r a.1.val i.val j.val ↔
      value a.1 i = value I j := by
    rw [hi]
    exact Codes.valReal U a.1 i j.val
  constructor
  · rintro ⟨x,d,hg,hd,h⟩
    obtain ⟨X,hx,hy⟩ := graphEntry G hg
    refine ⟨_,⟨X,?_,fun _ => Iff.rfl⟩,(hy.2 _).mp ((hitIff Z d a.2 b).mp hd)⟩
    intro t
    exact (ev _ _).symm.trans ((h _ (t 0).property _ (t 1).property).symm.trans (input x X hx _ _))
  · rintro ⟨D,⟨X,h,w⟩,hd⟩
    obtain ⟨x,d,hx,hy,hg⟩ := G.1 X
    refine ⟨x,d,hg,(hitIff Z d a.2 b).mpr ((hy.2 _).mpr ((w _).mp hd)),?_⟩
    intro i hi j hj
    exact (input x X hx ⟨i,hi⟩ ⟨j,hj⟩).trans
      ((h ![⟨i,hi⟩,⟨j,hj⟩]).symm.trans (ev ⟨i,hi⟩ ⟨j,hj⟩).symm)

def membersF (κ l g x f a : α) : Form α :=
  Core.univ ((Core.functionGraph v0 (some κ)).imp
    (Core.ball (some l)
      ((testF' (up2 κ) (up2 l) (up2 g) v1 v0 (up2 f) (up2 a)).iff
        (Core.exist (Core.mem v0 (up3 l) ⊓ (Core.mem v0 (up3 x) ⊓
          seedF (up3 κ) (up3 l) (up3 g) v2 v1 v0))))))

def members (r : M → M → Prop) (κ l g x f a : M) :=
  ∀ k, Core.graphOn r k κ → ∀ b, r b l →
    (test r κ l g k b f a ↔ ∃ c, r c l ∧ r c x ∧ seed r κ l g k b c)

theorem membersR (r : M → M → Prop) [Nonempty M] (κ l g x f a : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (membersF κ l g x f a) s ↔
      members r (s κ) (s l) (s g) (s x) (s f) (s a) := by
  let _ := Core.interpret r
  simp only [membersF,members,Core.ball,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_iff,fnReal,testR,seedR,memR,Option.elim]

def presentF (κ l g x : α) : Form α :=
  Core.exist ((Core.functionGraph v0 (some κ) ⊓ Core.ball (some κ) (Core.eval v1 v0 v0)) ⊓
    Core.exist (Core.functionGraph v0 (up2 κ) ⊓ Core.exist (Core.mem v0 (up3 l) ⊓
      membersF (up3 κ) (up3 l) (up3 g) (up3 x) v1 v0)))

def represented (r : M → M → Prop) (κ l g x : M) :=
  ∃ I, (Core.graphOn r I κ ∧ ∀ i, r i κ → Core.graphValue r I i i) ∧
    ∃ f, Core.graphOn r f κ ∧ ∃ a, r a l ∧ members r κ l g x f a

theorem presentR (r : M → M → Prop) [Nonempty M] (κ l g x : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (presentF κ l g x) s ↔
      represented r (s κ) (s l) (s g) (s x) := by
  let _ := Core.interpret r
  simp only [presentF,represented,Core.ball,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,fnReal,evalReal,membersR,memR,Option.elim]

theorem presentIff (Z : SupportFragment B) {E : Short (supplier B)} {g}
    (G : Graph E g) (x : M) :
    represented B.r B.κ B.support g x ↔ Present E x := by
  have U : UniverseBase (supplier B) := ⟨rfl,rfl,fun _ => rfl⟩
  have seeds (I : Fn (supplier B)) (hi : ∀ i, value I i = ground i)
      (z : Rep (supplier B)) :
      (∃ c, B.r c B.support ∧ B.r c x ∧ seed B.r B.κ B.support g z.1.val z.2.val c) ↔
      ∃ c : (supplier B).Lg, B.r c.val x ∧ atom E Eq z (I,c) := by
    constructor
    · rintro ⟨c,hc,hx,h⟩
      exact ⟨⟨c,hc⟩,hx,(seedIff Z G z ⟨c,hc⟩ I hi).mp h⟩
    · rintro ⟨c,hx,h⟩
      exact ⟨_,c.property,hx,(seedIff Z G z c I hi).mpr h⟩
  constructor
  · rintro ⟨i,⟨gi,ei⟩,f,hf,a,ha,h⟩
    let I : Fn (supplier B) := ⟨i,gi⟩
    let y : Rep (supplier B) := (⟨f,hf⟩,⟨a,ha⟩)
    have hi : ∀ j, value I j = ground j :=
      fun j => (Codes.valReal U I j j.val).mp (ei _ j.property)
    refine ⟨I,y,hi,fun z => ?_⟩
    exact (CopyCut.Tests.testIff Z G z y).symm.trans
      ((h _ z.1.property _ z.2.property).trans (seeds I hi z))
  · rintro ⟨I,y,hi,h⟩
    refine ⟨_,⟨I.property,fun i p => (Codes.valReal U I ⟨i,p⟩ i).mpr (hi _)⟩,
      _,y.1.property,_,y.2.property,?_⟩
    intro k hk b hb
    let z : Rep (supplier B) := (⟨k,hk⟩,⟨b,hb⟩)
    exact (CopyCut.Tests.testIff Z G z y).trans ((h z).trans (seeds I hi z).symm)

def missingF (κ l g d : α) : Form α :=
  Core.exist (Core.ball v0 (Core.mem v0 (up2 d)) ⊓
    (presentF (some κ) (some l) (some g) v0).not)

def missingAt (r : M → M → Prop) (κ l g d : M) :=
  ∃ x, (∀ z, r z x → r z d) ∧ ¬ represented r κ l g x

theorem missingR (r : M → M → Prop) [Nonempty M] (κ l g d : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (missingF κ l g d) s ↔
      missingAt r (s κ) (s l) (s g) (s d) := by
  let _ := Core.interpret r
  simp only [missingF,missingAt,Core.ball,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_not,presentR,memR,Option.elim]

def leastF : TupleForm 3 :=
  missingF 0 1 2 1 ⊓ Core.ball 1 (missingF (some 0) (some 1) (some 2) v0).not

theorem leastR (r : M → M → Prop) [Nonempty M] (s : Fin 3 → M) :
    Core.truth r leastF s ↔
      missingAt r (s 0) (s 1) (s 2) (s 1) ∧
      ∀ d, r d (s 1) → ¬ missingAt r (s 0) (s 1) (s 2) d := by
  let _ := Core.interpret r
  simp only [Core.truth,leastF,Core.ball,univClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_not,missingR,memR,Option.elim]

theorem interpretLeast {S P T : Stage.{u}} (A : Active S P T)
    (h : LocalTheory S A.B.support) :
    Core.truth S.r leastF ![A.B.κ,A.B.support,A.E.graph] ↔
    (Missing A.E.toShort A.B.support ∧ ∀ d, S.r d A.B.support → ¬ Missing A.E.toShort d) := by
  have Z : SupportFragment A.B := by
    apply supportOfAxioms
    · rw [A.supply]
      exact h.1 _ (.inl (by simp))
    · intro n p
      rw [A.supply]
      exact h.1 _ (.inr ⟨_,_,rfl⟩)
  rw [← A.supply]
  refine (leastR A.B.r _).trans ?_
  change (missingAt A.B.r A.B.κ A.B.support A.E.graph A.B.support ∧
    ∀ d, A.B.r d A.B.support → ¬ missingAt A.B.r A.B.κ A.B.support A.E.graph d) ↔ _
  simp only [missingAt,presentIff Z A.E.codes,Missing]
  rfl

theorem transfer {M Q U N P V : Stage.{u}} (A : Active M Q U) (B : Active N P V)
    (h : LocalTheory M A.B.support) (k : LocalTheory N B.B.support)
    (σ : M.X → N.X) (el : SetTheory.elementary M.r N.r σ)
    (hc : σ A.B.κ = B.B.κ) (hs : σ A.B.support = B.B.support)
    (hg : σ A.E.graph = B.E.graph) :
    (Missing A.E.toShort A.B.support ∧ ∀ d, M.r d A.B.support → ¬ Missing A.E.toShort d) ↔
    (Missing B.E.toShort B.B.support ∧ ∀ d, N.r d B.B.support → ¬ Missing B.E.toShort d) := by
  rw [← interpretLeast A h,← interpretLeast B k,← hc,← hs,← hg]
  have e : σ ∘ ![A.B.κ,A.B.support,A.E.graph] =
      ![σ A.B.κ,σ A.B.support,σ A.E.graph] := by
    funext i
    fin_cases i <;> rfl
  rw [← e]
  exact el leastF _

end
end PC2D1.FND06.CopyMissingElementary
