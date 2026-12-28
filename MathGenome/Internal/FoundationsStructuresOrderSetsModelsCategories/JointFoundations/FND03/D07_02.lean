import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D07_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Locality
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LocalSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D07_01
import Mathlib.Data.ZMod.Basic

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03
universe u v w z
namespace JointFoundations.FND03

theorem countAgreement : countAgreement_type.{u,v,w,z} := by
  intro L _ _ M N _ _ _ _ _ _ q hc
  exact (efWin_sentences L M N q).mp (locality L M N q hc)

theorem localSentenceTest : localSentenceTest_type.{u,v,w} :=
  basicLocalSentence

namespace Cycles
open scoped Classical
local instance finiteSymbols : Finite (Σ n, Language.graph.Relations n) := by
  refine Finite.of_surjective (fun _ : Unit => (⟨2,adj⟩ : Σ n, Language.graph.Relations n)) ?_
  rintro ⟨k,R⟩
  cases R
  exact ⟨(),rfl⟩

/-- One cyclic component per index. -/
def copies (I : Type) (n : ℕ) [Fact (1 < n)] : SimpleGraph (I × ZMod n) where
  Adj x y := x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by intro x h; simpa using h.2⟩

variable {I J : Type} {n m r : ℕ} [Fact (1 < n)] [Fact (1 < m)]
  [NeZero n] [NeZero m]

lemma smallDegree [Finite I] (x : I × ZMod n) :
    Nat.card ((copies I n).neighborSet x) ≤ 2 := by
  rw [Nat.card_coe_set_eq]
  refine (Set.ncard_mono (b := {(x.1,x.2+1), (x.1,x.2-1)}) ?_).trans
    ((Set.ncard_insert_le _ _).trans (by simp))
  rintro y ⟨e,h|h⟩
  · exact Or.inl (Prod.ext e.symm h.symm)
  · exact Or.inr (Prod.ext e.symm (eq_sub_iff_add_eq.mpr h))

lemma oneConnected (n : ℕ) [Fact (1 < n)] [NeZero n] : (copies Unit n).Connected := by
  have step (k : ℕ) : (copies Unit n).Reachable ((),0) ((),k) := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih =>
      apply ih.trans
      exact SimpleGraph.Adj.reachable ⟨rfl,Or.inl (Nat.cast_succ k).symm⟩
  have all (x : Unit × ZMod n) : (copies Unit n).Reachable ((),0) x := by
    simpa using step x.2.val
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

omit [NeZero n] in
lemma fixedIndex {x y : I × ZMod n} (p : (copies I n).Walk x y) : x.1 = y.1 := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.1.trans ih

lemma twoDisconnected (n : ℕ) [Fact (1 < n)] : ¬ (copies Bool n).Connected := by
  intro h
  obtain ⟨p⟩ := h.preconnected (false,0) (true,0)
  exact Bool.false_ne_true (fixedIndex p)

local instance cycleStructure : Language.graph.Structure (I × ZMod n) :=
  (copies I n).structure

variable [Finite I] [Nonempty I] [Finite J] [Nonempty J]

lemma edgeOfGaifman {x y : I × ZMod n}
    (e : (gaifmanGraph Language.graph (I × ZMod n)).Adj x y) :
    (copies I n).Adj x y := by
  obtain ⟨ne,k,R,t,h,⟨i,rfl⟩,⟨j,rfl⟩⟩ := e
  cases R
  change (copies I n).Adj (t 0) (t 1) at h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact (ne rfl).elim
  · exact h
  · exact h.symm
  · exact (ne rfl).elim

lemma liftWalk {x y : I × ZMod n} (p : (gaifmanGraph Language.graph (I × ZMod n)).Walk x y) :
    ∃ a : ℤ, a.natAbs ≤ p.length ∧ x.1 = y.1 ∧ x.2 + a = y.2 := by
  induction p with
  | nil => exact ⟨0,by simp,rfl,by simp⟩
  | cons h p ih =>
    obtain ⟨a,ha,hi,hv⟩ := ih
    obtain ⟨e,d|d⟩ := edgeOfGaifman h
    · refine ⟨1+a,by rw [SimpleGraph.Walk.length_cons]; omega,e.trans hi,?_⟩
      rw [Int.cast_add,Int.cast_one,← add_assoc,d,hv]
    · refine ⟨-1+a,by rw [SimpleGraph.Walk.length_cons]; omega,e.trans hi,?_⟩
      rw [Int.cast_add,Int.cast_neg,Int.cast_one,← add_assoc,← d,add_neg_cancel_right,hv]

abbrev Offset (r : ℕ) := {a : ℤ // a.natAbs ≤ r}
instance (r : ℕ) : Nonempty (Offset r) := ⟨⟨0,by simp⟩⟩

def atOffset (x : I × ZMod n) (a : Offset r) : I × ZMod n := (x.1,x.2 + a.val)

lemma covers (x : I × ZMod n) :
    gaifmanBall Language.graph x r ⊆ Set.range (atOffset (r := r) x) := by
  intro y hy
  obtain ⟨p,hp⟩ := (mem_gaifmanBall _ _ _ _).mp hy
  obtain ⟨a,ha,e,d⟩ := liftWalk p
  exact ⟨⟨a,ha.trans hp⟩,Prod.ext e d⟩

omit [Fact (1 < n)] [NeZero n] in
lemma shortCast {a b : ℤ} (h : (b-a).natAbs < n) :
    (a : ZMod n) = (b : ZMod n) ↔ a = b := by
  refine ⟨fun e => ?_,fun e => congrArg _ e⟩
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp e) (by simpa using h)
  omega

omit [Finite I] [Nonempty I] [Fact (1 < n)] [NeZero n] in
lemma uniqueOffset (hn : 2*r+2 < n) (x : I × ZMod n) :
    Function.Injective (atOffset (r := r) x) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  apply Subtype.ext
  exact (shortCast (n := n) (a := a) (b := b) (by omega)).mp
    (add_left_cancel (congrArg Prod.snd h : x.2 + a = x.2 + b))

omit [Finite I] [Nonempty I] [NeZero n] in
lemma offsetEdge (hn : 2*r+2 < n) (x : I × ZMod n) (a b : Offset r) :
    (copies I n).Adj (atOffset x a) (atOffset x b) ↔
    a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  have ha := a.property
  have hb := b.property
  change (x.1 = x.1 ∧ (x.2 + (a.val : ZMod n) + 1 = x.2 + b.val ∨
    x.2 + (b.val : ZMod n) + 1 = x.2 + a.val)) ↔ _
  simp only [true_and,add_assoc,add_right_inj,← Int.cast_one (R := ZMod n),
    ← Int.cast_add]
  apply or_congr <;> apply shortCast <;> omega

/-- Match equal signed offsets, then restrict the resulting isomorphism to the balls. -/
lemma sameRoot (hn : 2*r+2 < n) (hm : 2*r+2 < m)
    (x : I × ZMod n) (y : J × ZMod m) : rootedIso Language.graph r x y := by
  let X := atOffset (r := r) x
  let Y := atOffset (r := r) y
  let f := Y ∘ Function.invFun X
  let g := X ∘ Function.invFun Y
  have fx (a : Offset r) : f (X a) = Y a :=
    congrArg Y (Function.leftInverse_invFun (uniqueOffset hn x) a)
  have gy (a : Offset r) : g (Y a) = X a :=
    congrArg X (Function.leftInverse_invFun (uniqueOffset hm y) a)
  have root : f x = y := by
    simpa [X,Y,atOffset] using fx ⟨0,by simp⟩
  have iso : InducedIso Language.graph (Set.range X) (Set.range Y) f g := by
    constructor
    · rintro _ ⟨a,rfl⟩
      exact ⟨a,(fx a).symm⟩
    · rintro _ ⟨a,rfl⟩
      exact ⟨a,(gy a).symm⟩
    · rintro _ ⟨a,rfl⟩
      rw [fx,gy]
    · rintro _ ⟨a,rfl⟩
      rw [gy,fx]
    · intro k R t ht
      cases R
      obtain ⟨a,ha⟩ := ht 0
      obtain ⟨b,hb⟩ := ht 1
      change (copies I n).Adj (t 0) (t 1) ↔ (copies J m).Adj (f (t 0)) (f (t 1))
      rw [← ha,← hb,fx,fx]
      exact (offsetEdge hn x a b).trans (offsetEdge hm y a b).symm
  refine ⟨f,g,root,?_⟩
  have h := Locality.ballIso iso (covers (r := r) x) (by rw [root]; exact covers y)
  rw [root] at h
  exact h

lemma counts (n r : ℕ) [Fact (1 < n)] [Fact (1 < 2*n)] [NeZero n] [NeZero (2*n)]
    (hn : 2*r+2 < n) :
    equalRootCounts Language.graph r (Unit × ZMod (2*n)) (Bool × ZMod n) := by
  have hn' : 2*r+2 < 2*n := by omega
  have card : Nat.card (Unit × ZMod (2*n)) = Nat.card (Bool × ZMod n) := by
    simp
  constructor
  · intro x
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv (sameRoot hn' hn' x))).trans
      (card.trans (Nat.card_congr (Equiv.subtypeUnivEquiv (sameRoot hn' hn x))).symm)
  · intro y
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv (sameRoot hn hn y))).trans
      (card.symm.trans (Nat.card_congr (Equiv.subtypeUnivEquiv (sameRoot hn hn' y))).symm)

end Cycles
open Cycles
attribute [local instance] Cycles.finiteSymbols Cycles.cycleStructure

theorem noDegreeTwoConnectivity : noDegreeTwoConnectivity_type := by
  rintro ⟨p,h⟩
  let q := quantifierRank p
  let n := 2 * localityRadius q + 3
  have hn : 2 * localityRadius q + 2 < n := by unfold n; omega
  let : Fact (1 < n) := ⟨by omega⟩
  let : Fact (1 < 2*n) := ⟨by omega⟩
  let : NeZero n := ⟨by omega⟩
  let : NeZero (2*n) := ⟨by omega⟩
  have eqv := countAgreement Language.graph _ _ q (counts n _ hn) p le_rfl
  have yes := (h _ (copies Unit (2*n)) smallDegree).mpr (oneConnected _)
  exact twoDisconnected n ((h _ (copies Bool n) smallDegree).mp (eqv.mp yes))

theorem noConnectivity : noConnectivity_type := by
  rintro ⟨p,h⟩
  exact noDegreeTwoConnectivity ⟨p,fun V _ _ G _ => h V G⟩

end JointFoundations.FND03
