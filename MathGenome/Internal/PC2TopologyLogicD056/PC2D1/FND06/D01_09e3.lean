import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TwoLinesEvenChoice
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PrefixAgreement
import Mathlib.Data.List.Induction

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EvenRound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TwoLinesEvenChoice
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.D01_09e3
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity OddRound FixedDelta
universe u
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T R : M} {s t v : List (Letter W P)}

theorem Agrees.refl (d : Diagram W P T R s) : Agrees d d :=
  ⟨fun _ _ => rfl, fun _ _ => HEq.rfl, fun _ _ => HEq.rfl, fun _ _ => rfl,
    fun _ _ _ => HEq.rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Agrees.trans {d : Diagram W P T R s} {e : Diagram W P T R t}
    {f : Diagram W P T R v} (a : Agrees d e) (b : Agrees e f) (le : s.length ≤ t.length) :
    Agrees d f :=
  ⟨fun i h => (a.stages i h).trans (b.stages i (by omega)),
   fun i h => (a.charts i h).trans (b.charts i (by omega)),
   fun i h => (a.embeddings i h).trans (b.embeddings i (by omega)),
   fun i h => (a.parents i h).trans (b.parents i (by omega)),
   fun i h h' => (a.edges i h (by omega)).trans (b.edges i (by omega) h'),
   fun i h => (a.answers i h).trans (b.answers i (by omega)),
   fun i h => (a.strings i h).trans (b.strings i (by omega))⟩

/-- The common choice at a prefix includes the tree, answer and witness.
Only the last input coordinate of the legal graph varies among siblings. -/
def Successors (Good : ∀ s, Diagram W P T R s → Prop) (d : Diagram W P T R s) :=
  ∃ f : ∀ x : Letter W P, Diagram W P T R (s ++ [x]),
    (∀ x, Good (s ++ [x]) (f x) ∧ Agrees d (f x)) ∧
    ∀ x y, Agrees (f x) (f y)

/-- Recurse on lists from the right, choosing the whole successor family
at once, so its choice depends only on the state before the new letter. -/
theorem assembleFamily (Good : ∀ s, Diagram W P T R s → Prop)
    (start : Diagram W P T R []) (init : Good [] start)
    (next : ∀ s d, Good s d → Successors Good d) :
    ∃ F : ∀ s, Diagram W P T R s,
      (∀ s t, s <+: t → Agrees (F s) (F t)) ∧ (∀ s, Good s (F s)) ∧
      (∀ s x y, Agrees (F (s ++ [x])) (F (s ++ [y]))) ∧ F [] = start := by
  let State (s) := {d // Good s d}
  let step (s) (x) (d : State s) : State (s ++ [x]) :=
    ⟨(next s d.val d.property).choose x, ((next s d.val d.property).choose_spec.1 x).1⟩
  let F := List.reverseRec (motive := State) ⟨start,init⟩ step
  have one (s x) : Agrees (F s).val (F (s ++ [x])).val := by
    unfold F
    rw [List.reverseRec_concat]
    exact ((next s (F s).val (F s).property).choose_spec.1 x).2
  refine ⟨fun s => (F s).val,?_,fun s => (F s).property,?_,?_⟩
  · rintro s _ ⟨u,rfl⟩
    induction u using List.reverseRecOn with
    | nil => rw [List.append_nil]; exact Agrees.refl _
    | append_singleton u x ih =>
      rw [← List.append_assoc]
      exact ih.trans (one _ x) (by simp)
  · intro s x y
    change Agrees (F (s ++ [x])).val (F (s ++ [y])).val
    unfold F
    rw [List.reverseRec_concat,List.reverseRec_concat]
    exact (next s (F s).val (F s).property).choose_spec.2 x y
  · change (F []).val = start
    unfold F
    rw [List.reverseRec_nil]

def initialPrefix (W : World M) (P : Data M) : Prefix W P 0 where
  t := ⟨fun _ => base W, id, fun i _ => .pad (base W)⟩
  p := fun _ => id
  j := fun _ => id
  view := fun _ _ => ⟨Function.injective_id, fun x z => ⟨fun h => ⟨z,h,rfl⟩,
    by rintro ⟨y,h,rfl⟩; exact h⟩⟩
  root := fun _ => rfl
  elem := fun _ _ _ _ _ => Iff.rfl
  classes := fun _ _ _ x y => D01_09c2.deq W.r x y
  domains := fun _ _ => (D01_09c2.deq W.r () ()).cong fun _ =>
    ⟨fun _ => ⟨_,rfl⟩, fun _ => rfl⟩
  nice := ⟨fun i _ h => (Nat.not_lt_zero i h.choose).elim,
    fun i _ _ _ _ h => (Nat.not_lt_zero i h.choose).elim⟩
  marks := fun i _ h => (Nat.not_lt_zero i h.choose).elim
  pad := fun _ => rfl
  active := fun i _ h => (Nat.not_lt_zero i h).elim
  steps := fun i _ h => (Nat.not_lt_zero i h.choose).elim
  coherent := fun _ _ _ => rfl
  delta := fun _ _ => rfl

def emptyDiagram (P : Data M) (T : M) (hr : W.r (W.num 0) R) :
    Diagram W P T R [] where
  D := initialPrefix W P
  duplicate := fun h => (Nat.not_lt_zero 0 h).elim
  w := fun _ => W.num 0
  g := fun _ => W.num 0
  q := W.num 0
  legal := hr
  lengthQ := (emptySeq (W := W) P.X).1
  values := fun i h => (Nat.not_lt_zero i h).elim
  even := fun i h => (Nat.not_lt_zero i h).elim
  fixed := fun _ j _ h => (Nat.not_lt_zero j h).elim
  witness := fun i h => (Nat.not_lt_zero i h).elim

open D01_09c2 EvenRound

/-- The zero-edge tree and its extension by the single identity pad. -/
theorem paddedHistory (W : World M) (P : Data M) (hz : SetTheory.models W.r Core.ZFC)
    (n : ℕ) (hn : n ≤ 1) :
    PrefixAgreement.Rounds W
      (⟨fun _ => base W, id, fun _ _ => .pad (base W)⟩ : Iteration.FiniteTree n)
      (fun _ => id) := by
  refine ⟨⟨Function.surjective_id,fun _ _ => (initialPrefix W P).view 0 le_rfl,
    fun _ _ => hz,fun _ _ => (initialPrefix W P).domains 0 le_rfl,
    fun _ _ _ _ => rfl,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i a h; have e := h.choose_spec; cases e
  · intro i a h; have e := h.choose_spec; cases e
  · intro i a h; have e := h.choose_spec; cases e
  · intro i j _ a b h; have e := h.choose_spec; cases e
  · intro i a h; have e := h.choose_spec; cases e
  · intro i h
    constructor
    · rintro ⟨a,ha⟩; have e := ha.choose_spec; cases e
    · omega

def duplicateRoot (W : World M) (P : Data M) (hz : SetTheory.models W.r Core.ZFC) : ThroughOdd W P 0 where
  t := ⟨fun _ => base W, id, fun i _ => .pad (base W)⟩
  p := fun _ => id
  j := fun _ => id
  view := fun _ _ => (initialPrefix W P).view 0 (by decide)
  root := fun _ => rfl
  elem := fun _ _ _ _ _ => Iff.rfl
  classes := fun _ _ => (initialPrefix W P).classes 0 (by decide)
  domains := fun _ _ => (initialPrefix W P).domains 0 (by decide)
  nice := ⟨fun _ _ h => (by have eq := h.choose_spec; cases eq),
    fun _ _ _ _ _ h => (by have eq := h.choose_spec; cases eq)⟩
  marks := fun _ _ h => (by have eq := h.choose_spec; cases eq)
  pad := fun _ => rfl
  active := fun i hi h => by omega
  steps := fun _ _ h => (by have eq := h.choose_spec; cases eq)
  coherent := fun _ _ _ => rfl
  history := paddedHistory W P hz 1 le_rfl
  delta := fun _ _ => rfl
  duplicate := fun _ => rfl

variable {H : {B // Hierarchy W B}} {A L L₁ Γ : M}

theorem rootRealization (ha : assumptions W P A)
    (tree : construction W P H T L L₁ R Γ) :
    let z := W.num 0
    ∃ κ b, graphValue W.r Γ z (Internal.pack W (W.num 2) κ b) ∧
      realized W P H z z z L L₁ z κ b := by
  have F := zf ha
  have nilGraph (x) (hx : graphOn W.r x (W.num 0)) : x = W.num 0 := by
    refine setExt F fun i => iff_of_false (fun hi => ?_) (W.zero i)
    obtain ⟨j,hj,_⟩ := hx.2 i hi
    exact W.zero j hj
  obtain ⟨_,_,_,hz,_,build⟩ := tree
  obtain ⟨k,s,t,l,n,κ,b,r,_,ft,fs,first,gv,rq,_,init,_⟩ :=
    build _ _ hz (emptySeq (W := W) P.X).1
  have ek : k = W.num 0 := by
    refine setExt F fun i => iff_of_false (fun hi => ?_) (W.zero i)
    obtain ⟨_,_,⟨a,ha',_⟩,_⟩ := first i hi
    exact W.zero a ha'
  subst k
  obtain rfl := nilGraph _ fs.1
  obtain rfl := nilGraph _ ft.1
  obtain rfl := succEq F rq.1 (W.succ 0)
  obtain rfl := succEq F rq.2.1 (W.succ 1)
  obtain ⟨f,_,hf⟩ := requestWitness ha rq.2.2.1
  obtain rfl := nilGraph f hf.1.2.1.1
  let x : Fin 2 → M := ![P.S,L]
  exact ⟨κ,b,gv,hf.1,_,_,vectorCode W 2 x,W.succ 0,W.succ 1,
    ⟨hf.1.2.1.1,vectorGet F x 0,vectorGet F x 1,fun i hi => (W.zero i hi).elim⟩,init rfl⟩

theorem standardNat (ha : assumptions W P A) (i : ℕ) : W.r (W.num i) P.ω := by
  induction i with
  | zero => exact zeroNat ha
  | succ i ih => exact succNat ha ih (W.succ i)

/-- Extract the actual earlier round and the arity from the internal enumeration. -/
theorem previousRound (ha : assumptions W P A) (lt : listing W P T) {i : ℕ} (hi : 0 < i) :
    ∃ (m k : ℕ) (t v : M), m < i ∧ k+1 ≤ i ∧
      Omega.finiteSeq W.r P.ω (W.num (k+1)) t ∧
      graphValue W.r T (W.num i) t ∧ graphValue W.r T (W.num m) v ∧
      cut W.r t (W.num k) v := by
  obtain ⟨t,gt⟩ := (lt.1.1.1 _).mp (standardNat ha i)
  obtain ⟨l,_,ft,le,_,prev⟩ := lt.2.2.2 _ _ gt
  obtain ⟨j,v,a,sj,cv,ai,gv⟩ := prev (fun h => hi.ne (W.num_injective h).symm)
  obtain ⟨m,rfl⟩ := numIndex ai
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ, n ≤ i ∧ W.num n = l := by
    rcases le with rfl|e
    · exact ⟨i,le_rfl,rfl⟩
    obtain ⟨k,rfl⟩ := numIndex e
    exact ⟨k.val,k.isLt.le,rfl⟩
  cases n with
  | zero => exact (W.zero j ((sj j).mpr (.inr rfl))).elim
  | succ k =>
    obtain rfl := succPred (zf ha) sj
    exact ⟨m.val,k,t,v,m.isLt,hn,ft,gt,gv,cv⟩

/-- Code the initial segment in the root, with no standardness assumption on ω. -/
theorem inputWord (ha : assumptions W P A) (s : List (Letter W P)) (k : ℕ)
    (hk : k ≤ s.length) :
    ∃ z, Omega.finiteSeq W.r P.X (W.num k) z ∧
      ∀ j, j < k → ∀ h : j < s.length, graphValue W.r z (W.num j) s[j].val := by
  induction k with
  | zero => exact ⟨_,emptySeq _,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ k ih =>
    have h : k < s.length := hk
    obtain ⟨z,fz,values⟩ := ih h.le
    obtain ⟨w,aw,fw⟩ :=
      (((finiteSequences W.r (zf ha) _ (D01_09e1.omega ha) P.X).2 _ (standardNat ha k)).2 _ fz).2.2
        _ s[k].property _ (W.succ k) |>.exists
    refine ⟨w,fw,?_⟩
    intro j hj hj'
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|e
    · exact ⟨_,(aw _).mpr (.inr (W.pairs _ _)),W.pairs _ _⟩
    obtain ⟨p,hp,kp⟩ := values j e hj'
    exact ⟨p,(aw _).mpr (.inl hp),kp⟩

namespace Chart

variable {N : Type u} {U : World N} {p : N → M}

structure Preserves (W : World M) (U : World N) (p : N → M) : Prop where
  inj : Function.Injective p
  mem : ∀ x z, W.r z (p x) ↔ ∃ y, U.r y x ∧ p y = z

theorem ofView {E : Iteration.Stage.{u}} {p : E.X → M} {U : World E.X}
    (v : View (base W) E p) (eq : U.r = E.r) : Preserves W U p :=
  ⟨v.inj,fun x z => by rw [eq]; exact v.members x z⟩

variable (h : Preserves W U p) (F : modelsZF W.r)
include h

omit [Nonempty M] in
theorem send {a b} (r : U.r a b) : W.r (p a) (p b) :=
  (h.mem _ _).mpr ⟨_,r,rfl⟩

omit [Nonempty M] in
theorem two {a b c} (r : twoSet U.r a b c) : twoSet W.r (p a) (p b) (p c) := by
  intro z
  rw [h.mem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ((r _).mp hy).imp (congrArg p) (congrArg p)
  · rintro (rfl|rfl)
    · exact ⟨_,(r _).mpr (.inl rfl),rfl⟩
    · exact ⟨_,(r _).mpr (.inr rfl),rfl⟩

omit [Nonempty M] in
theorem ordered {a b c} (r : kuratowski U.r a b c) : kuratowski W.r (p a) (p b) (p c) := by
  obtain ⟨x,hx,y,hy,hz⟩ := r
  exact ⟨_,two h hx,_,two h hy,two h hz⟩

omit [Nonempty M] in
theorem value {q a b} (g : graphValue U.r q a b) : graphValue W.r (p q) (p a) (p b) :=
  ⟨_,send h g.choose_spec.1,ordered h g.choose_spec.2⟩

include F

theorem pair (a b) : p (U.pair a b) = W.pair (p a) (p b) :=
  (pairExists W.r F _ _).unique (ordered h (U.pairs a b)) (W.pairs _ _)

theorem numeral (n) : p (U.num n) = W.num n := by
  induction n with
  | zero =>
    exact setExt F fun z => iff_of_false (fun r => by
      obtain ⟨a,ha,_⟩ := (h.mem _ _).mp r
      exact U.zero a ha) (W.zero z)
  | succ n ih =>
    apply setExt F
    intro z
    rw [W.succ,← ih,h.mem,h.mem]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ((U.succ _ _).mp hx).imp (fun r => ⟨x,r,rfl⟩) (congrArg p)
    · rintro (⟨x,hx,rfl⟩|rfl)
      · exact ⟨_,(U.succ _ _).mpr (.inl hx),rfl⟩
      · exact ⟨_,(U.succ _ _).mpr (.inr rfl),rfl⟩

theorem packed (n : ℕ) (κ b) :
    p (Internal.pack U (U.num n) κ b) = Internal.pack W (W.num n) (p κ) (p b) := by
  unfold Internal.pack
  rw [pair h F,pair h F,numeral h F]

theorem pull {q n a b} (g : graphOn U.r q n) (v : graphValue W.r (p q) a b) :
    ∃ x y, graphValue U.r q x y ∧ p x = a ∧ p y = b := by
  obtain ⟨z,hz,kz⟩ := v
  obtain ⟨w,hw,rfl⟩ := (h.mem _ _).mp hz
  obtain ⟨x,_,y,ky⟩ := g.2 w hw
  exact ⟨x,y,⟨w,hw,ky⟩,(pairEquality W.r F _ _ _ _ _ _ (ordered h ky) kz).mp rfl⟩

theorem graph {q n} (g : graphOn U.r q n) : graphOn W.r (p q) (p n) := by
  refine ⟨⟨fun a => ?_,fun a ha => ?_⟩,fun z hz => ?_⟩
  · constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := (h.mem _ _).mp ha
      obtain ⟨y,hy⟩ := (g.1.1 _).mp hx
      exact ⟨_,value h hy⟩
    · rintro ⟨b,hb⟩
      obtain ⟨x,y,v,rfl,_⟩ := pull h F g hb
      exact send h ((g.1.1 _).mpr ⟨_,v⟩)
  · obtain ⟨x,hx,rfl⟩ := (h.mem _ _).mp ha
    obtain ⟨y,hy,uniq⟩ := g.1.2 _ hx
    refine ⟨_,value h hy,?_⟩
    intro b hb
    obtain ⟨u,v,hv,eq,rfl⟩ := pull h F g hb
    obtain rfl := h.inj eq
    exact congrArg p (uniq _ hv)
  · obtain ⟨w,hw,rfl⟩ := (h.mem _ _).mp hz
    obtain ⟨x,hx,y,ky⟩ := g.2 _ hw
    exact ⟨_,send h hx,_,ordered h ky⟩

theorem restrict {q n f} (c : cut U.r q (U.num n) f) :
    cut W.r (p q) (W.num n) (p f) := by
  refine ⟨numeral h F n ▸ graph h F c.1,fun z hz => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (h.mem _ _).mp hz
  exact send h (c.2 _ hx)

end Chart

/-- Data from old odd stages that the next request may need. The arity is
indexed by the listing so it can be read at any later visit to a child. -/
def History (L : M) (d : Diagram W P T R s) : Prop :=
  ∀ m, m < s.length → ∀ (k : ℕ) v, graphValue W.r T (W.num m) v →
    graphOn W.r v (W.num k) →
    let a := 2*m+1
    let J := d.D.j a
    ∃ V : World (d.D.t.M a).X, V.r = (d.D.t.M a).r ∧
    ∃ G : {B // Hierarchy V B}, Defined V G ∧
    ∃ g τ b η, d.D.p a g = d.g m ∧
      d.D.p a (Internal.pack V (V.num (k+2)) τ b) = d.w m ∧
      twoBelow V η (J L) ∧
      (∃ x, entries V (J P.S) (J L) (V.num k) (V.num (k+1)) g x ∧
        Internal.Realizes V G.val η (J P.δ) (V.num (k+2)) x τ b) ∧
      (∀ c, d.D.t.At a c → aboveOmega V τ c.B.support)

namespace Chart
variable {N : Type u} {U : World N} {p : N → M}

theorem pullPair (h : Preserves W U p) (F : modelsZF W.r)
    {q n i x w} (g : graphOn U.r q n)
    (v : graphValue W.r (p q) (p i) (W.pair x w)) :
    ∃ a b, graphValue U.r q i (U.pair a b) ∧ p a = x ∧ p b = w := by
  obtain ⟨j,z,vz,ej,ez⟩ := pull h F g v
  obtain rfl := h.inj ej
  obtain ⟨_,_,t,ht,ht'⟩ := W.pairs x w
  rw [← ez] at ht'
  obtain ⟨u,hu,rfl⟩ := (h.mem _ _).mp ((ht' t).mpr (.inr rfl))
  obtain ⟨a,_,rfl⟩ := (h.mem _ _).mp ((ht x).mpr (.inl rfl))
  obtain ⟨b,_,rfl⟩ := (h.mem _ _).mp ((ht w).mpr (.inr rfl))
  rw [← pair h F] at ez
  obtain rfl := h.inj ez
  exact ⟨a,b,vz,rfl,rfl⟩

/-- The fixation output of the even step applies to every old ambient
record, independently of the world used to encode the old graph. -/
theorem fixedValue (h : Preserves W U p) (F : modelsZF W.r)
    {q n i x w} (g : graphOn U.r q n)
    (v : graphValue W.r (p q) (W.num i) (W.pair x w))
    {B : Type u} (y : B → M) (j : N → B)
    (fix : ∀ k a b, graphValue U.r q k (U.pair a b) → y (j b) = p b) :
    ∃ b, p b = w ∧ y (j b) = w := by
  rw [← numeral h F i] at v
  obtain ⟨a,b,vb,_,eb⟩ := pullPair h F g v
  exact ⟨b,eb,(fix _ _ _ vb).trans eb⟩

variable (h : Preserves W U p) (F : modelsZF W.r)
include h F

theorem reflectPair {x y z} (k : kuratowski W.r x y (p z)) :
    ∃ a b, p a = x ∧ p b = y ∧ kuratowski U.r a b z := by
  have kp := k
  obtain ⟨_,_,t,ht,ht'⟩ := k
  obtain ⟨u,_,rfl⟩ := (h.mem _ _).mp ((ht' t).mpr (.inr rfl))
  obtain ⟨a,_,rfl⟩ := (h.mem _ _).mp ((ht x).mpr (.inl rfl))
  obtain ⟨b,_,rfl⟩ := (h.mem _ _).mp ((ht y).mpr (.inr rfl))
  have e := (pairExists W.r F _ _).unique kp (ordered h (U.pairs a b))
  exact ⟨a,b,rfl,rfl,(h.inj e).symm ▸ U.pairs a b⟩

theorem reflectValue {x y q} (v : graphValue W.r (p q) x y) :
    ∃ a b, p a = x ∧ p b = y ∧ graphValue U.r q a b := by
  obtain ⟨w,hw,kw⟩ := v
  obtain ⟨z,hz,rfl⟩ := (h.mem _ _).mp hw
  obtain ⟨a,b,ea,eb,kz⟩ := reflectPair h F kw
  exact ⟨a,b,ea,eb,z,hz,kz⟩

theorem reflectGraph {q n} (g : graphOn W.r (p q) (p n)) : graphOn U.r q n := by
  have total (i) (hi : U.r i n) : ∃ b, graphValue U.r q i b := by
    obtain ⟨y,v⟩ := (g.1.1 _).mp (send h hi)
    obtain ⟨a,b,ea,_,v'⟩ := reflectValue h F v
    obtain rfl := h.inj ea
    exact ⟨b,v'⟩
  refine ⟨⟨fun i => ⟨total i,?_⟩,fun i hi => ?_⟩,fun z hz => ?_⟩
  · rintro ⟨y,vy⟩
    obtain ⟨a,ha,ea⟩ := (h.mem _ _).mp ((g.1.1 _).mpr ⟨_,value h vy⟩)
    exact h.inj ea ▸ ha
  · obtain ⟨b,vb⟩ := total i hi
    exact ⟨b,vb,fun y vy => h.inj (vals g (value h vy) (value h vb))⟩
  · obtain ⟨x,hx,y,ky⟩ := g.2 _ (send h hz)
    obtain ⟨a,b,rfl,rfl,k⟩ := reflectPair h F ky
    obtain ⟨a',ha,ea⟩ := (h.mem _ _).mp hx
    exact ⟨a,h.inj ea ▸ ha,b,k⟩

end Chart

theorem internalLength (ha : assumptions W P A) (d : Diagram W P T R s)
    (U : World (d.D.t.M (2*s.length)).X) (eq : U.r = (d.D.t.M (2*s.length)).r) :
    graphOn U.r d.q (U.num s.length) := by
  have ch := Chart.ofView (d.D.view (2*s.length) le_rfl) eq
  apply Chart.reflectGraph ch (zf ha)
  rw [Chart.numeral ch (zf ha)]
  exact d.lengthQ

theorem numeralImage {N : Type u} [Nonempty N] (U : World N)
    (Z : SetTheory.models W.r Core.ZFC) (Z' : SetTheory.models U.r Core.ZFC)
    {j : M → N} (el : SetTheory.elementary W.r U.r j) (k : ℕ) :
    j (W.num k) = U.num k := by
  obtain ⟨φ,hφ⟩ := Uniform.numeral.{u} (α := Fin 1) k id 0
  let a : Fin 1 → M := fun _ => W.num k
  exact (hφ U Z' (j ∘ a)).mp ((el φ a).mp ((hφ W Z a).mpr rfl))

/-- Recover the predecessor's realization with the matching internal value
in the current even model. -/
theorem previousAnswer (ha : assumptions W P A) (d : Diagram W P T R s)
    (hist : History L d) {m k : ℕ} (hm : m < s.length)
    {v} (tv : graphValue W.r T (W.num m) v) (gv : graphOn W.r v (W.num k))
    (U : World (d.D.t.M (2*s.length)).X) (eq : U.r = (d.D.t.M (2*s.length)).r)
    :
    let i := 2*s.length
    let a := 2*m+1
    let J := d.D.j a
    ∃ V : World (d.D.t.M a).X, V.r = (d.D.t.M a).r ∧
    ∃ G : {B // Hierarchy V B}, Defined V G ∧
    ∃ g τ b η, d.D.p a g = d.g m ∧ twoBelow V η (J L) ∧
      (∃ x, entries V (J P.S) (J L) (V.num k) (V.num (k+1)) g x ∧
        Internal.Realizes V G.val η (J P.δ) (V.num (k+2)) x τ b) ∧
      (∃ x w, graphValue U.r d.q (U.num m) (U.pair x w) ∧
        d.D.p i w = d.D.p a (Internal.pack V (V.num (k+2)) τ b)) ∧
      (∀ c, d.D.t.At a c → aboveOmega V τ c.B.support) := by
  obtain ⟨V,ev,G,dg,g,τ,b,η,eg,eb,low,real,bd⟩ := hist m hm k v tv gv
  have ch := Chart.ofView (d.D.view (2*s.length) le_rfl) eq
  have val := d.values m hm
  rw [← Chart.numeral ch (zf ha) m] at val
  obtain ⟨x,w,hx,_,ew⟩ := Chart.pullPair ch (zf ha) (internalLength ha d U eq) val
  exact ⟨V,ev,G,dg,g,τ,b,η,eg,low,real,⟨x,w,hx,ew.trans eb.symm⟩,bd⟩

theorem inputProjection (ha : assumptions W P A) (d : Diagram W P T R s)
    (U : World (d.D.t.M (2*s.length)).X) (eq : U.r = (d.D.t.M (2*s.length)).r)
    (Z : SetTheory.models U.r Core.ZFC)
    (fx : ∀ x : Letter W P, d.D.p (2*s.length) (d.D.j (2*s.length) x.val) = x.val)
    (k : ℕ) (hk : k ≤ s.length) :
    let I := d.D.j (2*s.length)
    ∃ z, Omega.finiteSeq W.r P.X (W.num k) z ∧
      (∀ j, j < k → ∀ h : j < s.length, graphValue W.r z (W.num j) s[j].val) ∧
      ∀ j x, graphValue W.r z j x → ∃ w, graphValue U.r d.q (I j) (U.pair (I x) w) := by
  obtain ⟨z,fz,valsZ⟩ := inputWord ha s k hk
  refine ⟨z,fz,valsZ,?_⟩
  intro j x vx
  obtain ⟨a,rfl⟩ := numIndex ((fz.1.1.1 j).mpr ⟨_,vx⟩)
  have am := lt_of_lt_of_le a.isLt hk
  obtain rfl := vals fz.1 vx (valsZ _ a.isLt am)
  have ch := Chart.ofView (d.D.view (2*s.length) le_rfl) eq
  have val := d.values a.val am
  rw [← Chart.numeral ch (zf ha) a.val] at val
  obtain ⟨y,w,hy,ey,_⟩ := Chart.pullPair ch (zf ha) (internalLength ha d U eq) val
  have el : SetTheory.elementary W.r U.r (d.D.j (2*s.length)) := by
    rw [eq]
    exact d.D.elem _ le_rfl
  refine ⟨w,?_⟩
  rw [numeralImage U (zfc ha) Z el,← ch.inj (ey.trans (fx _).symm)]
  exact hy

/-- The new node extends the old ambient graph even though its internal
restriction is the image of the old node under the last embedding. -/
theorem appendValues (ha : assumptions W P A) (d : Diagram W P T R s)
    {N : Type u} (Z : World N) {y : N → M} (ch : Chart.Preserves W Z y)
    (x : Letter W P) (X q q' τ b : N) (k : ℕ)
    (fx : y X = x.val) (fq : y q = d.D.p (2*s.length) d.q)
    (c : cut Z.r q' (Z.num s.length) q) (len : graphOn Z.r q' (Z.num (s.length+1)))
    (v : graphValue Z.r q' (Z.num s.length) (Z.pair X (Internal.pack Z (Z.num (k+2)) τ b))) :
    let w := Function.update d.w s.length (Internal.pack W (W.num (k+2)) (y τ) (y b))
    graphOn W.r (y q') (W.num (s ++ [x]).length) ∧
    ∀ i (hi : i < (s ++ [x]).length),
      graphValue W.r (y q') (W.num i) (W.pair (s ++ [x])[i].val (w i)) := by
  have F := zf ha
  have gl := Chart.graph ch F len
  rw [Chart.numeral ch F] at gl
  refine ⟨by simpa using gl,?_⟩
  intro i hi
  simp only [List.length_append,List.length_singleton] at hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|lt
  · subst i
    have gv := Chart.value ch v
    rw [Chart.numeral ch F,Chart.pair ch F,fx,Chart.packed ch F] at gv
    simpa using gv
  · have sub := (Chart.restrict ch F c).2
    rw [fq] at sub
    obtain ⟨z,hz,kz⟩ := d.values i lt
    simp only [List.getElem_append_left lt,Function.update_of_ne lt.ne]
    exact ⟨z,sub _ hz,kz⟩

/-- The restriction graphs and rank fixation are for the very same
coordinate maps that measure increases of supports and jumps. -/
def FixesRank (W : World M) (P : Data M) (f : M → M) :=
  ∀ θ', Internal.Succ W P.θ θ' → ∀ x, inV W x θ' → f x = x

structure PrefixFacts {n : ℕ} (D : Prefix W P n) : Prop where
  rounds : PrefixAgreement.Rounds W D.t D.p
  codes : ∀ i, i ≤ 2*n → Restrictions (base W) (base W) id (D.p i ∘ D.j i)
  fixed : ∀ i, i ≤ 2*n → FixesRank W P (D.p i ∘ D.j i)

def Maintained (L : M) (start : Diagram W P T R []) (s : List (Letter W P))
    (d : Diagram W P T R s) :=
  History L d ∧ PrefixFacts d.D ∧ (s = [] → HEq d start)

theorem initial (ha : assumptions W P A) (hr : W.r (W.num 0) R) (T L : M) :
    Maintained L (emptyDiagram P T hr) [] (emptyDiagram P T hr) := by
  refine ⟨fun m hm => (Nat.not_lt_zero m hm).elim,
    ⟨paddedHistory W P (zfc ha) 0 (by decide),?_,fun _ _ _ _ _ _ => rfl⟩,fun _ => HEq.rfl⟩
  intro i hi a
  obtain ⟨g,hg,ev⟩ := ExtenderTruth.Codes.restriction (zf ha)
    (S := Eq) (fun x y => deq W.r x y) a (fun x _ => ⟨x,rfl,fun _ h => h.symm⟩)
  exact ⟨g,hg,fun x hx => (ev x x).mpr ⟨hx,rfl⟩⟩

theorem FixesRank.letter {f : M → M} (h : FixesRank W P f) (ha : assumptions W P A)
    (x : Letter W P) : f x.val = x.val := by
  have b : bounds W P := ha.2.2.2.2.2.2.2.2.2
  obtain ⟨l,lt,xl,_⟩ := b.2.2.2.2.2.2
  obtain ⟨θ',ot,st,_⟩ := D01_09c5.nextOrd (zf ha) b.2.2.1
  exact h θ' st _ (inVMono (zf ha) ot ((st l).mpr (.inl lt))
    (D01_09e1.down (zf ha) xl x.property))

theorem FixesRank.digit {f : M → M} (h : FixesRank W P f) (ha : assumptions W P A)
    (x : M) (hx : W.r x P.ω) : f x = x := by
  have b : bounds W P := ha.2.2.2.2.2.2.2.2.2
  obtain ⟨o,ho,oc⟩ := b.1.2
  have xo := (D01_09e1.omega ha).2 o ((UP.omegaReal _).mp ho).1 x hx
  have ot := b.2.2.1
  have ot' := D01_09c5.transOrd ot oc b.2.2.2.2.1
  obtain ⟨θ',ord,st,_⟩ := D01_09c5.nextOrd (zf ha) ot
  exact h θ' st _ (ordinalInV (zf ha) ord ((st x).mpr (.inl (D01_09c5.transOrd ot xo ot'))))

/-! A stage and its charts are kept together so that extending a finite
tree only requires ordinary equalities of the old stages and edges. -/
namespace Extension

open Iteration

variable {n i k l : ℕ}

structure Site (M : Type u) where
  model : Iteration.Stage.{u}
  p : model.X → M
  j : M → model.X

def Site.identity (s : Site M) := ∀ x, s.p (s.j x) = x

structure Arc (M : Type u) (i : ℕ) where
  k : ℕ
  src : Site M
  prev : Site M
  dst : Site M
  step : Step i k src.model prev.model dst.model

namespace Arc
variable (a : Arc M i)
abbrev Act := Active a.src.model a.prev.model a.dst.model
def uses (e : a.Act) := a.step.data = some e
def moves (x y : M) := ∃ z, a.prev.p z = x ∧ a.dst.p (a.step.map z) = y

omit [Nonempty M] in
theorem le : a.k ≤ i := by
  rcases a with ⟨k,s,p,t,e⟩
  change k ≤ i
  generalize s.model = S at e
  generalize p.model = B at e
  generalize t.model = T at e
  cases e with
  | pad => exact le_rfl
  | use h _ => exact h

omit [Nonempty M] in
theorem step_eq {a b : Arc M i} (e : a = b) : HEq a.step b.step := by cases e; rfl

end Arc

structure Line (M : Type u) (n : ℕ) where
  t : FiniteTree.{u} n
  p : ∀ i, (t.M i).X → M
  j : ∀ i, M → (t.M i).X

namespace Line
variable (D : Line M n)
def site (i : ℕ) : Site M := ⟨D.t.M i,D.p i,D.j i⟩
def arc (i) (h : i < n) : Arc M i :=
  ⟨D.t.parent i,D.site i,D.site (D.t.parent i),D.site (i+1),D.t.step i h⟩

/-- Equality of bundles retains the dependent maps as well as their types. -/
structure Keeps (E : Line M l) : Prop where
  length : n ≤ l
  sites : ∀ i, i ≤ n → D.site i = E.site i
  arcs : ∀ i h h', D.arc i h = E.arc i h'

omit [Nonempty M] in
theorem Keeps.trans {E : Line M l} {F : Line M k} (h : D.Keeps E) (g : E.Keeps F) :
    D.Keeps F :=
  ⟨h.length.trans g.length,fun i hi => (h.sites i hi).trans (g.sites i (hi.trans h.length)),
    fun i hi hj => (h.arcs i hi (hi.trans_le h.length)).trans (g.arcs _ _ hj)⟩

def ofPrefix (B : Prefix W P n) : Line M (2*n) := ⟨B.t,B.p,B.j⟩
def ofOdd (B : ThroughOdd W P n) : Line M (2*n+1) := ⟨B.t,B.p,B.j⟩

end Line

open Line

omit [Nonempty M] in
theorem Site.charts {a b : Site M} (h : a = b) : HEq a.p b.p := by cases h; rfl

omit [Nonempty M] in
theorem Site.embeddings {a b : Site M} (h : a = b) : HEq a.j b.j := by cases h; rfl

omit [Nonempty M] in
theorem Site.eq_of_heq {a b : Site M} (hm : a.model = b.model)
    (hp : HEq a.p b.p) (hj : HEq a.j b.j) : a = b := by
  cases a
  cases b
  cases hm
  cases hp
  cases hj
  rfl

omit [Nonempty M] in
theorem Arc.eq_of_heq {a b : Arc M i} (hk : a.k = b.k)
    (hs : a.src = b.src) (hp : a.prev = b.prev) (hd : a.dst = b.dst)
    (he : HEq a.step b.step) : a = b := by
  cases a
  cases b
  cases hk
  cases hs
  cases hp
  cases hd
  cases he
  rfl

omit [Nonempty M] in
/-- Reassemble componentwise prefix agreement, including the site at the
parent of each old edge. The parent lies in the old prefix by construction. -/
theorem Line.keepsOfComponents (D : Line M n) (E : Line M l) (le : n ≤ l)
    (stages : ∀ i, i ≤ n → D.t.M i = E.t.M i)
    (charts : ∀ i, i ≤ n → HEq (D.p i) (E.p i))
    (embeddings : ∀ i, i ≤ n → HEq (D.j i) (E.j i))
    (parents : ∀ i, i < n → D.t.parent i = E.t.parent i)
    (steps : ∀ i h h', HEq (D.t.step i h) (E.t.step i h')) :
    D.Keeps E := by
  have sites (i) (hi : i ≤ n) : D.site i = E.site i :=
    Site.eq_of_heq (stages i hi) (charts i hi) (embeddings i hi)
  refine ⟨le,sites,?_⟩
  intro i hi hi'
  refine Arc.eq_of_heq (parents i hi) (sites i hi.le) ?_ (sites (i+1) hi) (steps i hi hi')
  change D.site (D.t.parent i) = E.site (E.t.parent i)
  rw [← parents i hi]
  exact sites _ ((D.arc i hi).le.trans hi.le)

theorem agrees {d : Diagram W P T R s} {e : Diagram W P T R t}
    (h : (ofPrefix d.D).Keeps (ofPrefix e.D))
    (w : ∀ i, i < s.length → d.w i = e.w i)
    (g : ∀ i, i < s.length → d.g i = e.g i) : Agrees d e where
  stages i hi := congrArg Site.model (h.sites i hi)
  charts i hi := Site.charts (h.sites i hi)
  embeddings i hi := Site.embeddings (h.sites i hi)
  parents i hi := congrArg Arc.k (h.arcs i hi (hi.trans_le h.length))
  edges i hi hj := Arc.step_eq (h.arcs i hi hj)
  answers := w
  strings := g

def Site.sectionAt (P : Data M) (a : Site M) (k : ℕ) (z t g : M) :=
  ∃ V : World a.model.X, V.r = a.model.r ∧
  ∃ x y f, a.p x = z ∧ a.p y = t ∧ a.p f = g ∧
    sectionMem V (image P a.j) (V.num k) x y f

def Arc.recordAt (P : Data M) (a : Arc M i) (k : ℕ) (L g w : M) :=
  let J := a.src.j
  ∃ V : World a.src.model.X, V.r = a.src.model.r ∧
  ∃ G : {B // Hierarchy V B}, Defined V G ∧
  ∃ f τ b η, a.src.p f = g ∧
    a.src.p (Internal.pack V (V.num (k+2)) τ b) = w ∧
    twoBelow V η (J L) ∧
    (∃ x, entries V (J P.S) (J L) (V.num k) (V.num (k+1)) f x ∧
      Internal.Realizes V G.val η (J P.δ) (V.num (k+2)) x τ b) ∧
    (∀ c, a.uses c → aboveOmega V τ c.B.support)

theorem history_iff (d : Diagram W P T R s) :
    History L d ↔ ∀ m (hm : m < s.length) (k : ℕ) v, graphValue W.r T (W.num m) v →
      graphOn W.r v (W.num k) →
      ((ofPrefix d.D).arc (2*m+1) (by omega)).recordAt P k L (d.g m) (d.w m) := by
  constructor
  · intro h m hm k v tv gv
    obtain ⟨V,ev,G,dg,f,τ,b,η,ef,eb,lo,real,bd⟩ := h m hm k v tv gv
    exact ⟨V,ev,G,dg,f,τ,b,η,ef,eb,lo,real,fun c hc => bd c ⟨by omega,hc⟩⟩
  · intro h m hm k v tv gv
    obtain ⟨V,ev,G,dg,f,τ,b,η,ef,eb,lo,real,bd⟩ := h m hm k v tv gv
    exact ⟨V,ev,G,dg,f,τ,b,η,ef,eb,lo,real,fun c hc => bd c hc.choose_spec⟩

theorem maps_iff (D : Prefix W P n) (hi : i < 2*n) (x y : M) :
    maps W P D i x y ↔ ((ofPrefix D).arc i hi).moves x y :=
  ⟨fun ⟨_,z,h⟩ => ⟨z,h⟩,fun ⟨z,h⟩ => ⟨hi,z,h⟩⟩

/-- Data at the terminal even stage, stated independently of its index. -/
def Site.node (W : World M) (P : Data M) (a : Site M) (R : M)
    (s : List (Letter W P)) (w : ℕ → M) :=
  ∃ q, a.model.r q (a.j R) ∧ graphOn W.r (a.p q) (W.num s.length) ∧
    ∀ i (hi : i < s.length), graphValue W.r (a.p q) (W.num i) (W.pair s[i].val (w i))

theorem evenNode (ha : assumptions W P A) (d : Diagram W P T R s)
    (a : Site M) (view : View (base W) a.model a.p) (Z : World a.model.X) (eq : Z.r = a.model.r)
    (x : Letter W P) (q q' τ b : a.model.X) (k : ℕ)
    (fx : a.p (a.j x.val) = x.val) (fq : a.p q = d.D.p (2*s.length) d.q)
    (c : cut Z.r q' (Z.num s.length) q) (len : graphOn Z.r q' (Z.num (s.length+1)))
    (v : graphValue Z.r q' (Z.num s.length)
      (Z.pair (a.j x.val) (Internal.pack Z (Z.num (k+2)) τ b)))
    (r : Z.r q' (a.j R)) :
    a.node W P R (s ++ [x]) (Function.update d.w s.length
      (Internal.pack W (W.num (k+2)) (a.p τ) (a.p b))) := by
  rw [eq] at r
  exact ⟨q',r,appendValues ha d Z (Chart.ofView view eq) x _ q q' τ b k fx fq c len v⟩

omit [Nonempty M] in
/-- Recover the auxiliary history from the high realization supplied by
the even round, retaining the domain bound on its active extender. -/
theorem recordOfRealization {a : Arc M i} (V : World a.src.model.X)
    (eq : V.r = a.src.model.r) (F : modelsZF V.r)
    (G : {B // Hierarchy V B}) (dg : Defined V G)
    (x y f τ b η : a.src.model.X)
    (lo : twoBelow V η (a.src.j L))
    (r : realized V (image P a.src.j) G x y (V.num k) (a.src.j L) η f τ b)
    (bd : ∀ c, a.uses c → aboveOmega V τ c.B.support) :
    a.src.sectionAt P k (a.src.p x) (a.src.p y) (a.src.p f) ∧
    a.recordAt P k L (a.src.p f) (a.src.p (Internal.pack V (V.num (k+2)) τ b)) := by
  obtain ⟨sec,l,n,z,sl,sn,ent,rr⟩ := r
  obtain rfl := succEq F sl (V.succ k)
  obtain rfl := succEq F sn (V.succ (k+1))
  exact ⟨⟨V,eq,x,y,f,rfl,rfl,rfl,sec⟩,V,eq,G,dg,f,τ,b,η,rfl,rfl,lo,⟨z,ent,rr⟩,bd⟩

/-- The transitive class presentation takes transitive sets to transitive sets. -/
theorem chartTransitive {S : Iteration.Stage.{u}} {p : S.X → M}
    (v : View (base W) S p) {z : S.X} (tr : Core.transSet S.r z) :
    Core.transSet W.r (p z) := by
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := (v.members _ _).mp ha
  obtain ⟨j,hj,rfl⟩ := (v.members _ _).mp hb
  exact (v.members _ _).mpr ⟨j,tr i hi j hj,rfl⟩

section
variable {S : Iteration.Stage.{u}} {p : S.X → M} {V : World S.X}
    (view : View (base W) S p) (ev : V.r = S.r) (F : modelsZF W.r)
include view ev F

theorem chartOrdinal {x} (ord : PreExtender.IsOrdinal V.r x) :
    PreExtender.IsOrdinal W.r (p x) := by
  rw [ev] at ord
  have o := (ordinalRealize S.r (fun _ => x) ()).2.1.mp ord
  apply D01_09c5.asOrd.mpr
  refine ordOfTransitiveMembers F (chartTransitive view o.1) ?_
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (view.members _ _).mp hz
  exact chartTransitive view (ordMember o hy).1

/-- The internal rank calculation remains a rank calculation in the
ambient universe. Every member of its domain and graph is in the chart. -/
theorem chartLevel {x i} (hx : inV V x i) : inV W (p x) (p i) := by
  obtain ⟨oi,a,f,xa,g,tr,rk,b,vb,bi⟩ := hx
  have ch := Chart.ofView view ev
  refine ⟨chartOrdinal view ev F oi,p a,p f,Chart.send ch xa,Chart.graph ch F g,
    ?_,?_,p b,Chart.value ch vb,Chart.send ch bi⟩
  · intro y hy z hz
    obtain ⟨u,hu,rfl⟩ := (ch.mem _ _).mp hy
    obtain ⟨v,hv,rfl⟩ := (ch.mem _ _).mp hz
    exact Chart.send ch (tr _ hu _ hv)
  · intro y c vc
    obtain ⟨u,d,vd,rfl,rfl⟩ := Chart.pull ch F g vc
    obtain ⟨od,rd⟩ := rk u d vd
    refine ⟨chartOrdinal view ev F od,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := (ch.mem _ _).mp hz
      obtain ⟨j,w,hj,vw,tw⟩ := (rd t).mp ht
      exact ⟨p j,p w,Chart.send ch hj,Chart.value ch vw,tw.imp (Chart.send ch) (congrArg p)⟩
    · rintro ⟨j,w,hj,vw,tw⟩
      obtain ⟨k,m,vm,rfl,rfl⟩ := Chart.pull ch F g vw
      obtain ⟨j,hju,ej⟩ := (ch.mem _ _).mp hj
      obtain rfl := ch.inj ej
      rcases tw with tw|rfl
      · obtain ⟨t,ht,rfl⟩ := (ch.mem _ _).mp tw
        exact Chart.send ch ((rd _).mpr ⟨_,_,hju,vm,.inl ht⟩)
      · exact Chart.send ch ((rd _).mpr ⟨_,_,hju,vm,.inr rfl⟩)
end

/-- A standard finite graph is fixed when all its values are fixed. -/
theorem fixedWord (ha : assumptions W P A) {S : Iteration.Stage.{u}} {p : S.X → M}
    {j : M → S.X} (view : View (base W) S p) (elem : SetTheory.elementary W.r S.r j)
    (V : World S.X) (ev : V.r = S.r) (Z : SetTheory.models V.r Core.ZFC)
    {f X : M} (hf : Omega.finiteSeq W.r X (W.num k) f)
    (fx : ∀ x, W.r x X → p (j x) = x) : p (j f) = f := by
  have el : SetTheory.elementary W.r V.r (j) := by rw [ev]; exact elem
  have ch := Chart.ofView view ev
  have num (a) : p (j (W.num a)) = W.num a := by
    rw [numeralImage V (zfc ha) Z el,Chart.numeral ch (zf ha)]
  have g : graphOn V.r (j f) (j (W.num k)) := by
    obtain ⟨φ,rφ⟩ := Uniform.graph.{u} (0 : Fin 2) 1
    exact (rφ V Z _).mp ((el φ ![f,W.num k]).mp ((rφ W (zfc ha) _).mpr hf.1))
  have gg := Chart.graph ch (zf ha) g
  rw [num] at gg
  have sub : setIncl W.r f (p (j f)) := by
    apply graphSub (zf ha) hf.1
    intro b hj y vy
    obtain ⟨a,rfl⟩ := numIndex hj
    have gv : graphValue V.r (j f) (j (W.num a.val)) (j y) := by
      obtain ⟨φ,rφ⟩ := Uniform.gv.{u} (0 : Fin 3) 1 2
      exact (rφ V Z _).mp ((el φ ![f,W.num a.val,y]).mp ((rφ W (zfc ha) _).mpr vy))
    have v := Chart.value ch gv
    have fy : p (j y) = y := fx y (hf.2 _ _ vy)
    rwa [num,fy] at v
  refine setExt (zf ha) fun z => ⟨?_,sub z⟩
  apply graphSub (zf ha) gg _ z
  intro b hj y vy
  obtain ⟨w,vw⟩ := (hf.1.1.1 b).mp hj
  exact vals gg (gvSub sub vw) vy ▸ vw

namespace Syntax
variable {S : Iteration.Stage.{u}} {p : S.X → M} {V : World S.X}
    (view : View (base W) S p) (ev : V.r = S.r) (F : modelsZF W.r)
    (G : modelsZF V.r)
include view ev

theorem succ {i j} (s : Internal.Succ V i j) : Internal.Succ W (p i) (p j) := by
  have h := Chart.ofView view ev
  intro z
  rw [h.mem,h.mem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ((s y).mp hy).imp (fun r => ⟨_,r,rfl⟩) (congrArg p)
  · rintro (⟨y,hy,rfl⟩|rfl)
    · exact ⟨_,(s _).mpr (.inl hy),rfl⟩
    · exact ⟨_,(s _).mpr (.inr rfl),rfl⟩

include F G in
theorem omegaImage {o} (ho : Omega.leastInductive V.r o) :
    Omega.leastInductive W.r (p o) := by
  have h := Chart.ofView view ev
  constructor
  · obtain ⟨⟨z,hz,vz⟩,step⟩ := ho.1
    constructor
    · refine ⟨p z,Chart.send h hz,fun y hy => ?_⟩
      obtain ⟨x,hx,_⟩ := (h.mem _ _).mp hy
      exact vz x hx
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (h.mem _ _).mp hy
      obtain ⟨j,hj,s⟩ := step _ hx
      exact ⟨p j,Chart.send h hj,succ view ev s⟩
  · intro a ha
    refine setInduction F (P := fun x => W.r x (p o) → W.r x a)
      ((dparam () (p o)).imp (dparam () a)) ?_
    intro y ih hy
    obtain ⟨x,hx,rfl⟩ := (h.mem _ _).mp hy
    rcases ((omegaOrder V.r G o ho).2 x hx).2.2.1 with empty|⟨i,hi,si⟩
    · obtain ⟨z,hz,vz⟩ := ha.1
      have e : p x = z := by
        apply setExt F
        intro b
        refine iff_of_false (fun hb => ?_) (vz b)
        obtain ⟨t,ht,_⟩ := (h.mem _ _).mp hb
        exact empty t ht
      exact e.symm ▸ hz
    · have s := succ view ev si
      obtain ⟨j,hj,sj⟩ := ha.2 _ (ih (p i) ((s _).mpr (.inr rfl)) (Chart.send h hi))
      exact (succEq F s sj).symm ▸ hj

include F G in
theorem nat {i} (hi : Internal.NatCode V i) : Internal.NatCode W (p i) := by
  obtain ⟨o,ho,io⟩ := natFacts G hi
  exact ⟨_,(UP.omegaReal _).mpr (omegaImage view ev F G ho),Chart.send (Chart.ofView view ev) io⟩

include F G in
theorem domain {κ} (d : Domain V κ) : Domain W (p κ) := by
  have h := Chart.ofView view ev
  obtain ⟨ord,⟨o,ho,ok⟩,lim⟩ := d
  refine ⟨chartOrdinal view ev F ord,⟨p o,(UP.omegaReal _).mpr
    (omegaImage view ev F G ((UP.omegaReal _).mp ho)),Chart.send h ok⟩,?_⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := (h.mem _ _).mp ha
  obtain ⟨b,bx,bk⟩ := lim _ hx
  exact ⟨_,Chart.send h bx,Chart.send h bk⟩

include F

/-- Transport a derivation table as a set. Any triple read from it in the
ambient universe comes from a triple of the source, by transitivity. -/
theorem derive {r : (S.X → S.X → S.X → Prop) → S.X → S.X → S.X → Prop}
    {r' : (M → M → M → Prop) → M → M → M → Prop}
    (lift : ∀ (J : S.X → S.X → S.X → Prop) (K : M → M → M → Prop),
      (∀ x y z, J x y z → K (p x) (p y) (p z)) →
      ∀ x y z, r J x y z → r' K (p x) (p y) (p z))
    {a b c} (d : Internal.derive V r a b c) :
    Internal.derive W r' (p a) (p b) (p c) := by
  obtain ⟨g,hg,step⟩ := d
  have h := Chart.ofView view ev
  let J x y z := V.r (V.pair x (V.pair y z)) g
  let K x y z := W.r (W.pair x (W.pair y z)) (p g)
  have up (x y z) (m : J x y z) : K (p x) (p y) (p z) := by
    unfold K
    rw [← Chart.pair h F,← Chart.pair h F]
    exact Chart.send h m
  refine ⟨p g,up _ _ _ hg,?_⟩
  intro x y z m
  obtain ⟨t,ht,et⟩ := (h.mem _ _).mp m
  have kt : kuratowski W.r x (W.pair y z) (p t) := et.symm ▸ W.pairs _ _
  obtain ⟨x',u,rfl,eu,_⟩ := Chart.reflectPair h F kt
  have ku : kuratowski W.r y z (p u) := eu.symm ▸ W.pairs _ _
  obtain ⟨y',z',rfl,rfl,_⟩ := Chart.reflectPair h F ku
  rw [← Chart.pair h F,← Chart.pair h F] at et
  obtain rfl := h.inj et
  exact lift J K up _ _ _ (step _ _ _ ht)

theorem vec {i t} (v : Internal.Vec V i t) : Internal.Vec W (p i) (p t) := by
  have h := Chart.ofView view ev
  unfold Internal.Vec
  rw [← Chart.numeral h F 0]
  refine derive view ev F (r := fun J i s _ => (i = V.num 0 ∧ s = V.num 0) ∨
    ∃ j a b, Internal.Succ V j i ∧ s = V.pair a b ∧ J j b (V.num 0)) ?_ v
  intro J K up i s z step
  rcases step with ⟨rfl,rfl⟩|⟨j,a,b,sj,rfl,hb⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨_,_,_,succ view ev sj,Chart.pair h F a b,up _ _ _ hb⟩

theorem get {t i x} (v : Internal.Get V t i x) : Internal.Get W (p t) (p i) (p x) := by
  have h := Chart.ofView view ev
  unfold Internal.Get at *
  refine derive view ev F ?_ v
  intro J K up s k y step
  obtain ⟨a,b,rfl,hk⟩ := step
  refine ⟨p a,p b,Chart.pair h F _ _,?_⟩
  rcases hk with ⟨rfl,rfl⟩|⟨j,sj,hj⟩
  · exact .inl ⟨Chart.numeral h F _,rfl⟩
  · exact .inr ⟨_,succ view ev sj,up _ _ _ hj⟩

include G in
theorem inj {i j t} (u : Internal.Inj V i j t) :
    Internal.Inj W (p i) (p j) (p t) := by
  have h := Chart.ofView view ev
  obtain ⟨ni,nj,v,total,uniq⟩ := u
  refine ⟨nat view ev F G ni,nat view ev F G nj,vec view ev F v,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := (h.mem _ _).mp hx
    obtain ⟨b,gb,hb⟩ := total a ha
    exact ⟨p b,get view ev F gb,Chart.send h hb⟩
  · intro x y z hx hy gx gy
    obtain ⟨a,ha,rfl⟩ := (h.mem _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (h.mem _ _).mp hy
    obtain ⟨c,gc,_⟩ := total a ha
    obtain ⟨d,gd,_⟩ := total b hb
    have eq := h.inj ((getUnique F (get view ev F gc) gx).trans
      (getUnique F gy (get view ev F gd)))
    subst d
    exact congrArg p (uniq _ _ _ ha hb gc gd)

theorem free {i κ v w} (u : Internal.free V i κ none none v w) :
    Internal.free W (p i) (p κ) none none (p v) (p w) := by
  have h := Chart.ofView view ev
  rcases u with ⟨j,hj,rfl,k,ek,rfl⟩|⟨rfl,rfl⟩|⟨rfl,ew⟩|⟨y,hy,rfl,rfl⟩
  · exact .inl ⟨p j,Chart.send h hj,by rw [Chart.pair h F,Chart.numeral h F],
      p k,congrArg p (show k = j from ek),by rw [Chart.pair h F,Chart.numeral h F]⟩
  · exact .inr (.inl ⟨by simp only [Chart.pair h F,Chart.numeral h F],rfl⟩)
  · exact .inr (.inr (.inl ⟨by simp only [Chart.pair h F,Chart.numeral h F],
      congrArg p (show w = _ from ew)⟩))
  · exact .inr (.inr (.inr ⟨p y,chartLevel view ev F hy,
      by simp only [Chart.pair h F,Chart.numeral h F],rfl⟩))

theorem term {i κ s v w}
    (u : Internal.term V false (Internal.free V i κ none none) s v w) :
    Internal.term W false (Internal.free W (p i) (p κ) none none) (p s) (p v) (p w) := by
  have h := Chart.ofView view ev
  unfold Internal.term at *
  refine derive view ev F ?_ u
  intro J K up s v w a
  rcases a with ⟨rfl,b⟩|⟨x,y,rfl,b⟩
  · exact .inl ⟨Chart.numeral h F _,free view ev F b⟩
  refine .inr ⟨p x,p y,Chart.pair h F _ _,?_⟩
  rcases b with ⟨rfl,rfl⟩|⟨j,k,rfl,hk,rfl⟩
  · exact .inl ⟨Chart.numeral h F _,Chart.numeral h F 0⟩
  · exact .inr ⟨p j,p k,by simp only [Chart.pair h F,Chart.numeral h F],up _ _ _ hk,
      by simp [Chart.pair h F,Chart.numeral h F]⟩

theorem args {i κ s n t u}
    (a : Internal.args V (Internal.term V false (Internal.free V i κ none none) s) n t u) :
    Internal.args W (Internal.term W false (Internal.free W (p i) (p κ) none none) (p s))
      (p n) (p t) (p u) := by
  refine ⟨vec view ev F a.1,vec view ev F a.2.1,?_⟩
  intro j hj
  obtain ⟨k,hk,rfl⟩ := ((Chart.ofView view ev).mem _ _).mp hj
  obtain ⟨v,w,gv,gw,r⟩ := a.2.2 k hk
  exact ⟨p v,p w,get view ev F gv,get view ev F gw,term view ev F r⟩

include G

theorem atom {i κ s c b}
    (a : Internal.atom V (Internal.term V false (Internal.free V i κ none none) s) c b) :
    Internal.atom W (Internal.term W false (Internal.free W (p i) (p κ) none none) (p s))
      (p c) (p b) := by
  have h := Chart.ofView view ev
  rcases a with ⟨rfl,rfl⟩|⟨t,v,w,y,z,ht,rfl,r,sw,rfl⟩|
    ⟨n,m,f,v,w,x,y,z,u,hf,rfl,r,sw,ax,rfl⟩|⟨n,v,w,x,y,z,u,hn,rfl,r,sw,ax,rfl⟩
  · exact .inl ⟨Chart.numeral h F _,Chart.numeral h F _⟩
  · refine .inr (.inl ⟨p t,p v,p w,p y,p z,?_,?_,term view ev F r,term view ev F sw,?_⟩)
    · rcases ht with rfl|rfl|rfl <;> simp [Chart.numeral h F]
    all_goals simp only [Chart.pair h F]
  · refine .inr (.inr (.inl ⟨p n,p m,p f,p v,p w,p x,p y,p z,p u,inj view ev F G hf,
      ?_,term view ev F r,term view ev F sw,args view ev F ax,?_⟩))
    all_goals simp only [Chart.pair h F,Chart.numeral h F]
  · refine .inr (.inr (.inr ⟨p n,p v,p w,p x,p y,p z,p u,nat view ev F G hn,
      ?_,term view ev F r,term view ev F sw,args view ev F ax,?_⟩))
    all_goals simp only [Chart.pair h F,Chart.numeral h F]

theorem legal {i κ c} (a : Internal.legal V i κ c) :
    Internal.legal W (p i) (p κ) (p c) := by
  have h := Chart.ofView view ev
  unfold Internal.legal Internal.rename at *
  rw [← Chart.numeral h F 0]
  refine derive view ev F ?_ a
  intro J K up s f g step
  rcases step with at'|⟨x,y,z,w,rfl,rfl,rx,ry⟩|⟨x,y,rfl,rfl,rx⟩
  · exact .inl (atom view ev F G at')
  · refine .inr (.inl ⟨p x,p y,p z,p w,?_,?_,up _ _ _ rx,up _ _ _ ry⟩)
    all_goals simp only [Chart.pair h F,Chart.numeral h F]
  · refine .inr (.inr ⟨p x,p y,?_,?_,?_⟩)
    · simp only [Chart.pair h F,Chart.numeral h F]
    · simp only [Chart.pair h F,Chart.numeral h F]
    · rw [← Chart.pair h F]
      exact up _ _ _ rx

/-- Legality of the record is upward absolute, including for internally
finite syntax which need not be externally well founded. -/
theorem record {k : ℕ} {κ b} (r : Internal.Record V (V.num k) κ b) :
    Internal.Record W (W.num k) (p κ) (p b) := by
  have h := Chart.ofView view ev
  refine ⟨numNat F k,domain view ev F G r.2.1,?_⟩
  intro z hz
  obtain ⟨c,hc,rfl⟩ := (h.mem _ _).mp hz
  rw [← Chart.numeral h F k]
  exact legal view ev F G (r.2.2 c hc)

end Syntax

/-- The predecessor condition is vacuous for the pad. The map in
a positive round is the actual odd edge in the given coordinates. -/
def Predecessor (d : Diagram W P T R s) (a : Arc M (2*s.length)) (k : ℕ) (t g : M) :=
  0 < s.length → ∃ m h v u, m < s.length ∧ k = h+1 ∧ graphValue W.r T (W.num m) v ∧
    cut W.r t (W.num h) v ∧ a.k = 2*m+1 ∧ a.moves (d.g m) u ∧ cut W.r g (W.num h) u

/-- Insert the last graph and transport all earlier witnesses. Keep the
chosen tree, answers, and strings explicit for the comparison of siblings. -/
theorem attach (ha : assumptions W P A) (lt : listing W P T)
    (d : Diagram W P T R s) (hist : History L d) (x : Letter W P)
    (B : Prefix W P n) (size : n = (s ++ [x]).length)
    (dup : ∀ x, B.p 1 (B.j 1 x) = x)
    (old : (ofPrefix d.D).Keeps (ofPrefix B))
    (k : ℕ) (t z g w : M) (hk : k ≤ s.length)
    (gt : graphValue W.r T (W.num s.length) t)
    (ft : Omega.finiteSeq W.r P.ω (W.num k) t)
    (fz : Omega.finiteSeq W.r P.X (W.num k) z)
    (zv : ∀ j, j < k → ∀ hj : j < s.length, graphValue W.r z (W.num j) s[j].val)
    (ad : ∃ κ b, w = Internal.pack W (W.num (k+2)) κ b ∧ admissible W P (W.num (k+2)) κ b)
    (sec : ((ofPrefix B).site (2*s.length+1)).sectionAt P k z t g)
    (prev : Predecessor d ((ofPrefix B).arc (2*s.length) (by simp at size; omega)) k t g)
    (even : B.t.parent (2*s.length+1) = if s.length = 0 then 1 else 2*s.length)
    (fix : ∀ i, i < s.length →
      ((ofPrefix B).arc (2*s.length+1) (by simp at size; omega)).moves (d.w i) (d.w i))
    (stored : ((ofPrefix B).arc (2*s.length+1) (by simp at size; omega)).recordAt P k L g w)
    (node : ((ofPrefix B).site (2*n)).node W P R (s ++ [x]) (Function.update d.w s.length w)) :
    ∃ e : Diagram W P T R (s ++ [x]), HEq e.D B ∧ e.w = Function.update d.w s.length w ∧
      e.g = Function.update d.g s.length g ∧ History L e ∧ Agrees d e := by
  subst n
  let E := ofPrefix B
  let ws := Function.update d.w s.length w
  let gs := Function.update d.g s.length g
  have endLen : (s ++ [x]).length = s.length+1 := by simp
  have pw (i) (hi : i < s.length) : ws i = d.w i := Function.update_of_ne hi.ne _ _
  have pg (i) (hi : i < s.length) : gs i = d.g i := Function.update_of_ne hi.ne _ _
  have nw : ws s.length = w := Function.update_self _ _ _
  have ng : gs s.length = g := Function.update_self _ _ _
  have par (i) (hi : i < 2*s.length) : d.D.t.parent i = B.t.parent i :=
    congrArg Arc.k (old.arcs i hi (hi.trans_le old.length))
  have mapOld (i) (hi : i < 2*s.length) (a b) : maps W P d.D i a b → maps W P B i a b := by
    rw [maps_iff d.D hi,maps_iff B (hi.trans_le old.length)]
    exact (old.arcs i hi (hi.trans_le old.length)) ▸ (fun e => e)
  obtain ⟨q,r,qlen,qval⟩ := node
  let e : Diagram W P T R (s ++ [x]) := {
    D := B
    duplicate := fun _ => dup
    w := ws
    g := gs
    q := q
    legal := r
    lengthQ := qlen
    values := qval
    even := by
      intro i hi
      rcases (show i ≤ s.length by omega).eq_or_lt with eq|lt'
      · subst i
        exact even
      · exact (par _ (by omega)).symm.trans (d.even i lt')
    fixed := by
      intro i j ij hj
      rw [pw i (by omega)]
      rcases (show j ≤ s.length by omega).eq_or_lt with eq|lj
      · subst j
        exact (maps_iff B (by omega) _ _).mpr (fix i ij)
      · exact mapOld _ (by omega) _ _ (d.fixed i j ij lj)
    witness := by
      intro i hi
      rcases (show i ≤ s.length by omega).eq_or_lt with eq|li
      · subst i
        rw [nw,ng]
        refine ⟨k,t,z,hk,gt,ft,fz,?_,ad,sec,?_⟩
        · intro j hj hj'
          rw [List.getElem_append_left (by omega : j < s.length)]
          exact zv j hj (by omega)
        · intro pos
          obtain ⟨m,h,v,u,hm,ek,gv,cv,odd,move,cutg⟩ := prev pos
          have move' : maps W P B (2*s.length) (gs m) u := by
            rw [pg m hm]
            exact (maps_iff B (by omega) _ _).mpr move
          exact ⟨m,h,v,u,hm,ek,gv,cv,odd,move',cutg⟩
      · rw [pw i li,pg i li]
        obtain ⟨k',t',z',ki,gt',ft',fz',zv',ad',sec',prev⟩ := d.witness i li
        refine ⟨k',t',z',ki,gt',ft',fz',?_,ad',?_,?_⟩
        · intro j hj hj'
          rw [List.getElem_append_left (by omega : j < s.length)]
          exact zv' j hj (by omega)
        · change (E.site (2*i+1)).sectionAt P k' z' t' (d.g i)
          rw [← old.sites _ (by omega)]
          exact sec'
        · intro pos
          obtain ⟨j,b,c,u',ji,eq',gc,cc,pj,mj,cg⟩ := prev pos
          refine ⟨j,b,c,u',ji,eq',gc,cc,(par _ (by omega)).symm.trans pj,?_,cg⟩
          rw [pg j (by omega)]
          exact mapOld _ (by omega) _ _ mj }
  refine ⟨e,HEq.rfl,rfl,rfl,(history_iff e).mpr ?_,agrees old (fun i hi => (pw i hi).symm)
    (fun i hi => (pg i hi).symm)⟩
  intro i hi k' t' gt' gl
  change (E.arc (2*i+1) (by omega)).recordAt P k' L (gs i) (ws i)
  rcases (show i ≤ s.length by omega).eq_or_lt with eq|li
  · subst i
    obtain rfl := vals lt.1 gt' gt
    obtain rfl := W.num_injective (graphDomain (zf ha) gl ft.1)
    rw [ng,nw]
    exact stored
  · rw [pg i li,pw i li,← old.arcs _ (by omega)]
    exact (history_iff d).mp hist i li k' t' gt' gl

theorem siblings {d : Diagram W P T R s} {e : Diagram W P T R t}
    (len : s.length = t.length) (eq : HEq d.D e.D) (hw : d.w = e.w) (hg : d.g = e.g) :
    Agrees d e := by
  have same {n m} {B : Prefix W P n} {C : Prefix W P m} (h : n = m) (he : HEq B C) :
      (ofPrefix B).Keeps (ofPrefix C) := by
    cases h
    cases he
    exact ⟨le_rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  exact agrees (same len eq) (fun i _ => congrFun hw i) (fun i _ => congrFun hg i)

/-- The family may choose different witnesses for graph membership.
The data that determine a round have already been fixed. -/
theorem combine (start : Diagram W P T R []) (d : Diagram W P T R s)
    (C : Prefix W P (s.length+1)) (facts : PrefixFacts C) (w g : ℕ → M)
    (next : ∀ x, ∃ e : Diagram W P T R (s ++ [x]), HEq e.D C ∧
      e.w = w ∧ e.g = g ∧ History L e ∧ Agrees d e) :
    Successors (Maintained L start) d := by
  choose f hf using next
  have transfer {m n : ℕ} {B : Prefix W P m} {D : Prefix W P n}
      (h : m = n) (e : HEq B D) (p : PrefixFacts D) : PrefixFacts B := by
    cases h
    cases e
    exact p
  refine ⟨f,fun x => ?_,fun x y => ?_⟩
  · obtain ⟨e,_,_,hh,ag⟩ := hf x
    exact ⟨⟨hh,transfer (by simp) e facts,by simp⟩,ag⟩
  · obtain ⟨e,a,b,_⟩ := hf x
    obtain ⟨e',a',b',_⟩ := hf y
    exact siblings (by simp) (e.trans e'.symm) (a.trans a'.symm) (b.trans b'.symm)

section
variable (B : ThroughOdd W P n) {Y : Iteration.Stage.{u}}
    (e : Active (B.t.M (2*n+1)) (B.t.M (2*n)) Y) (p : Y.X → M)

def target : Site M := ⟨Y,p,e.map ∘ B.j (2*n)⟩

/-- At the first active edge the two parent sites agree, but the
chronological parent index is 1, avoiding a jump over the pad. -/
def returnArc : Arc M (2*n+1) :=
  ⟨if n = 0 then 1 else 2*n,(ofOdd B).site (2*n+1),(ofOdd B).site (2*n),
    target B e p,.use (by split <;> omega) e⟩

variable {B e p} {C : Prefix W P (n+1)}

theorem keepsOdd (ext : Extended B e p C) : (ofOdd B).Keeps (ofPrefix C) :=
  keepsOfComponents _ _ (by omega) (fun i hi => (ext.stages i hi).symm)
    (fun i hi => (ext.charts i hi).symm) (fun i hi => (ext.maps i hi).symm)
    (fun i hi => (ext.parents i hi).symm) (fun i hi _ => (ext.edges i hi).symm)

theorem targetEq (ext : Extended B e p C) :
    (ofPrefix C).site (2*n+2) = target B e p :=
  Site.eq_of_heq ext.target ext.chart ext.image

private theorem stepEq {a b : ℕ} {S S' E E' T T' : Iteration.Stage.{u}}
    {w : Step i a S E T} {c : Active S E T} {d : Active S' E' T'}
    (h : b ≤ i) (ab : a = b) (hs : S = S') (he : E = E') (ht : T = T')
    (data : w.data = some c) (eq : HEq c d) : HEq w (Step.use h d) := by
  subst b S' E' T'
  cases eq
  cases w with
  | pad => cases data
  | use _ f =>
    cases Option.some.inj data
    rfl

theorem returnEq (ext : Extended B e p C)
    (root : n = 0 → (ofOdd B).site 1 = (ofOdd B).site (2*n)) :
    (ofPrefix C).arc (2*n+1) (by omega) = returnArc B e p := by
  have keep := keepsOdd ext
  have src := (keep.sites (2*n+1) le_rfl).symm
  have prv : (ofPrefix C).site (C.t.parent (2*n+1)) = (ofOdd B).site (2*n) := by
    rw [ext.parent]
    split
    · exact ((keep.sites 1 (by omega)).symm).trans (root (by assumption))
    · exact (keep.sites (2*n) (by omega)).symm
  have dst := targetEq ext
  refine Arc.eq_of_heq ext.parent src prv dst ?_
  obtain ⟨c,⟨hi,hc⟩,he,_⟩ := ext.edge
  exact stepEq (d := e) (w := C.t.step _ hi) (by split <;> omega) ext.parent
    (congrArg Site.model src) (congrArg Site.model prv) (congrArg Site.model dst) hc he

end

/-- The standard predecessor index is obtained from the internal listing.
The high realization and domain gap are read from that very old diagram. -/
theorem prepareOdd (ha : assumptions W P A) (lt : listing W P T)
    (d : Diagram W P T R s) (hist : History L d) (facts : PrefixFacts d.D)
    (pos : 0 < s.length) :
    ∃ (m k : ℕ) (z t v : M), TwoLinesOddExtension.Prepared d L m k z t v := by
  have fx := (facts.fixed (2*s.length) le_rfl).letter ha
  obtain ⟨m,k,t,v,hm,hk,ft,gt,gv,c⟩ := previousRound ha lt pos
  have Z := facts.rounds.1.zfc (2*s.length) le_rfl
  obtain ⟨U,eq⟩ := D01_09c3.worldOf (r := (d.D.t.M (2*s.length)).r)
    (fun σ hσ => Z σ (.inr hσ))
  have zu : SetTheory.models U.r Core.ZFC := by rw [eq]; exact Z
  obtain ⟨z,fz,vs,proj⟩ := inputProjection ha d U eq zu fx (k+1) hk
  exact ⟨m,k,z,t,v,hm,hk,fz,vs,ft,gt,gv,c,U,eq,by rw [eq]; exact d.legal,
    internalLength ha d U eq,proj,previousAnswer ha d hist hm gv c.1 U eq⟩

/-- Compute the root record of the chosen response. Syntax travels
through the transitive view. Inaccessibility is supplied for this exact
domain by the joint choice, or by identity in the first round. -/
theorem ambientRecord {S : Iteration.Stage.{u}} {p : S.X → M} {j : M → S.X}
    {V : World S.X} {G : {C // Hierarchy V C}} {K τ c g x y η : S.X}
    (ha : assumptions W P A) (view : View (base W) S p) (ev : V.r = S.r)
    (F : modelsZF V.r) (delta : p (j P.δ) = P.δ)
    (low : W.r P.θ (p K)) (gap : aboveOmega V K τ) (td : V.r τ (j P.δ))
    (inacc : Inacc W (p τ)) (ela : Internal.Elastic V (V.num (k+2)) c)
    (high : realized V (image P j) G x y (V.num k) (j L) η g τ c) :
    admissible W P (W.num (k+2)) (p τ) (p c) := by
  have ch := Chart.ofView view ev
  have rv : Internal.Record V (V.num (k+2)) τ c := by
    obtain ⟨_,l,n,z,sl,sn,_,rr⟩ := high
    obtain rfl := succEq F sl (V.succ k)
    obtain rfl := succEq F sn (V.succ (k+1))
    exact ⟨ela.1,rr.1,fun i hi => ((Set.ext_iff.mp rr.2.2.2.2 i).mp hi).1⟩
  refine ⟨Syntax.record view ev (zf ha) F rv,inacc,?_,?_⟩
  · obtain ⟨a,ha',ea⟩ := (ch.mem _ _).mp low
    obtain ⟨l,dl,kl,lt⟩ := gap
    rw [← ea]
    exact Chart.send ch (D01_09c5.transOrd rv.2.1.1 (D01_09c5.transOrd dl.1 ha' kl) lt)
  · rw [← delta]
    exact Chart.send ch td

set_option maxHeartbeats 900000 in
/-- The same return construction works at the pad and at positive times.
The prefix from the handoff already contains the inequalities in the
root relation. Preserve it unchanged while appending each legal node. -/
theorem finishRound (ha : assumptions W P A) (lt : listing W P T)
    (start : Diagram W P T R []) (d : Diagram W P T R s) (hist : History L d)
    (k : ℕ) (z t : M) (hk : k ≤ s.length)
    (gt : graphValue W.r T (W.num s.length) t)
    (ft : Omega.finiteSeq W.r P.ω (W.num k) t)
    (fz : Omega.finiteSeq W.r P.X (W.num k) z)
    (zv : ∀ j, j < k → ∀ hj : j < s.length, graphValue W.r z (W.num j) s[j].val)
    (B : ThroughOdd W P s.length)
    (old : (ofPrefix d.D).Keeps (ofOdd B))
    (root : s.length = 0 → (ofOdd B).site 1 = (ofOdd B).site (2*s.length))
    (U : World (B.t.M (2*s.length)).X) (V : World (B.t.M (2*s.length+1)).X)
    (eu : U.r = (B.t.M (2*s.length)).r) (ev : V.r = (B.t.M (2*s.length+1)).r)
    (G : {C // Hierarchy V C}) (dg : Defined V G)
    (q : (B.t.M (2*s.length)).X) (qg : graphOn U.r q (U.num s.length))
    (qe : B.p (2*s.length) q = d.D.p (2*s.length) d.q)
    (K g τ c η : (B.t.M (2*s.length+1)).X)
    (prev : Predecessor d ((ofOdd B).arc (2*s.length) (Nat.lt_succ_self _)) k t
      (B.p (2*s.length+1) g))
    (low : twoBelow V η (B.j (2*s.length+1) L)) (gap : aboveOmega V K τ)
    (td : V.r τ (B.j (2*s.length+1) P.δ)) (inacc : Inacc W (B.p (2*s.length+1) τ))
    (ela : Internal.Elastic V (V.num (k+2)) c)
    (high : realized V (image P (B.j (2*s.length+1))) G
      (B.j (2*s.length+1) z) (B.j (2*s.length+1) t) (V.num k) (B.j (2*s.length+1) L) η g τ c)
    {Y : Iteration.Stage.{u}} (e : Active (B.t.M (2*s.length+1)) (B.t.M (2*s.length)) Y)
    (p : Y.X → M) (C : Prefix W P (s.length+1)) (ext : Extended B e p C)
    (rs : RealStep (V := base W) e (B.p (2*s.length+1)) (B.p (2*s.length)) p)
    (ekappa : e.B.κ = K) (strength : aboveOmega V τ e.B.support)
    (θ : W.r P.θ (B.p (2*s.length+1) e.B.κ))
    (fixq : p (e.map q) = B.p (2*s.length) q)
    (fixw : ∀ j x w, graphValue U.r q j (U.pair x w) → p (e.map w) = B.p (2*s.length) w)
    (Z : World Y.X) (ez : Z.r = Y.r) (τ' c' : Y.X)
    (et : p τ' = B.p (2*s.length+1) τ) (ec : p c' = B.p (2*s.length+1) c)
    (extend : ∀ x, W.r x P.X → ∃ q', cut Z.r q' (Z.num s.length) (e.map q) ∧
      graphOn Z.r q' (Z.num (s.length+1)) ∧
      graphValue Z.r q' (Z.num s.length)
        (Z.pair (e.map (B.j (2*s.length) x)) (Internal.pack Z (Z.num (k+2)) τ' c')) ∧
      Z.r q' (e.map (B.j (2*s.length) R))) :
    Successors (Maintained L start) d := by
  have keep := keepsOdd ext
  have fin := returnEq ext root
  have last := targetEq ext
  have dup : ((ofPrefix C).site 1).identity := by
    rw [← keep.sites _ (by omega)]
    exact B.duplicate
  have facts : PrefixFacts C := ⟨ext.history, ext.codes, ext.fixed⟩
  have oddFixed : FixesRank W P (B.p (2*s.length+1) ∘ B.j (2*s.length+1)) := by
    have hx : FixesRank W P (((ofPrefix C).site (2*s.length+1)).p ∘
        ((ofPrefix C).site (2*s.length+1)).j) := facts.fixed _ (by omega)
    rw [← keep.sites _ le_rfl] at hx
    exact hx
  have ZV : SetTheory.models V.r Core.ZFC := by
    rw [ev]
    exact B.history.1.zfc _ le_rfl
  have F : modelsZF V.r := fun σ hσ => ZV σ (.inr hσ)
  have view := B.view (2*s.length+1) le_rfl
  have el : SetTheory.elementary W.r (B.t.M (2*s.length+1)).r (B.j (2*s.length+1)) :=
    B.elem _ le_rfl
  have ex := fixedWord ha view el V ev ZV fz (fun x hx => oddFixed.letter ha ⟨x,hx⟩)
  have ey := fixedWord ha view el V ev ZV ft (oddFixed.digit ha)
  have ch := Chart.ofView view ev
  have cs := Chart.ofView (B.view (2*s.length) (by omega)) eu
  have support : ∀ a, (returnArc B e p).uses a → aboveOmega V τ a.B.support := by
    intro a ha'
    have eq : some e = some a := ha'
    cases Option.some.inj eq
    exact strength
  obtain ⟨sectionV,recordV⟩ := recordOfRealization (P := P) (L := L) (k := k)
    (a := returnArc B e p) V ev F G dg _ _ g τ c η low high support
  rw [ekappa] at θ
  have ad := ambientRecord ha view ev F (B.delta _ le_rfl) θ gap td inacc ela high
  let w := Internal.pack W (W.num (k+2)) (B.p (2*s.length+1) τ) (B.p (2*s.length+1) c)
  refine combine start d C facts (Function.update d.w s.length w)
    (Function.update d.g s.length (B.p (2*s.length+1) g)) ?_
  intro x
  refine attach ha lt d hist x C (by simp) dup (Keeps.trans _ old keep)
    k t z (B.p (2*s.length+1) g) w hk gt ft fz zv ⟨_,_,rfl,ad⟩ ?_ ?_ ext.parent ?_ ?_ ?_
  · rw [← keep.sites _ le_rfl,← ex,← ey]
    exact sectionV
  · rw [← keep.arcs _ (by omega)]
    exact prev
  · intro i hi
    rw [fin]
    have vi := d.values i hi
    rw [← qe] at vi
    exact Chart.fixedValue cs (zf ha) qg vi p e.map fixw
  · rw [fin]
    change (returnArc B e p).recordAt P k L (B.p (2*s.length+1) g)
      (B.p (2*s.length+1) (Internal.pack V (V.num (k+2)) τ c)) at recordV
    rw [Chart.packed ch (zf ha)] at recordV
    exact recordV
  · have fx : ((ofPrefix C).site (2*s.length+2)).p
        (((ofPrefix C).site (2*s.length+2)).j x.val) = x.val :=
      (facts.fixed _ le_rfl).letter ha x
    change ((ofPrefix C).site (2*s.length+2)).node W P R (s ++ [x]) (Function.update d.w s.length w)
    rw [last] at fx ⊢
    obtain ⟨q',cut',len',val',r'⟩ := extend x.val x.property
    have node := evenNode ha d (target B e p) rs.target Z ez x _ q' τ' c' k
      fx (fixq.trans qe) cut' len' val' r'
    change (target B e p).node W P R (s ++ [x]) (Function.update d.w s.length
      (Internal.pack W (W.num (k+2)) (p τ') (p c'))) at node
    rw [et,ec] at node
    exact node

set_option maxHeartbeats 900000 in
/-- Start with the empty graph at both names of the root. Here the
inaccessible domain in the odd model is literally a root inaccessible. -/
theorem firstRound (step : EvenRound.Expected.extendWithHistory.{u})
    (dh : Defined W H) (ha : assumptions W P A) (lt : listing W P T)
    (tops : indiscernibles W P H L L₁) (tree : construction W P H T L L₁ R Γ) :
    let start := emptyDiagram P T tree.choose_spec.2.2.1
    Successors (Maintained L start) start := by
  intro start
  let B := duplicateRoot W P (zfc ha)
  have old : (ofPrefix start.D).Keeps (ofOdd B) :=
    ⟨Nat.zero_le _,fun _ _ => rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  obtain ⟨κ,b,gv,real⟩ := rootRealization ha tree
  have hr := tree.choose_spec.2.2.1
  have qg := (emptySeq (W := W) P.X).1
  obtain ⟨_,_,_,_,_,_,⟨τ,c,η,⟨low,gap,td,ina,ela,high⟩,finish⟩,_⟩ :=
    step W P H dh A ha T L L₁ R Γ lt tops tree 0 0 B
      W W rfl rfl H dh _ κ b κ b _ _ _ hr qg gv rfl rfl
      (fun _ h => by have eq := h.choose_spec; cases eq) real
  obtain ⟨_,_,Y,e,p,⟨C,ext⟩,_,_,_,rs,_,_,_,ek,bd,θ,_,_,_,_,_,_,_,_,fixq,fixw,
    Z,ez,_,_,τ',c',_,et,ec,_,_,_,extend⟩ := finish
  exact finishRound ha lt start start (initial ha hr T L).1 0 (W.num 0) (W.num 0)
    le_rfl lt.2.1 (emptySeq _) (emptySeq _) (fun j hj => (Nat.not_lt_zero j hj).elim)
    B old (fun _ => rfl) W W rfl rfl H dh _ qg rfl κ (W.num 0) τ c η
    (fun h => (Nat.not_lt_zero 0 h).elim) low gap td ina ela high
    e p C ext rs ek bd θ fixq fixw Z ez τ' c' et ec extend

set_option maxHeartbeats 900000 in
/-- The joint choice supplies the odd extension, the actual even return
and the ambient inaccessibility for that same response. -/
theorem extendPositive (chooseEven : TwoLinesEvenChoice.expected.{u})
    (dh : Defined W H) (ha : assumptions W P A) (lt : listing W P T)
    (tops : indiscernibles W P H L L₁) (tree : construction W P H T L L₁ R Γ)
    (start : Diagram W P T R []) (d : Diagram W P T R s)
    (hist : History L d) (facts : PrefixFacts d.D) (pos : 0 < s.length) :
    Successors (Maintained L start) d := by
  obtain ⟨m,h,z,t,v,prep⟩ := prepareOdd ha lt d hist facts pos
  obtain ⟨B,U,V,G,q,κ,b,K,b',g,u,oddData,evenData⟩ :=
    chooseEven W P H dh A ha T L L₁ R Γ lt tops tree s d facts.rounds m h z t v prep
  obtain ⟨hm,hk,fz,zv,ft,gt,gv,cv,_⟩ := prep
  obtain ⟨stages,charts,embeddings,parents,steps,odd,eu,ev,dg,_,qg,qe,_,_,_,_,
    ⟨_,oldg,eg,ug⟩,cg,_⟩ := oddData
  have old := (ofPrefix d.D).keepsOfComponents (ofOdd B) (Nat.le_succ _) stages charts
    embeddings parents steps
  obtain ⟨_,_,τ,c,η,_,_,_,_,low,gap,td,_,ina,ela,high,_,_,
    Y,e,p,⟨C,ext⟩,_,_,_,rs,_,_,_,ek,bd,θ,_,_,_,_,_,_,_,_,fixq,fixw,
    Z,ez,_,_,τ',c',_,et,ec,_,_,_,extend⟩ := evenData
  exact finishRound ha lt start d hist (h+1) z t hk gt ft fz zv
    B old (fun eq => (pos.ne eq.symm).elim) U V eu ev G dg q qg qe K g τ c η
    (fun _ => ⟨m,h,v,u,hm,rfl,gv,cv,odd,⟨oldg,eg,ug⟩,cg⟩)
    low gap td ina ela high e p C ext rs ek bd θ fixq fixw Z ez τ' c' et ec extend

end Extension

/-- The actual comparisons in a round history imply the ordinary
mark and niceness tests, and supply closed charts at all used stages. -/
theorem Diagram.presentation (ha : assumptions W P A) (d : Diagram W P T R s)
    (rounds : PrefixAgreement.Rounds W d.D.t d.D.p) :
    d.D.t.Nice ∧ d.D.t.Marked ∧
      ∀ i, i ≤ 2*s.length → ∃ C : D01_09b1.Internal.Chart W.r (d.D.t.M i),
        C.code = d.D.p i ∧ D01_09b1.Internal.Founded C ∧ D01_09b1.Internal.Closed C :=
  PrefixAgreement.presentation W (zfc ha) d.D.t d.D.p rounds.1

/-- Simultaneous construction with a single choice for all children of
each prefix. The first round uses the identity pad. Later rounds require
the combined odd and even choice for root admissibility. -/
theorem coherentWithHistory_conditional
    (step : EvenRound.Expected.extendWithHistory.{u})
    (chooseEven : TwoLinesEvenChoice.expected.{u}) :
    D01_09e3.Expected.coherentWithHistory.{u} := by
  intro M inst W P H dh A ha T L L₁ R Γ lt tops tree
  let start := emptyDiagram P T tree.choose_spec.2.2.1
  have next (s) (d : Diagram W P T R s) (hd : Maintained L start s d) :
      Successors (Maintained L start) d := by
    cases s with
    | nil =>
      obtain rfl := eq_of_heq (hd.2.2 rfl)
      exact Extension.firstRound step dh ha lt tops tree
    | cons x xs =>
      exact Extension.extendPositive chooseEven dh ha lt tops tree start d hd.1 hd.2.1 (by simp)
  obtain ⟨F,pref,good,siblings,root⟩ := assembleFamily (Maintained L start)
    start (initial ha _ T L) next
  refine ⟨F,pref,fun s => (good s).2.1.rounds,?_,siblings,?_⟩
  · intro s i hi
    exact ⟨(good s).2.1.codes i hi,(good s).2.1.fixed i hi⟩
  · rw [root]
    exact ⟨rfl,HEq.rfl,HEq.rfl,rfl⟩

/-- Project the public two-lines family from the stronger conclusion. -/
theorem twoLines_conditional
    (step : EvenRound.Expected.extendWithHistory.{u})
    (chooseEven : TwoLinesEvenChoice.expected.{u}) : D01_09e3.expected.{u} := by
  intro M inst W P H dh A ha T L L₁ R Γ lt tops tree
  obtain ⟨F,pref,_⟩ := coherentWithHistory_conditional step chooseEven
    W P H dh A ha T L L₁ R Γ lt tops tree
  exact ⟨F,pref⟩

end PC2D1.FND06.D01_09e3

universe v8_closure_9f72a365ab80d6d3_u0
theorem _root_.«PC2D1».«FND06».«D01_09e3».«coherentWithHistory» : _root_.«PC2D1».«FND06».«D01_09e3».«Expected».«coherentWithHistory».{v8_closure_9f72a365ab80d6d3_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09e3».«coherentWithHistory_conditional».{v8_closure_9f72a365ab80d6d3_u0} (@_root_.«PC2D1».«FND06».«EvenRound».«extendWithHistory».{v8_closure_9f72a365ab80d6d3_u0}) (@_root_.«PC2D1».«FND06».«TwoLinesEvenChoice».«chooseEven».{v8_closure_9f72a365ab80d6d3_u0})
theorem _root_.«PC2D1».«FND06».«D01_09e3».«twoLines» : _root_.«PC2D1».«FND06».«D01_09e3».«expected».{v8_closure_9f72a365ab80d6d3_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09e3».«twoLines_conditional».{v8_closure_9f72a365ab80d6d3_u0} (@_root_.«PC2D1».«FND06».«EvenRound».«extendWithHistory».{v8_closure_9f72a365ab80d6d3_u0}) (@_root_.«PC2D1».«FND06».«TwoLinesEvenChoice».«chooseEven».{v8_closure_9f72a365ab80d6d3_u0})
