import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TwoLinesOddExtension

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OddRound
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.TwoLinesOddExtension
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity OddRound FixedDelta EvenRound D01_09e3
universe u
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T R : M} {s : List (Letter W P)}

open Iteration
variable {A L L₁ Γ : M}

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

theorem numeral (n) : p (U.num n) = W.num n := by
  have ext := (extensionalitySemantics W.r).mp (F _ ((memZF _).mpr (.inl rfl)))
  induction n with
  | zero =>
    exact ext _ _ fun z => iff_of_false (fun r => by
      obtain ⟨a,ha,_⟩ := (h.mem _ _).mp r
      exact U.zero a ha) (W.zero z)
  | succ n ih =>
    apply ext _ _
    intro z
    rw [W.succ,← ih,h.mem,h.mem]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ((U.succ _ _).mp hx).imp (fun r => ⟨x,r,rfl⟩) (congrArg p)
    · rintro (⟨x,hx,rfl⟩|rfl)
      · exact ⟨_,(U.succ _ _).mpr (.inl hx),rfl⟩
      · exact ⟨_,(U.succ _ _).mpr (.inr rfl),rfl⟩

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
variable {n i k l : ℕ}

structure Site (M : Type u) where
  model : Iteration.Stage.{u}
  p : model.X → M
  j : M → model.X

structure Site.Valid (W : World M) (P : Data M) (s : Site M) : Prop where
  view : View (base W) s.model s.p
  elem : SetTheory.elementary W.r s.model.r s.j
  classes : Reflection.Def₂ W.r (fun x y => s.p (s.j x) = y)
  domains : Reflection.D W.r (fun a : Unit → M => ∃ x, s.p x = a ())
  delta : s.p (s.j P.δ) = P.δ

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
def live := ∃ e, a.uses e
def pad := a.step.data = none
def moves (x y : M) := ∃ z, a.prev.p z = x ∧ a.dst.p (a.step.map z) = y

def good (W : World M) (P : Data M) :=
  (∀ x, a.step.map (a.prev.j x) = a.dst.j x) ∧
  ∀ e, a.uses e → e.Nice ∧
    RealStep (V := base W) e a.src.p a.prev.p a.dst.p ∧
    W.r P.θ (a.src.p e.B.κ) ∧ W.r (a.src.p e.B.support) P.δ ∧
    Reflection.Def₂ W.r (fun x y => ∃ z, a.prev.p z = x ∧ a.dst.p (e.map z) = y)

def before (b : Arc M l) :=
  ∀ e f, a.uses e → b.uses f →
    Smaller (S := a.src.model) (T := b.src.model) e.B.support f.B.support

def below (b : Arc M l) :=
  ∀ e f, a.uses e → b.uses f →
    Smaller (S := a.src.model) (T := b.src.model) e.B.κ f.B.support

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

def realize (s p t : Site M) (hs : a.src = s) (hp : a.prev = p) (ht : a.dst = t) :
    Step i a.k s.model p.model t.model := by
  subst s p t
  exact a.step

omit [Nonempty M] in
theorem rebuild (s p t : Site M) (hs : a.src = s) (hp : a.prev = p) (ht : a.dst = t) :
    (⟨a.k,s,p,t,a.realize s p t hs hp ht⟩ : Arc M i) = a := by
  subst s p t
  rfl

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

def marked (j) (hj : j < n) :=
  (D.arc j hj).live → (D.arc j hj).k < j →
  ∃ i, (D.arc j hj).k ≤ i ∧ ∃ hi : i < j,
    (D.arc i (hi.trans hj)).live ∧
    (∀ l, (D.arc j hj).k ≤ l → ∀ hl : l < i, ¬ (D.arc l (hl.trans (hi.trans hj))).live) ∧
    (D.arc j hj).below (D.arc i (hi.trans hj))

structure Valid (W : World M) (P : Data M) : Prop where
  sites : ∀ i, i ≤ n → (D.site i).Valid W P
  root : (D.site 0).identity
  dup : 0 < n → (D.site 1).identity
  edges : ∀ i h, (D.arc i h).good W P
  increasing : ∀ i j, i < j → ∀ hi hj, (D.arc i hi).before (D.arc j hj)
  marks : ∀ i h, D.marked i h
  pad : ∀ h, (D.arc 0 h).pad
  active : ∀ i, 0 < i → ∀ h, (D.arc i h).live

omit [Nonempty M] in
theorem uses_iff {i} (h : i < n) (e : D.t.Act i) :
    (D.arc i h).uses e ↔ D.t.At i e :=
  ⟨fun v => ⟨h,v⟩,fun ⟨_,v⟩ => v⟩

omit [Nonempty M] in
theorem unique {i} {a b : D.t.Act i} (ha : D.t.At i a) (hb : D.t.At i b) : a = b := by
  obtain ⟨h,ea⟩ := ha
  obtain ⟨_,eb⟩ := hb
  exact Option.some.inj (ea.symm.trans eb)

omit [Nonempty M] in
theorem marked_iff : D.t.Marked ↔ ∀ i h, D.marked i h := by
  constructor
  · rintro marks j hj ⟨b,hb⟩ jump
    have hb' := (D.uses_iff hj b).mp hb
    obtain ⟨i,le,lt,a,ha,gap,bd⟩ := marks j b hb' jump
    refine ⟨i,le,lt,⟨a,(D.uses_iff _ a).mpr ha⟩,?_,?_⟩
    · rintro l lo hi ⟨c,hc⟩
      exact gap l lo hi c ((D.uses_iff _ c).mp hc)
    · intro e f he hf
      obtain rfl := D.unique hb' ((D.uses_iff _ e).mp he)
      obtain rfl := D.unique ha ((D.uses_iff _ f).mp hf)
      exact bd
  · intro marks j b hb jump
    have hj := hb.choose
    have ub := (D.uses_iff hj b).mpr hb
    obtain ⟨i,le,lt,⟨a,ha⟩,gap,bd⟩ := marks j hj ⟨b,ub⟩ jump
    exact ⟨i,le,lt,a,(D.uses_iff _ a).mp ha,
      fun l lo hi c hc => gap l lo hi ⟨c,(D.uses_iff _ c).mpr hc⟩,bd b a ub ha⟩

theorem nice (v : D.Valid W P) : D.t.Nice := by
  refine ⟨fun i a h => ?_,fun i j ij a b ha hb => ?_⟩
  · exact ((v.edges i h.choose).2 a ((D.uses_iff _ a).mpr h)).1
  · exact v.increasing i j ij ha.choose hb.choose a b
      ((D.uses_iff _ a).mpr ha) ((D.uses_iff _ b).mpr hb)


/-- Equality of bundles retains the dependent maps as well as their types. -/
structure Keeps (E : Line M l) : Prop where
  length : n ≤ l
  sites : ∀ i, i ≤ n → D.site i = E.site i
  arcs : ∀ i h h', D.arc i h = E.arc i h'

omit [Nonempty M] in
theorem realize (s : ℕ → Site M) (e : ∀ i, i < n → Arc M i)
    (src : ∀ i h, (e i h).src = s i)
    (prev : ∀ i h, (e i h).prev = s (e i h).k)
    (dst : ∀ i h, (e i h).dst = s (i+1)) :
    ∃ E : Line M n, (∀ i, E.site i = s i) ∧ ∀ i h, E.arc i h = e i h := by
  let par (i) := if h : i < n then (e i h).k else i
  have pk (i) (h : i < n) : par i = (e i h).k := dite_eq_left h
  have build (i) (h : i < n) :
      ∃ a : Step i (par i) (s i).model (s (par i)).model (s (i+1)).model,
        (⟨par i,s i,s (par i),s (i+1),a⟩ : Arc M i) = e i h := by
    rw [pk i h]
    exact ⟨_,(e i h).rebuild _ _ _ (src i h) (prev i h) (dst i h)⟩
  exact ⟨⟨⟨fun i => (s i).model,par,fun i h => (build i h).choose⟩,
    fun i => (s i).p,fun i => (s i).j⟩,fun i => rfl,fun i h => (build i h).choose_spec⟩

omit [Nonempty M] in
theorem snoc (a : Arc M n) (src : a.src = D.site n) (prev : a.prev = D.site a.k) :
    ∃ E : Line M (n+1), D.Keeps E ∧ E.site (n+1) = a.dst ∧ E.arc n (by omega) = a := by
  let s := Function.update D.site (n+1) a.dst
  have old (i) (h : i ≤ n) : D.site i = s i := (Function.update_of_ne (by omega : i ≠ n+1) _ _).symm
  have last : s (n+1) = a.dst := Function.update_self _ _ _
  let e (i) (h : i < n+1) : Arc M i :=
    if hi : i < n then D.arc i hi else (show n = i by omega) ▸ a
  have before (i) (h : i < n) : e i (by omega) = D.arc i h := dite_eq_left h
  have finalEq : e n (by omega) = a := by simp [e]
  have valid (i) (h : i < n+1) :
      (e i h).src = s i ∧ (e i h).prev = s (e i h).k ∧ (e i h).dst = s (i+1) := by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|hi
    · rw [finalEq]
      exact ⟨src.trans (old _ le_rfl),prev.trans (old _ a.le),last.symm⟩
    · rw [before i hi]
      exact ⟨old _ hi.le,old _ ((D.arc i hi).le.trans hi.le),old _ hi⟩
  obtain ⟨E,es,ee⟩ := realize s e (fun i h => (valid i h).1)
    (fun i h => (valid i h).2.1) (fun i h => (valid i h).2.2)
  exact ⟨E,⟨by omega,fun i hi => (old i hi).trans (es i).symm,
    fun i h h' => (before i h).symm.trans (ee i h').symm⟩,
    (es _).trans last,(ee _ _).trans finalEq⟩

omit [Nonempty M] in
theorem Keeps.mark {E : Line M l} (h : D.Keeps E) (j) (hj : j < n)
    (m : D.marked j hj) : E.marked j (hj.trans_le h.length) := by
  unfold marked at *
  rw [← h.arcs j hj]
  intro live jump
  obtain ⟨i,lo,hi,act,gap,bd⟩ := m live jump
  refine ⟨i,lo,hi,?_,?_,?_⟩
  · rw [← h.arcs i (hi.trans hj)]
    exact act
  · intro k hk lt
    rw [← h.arcs k (lt.trans (hi.trans hj))]
    exact gap k hk lt
  · rw [← h.arcs i (hi.trans hj)]
    exact bd


theorem appendValid (v : D.Valid W P) (a : Arc M n)
    (src : a.src = D.site n) (prev : a.prev = D.site a.k)
    (dst : a.dst.Valid W P) (good : a.good W P) (act : a.live)
    (pos : 0 < a.k)
    (inc : ∀ i h, (D.arc i h).before a)
    (jump : ∀ h, a.below (D.arc a.k h)) :
    ∃ E : Line M (n+1), E.Valid W P ∧ D.Keeps E ∧
      E.site (n+1) = a.dst ∧ E.arc n (by omega) = a := by
  obtain ⟨E,h,last,fin⟩ := D.snoc a src prev
  have pn := pos.trans_le a.le
  refine ⟨E,?_,h,last,fin⟩
  constructor
  · intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · rw [last]
      exact dst
    · rw [← h.sites i (by omega)]
      exact v.sites i (by omega)
  · rw [← h.sites 0 (by omega)]
    exact v.root
  · intro _
    rw [← h.sites 1 pn]
    exact v.dup pn
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · rw [fin]
      exact good
    · rw [← h.arcs i lt]
      exact v.edges i lt
  · intro i j ij hi hj
    have lt : i < n := by omega
    rw [← h.arcs i lt]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lj
    · rw [fin]
      exact inc i lt
    · rw [← h.arcs j lj]
      exact v.increasing i j ij lt lj
  · intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lj
    · unfold marked
      rw [fin]
      intro _ lt
      refine ⟨a.k,le_rfl,lt,?_,fun i lo hi => (Nat.not_lt_of_ge lo hi).elim,?_⟩
      · rw [← h.arcs a.k lt]
        exact v.active a.k pos lt
      · rw [← h.arcs a.k lt]
        exact jump lt
    · exact Keeps.mark D h j lj (v.marks j lj)
  · intro hi
    rw [← h.arcs 0 pn]
    exact v.pad pn
  · intro i pi hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · rw [fin]
      exact act
    · rw [← h.arcs i lt]
      exact v.active i pi lt


def ofPrefix (B : Prefix W P n) : Line M (2*n) := ⟨B.t,B.p,B.j⟩
def ofOdd (B : ThroughOdd W P n) : Line M (2*n+1) := ⟨B.t,B.p,B.j⟩

theorem validPrefix (B : Prefix W P n) (dup : 0 < n → ∀ x, B.p 1 (B.j 1 x) = x) :
    (ofPrefix B).Valid W P where
  sites i h := ⟨B.view i h,B.elem i h,B.classes i h,B.domains i h,B.delta i h⟩
  root := B.root
  dup h := dup (by omega)
  edges i h := ⟨B.coherent i h,fun a u =>
    ⟨B.nice.1 i a ⟨h,u⟩,B.steps i a ⟨h,u⟩⟩⟩
  increasing i j lt hi hj a b u v := B.nice.2 i j lt a b ⟨hi,u⟩ ⟨hj,v⟩
  marks := (ofPrefix B).marked_iff.mp B.marks
  pad := B.pad
  active i pos hi := by
    obtain ⟨a,_,ha⟩ := B.active i pos hi
    exact ⟨a,ha⟩

def toOdd (B : Line M (2*n+1)) (v : B.Valid W P) (hist : PrefixAgreement.Rounds W B.t B.p) : ThroughOdd W P n where
  t := B.t
  p := B.p
  j := B.j
  view i h := (v.sites i h).view
  root := v.root
  elem i h := (v.sites i h).elem
  classes i h := (v.sites i h).classes
  domains i h := (v.sites i h).domains
  nice := B.nice v
  marks := B.marked_iff.mpr v.marks
  pad := v.pad
  active i pos hi := by
    obtain ⟨a,ha⟩ := v.active i pos hi
    exact ⟨a,hi,ha⟩
  steps i a ha := ((v.edges i ha.choose).2 a ha.choose_spec).2
  coherent i h := (v.edges i h).1
  delta i h := (v.sites i h).delta
  history := hist
  duplicate := v.dup (by omega)


section
variable {Y : Iteration.Stage.{u}} (hk : k ≤ n)
  (e : Active (D.t.M n) (D.t.M k) Y) (y : Y.X → M)

def target : Site M := ⟨Y,y,e.map ∘ D.j k⟩
def newArc (hk : k ≤ n) : Arc M n :=
  ⟨k,D.site n,D.site k,D.target e y,.use hk e⟩

theorem targetValid (v : D.Valid W P) (le : k ≤ n)
    (rs : RealStep (V := base W) e (D.p n) (D.p k) y)
    (el : SetTheory.elementary (D.t.M k).r Y.r e.map)
    (cl : Reflection.Def₂ W.r (fun x z => ∃ w, D.p k w = x ∧ y (e.map w) = z))
    (dom : Reflection.D W.r (fun s : Unit → M => ∃ w, y w = s ()))
    (fixD : y (e.map (D.j k P.δ)) = P.δ) :
    (D.target e y).Valid W P := by
  have prev := v.sites k le
  refine ⟨rs.target,?_,?_,dom,fixD⟩
  · intro m φ s
    exact (prev.elem φ s).trans (el φ (D.j k ∘ s))
  · intro α a b
    have comp : Reflection.D W.r (fun s : α → M =>
        ∃ z, D.p k (D.j k (s a)) = z ∧ ∃ w, D.p k w = z ∧ y (e.map w) = s b) := by
      apply Reflection.D.ex
      exact (prev.classes (some a) none).and (cl none (some b))
    apply comp.cong
    intro s
    constructor
    · rintro ⟨z,rfl,w,ew,r⟩
      obtain rfl := rs.parent.inj ew
      exact r
    · exact fun r => ⟨_,rfl,_,rfl,r⟩

/-- Both the odd and the even construction give these hypotheses. The
new parent is positive because time zero is the duplicate-root pad. -/
theorem appendActive (v : D.Valid W P) (le : k ≤ n) (pos : 0 < k)
    (rs : RealStep (V := base W) e (D.p n) (D.p k) y)
    (niceE : e.Nice)
    (θ : W.r P.θ (D.p n e.B.κ)) (δ : W.r (D.p n e.B.support) P.δ)
    (inc : ∀ j c, D.t.At j c → Smaller (S := D.t.M j) (T := D.t.M n) c.B.support e.B.support)
    (jump : ∀ c, D.t.At k c → Smaller (S := D.t.M n) (T := D.t.M k) e.B.κ c.B.support)
    (el : SetTheory.elementary (D.t.M k).r Y.r e.map)
    (cl : Reflection.Def₂ W.r (fun x z => ∃ w, D.p k w = x ∧ y (e.map w) = z))
    (dom : Reflection.D W.r (fun s : Unit → M => ∃ w, y w = s ()))
    (fixD : y (e.map (D.j k P.δ)) = P.δ) :
    ∃ E : Line M (n+1), E.Valid W P ∧ D.Keeps E ∧
      E.site (n+1) = D.target e y ∧ E.arc n (by omega) = D.newArc e y le := by
  refine D.appendValid v (D.newArc e y le) rfl rfl
    (D.targetValid e y v le rs el cl dom fixD) ⟨fun _ => rfl,?_⟩ ⟨e,rfl⟩ pos ?_ ?_
  · intro b hb
    have eq : some e = some b := hb
    cases Option.some.inj eq
    exact ⟨niceE,rs,θ,δ,cl⟩
  · intro j h c b hc hb
    have eq : some e = some b := hb
    cases Option.some.inj eq
    exact inc j c ⟨h,hc⟩
  · intro h b c hb hc
    have eq : some e = some b := hb
    cases Option.some.inj eq
    exact jump c ⟨h,hc⟩

end

end Line

open Line

omit [Nonempty M] in
theorem Site.charts {a b : Site M} (h : a = b) : HEq a.p b.p := by cases h; rfl

omit [Nonempty M] in
theorem Site.embeddings {a b : Site M} (h : a = b) : HEq a.j b.j := by cases h; rfl

/-- The two ends of an odd edge contain the request and its realization.
Bundle them together before changing the index family of the tree. -/
def Arc.ready (a : Arc M i) (d : Diagram W P T R s) (L L₁ Γ : M)
    (m h : ℕ) (z t : M) :=
  a.k = 2*m+1 ∧
  ∃ U : World a.src.model.X, U.r = a.src.model.r ∧
  ∃ V : World a.dst.model.X, V.r = a.dst.model.r ∧
  ∃ G : {C // Hierarchy V C}, Defined V G ∧
  ∃ q κ b K b' g u, U.r q (a.src.j R) ∧ graphOn U.r q (U.num s.length) ∧
    a.src.p q = d.D.p (2*s.length) d.q ∧
    graphValue U.r (a.src.j Γ) q (Internal.pack U (U.num (h+3)) κ b) ∧
    a.dst.p K = a.src.p κ ∧ a.dst.p b' = a.src.p b ∧
    (∀ c, a.uses c → aboveOmega U κ c.B.support) ∧
    a.moves (d.g m) u ∧ cut W.r (a.dst.p g) (W.num h) u ∧
    realized V (image P a.dst.j) G (a.dst.j z) (a.dst.j t) (V.num (h+1))
      (a.dst.j L) (a.dst.j L₁) g K b'

omit [Nonempty M] in
theorem Site.equal {a b : Site M} (hs : a.model = b.model) (hp : HEq a.p b.p)
    (hj : HEq a.j b.j) : a = b := by
  cases a
  cases b
  dsimp at *
  cases hs
  cases hp
  cases hj
  rfl

omit [Nonempty M] in
theorem Arc.equal {a b : Arc M i} (hk : a.k = b.k) (hs : a.src = b.src)
    (hp : a.prev = b.prev) (ht : a.dst = b.dst) (he : HEq a.step b.step) : a = b := by
  cases a
  cases b
  dsimp at *
  cases hk
  cases hs
  cases hp
  cases ht
  cases he
  rfl

private theorem stepUse {S B Y : Iteration.Stage.{u}} {step : Step i k S B Y}
    {c : Active S B Y} (hc : step.data = some c) (le : k ≤ i) :
    step = .use le c := by
  cases step with
  | pad => contradiction
  | use _ e =>
    cases Option.some.inj (show some e = some c from hc)
    rfl

omit [Nonempty M] in
theorem Arc.equalActive {a b : Arc M i} (hk : a.k = b.k) (hs : a.src = b.src)
    (hp : a.prev = b.prev) (ht : a.dst = b.dst)
    {c : a.Act} {e : b.Act} (hc : a.uses c) (he : b.uses e) (eq : HEq c e) : a = b := by
  have la := a.le
  have lb := b.le
  apply Arc.equal hk hs hp ht
  rw [stepUse hc la,stepUse he lb]
  cases a
  cases b
  dsimp at hk hs hp ht
  cases hk
  cases hs
  cases hp
  cases ht
  cases eq
  rfl

namespace Line
variable {D : Prefix W P n} (C : Extension W P D)

def ofExtension : Line M (2*n+1) := ⟨C.t,C.p,C.j⟩

theorem oldSite (j) (hj : j ≤ 2*n) :
    (ofExtension C).site j = (ofPrefix D).site j :=
  Site.equal (C.stages j hj) (C.charts j hj) (C.maps j hj)

theorem preserves : (ofPrefix D).Keeps (ofExtension C) := by
  refine ⟨by omega,fun j hj => (oldSite C j hj).symm,?_⟩
  intro j hj hj'
  apply Eq.symm
  apply Arc.equal (C.parents j hj) (oldSite C j hj.le) _ (oldSite C (j+1) hj) (C.edges j hj)
  change (ofExtension C).site (C.t.parent j) = (ofPrefix D).site (D.t.parent j)
  rw [C.parents j hj]
  exact oldSite C _ (((ofPrefix D).arc j hj).le.trans hj.le)

theorem validExtension (pos : 0 < n) (dup : ∀ x, D.p 1 (D.j 1 x) = x) :
    (ofExtension C).Valid W P where
  sites i h := ⟨C.history.1.view i h,C.elem i h,C.classes i h,C.history.1.domain i h,C.delta i h⟩
  root := C.root
  dup _ := by rw [oldSite C 1 (by omega)]; exact dup
  edges i h := ⟨C.coherent i h,fun a u =>
    ⟨C.nice.1 i a ⟨h,u⟩,C.steps i a ⟨h,u⟩⟩⟩
  increasing i j lt hi hj a b u v := C.nice.2 i j lt a b ⟨hi,u⟩ ⟨hj,v⟩
  marks := (ofExtension C).marked_iff.mp C.marks
  pad := C.pad
  active i hi h := by
    obtain ⟨a,_,ha⟩ := (C.history.2 i h).mpr hi
    exact ⟨a,ha⟩

end Line

/-- Assemble the intermediate tree from the edge data of a positive
odd round. The cut is transported through the new transitive chart. -/
theorem appendOdd (ha : assumptions W P A) (d : Diagram W P T R s)
    (m h : ℕ) (hm : m < s.length) (z t : M)
    (U : World (d.D.t.M (2*s.length)).X) (eu : U.r = (d.D.t.M (2*s.length)).r)
    (qg : graphOn U.r d.q (U.num s.length))
    (κ b : (d.D.t.M (2*s.length)).X)
    (req : graphValue U.r (d.D.j (2*s.length) Γ) d.q (Internal.pack U (U.num (h+3)) κ b))
    (oldg : (d.D.t.M (2*m+1)).X) (eg : d.D.p (2*m+1) oldg = d.g m)
    (Y : Iteration.Stage.{u}) (e : Active (d.D.t.M (2*s.length)) (d.D.t.M (2*m+1)) Y)
    (p : Y.X → M)
    (rs : RealStep (V := base W) e (d.D.p (2*s.length)) (d.D.p (2*m+1)) p)
    (C : Extension W P d.D) (par : C.t.parent (2*s.length) = 2*m+1)
    (dst : C.t.M (2*s.length+1) = Y) (ch : HEq (C.p (2*s.length+1)) p)
    (emb : HEq (C.j (2*s.length+1)) (e.map ∘ d.D.j (2*m+1)))
    (c : C.t.Act (2*s.length)) (hc : C.t.At (2*s.length) c) (he : HEq c e)
    (bound : aboveOmega U κ e.B.support)
    (V : World Y.X) (ev : V.r = Y.r) (G : {C // Hierarchy V C}) (dg : Defined V G)
    (g K b' : Y.X) (ek : p K = d.D.p (2*s.length) κ) (eb : p b' = d.D.p (2*s.length) b)
    (cg : cut V.r g (V.num h) (e.map oldg))
    (real : let J := e.map ∘ d.D.j (2*m+1)
            realized V (image P J) G (J z) (J t) (V.num (h+1)) (J L) (J L₁) g K b') :
    ∃ B : ThroughOdd W P s.length, (ofPrefix d.D).Keeps (ofOdd B) ∧
      ((ofOdd B).arc (2*s.length) (by omega)).ready d L L₁ Γ m h z t := by
  have F : modelsZF W.r := fun σ r => ha.2.2.2.2.2.2.2.1.1.1 σ (.inr r)
  let D := ofPrefix d.D
  have le : 2*m+1 ≤ 2*s.length := by omega
  let E := ofExtension C
  have valid := validExtension C (by omega) (d.duplicate (by omega))
  have fin : E.arc (2*s.length) (by omega) = D.newArc e p le := by
    have prev : E.site (C.t.parent (2*s.length)) = D.site (2*m+1) := by
      rw [par]
      exact oldSite C _ le
    exact Arc.equalActive (a := E.arc (2*s.length) (by omega)) (b := D.newArc e p le)
      (c := c) (e := e) par (oldSite C _ le_rfl) prev
      (Site.equal dst ch emb) hc.choose_spec rfl he
  refine ⟨E.toOdd valid C.history,preserves C,?_⟩
  change (E.arc (2*s.length) (by omega)).ready d L L₁ Γ m h z t
  rw [fin]
  have qr : U.r d.q (d.D.j (2*s.length) R) := by rw [eu]; exact d.legal
  refine ⟨rfl,U,eu,V,ev,G,dg,d.q,κ,b,K,b',g,p (e.map oldg),qr,
    qg,rfl,req,ek,eb,?_,⟨oldg,eg,rfl⟩,
    Chart.restrict (Chart.ofView rs.target ev) F cg,real⟩
  intro a ua
  have hea : some e = some a := ua
  cases Option.some.inj hea
  exact bound

theorem expose (d : Diagram W P T R s) (m h : ℕ) (z t : M)
    (B : ThroughOdd W P s.length) (keep : (ofPrefix d.D).Keeps (ofOdd B))
    (ready : ((ofOdd B).arc (2*s.length) (by omega)).ready d L L₁ Γ m h z t) :
    ∃ U V G q κ b K b' g u, OddExtension d L L₁ Γ m h z t B U V G q κ b K b' g u := by
  obtain ⟨par,U,eu,V,ev,G,dg,q,κ,b,K,b',g,u,qr,qg,qe,req,ek,eb,bd,move,cg,real⟩ := ready
  obtain ⟨w,ew,em⟩ := move
  refine ⟨U,V,G,q,κ,b,K,b',g,u,?_,?_,?_,?_,?_,par,eu,ev,dg,qr,qg,qe,req,ek,eb,
    ?_,⟨by omega,w,ew,em⟩,cg,real⟩
  · exact fun j hj => congrArg Site.model (keep.sites j hj)
  · exact fun j hj => Site.charts (keep.sites j hj)
  · exact fun j hj => Site.embeddings (keep.sites j hj)
  · exact fun j hj => congrArg Arc.k (keep.arcs j hj (hj.trans_le keep.length))
  · exact fun j r r' => Arc.step_eq (keep.arcs j r r')
  · exact fun c hc => bd c hc.choose_spec

theorem extendOdd_conditional (extend : OddRound.Expected.extendWithHistory.{u}) : expected.{u} := by
  intro M inst W P H dh A ha T L L₁ R Γ lt ind tree s d hD m h z t v prep
  obtain ⟨hm,_,fz,_,ft,gt,gv,cutT,U,eu,qr,qg,proj,V,ev,F,df,oldg,τ,b₀,η,eg,
    high,old,answer,support⟩ := prep
  obtain ⟨κ,b,req,_,Y,e,p,⟨C,par,dst,ch,emb,c,hc,he,_⟩,_,_,_,rs,_,_,_,bound,_,_,_,_,_,_,_,_,_,
    Z,ez,G,dg,g,K,b',_,ek,eb,_,_,cg,_,_,real⟩ :=
    extend.2 W P H dh A ha T L L₁ R Γ lt ind tree s.length m h hm z t v fz ft gt gv cutT
      d.D hD U V eu ev d.q qr qg proj F df oldg τ b₀ η high old answer support
  obtain ⟨B,keep,ready⟩ := appendOdd ha d m h hm z t U eu qg κ b req oldg eg Y e p rs C par dst ch emb c hc he
    bound Z ez G dg g K b' ek eb cg real
  exact ⟨B,expose d m h z t B keep ready⟩

end PC2D1.FND06.TwoLinesOddExtension

universe v8_closure_9bb98b860d8ac620_u0
theorem _root_.«PC2D1».«FND06».«TwoLinesOddExtension».«extendOdd» : _root_.«PC2D1».«FND06».«TwoLinesOddExtension».«expected».{v8_closure_9bb98b860d8ac620_u0} :=
  @_root_.«PC2D1».«FND06».«TwoLinesOddExtension».«extendOdd_conditional».{v8_closure_9bb98b860d8ac620_u0} (@_root_.«PC2D1».«FND06».«OddRound».«extendWithHistory».{v8_closure_9bb98b860d8ac620_u0})
