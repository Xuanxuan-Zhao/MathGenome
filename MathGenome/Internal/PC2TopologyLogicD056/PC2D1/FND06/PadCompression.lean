import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PadCompression
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09a3

open JointFoundations.FND02 PC2D1.FND06.Iteration
universe u
namespace PC2D1.FND06.PadCompression
noncomputable section
open Classical
variable {t : OmegaTree.{u}} {i j k n : ℕ}

theorem bound {S P T : Stage.{u}} (a : Step n k S P T) : k ≤ n := by
  cases a with
  | pad => exact le_rfl
  | use h => exact h

def tr {S T : Stage.{u}} (e : S = T) : S.X → T.X := cast (congrArg Stage.X e)

theorem padData {S P T : Stage.{u}} (a : Step n k S P T) (h : ∀ b, a.data ≠ some b) :
    ∃ (_ : k = n) (p : P = S) (q : S = T), a.map = tr (p.trans q) := by
  cases a with
  | pad => exact ⟨rfl,rfl,rfl,rfl⟩
  | use _ b => exact (h b rfl).elim

theorem pad (h : ¬ Used t n) :
    ∃ e : t.M n = t.M (n+1), t.Link n (n+1) (tr e) := by
  have aux (k) (a : Step n k (t.M n) (t.M k) (t.M (n+1)))
      (l : t.Link k (n+1) a.map) (d : ∀ b, a.data ≠ some b) :
      ∃ e : t.M n = t.M (n+1), t.Link n (n+1) (tr e) := by
    obtain ⟨rfl,p,q,m⟩ := padData a d
    rw [m] at l
    exact ⟨q,l⟩
  exact aux _ (t.step n trivial) (.step n trivial) fun b e => h ⟨b,trivial,e⟩

theorem Route.append {f g} (a : Route t i j f) (b : Route t j k g) :
    Route t i k (g ∘ f) := by
  induction a with
  | nil => exact b
  | @cons a c d u v l _ ih => exact Route.cons (f := u) (g := g ∘ v) l (ih b)

theorem tr_comp {A B C : Stage.{u}} (e : A = B) (d : B = C) :
    tr d ∘ tr e = tr (e.trans d) := by cases e; cases d; rfl

theorem pads (h : i ≤ j) (a : ∀ l, i ≤ l → l < j → ¬ Used t l) :
    ∃ e : t.M i = t.M j, Route t i j (tr e) := by
  induction h with
  | refl => exact ⟨rfl,.nil _⟩
  | @step l h ih =>
    obtain ⟨e,r⟩ := ih fun m u v => a m u (by omega)
    obtain ⟨d,s⟩ := pad (a l h (by omega))
    refine ⟨e.trans d, ?_⟩
    rw [← tr_comp]
    exact r.append (g := tr d) (Route.cons (g := id) s (.nil _))

theorem partition (t : OmegaTree.{u}) (h : ∀ n, ∃ k, n ≤ k ∧ Used t k) :
    Nonempty (Blocks t) := by
  let inst (x : ℕ) : DecidablePred (fun n => x ≤ n ∧ Used t n) := Classical.decPred _
  let next (x : ℕ) := @Nat.find _ (inst _) (h x) + 1
  let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 fun _ x => next x
  have fs (i : ℕ) : f (i+1) = @Nat.find _ (inst _) (h (f i)) + 1 := rfl
  have inc : StrictMono f := strictMono_nat_of_lt_succ fun i =>
    Nat.lt_succ_of_le (Nat.find_spec (h (f i))).1
  have ex (n) : ∃ i, n < f (i+1) := ⟨n,lt_of_lt_of_le (by omega : n < n+1) (inc.id_le _)⟩
  let b (n) := Nat.find (ex n)
  have bd (n) : f (b n) ≤ n ∧ n < f (b n + 1) := by
    refine ⟨?_,Nat.find_spec (ex n)⟩
    cases e : b n with
    | zero => exact Nat.zero_le _
    | succ k =>
      exact le_of_not_gt (Nat.find_min (ex n) (show k < b n by omega))
  have uniq (n i) (l : f i ≤ n) (r : n < f (i+1)) : b n = i := by
    have u : b n < i+1 := inc.lt_iff_lt.mp ((bd n).1.trans_lt r)
    have v : i < b n+1 := inc.lt_iff_lt.mp (l.trans_lt (bd n).2)
    omega
  have act (n) : Used t n ↔ ∃ i, f (i+1) = n+1 := by
    constructor
    · intro a
      refine ⟨b n, le_antisymm (Nat.succ_le_succ (Nat.find_min' (h (f (b n))) ⟨(bd n).1,a⟩)) (bd n).2⟩
    · rintro ⟨i,e⟩
      rw [fs] at e
      rw [← Nat.succ.inj e]
      exact (Nat.find_spec (h (f i))).2
  have same (n) : t.M n = t.M (f (b n)) := by
    apply Eq.symm
    refine (pads (t := t) (bd n).1 ?_).choose
    intro l hl hn a
    exact Nat.find_min (h (f (b n))) (show l < _ from by
      have z := (bd n).2
      rw [fs] at z
      omega) ⟨hl,a⟩
  let d (i) := f (i+1)-1
  have eq (i) : f (i+1) = d i + 1 := by rw [fs]; rfl
  have bi (i) : b (d i) = i := uniq _ _ (by have hh : f i < f (i+1) := inc (Nat.lt_succ_self i); have := eq i; omega) (by have := eq i; omega)
  have a (i) := (act (d i)).mpr ⟨i,eq i⟩
  have s (i) : t.M (d i) = t.M (f i) := (same _).trans (congrArg _ (congrArg f (bi i)))
  refine ⟨⟨f,b,rfl,inc,bd,act,same,fun i =>
    reindex (a i).choose (s i) (same _) (congrArg t.M (eq i).symm),?_,?_⟩⟩
  · intro i n e c hc
    have en := Nat.succ.inj ((eq i).symm.trans e)
    subst n
    obtain ⟨_,u⟩ := (a i).choose_spec
    obtain ⟨_,v⟩ := hc
    have ec := Option.some.inj (u.symm.trans v)
    subst c
    exact ⟨_,_,_,rfl⟩
  · intro i
    apply Nat.le_of_lt_succ
    apply inc.lt_iff_lt.mp
    exact (bd _).1.trans_lt ((bound (t.step (d i) trivial)).trans_lt (show d i < f (i+1) by have := eq i; omega))

structure Pack where
  S : Stage.{u}
  P : Stage.{u}
  T : Stage.{u}
  a : Active S P T

def pack {S P T : Stage.{u}} (a : Active S P T) : Pack := ⟨S,P,T,a⟩
def nice (A : Pack) := A.a.Nice
def less (A B : Pack.{u}) := Smaller (S := A.S) (T := B.S) A.a.B.support B.a.B.support
def jump (A B : Pack.{u}) := Smaller (S := A.S) (T := B.S) A.a.B.κ B.a.B.support

theorem pack_eq {S P T S' P' T' : Stage.{u}} (a : Active S P T)
    (s : S = S') (p : P = P') (q : T = T') :
    pack (reindex a s p q) = pack a := by cases s; cases p; cases q; rfl

namespace Blocks
variable (B : Blocks t)
def d (i) := B.first (i+1)-1
theorem endEq (i) : B.first (i+1) = B.d i + 1 := by
  have h : i+1 ≤ B.first (i+1) := B.inc.id_le _
  unfold d
  omega
theorem before (i) : B.first i ≤ B.d i := by
  have h : B.first i < B.first (i+1) := B.inc (by omega)
  rw [B.endEq] at h
  omega
theorem mono : StrictMono B.d := by
  intro i j h
  have l : B.first (i+1) < B.first (j+1) := B.inc (by omega)
  rw [B.endEq,B.endEq] at l
  omega
theorem used (i) : Used t (B.d i) := (B.active _).mpr ⟨i,B.endEq i⟩
theorem inside (n) : n ≤ B.d (B.block n) := by
  have h := (B.bounds n).2
  rw [B.endEq] at h
  omega
theorem noPadUse (n l) (u : n ≤ l) (v : l < B.d (B.block n)) : ¬ Used t l := by
  intro hl
  obtain ⟨i,hi⟩ := (B.active l).mp hl
  have e := Nat.succ.inj ((B.endEq i).symm.trans hi)
  have r := B.mono.lt_iff_lt.mp (e.trans_lt v)
  have := (B.inc.monotone (show i+1 ≤ B.block n from r)).trans (B.bounds n).1
  omega
theorem dataEq (i) {a} (h : B.tree.At i a) : a = B.step i := by
  obtain ⟨_,e⟩ := h
  exact (Option.some.inj e).symm
theorem original (i) {a} (h : B.tree.At i a) :
    ∃ c, t.At (B.d i) c ∧ pack a = pack c := by
  obtain ⟨c,hc⟩ := B.used i
  obtain ⟨s,p,q,e⟩ := B.retained i _ (B.endEq i) c hc
  exact ⟨c,hc,(congrArg (fun x : B.tree.Act i => pack x) (B.dataEq i h)).trans
    ((congrArg pack e).trans (pack_eq c s p q))⟩

theorem valid (hn : t.Nice) (hm : t.Marked) : B.tree.Nice ∧ B.tree.Marked := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i a ha
    obtain ⟨c,hc,e⟩ := B.original i ha
    change nice (pack a)
    rw [e]
    exact hn.1 _ _ hc
  · intro i j lt a b ha hb
    obtain ⟨c,hc,e⟩ := B.original i ha
    obtain ⟨d,hd,g⟩ := B.original j hb
    change less (pack a) (pack b)
    rw [e,g]
    exact hn.2 _ _ (B.mono lt) _ _ hc hd
  · intro j b hb lt
    obtain ⟨c,hc,e⟩ := B.original j hb
    let k := t.parent (B.d j)
    change B.block k < j at lt
    have a := B.inside k
    have v := B.mono lt
    obtain ⟨i,l,r,w,hw,none,sm⟩ := hm _ _ hc (a.trans_lt v)
    have ei : i = B.d (B.block k) := by
      exact le_antisymm (le_of_not_gt fun h => none _ a h _ (B.used _).choose_spec)
        (le_of_not_gt fun h => B.noPadUse k i l h ⟨w,hw⟩)
    subst i
    refine ⟨B.block k,le_rfl,lt,B.step _,⟨trivial,rfl⟩,fun l hl hl' => (not_lt_of_ge hl hl').elim,?_⟩
    obtain ⟨s,p,q,g⟩ := B.retained _ _ (B.endEq (B.block k)) _ hw
    change jump (pack b) (pack (B.step (B.block k)))
    rw [e,g,pack_eq]
    exact sm

theorem map_eq {S P T S' P' T' : Stage.{u}} (a : Active S P T)
    (s : S = S') (p : P = P') (q : T = T') :
    (reindex a s p q).map = tr q ∘ (a.map ∘ tr p.symm) := by
  cases s; cases p; cases q; rfl

theorem changeEnd {f} (r : Route t i j f) (e : j = k) :
    Route t i k (tr (congrArg t.M e) ∘ f) := by subst k; exact r

theorem stepMap {S P T : Stage.{u}} (a : Step n k S P T)
    {c} (h : a.data = some c) : a.map = c.map := by
  cases a with
  | pad => contradiction
  | use _ _ => cases h; rfl

theorem expandStep (i) :
    Route t (B.first (B.tree.parent i)) (B.first (i+1)) (B.step i).map := by
  obtain ⟨c,hc⟩ := B.used i
  obtain ⟨s,p,q,e⟩ := B.retained _ _ (B.endEq i) _ hc
  rw [e,map_eq]
  apply changeEnd (e := (B.endEq i).symm)
  have link := Tree.Link.step (t := t) (B.d i) trivial
  rw [stepMap _ hc.choose_spec] at link
  refine Route.append (f := tr p.symm) (g := c.map) ?_ (Route.cons (g := id) link (.nil _))
  let m := t.parent (B.d i)
  obtain ⟨_,r⟩ := pads (t := t) (B.bounds m).1 (by
    intro l u v a
    obtain ⟨j,hj⟩ := (B.active l).mp a
    have z : j+1 ≤ B.block m := le_of_not_gt fun g => by
      have := B.inc.monotone (show B.block m + 1 ≤ j+1 from g)
      have := (B.bounds m).2
      omega
    have := B.inc.monotone z
    omega)
  exact r

theorem expandLink {f} (a : B.tree.Link i j f) : Route t (B.first i) (B.first j) f := by
  cases a with
  | step n _ => exact B.expandStep n

theorem expand {f} (r : Route B.tree i j f) : Route t (B.first i) (B.first j) f := by
  induction r with
  | nil => exact .nil _
  | cons h _ ih => exact (B.expandLink h).append ih
end Blocks

theorem linkLt {f} (l : t.Link i j f) : i < j := by
  cases l with
  | step n h => exact Nat.lt_succ_of_le (bound (t.step n h))

theorem routeLe {f} (l : Route t i j f) : i ≤ j := by
  induction l with
  | nil => exact le_rfl
  | cons h _ ih => exact (linkLt h).le.trans ih

theorem routeSelf {f} (l : Route t i i f) : f = id := by
  cases l with
  | nil => rfl
  | cons h r => exact (not_lt_of_ge (routeLe r) (linkLt h)).elim

theorem splitRoute {f} (l : Route t i j f) (lt : i < j) :
    ∃ k g h, t.Link i k g ∧ Route t k j h ∧ f = h ∘ g := by
  cases l with
  | nil => exact (lt_irrefl _ lt).elim
  | cons h r => exact ⟨_,_,_,h,r,rfl⟩

structure Schedule (t : OmegaTree.{u}) where
  a : ℕ → ℕ
  root : a 0 = 0
  inc : StrictMono a
  g : ∀ i, (t.M (a i)).X → (t.M (a (i+1))).X
  path : ∀ i, Route t (a i) (a (i+1)) (g i)

namespace Schedule
variable (A : Schedule t)
structure State where
  pos : ℕ
  idx : ℕ
  lt : pos < A.a (idx+1)
  f : (t.M pos).X → (t.M (A.a (idx+1))).X
  path : Route t pos (A.a (idx+1)) f

def start (i : ℕ) : A.State := ⟨A.a i,i,A.inc (Nat.lt_succ_self i),A.g i,A.path i⟩

def Advance (s r : A.State) (f : (t.M s.pos).X → (t.M r.pos).X) :=
  (∃ e : r.pos = A.a (s.idx+1), r = A.start (s.idx+1) ∧
    ∀ x, tr (congrArg t.M e) (f x) = s.f x) ∨
  (∃ e : r.idx = s.idx, ∀ x,
    tr (congrArg (fun i => t.M (A.a (i+1))) e) (r.f (f x)) = s.f x)

theorem next (s : A.State) : ∃ r f, t.Link s.pos r.pos f ∧ A.Advance s r f := by
  obtain ⟨k,g,h,l,p,e⟩ := splitRoute s.path s.lt
  rcases (routeLe p).eq_or_lt with eq|lt
  · subst k
    rw [routeSelf p] at e
    exact ⟨A.start (s.idx+1),g,l,.inl ⟨rfl,rfl,fun x => (congrFun e x).symm⟩⟩
  · exact ⟨⟨k,s.idx,lt,h,p⟩,g,l,.inr ⟨rfl,fun x => (congrFun e x).symm⟩⟩

def seq : ℕ → A.State := Nat.rec (A.start 0) fun _ s => (A.next s).choose
def edge (i) : (t.M (A.seq i).pos).X → (t.M (A.seq (i+1)).pos).X :=
  (A.next (A.seq i)).choose_spec.choose
theorem link (i) : t.Link (A.seq i).pos (A.seq (i+1)).pos (A.edge i) :=
  (A.next (A.seq i)).choose_spec.choose_spec.1
theorem adv (i) : A.Advance (A.seq i) (A.seq (i+1)) (A.edge i) :=
  (A.next (A.seq i)).choose_spec.choose_spec.2

def branch : Branch t where
  b i := (A.seq i).pos
  root := A.root
  inc := strictMono_nat_of_lt_succ fun i => linkLt (A.link i)
  cofinal n := ⟨n,(strictMono_nat_of_lt_succ (f := fun i => (A.seq i).pos)
    fun i => linkLt (A.link i)).id_le n⟩
  f := A.edge
  link := A.link

abbrev C := A.branch.chain

theorem along (i x) : A.C.ι (i+1) (A.edge i x) = A.C.ι i x := by
  have e := A.C.move (Nat.le_succ i) x
  change A.C.ι (i+1) (A.branch.move _ x) = _ at e
  rw [Branch.move_next _ (le_refl i), Branch.move_self] at e
  exact e

def atPos (n : ℕ) (s : A.State) (e : A.seq n = s) (x : (t.M s.pos).X) :=
  A.C.ι n (tr (congrArg (fun r : A.State => t.M r.pos) e.symm) x)

theorem hit (n : ℕ) :
    ∃ m, n < m ∧ ∃ e : A.seq m = A.start ((A.seq n).idx+1),
      ∀ x, A.atPos m _ e ((A.seq n).f x) = A.C.ι n x := by
  rcases A.adv n with ⟨e,r,h⟩|⟨e,h⟩
  · refine ⟨n+1,by omega,r,fun x => ?_⟩
    rw [← h x]
    unfold atPos
    have aux {S T : Stage.{u}} (u : S = T) (v : T = S) (y : S.X) :
        tr v (tr u y) = y := by cases u; rfl
    erw [aux]
    exact A.along n x
  · obtain ⟨m,lt,r,j⟩ := hit (n+1)
    refine ⟨m,by omega,r.trans (congrArg (fun i => A.start (i+1)) e),fun x => ?_⟩
    rw [← h x, ← A.along n x, ← j]
    generalize (A.seq (n+1)).f (A.edge n x) = y
    exact (show ∀ (i k) (eq : i = k) (u : A.seq m = A.start (i+1))
      (y : (t.M (A.a (i+1))).X), A.atPos m _ (u.trans (congrArg (fun l => A.start (l+1)) eq))
        (tr (congrArg (fun l => t.M (A.a (l+1))) eq) y) = A.atPos m _ u y from
      fun i k eq => by cases eq; intros; rfl) _ _ e r y
termination_by A.a ((A.seq n).idx+1) - (A.seq n).pos
decreasing_by
  have l := (A.seq (n+1)).lt
  have g := linkLt (A.link n)
  rw [e] at l ⊢
  omega

theorem hitFrom (n) (s : A.State) (u : A.seq n = s) :
    ∃ m, n < m ∧ ∃ e : A.seq m = A.start (s.idx+1),
      ∀ x, A.atPos m _ e (s.f x) = A.atPos n _ u x := by
  subst s
  exact A.hit n

def times : ∀ i, {n // A.seq n = A.start i}
  | 0 => ⟨0,rfl⟩
  | i+1 =>
    let v := times i
    let h := A.hitFrom v.val _ v.property
    ⟨h.choose,h.choose_spec.2.choose⟩

def m (i : ℕ) := (A.times i).val
theorem strict : StrictMono A.m := strictMono_nat_of_lt_succ fun i =>
  (A.hitFrom (A.m i) _ (A.times i).property).choose_spec.1
theorem pos (i) : A.branch.b (A.m i) = A.a i := congrArg State.pos (A.times i).property

def point (i : ℕ) (x : (t.M (A.a i)).X) := A.atPos (A.m i) _ (A.times i).property x

theorem commute (i x) : A.point (i+1) (A.g i x) = A.point i x :=
  (A.hitFrom (A.m i) _ (A.times i).property).choose_spec.2.choose_spec x

theorem rangePoint (i) (y : A.C.M (A.m i)) : ∃ x, A.point i x = A.C.ι (A.m i) y := by
  refine ⟨tr (congrArg t.M (A.pos i)) y,?_⟩
  apply congrArg (A.C.ι (A.m i))
  exact (show ∀ {S T : Stage.{u}} (e : S = T) (x : S.X), tr e.symm (tr e x) = x from
    by intro S T e; cases e; intro; rfl) (congrArg t.M (A.pos i)) y

theorem cover (y : A.C.Limit) : ∃ i x, A.point i x = y := by
  induction y using Quot.inductionOn with
  | _ z =>
    obtain ⟨x,h⟩ := A.rangePoint z.1 (A.C.j (A.strict.id_le _) z.2)
    exact ⟨_,x,h.trans (A.C.move _ _)⟩

theorem reflects (i) (x y : (t.M (A.a i)).X) :
    (A.point i x = A.point i y ↔ x = y) ∧
    (A.C.edge (A.point i x) (A.point i y) ↔ (t.M (A.a i)).r x y) := by
  have aux {S T : Stage.{u}} (e : S = T) (x y : S.X) :
      (tr e x = tr e y ↔ x = y) ∧ (T.r (tr e x) (tr e y) ↔ S.r x y) := by
    cases e; exact ⟨Iff.rfl,Iff.rfl⟩
  have h := aux (congrArg t.M (A.pos i).symm) x y
  exact ⟨(A.C.inj _).eq_iff.trans h.1,(A.C.edge_ι _ _ _).trans h.2⟩
end Schedule

open BranchLimit in
theorem identify (C D : Chain.{u}) (p : ∀ i, C.M i → D.Limit)
    (cov : ∀ y, ∃ i x, p i x = y)
    (comm : ∀ {i j} (h : i ≤ j) x, p j (C.j h x) = p i x)
    (ref : ∀ i x y, (p i x = p i y ↔ x = y) ∧ (D.edge (p i x) (p i y) ↔ C.E i x y)) :
    ∃ F : C.Limit ≃ D.Limit, (∀ x y, C.edge x y ↔ D.edge (F x) (F y)) ∧
      ∀ i x, F (C.ι i x) = p i x := by
  let F : C.Limit → D.Limit := Quot.lift (fun z : C.Tag => p z.1 z.2) (by
    rintro x y ⟨k,h,g,e⟩
    exact (comm h _).symm.trans ((congrArg (p k) e).trans (comm g _)))
  have both (x y) : (F x = F y ↔ x = y) ∧ (D.edge (F x) (F y) ↔ C.edge x y) := by
    induction x using Quot.inductionOn with
    | _ a =>
      induction y using Quot.inductionOn with
      | _ b =>
        let k := max a.1 b.1
        have h : a.1 ≤ k := le_max_left _ _
        have g : b.1 ≤ k := le_max_right _ _
        change (p _ a.2 = p _ b.2 ↔ C.ι _ a.2 = C.ι _ b.2) ∧
          (D.edge (p _ a.2) (p _ b.2) ↔ C.edge (C.ι _ a.2) (C.ι _ b.2))
        rw [← comm h, ← comm g, ← C.move h, ← C.move g, C.edge_ι, (C.inj k).eq_iff]
        exact ref _ _ _
  have bij : Function.Bijective F := by
    refine ⟨fun x y => (both x y).1.mp,fun y => ?_⟩
    obtain ⟨i,x,h⟩ := cov y
    exact ⟨C.ι i x,h⟩
  exact ⟨Equiv.ofBijective F bij,fun x y => (both x y).2.symm,fun _ _ => rfl⟩

theorem laws (p : Branch t) : Laws p :=
  ⟨fun i => congrFun (p.move_self i),fun h g => p.move_comp h g,fun h => p.move_elem h⟩

theorem liftBranch (B : Blocks t) (p : Branch B.tree) : Lift B p := by
  let A : Schedule t := ⟨B.first ∘ p.b,by simp [p.root,B.zero],B.inc.comp p.inc,
    p.f,fun i => B.expandLink (p.link i)⟩
  have comm {i j} (h : i ≤ j) (x : p.chain.M i) :
      A.point j (p.move h x) = A.point i x := by
    induction h with
    | refl => rw [Branch.move_self]; rfl
    | @step j h ih =>
      rw [Branch.move_next p h]
      exact (A.commute j _).trans ih
  obtain ⟨F,r,e⟩ := identify p.chain A.C A.point A.cover (fun h => comm h) A.reflects
  exact ⟨A.branch,A.m,A.strict,A.pos,laws p,laws A.branch,F,r,e⟩

theorem compress : Expected.compress.{u} := by
  intro t hn hm h
  obtain ⟨B⟩ := partition t h
  obtain ⟨a,b⟩ := B.valid hn hm
  exact ⟨B,a,b,fun x hx => ⟨fun i => hx.1 _,fun i j f r l =>
    hx.2 _ _ _ (B.expand r) (B.inc l)⟩,liftBranch B⟩

theorem reachable (t : OmegaTree.{u}) (n : ℕ) : ∃ f, Route t 0 n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨id,.nil _⟩
    | succ n =>
      obtain ⟨f,r⟩ := ih _ (Nat.lt_succ_of_le (bound (t.step n trivial)))
      exact ⟨_,r.append (g := (t.step n trivial).map)
        (Route.cons (g := id) (.step n trivial) (.nil _))⟩

theorem padLink {f} (l : t.Link i j f) (h : ¬ Used t (j-1)) :
    i+1 = j ∧ Function.Surjective f := by
  cases l with
  | step n u =>
    obtain ⟨e,p,q,m⟩ := padData (t.step n u) fun b d => h ⟨b,u,d⟩
    rw [m]
    exact ⟨congrArg Nat.succ e,(show ∀ {S T : Stage.{u}} (a : S = T), Function.Surjective (tr a)
      by intro S T a; cases a; exact Function.surjective_id) _⟩

theorem tail : Expected.tail.{u} := by
  intro t N h
  obtain ⟨f,r⟩ := reachable t (N+1)
  let a : ℕ → ℕ
    | 0 => 0
    | k+1 => N+1+k
  have inc : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro i
    cases i <;> simp [a]
  have ex (i) : ∃ g, Route t (a i) (a (i+1)) g := by
    cases i with
    | zero => exact ⟨f,r⟩
    | succ k =>
      obtain ⟨e,l⟩ := pad (h (N+1+k) (by omega))
      exact ⟨tr e,Route.cons (g := id) l (.nil _)⟩
  let A : Schedule t := ⟨a,rfl,inc,fun i => (ex i).choose,fun i => (ex i).choose_spec⟩
  let q := A.branch
  have pos (k) : q.b (A.m (k+1)) = N+1+k := A.pos _
  have ms (k) : A.m (k+1) = A.m 1 + k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have l : A.m (k+1) < A.m (k+1+1) := A.strict (by omega)
      have u : A.m (k+1+1) ≤ A.m (k+1)+1 := by
        apply q.inc.le_iff_le.mp
        have b : q.b (A.m (k+1)) < q.b (A.m (k+1)+1) := q.inc (by omega)
        rw [pos k] at b
        rw [pos]
        omega
      omega
  let i := A.m 1 - 1
  have mi : A.m 1 = i+1 := by
    have z : 1 ≤ A.m 1 := A.strict.id_le _
    unfold i
    omega
  have path (k) : q.b (i+k) = N+k := by
    cases k with
    | zero =>
      have b : q.b (i+1) = N+1 := mi ▸ pos 0
      have c := (padLink (q.link i) (h _ (by omega))).1
      exact Nat.succ.inj (c.trans b)
    | succ k =>
      have b := pos k
      rw [ms,mi] at b
      rw [show i+k.succ = i+1+k by omega,b]
      omega
  have surj (j) (l : i ≤ j) : Function.Surjective (q.chain.j l) := by
    induction l with
    | refl => exact fun x => ⟨x,q.chain.refl _ _⟩
    | @step j l ih =>
      have b : q.b i = N := path 0
      have c : q.b i < q.b (j+1) := q.inc (Nat.lt_succ_of_le l)
      have s := (padLink (q.link j) (h _ (by omega))).2
      intro y
      obtain ⟨x,rfl⟩ := s y
      obtain ⟨z,rfl⟩ := ih x
      exact ⟨z,by change q.move _ _ = _; rw [Branch.move_next q l]; rfl⟩
  refine ⟨q,i,laws q,path,⟨q.chain.inj i,?_⟩,q.chain.edge_ι i⟩
  intro y
  change q.chain.Limit at y
  induction y using Quot.inductionOn with
  | _ z =>
    let k := max i z.1
    have l : i ≤ k := le_max_left _ _
    have g : z.1 ≤ k := le_max_right _ _
    obtain ⟨x,e⟩ := surj _ l (q.chain.j g z.2)
    exact ⟨x,(q.chain.move l x).symm.trans
      ((congrArg (q.chain.ι k) e).trans (q.chain.move g _))⟩

end
end PC2D1.FND06.PadCompression
