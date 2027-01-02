import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Automorphism
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_03
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Analysis.Real.Cardinality
import Mathlib.GroupTheory.Perm.Cycle.Basic
namespace PC2D1.FND06.Automorphism
open Set
universe u v
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]

private theorem proj (P : Y → X → Prop)
    (h : MeasurableSet {p : Y × X | P p.1 p.2})
    (c : ∀ y, Set.Countable {x | P y x}) :
    MeasurableSet {y | ∃ x, P y x} :=
  (C05_03.uniformization _ h c).1

private theorem readMap (P : Y → X → Prop)
    (h : MeasurableSet {p : Y × X | P p.1 p.2})
    (u : ∀ y, ∃! x, P y x) : ∃ f : Y → X, Measurable f ∧ ∀ y, P y (f y) := by
  obtain ⟨_,g,hg,he⟩ := C05_03.uniformization _ h (fun y =>
    show Set.Countable {x | P y x} from
      (Set.Subsingleton.countable (fun _ ha _ hb => (u y).unique ha hb)))
  let j : Y → Spaces.dom {p : Y × X | P p.1 p.2} := fun y => ⟨y,(u y).exists⟩
  exact ⟨g ∘ j,hg.comp (measurable_id.subtype_mk),fun y => he (j y)⟩

private theorem labels (F : Setoid X) (b : MeasurableSet {p : X × X | F.r p.1 p.2})
    (c : ∀ x, Set.Finite {y | F.r x y}) :
    ∃ f : X → ℝ, Measurable f ∧ ∀ x y, F.r x y ↔ f x = f y := by
  obtain ⟨g,hg,ig⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let e := (PolishSpace.measurableEquivNatBoolOfNotCountable (α := ℝ)
    not_countable).symm
  let a := e ∘ g
  have ma : Measurable a := e.measurable.comp hg
  have ia : Function.Injective a := e.injective.comp ig
  let P := fun x y => F.r x y ∧ ¬ ∃ z, F.r x z ∧ a z < a y
  have mp : MeasurableSet {p : X × X | P p.1 p.2} := by
    refine b.inter (proj (fun p : X × X => fun z => F.r p.1 z ∧ a z < a p.2) ?_
      (fun p => (c p.1).countable.mono fun _ h => h.1)).compl
    exact (b.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (measurableSet_lt (ma.comp measurable_snd) (ma.comp (measurable_snd.comp measurable_fst)))
  have uniq {x y z} (hy : P x y) (hz : P x z) : y = z :=
    ia (le_antisymm (le_of_not_gt fun h => hy.2 ⟨z,hz.1,h⟩)
      (le_of_not_gt fun h => hz.2 ⟨y,hy.1,h⟩))
  obtain ⟨f,mf,hf⟩ := readMap P mp (by
    intro x
    obtain ⟨y,hy,hm⟩ := Set.exists_min_image _ a (c x) ⟨x,F.refl x⟩
    have h : P x y := ⟨hy,by rintro ⟨z,hz,lt⟩; exact lt.not_ge (hm z hz)⟩
    exact ⟨y,h,fun _ hz => uniq hz h⟩)
  refine ⟨a ∘ f,ma.comp mf,fun x y => ?_⟩
  simp only [Function.comp_apply, ia.eq_iff]
  constructor
  · intro h
    exact uniq (hf x) ⟨F.trans h (hf y).1,by
      rintro ⟨z,hz,lt⟩
      exact (hf y).2 ⟨z,F.trans (F.symm h) hz,lt⟩⟩
  · intro h
    exact F.trans (hf x).1 (h.symm ▸ F.symm (hf y).1)

structure Chain (E : Setoid X) where
  R : X → X → Prop
  borel : MeasurableSet {p : X × X | R p.1 p.2}
  sub : ∀ {x y}, R x y → E.r x y
  irr : ∀ x, ¬ R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  total : ∀ {x y}, E.r x y → x = y ∨ R x y ∨ R y x
  fin : ∀ {x y}, R x y → Set.Finite {z | R x z ∧ R z y}


/-- Compare the labels of the two blocks just before their first common stage. -/ 
private theorem build (F : ℕ → Setoid X)
    (zero : ∀ x y, (F 0).r x y ↔ x = y)
    (inc : ∀ n m, n ≤ m → ∀ x y, (F n).r x y → (F m).r x y)
    (b : ∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2})
    (c : ∀ n x, Set.Finite {y | (F n).r x y}) :
    ∃ E : Setoid X, (∀ x y, E.r x y ↔ ∃ n, (F n).r x y) ∧
      (∀ x, Set.Countable {y | E.r x y}) ∧ Nonempty (Chain E) := by
  let E : Setoid X := ⟨fun x y => ∃ n, (F n).r x y,
    ⟨fun x => ⟨0,(F 0).refl x⟩,by rintro x y ⟨n,h⟩; exact ⟨n,(F n).symm h⟩,by
      rintro x y z ⟨i,h⟩ ⟨j,k⟩
      exact ⟨max i j,(F _).trans (inc _ _ (le_max_left _ _) _ _ h)
        (inc _ _ (le_max_right _ _) _ _ k)⟩⟩⟩
  choose f mf hf using fun n => labels (F n) (b n) (c n)
  let R := fun x y => ∃ n, (F (n+1)).r x y ∧ f n x < f n y
  have join {x y z : X} {i j : ℕ}
      (a : (F (i+1)).r x y) (d : f i x < f i y)
      (g : (F (j+1)).r y z) (k : f j y < f j z) :
      (F (max i j+1)).r x z ∧ f (max i j) x < f (max i j) z := by
    refine ⟨(F _).trans (inc _ _ (by omega) _ _ a) (inc _ _ (by omega) _ _ g),?_⟩
    rcases lt_trichotomy i j with l|rfl|l
    · rw [max_eq_right l.le,(hf j x y).mp (inc _ _ l _ _ a)]
      exact k
    · simpa using d.trans k
    · rw [max_eq_left l.le,← (hf i y z).mp (inc _ _ l _ _ g)]
      exact d
  refine ⟨E,fun _ _ => Iff.rfl,?_,⟨⟨R,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro x
    exact (Set.countable_iUnion fun n => (c n x).countable).mono
      (by rintro y ⟨n,h⟩; exact mem_iUnion.mpr ⟨n,h⟩)
  · change MeasurableSet {p : X × X | ∃ n, (F (n+1)).r p.1 p.2 ∧ f n p.1 < f n p.2}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => (b (n+1)).inter
      (measurableSet_lt ((mf n).comp measurable_fst) ((mf n).comp measurable_snd))
  · rintro x y ⟨n,h,_⟩
    exact ⟨_,h⟩
  · rintro x ⟨n,_,h⟩
    exact lt_irrefl _ h
  · rintro x y z ⟨i,a,d⟩ ⟨j,g,k⟩
    exact ⟨_,join a d g k⟩
  · rintro x y ⟨n,h⟩
    induction n with
    | zero => exact .inl ((zero _ _).mp h)
    | succ n ih =>
      rcases lt_trichotomy (f n x) (f n y) with l|e|l
      · exact .inr (.inl ⟨n,h,l⟩)
      · exact ih ((hf n x y).mpr e)
      · exact .inr (.inr ⟨n,(F _).symm h,l⟩)
  · rintro x y ⟨n,h,_⟩
    apply (c (n+1) x).subset
    rintro z ⟨⟨i,a,d⟩,⟨j,g,k⟩⟩
    have lt : max i j < n+1 := lt_of_not_ge fun l =>
      (join a d g k).2.ne ((hf _ x y).mp (inc _ _ l _ _ h))
    exact inc _ (n+1) (by omega) _ _ a

namespace Chain
variable {E : Setoid X} (L : Chain E) {x y z : X}

def rev : Chain E where
  R x y := L.R y x
  borel := L.borel.preimage (measurable_snd.prodMk measurable_fst)
  sub h := E.symm (L.sub h)
  irr := L.irr
  trans a b := L.trans b a
  total h := L.total (E.symm h) |>.imp_left Eq.symm
  fin h := (L.fin h).subset fun _ k => k.symm

def step (x y : X) := L.R x y ∧ ¬ ∃ z, L.R x z ∧ L.R z y

def last (x : X) := ¬ ∃ y, L.R x y

def ends (x : X) := ∃ y, E.r x y ∧ L.last y

theorem ends_iff (h : E.r x y) : L.ends x ↔ L.ends y :=
  ⟨fun ⟨z,hz,k⟩ => ⟨z,E.trans (E.symm h) hz,k⟩,
   fun ⟨z,hz,k⟩ => ⟨z,E.trans h hz,k⟩⟩

theorem last_eq (h : E.r x y) (a : L.last x) (b : L.last y) : x = y := by
  rcases L.total h with e|l|l
  · exact e
  · exact (a ⟨_,l⟩).elim
  · exact (b ⟨_,l⟩).elim

theorem step_rev : L.rev.step y x ↔ L.step x y := by
  exact and_congr_right fun _ => not_congr (exists_congr fun _ => and_comm)

theorem step_eq (a : L.step x y) (b : L.step x z) : y = z := by
  rcases L.total (E.trans (E.symm (L.sub a.1)) (L.sub b.1)) with e|l|l
  · exact e
  · exact (b.2 ⟨_,a.1,l⟩).elim
  · exact (a.2 ⟨_,b.1,l⟩).elim

theorem walk {x y : X} {P : X → X → Prop} (base : ∀ a b, L.step a b → P a b)
    (join : ∀ a b c, P a b → P b c → P a c) (h : L.R x y) : P x y := by
  by_cases u : ∃ z, L.R x z ∧ L.R z y
  · obtain ⟨z,a,b⟩ := u
    exact join x z y (walk base join a) (walk base join b)
  · exact base x y ⟨h,u⟩
termination_by {z | L.R x z ∧ L.R z y}.ncard
decreasing_by
  · exact Set.ncard_lt_ncard ⟨fun _ k => ⟨k.1,L.trans k.2 b⟩,
      fun sub => L.irr z (sub (show L.R x z ∧ L.R z y from ⟨a,b⟩)).2⟩ (L.fin h)
  · exact Set.ncard_lt_ncard ⟨fun _ k => ⟨L.trans a k.1,k.2⟩,
      fun sub => L.irr z (sub (show L.R x z ∧ L.R z y from ⟨a,b⟩)).1⟩ (L.fin h)

theorem next_exists (h : ¬ L.last x) : ∃ y, L.step x y := by
  obtain ⟨y,k⟩ := not_not.mp h
  exact L.walk (P := fun a _ => ∃ b, L.step a b)
    (fun _ b s => ⟨b,s⟩) (fun _ _ _ p _ => p) k

variable (cnt : ∀ x, Set.Countable {y | E.r x y})
include cnt in
theorem mstep : MeasurableSet {p : X × X | L.step p.1 p.2} := by
  refine L.borel.inter (proj (fun p : X × X => fun z => L.R p.1 z ∧ L.R z p.2)
    ?_ (fun p => (cnt p.1).mono fun _ h => L.sub h.1)).compl
  exact (L.borel.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
    (L.borel.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

include cnt in
theorem mlast : MeasurableSet {x | L.last x} :=
  (proj L.R L.borel fun x => (cnt x).mono fun _ => L.sub).compl

variable (me : MeasurableSet {p : X × X | E.r p.1 p.2})
include cnt me in
theorem mends : MeasurableSet {x | L.ends x} :=
  proj _ (me.inter ((L.mlast cnt).preimage measurable_snd)) fun x =>
    (cnt x).mono fun _ h => h.1

end Chain

open Equiv.Perm
variable {E : Setoid X} {G H : X → X → Prop} {x y : X}

structure Good (E : Setoid X) (G : X → X → Prop) (x : X) : Prop where
  out : ∃! y, G x y
  inp : ∃! y, G y x
  conn : ∀ T : Equiv.Perm X, (∀ a b, E.r x a → G a b → T a = b) →
    ∀ y, E.r x y → T.SameCycle x y

structure Graph (E : Setoid X) (G : X → X → Prop) : Prop where
  sub : ∀ {x y}, G x y → E.r x y
  meas : MeasurableSet {p : X × X | G p.1 p.2}

theorem Good.transfer (g : Good E G x) (s : Graph E G) (t : Graph E H)
    (eq : ∀ a b, E.r x a → (G a b ↔ H a b)) : Good E H x := by
  constructor
  · simp_rw [← eq x _ (E.refl x)]
    exact g.out
  · have e (a) : G a x ↔ H a x :=
      ⟨fun h => (eq a x (E.symm (s.sub h))).mp h,fun h => (eq a x (E.symm (t.sub h))).mpr h⟩
    simp_rw [← e]
    exact g.inp
  · exact fun T h => g.conn T fun a b r k => h a b r ((eq a b r).mp k)

namespace Chain
variable (L : Chain E)
def wrap (x y : X) := L.step x y ∨ E.r x y ∧ L.last x ∧ L.rev.last y

theorem wrapGraph (cnt : ∀ x, Set.Countable {y | E.r x y})
    (me : MeasurableSet {p : X × X | E.r p.1 p.2}) : Graph E L.wrap := by
  constructor
  · rintro x y (h|h)
    · exact L.sub h.1
    · exact h.1
  · exact (L.mstep cnt).union (me.inter (((L.mlast cnt).preimage measurable_fst).inter
      ((L.rev.mlast cnt).preimage measurable_snd)))

theorem outWrap (h : L.ends x → L.rev.ends x) : ∃! y, L.wrap x y := by
  by_cases a : L.last x
  · obtain ⟨y,r,b⟩ := h ⟨x,E.refl _,a⟩
    refine ⟨y,.inr ⟨r,a,b⟩,?_⟩
    rintro z (s|⟨k,_,l⟩)
    · exact (a ⟨_,s.1⟩).elim
    · exact L.rev.last_eq (E.trans (E.symm k) r) l b
  · obtain ⟨y,s⟩ := L.next_exists a
    refine ⟨y,.inl s,?_⟩
    rintro z (t|t)
    · exact L.step_eq t s
    · exact (a t.2.1).elim

theorem wrapGood (h : L.ends x ↔ L.rev.ends x) : Good E L.wrap x := by
  refine ⟨L.outWrap h.mp,?_,?_⟩
  · have e (y) : L.wrap y x ↔ L.rev.wrap x y :=
      or_congr L.step_rev.symm (and_congr ⟨E.symm,E.symm⟩ and_comm)
    simp_rw [e]
    exact L.rev.outWrap h.mpr
  · intro T ht y r
    have aux {a b} (k : L.R a b) : E.r x a → T.SameCycle a b := by
      refine (L.walk (P := fun c d => E.r c d ∧ (E.r x c → T.SameCycle c d)) ?_ ?_ k).2
      · intro c d s
        refine ⟨L.sub s.1,fun u => ?_⟩
        rw [← ht c d u (.inl s)]
        exact (SameCycle.refl T c).apply_right
      · intro c d e i j
        exact ⟨E.trans i.1 j.1,fun u => (i.2 u).trans (j.2 (E.trans u i.1))⟩
    rcases L.total r with e|l|l
    · exact e.sameCycle T
    · exact aux l (E.refl _)
    · exact (aux l r).symm

/-- Distance from the first point, when there is one. -/
def dist : ℕ → X → Prop
  | 0, a => L.rev.last a
  | n+1, a => ∃ b, dist n b ∧ L.step b a

theorem mdist (cnt : ∀ x, Set.Countable {y | E.r x y}) (n : ℕ) :
    MeasurableSet {x | L.dist n x} := by
  induction n with
  | zero => exact L.rev.mlast cnt
  | succ n ih =>
    exact proj (fun a b => L.dist n b ∧ L.step b a)
      ((ih.preimage measurable_snd).inter
        ((L.mstep cnt).preimage (measurable_snd.prodMk measurable_fst)))
      fun a => (cnt a).mono fun _ h => E.symm (L.sub h.2.1)

theorem dist_unique {n m : ℕ} (a : L.dist n x) (b : L.dist m x) : n = m := by
  induction n generalizing x m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      obtain ⟨y,_,s⟩ := b
      exact False.elim ((show L.rev.last x from a) ⟨y,s.1⟩)
  | succ n ih =>
    obtain ⟨y,h,s⟩ := a
    cases m with
    | zero => exact False.elim ((show L.rev.last x from b) ⟨y,s.1⟩)
    | succ m =>
      obtain ⟨z,k,t⟩ := b
      have e := L.rev.step_eq (L.step_rev.mpr s) (L.step_rev.mpr t)
      subst z
      exact congrArg Nat.succ (ih h k)

theorem point_unique {n : ℕ} (h : E.r x y) (a : L.dist n x) (b : L.dist n y) : x = y := by
  induction n generalizing x y with
  | zero => exact L.rev.last_eq h a b
  | succ n ih =>
    obtain ⟨u,p,s⟩ := a
    obtain ⟨v,q,t⟩ := b
    have e := ih (E.trans (L.sub s.1) (E.trans h (E.symm (L.sub t.1)))) p q
    subst v
    exact L.step_eq s t

def coord (i : ℤ) (a : X) := L.dist (Equiv.intEquivNat i) a

theorem coord_unique {i j : ℤ} (a : L.coord i x) (b : L.coord j x) : i = j :=
  Equiv.intEquivNat.injective (L.dist_unique a b)

theorem coord_exists (h : L.rev.ends x) : ∃ i, L.coord i x := by
  obtain ⟨a,r,u⟩ := h
  suffices ∃ n, L.dist n x by
    obtain ⟨n,d⟩ := this
    exact ⟨Equiv.intEquivNat.symm n,by simpa [coord] using d⟩
  rcases L.total r with e|l|l
  · subst a
    exact ⟨0,u⟩
  · exact (u ⟨_,l⟩).elim
  · exact L.walk (P := fun b c => (∃ n, L.dist n b) → ∃ n, L.dist n c)
      (fun b c s ⟨n,d⟩ => ⟨n+1,b,d,s⟩) (fun _ _ _ f g => g ∘ f) l ⟨0,u⟩

theorem point_exists (h : L.rev.ends x) (k : ¬ L.ends x) (i : ℤ) :
    ∃ y, E.r x y ∧ L.coord i y := by
  unfold coord
  induction Equiv.intEquivNat i with
  | zero => exact h
  | succ n ih =>
    obtain ⟨a,r,d⟩ := ih
    obtain ⟨b,s⟩ := L.next_exists (fun t => k ⟨a,r,t⟩)
    exact ⟨b,E.trans r (L.sub s.1),a,d,s⟩

def ray (x y : X) := E.r x y ∧ ∃ i : ℤ, L.coord i x ∧ L.coord (i+1) y

theorem rayGraph (cnt : ∀ x, Set.Countable {y | E.r x y})
    (me : MeasurableSet {p : X × X | E.r p.1 p.2}) : Graph E L.ray := by
  refine ⟨fun h => h.1,?_⟩
  change MeasurableSet ({p : X × X | E.r p.1 p.2} ∩
    {p | ∃ i, L.coord i p.1 ∧ L.coord (i+1) p.2})
  rw [Set.ofPred_exists]
  exact me.inter (MeasurableSet.iUnion fun i =>
    ((L.mdist cnt (Equiv.intEquivNat i)).preimage measurable_fst).inter
      ((L.mdist cnt (Equiv.intEquivNat (i+1))).preimage measurable_snd))

theorem rayGood (h : L.rev.ends x) (k : ¬ L.ends x) : Good E L.ray x := by
  obtain ⟨i,d⟩ := L.coord_exists h
  constructor
  · obtain ⟨y,r,a⟩ := L.point_exists h k (i+1)
    refine ⟨y,⟨r,i,d,a⟩,?_⟩
    rintro z ⟨s,j,e,b⟩
    have := L.coord_unique d e
    subst j
    exact L.point_unique (E.trans (E.symm s) r) b a
  · obtain ⟨y,r,a⟩ := L.point_exists h k (i-1)
    refine ⟨y,⟨E.symm r,i-1,a,by simpa using d⟩,?_⟩
    rintro z ⟨s,j,e,b⟩
    have u := L.coord_unique d b
    have v : i-1 = j := by omega
    rw [v] at a
    exact L.point_unique (E.trans s r) e a
  · intro T ht y r
    choose f rf cf using L.point_exists h k
    have step (j : ℤ) : T (f j) = f (j+1) :=
      ht _ _ (rf j) ⟨E.trans (E.symm (rf j)) (rf _),j,cf _,cf _⟩
    have all (j : ℤ) : T.SameCycle (f 0) (f j) := by
      induction j using Int.induction_on with
      | zero => exact SameCycle.rfl
      | succ j ih =>
        rw [← step]
        exact ih.apply_right
      | pred j ih =>
        apply sameCycle_apply_right.mp
        rw [step, sub_add_cancel]
        exact ih
    obtain ⟨j,b⟩ := L.coord_exists ((L.rev.ends_iff r).mp h)
    rw [L.point_unique (rf i) d (cf i), L.point_unique (E.trans (E.symm r) (rf j)) b (cf j)]
    exact (all i).symm.trans (all j)

end Chain

def branch (P : X → Prop) (G H : X → X → Prop) (a b : X) :=
  (P a ∧ G a b) ∨ (¬ P a ∧ H a b)

theorem Graph.branchGraph {P : X → Prop} (g : Graph E G) (h : Graph E H)
    (m : MeasurableSet {a | P a}) : Graph E (branch P G H) := by
  refine ⟨?_,((m.preimage measurable_fst).inter g.meas).union
    ((m.compl.preimage measurable_fst).inter h.meas)⟩
  rintro a b (s|s)
  · exact g.sub s.2
  · exact h.sub s.2

theorem branchGood {P : X → Prop} (g : Graph E G) (h : Graph E H)
    (m : MeasurableSet {a | P a}) (inv : ∀ a b, E.r a b → (P a ↔ P b))
    (i : P x → Good E G x) (j : ¬ P x → Good E H x) : Good E (branch P G H) x := by
  by_cases u : P x
  · apply (i u).transfer g (g.branchGraph h m)
    intro a b r
    simp [branch,(inv x a r).mp u]
  · apply (j u).transfer h (g.branchGraph h m)
    intro a b r
    simp [branch,mt (inv x a r).mpr u]

/-- A class with just a final endpoint uses the ray construction in reverse order. -/
theorem Chain.assemble (L : Chain E) (cnt : ∀ x, Set.Countable {y | E.r x y})
    (me : MeasurableSet {p : X × X | E.r p.1 p.2}) :
    ∃ G, Graph E G ∧ ∀ x, Good E G x := by
  let P := fun a => L.rev.ends a ∧ ¬ L.ends a
  let Q := fun a => L.ends a ∧ ¬ L.rev.ends a
  have p : MeasurableSet {a | P a} := (L.rev.mends cnt me).inter (L.mends cnt me).compl
  have q : MeasurableSet {a | Q a} := (L.mends cnt me).inter (L.rev.mends cnt me).compl
  have ip : ∀ a b, E.r a b → (P a ↔ P b) :=
    fun _ _ r => and_congr (L.rev.ends_iff r) (not_congr (L.ends_iff r))
  have iq : ∀ a b, E.r a b → (Q a ↔ Q b) :=
    fun _ _ r => and_congr (L.ends_iff r) (not_congr (L.rev.ends_iff r))
  have g := L.rayGraph cnt me
  have j := L.rev.rayGraph cnt me
  have w := L.wrapGraph cnt me
  refine ⟨_,g.branchGraph (j.branchGraph w q) p,fun x =>
    branchGood g (j.branchGraph w q) p ip (fun h => L.rayGood h.1 h.2) fun a =>
    branchGood j w q iq (fun h => L.rev.rayGood h.1 h.2) fun b => L.wrapGood ?_⟩
  exact ⟨fun l => Classical.byContradiction fun u => b ⟨l,u⟩,fun r => Classical.byContradiction fun u => a ⟨r,u⟩⟩

theorem realize (g : Graph E G) (good : ∀ x, Good E G x) :
    ∃ T : Equiv.Perm X, Measurable T ∧ Measurable T.symm ∧
      ∀ x y, E.r x y ↔ T.SameCycle x y := by
  obtain ⟨f,mf,hf⟩ := readMap G g.meas (fun a => (good a).out)
  obtain ⟨u,mu,hu⟩ := readMap (fun a b => G b a)
    (g.meas.preimage (measurable_snd.prodMk measurable_fst)) (fun a => (good a).inp)
  let T : Equiv.Perm X := ⟨f,u,fun a => (good (f a)).inp.unique (hu _) (hf a),
    fun a => (good (u a)).out.unique (hf _) (hu a)⟩
  refine ⟨T,mf,mu,fun a b => ⟨(good a).conn T
    (fun c d _ k => (good c).out.unique (hf c) k) b,?_⟩⟩
  rintro ⟨i,rfl⟩
  induction i using Int.induction_on with
  | zero => simpa using E.refl a
  | succ i ih =>
    rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply]
    exact E.trans ih (g.sub (hf _))
  | pred i ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,Equiv.Perm.mul_apply]
    exact E.trans ih (E.symm (g.sub (hu _)))

theorem generator (F : ℕ → Setoid X)
    (zero : ∀ x y, (F 0).r x y ↔ x = y)
    (inc : ∀ n m, n ≤ m → ∀ x y, (F n).r x y → (F m).r x y)
    (b : ∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2})
    (c : ∀ n x, Set.Finite {y | (F n).r x y}) :
    ∃ T : Equiv.Perm X, Measurable T ∧ Measurable T.symm ∧
      ∀ x y, (∃ n, (F n).r x y) ↔ ∃ k : ℤ, (T ^ k) x = y := by
  obtain ⟨E,r,cnt,⟨L⟩⟩ := build F zero inc b c
  have m : MeasurableSet {p : X × X | E.r p.1 p.2} := by
    simp_rw [r,Set.ofPred_exists]
    exact MeasurableSet.iUnion b
  obtain ⟨G,g,h⟩ := L.assemble cnt m
  obtain ⟨T,mf,mu,k⟩ := realize g h
  exact ⟨T,mf,mu,fun x y => (r x y).symm.trans (k x y)⟩

end PC2D1.FND06.Automorphism
