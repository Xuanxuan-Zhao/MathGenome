import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D03_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GScanInvariant
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GScanCost
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace A056.GScan
open private pathSubset ordered detOK test line_eq sameXY support capped from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GScanInvariant
variable {f : Frame} {a b c p : E 2} {s : List (E 2)} {K : Set (E 2)}

private def side (f : Frame) (a b p : E 2) :=
  test f (slope f a b) a ≤ test f (slope f a b) p ∧
  (test f (slope f a b) a = test f (slope f a b) p → p ∈ segment ℝ a b)

private lemma strictSide {m n : ℝ} (h : m < n) (u : X f a < X f b) :
    test f n b - test f n a < test f m b - test f m a := by
  unfold test
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr u)]

private lemma edges (o : ordered f (b :: s)) (r : rising f (b :: s))
    (M : ℝ) (cap : capped f b M s) :
    (b :: s).IsChain (fun y x => X f x < X f y ∧ slope f x y ≤ M ∧
      ∀ p ∈ b :: s, side f x y p) := by
  induction s generalizing b M with
  | nil => simp
  | cons a s ih =>
    obtain ⟨hb, ot⟩ := List.pairwise_cons.mp o
    have u := hb a (by simp)
    change slope f a b ≤ M at cap
    obtain ⟨N, hn, rt, cn⟩ : ∃ N, N < slope f a b ∧ rising f (a :: s) ∧ capped f a N s := by
      cases s with
      | nil => exact ⟨_, sub_one_lt _, trivial, trivial⟩
      | cons c s => rw [rising] at r; exact ⟨_, r.1, r.2, le_rfl⟩
    have e := line_eq u
    apply List.isChain_cons_cons.mpr
    constructor
    · refine ⟨u, cap, List.forall_mem_cons.mpr ⟨⟨e.ge, fun _ => right_mem_segment ..⟩,
        List.forall_mem_cons.mpr ⟨⟨le_rfl, fun _ => left_mem_segment ..⟩, ?_⟩⟩⟩
      intro p hp
      have v := (List.pairwise_cons.mp ot).1 p hp
      have k := (support ot rt N cn).1 p (.tail _ hp)
      have l : test f (slope f a b) a < test f (slope f a b) p := by
        linarith [strictSide hn v]
      exact ⟨l.le, fun eq => (l.ne eq).elim⟩
    · apply (ih ot rt N cn).imp
      intro y x h
      obtain ⟨v, m, k⟩ := h
      have l : test f (slope f x y) x < test f (slope f x y) b := by
        linarith [strictSide (m.trans_lt hn) u, (k a (by simp)).1]
      exact ⟨v, m.trans (hn.le.trans cap),
        List.forall_mem_cons.mpr ⟨⟨l.le, fun eq => (l.ne eq).elim⟩, k⟩⟩

private lemma mix (f : Frame) (m i j : ℝ) (p q : E 2) :
    test f m (i • p + j • q) = i * test f m p + j * test f m q := by
  simp [test, X, Y]; ring

private lemma splitEq {i j x y z : ℝ} (hi : 0 < i) (hj : 0 < j) (h : i+j=1)
    (hx : z ≤ x) (hy : z ≤ y) (e : z = i*x+j*y) : z = x ∧ z = y := by
  constructor <;> nlinarith [mul_nonneg hi.le (sub_nonneg.mpr hx),
    mul_nonneg hj.le (sub_nonneg.mpr hy), congrArg (fun t => t*z) h]

private lemma convexSide (f : Frame) (a b : E 2) : Convex ℝ {p | side f a b p} := by
  intro p hp q hq i j hi hj h
  rcases hi.eq_or_lt with e|hi
  · subst i; simp at h; simpa [h] using hq
  rcases hj.eq_or_lt with e|hj
  · subst j; simp at h; simpa [h] using hp
  change side f a b p at hp
  change side f a b q at hq
  change side f a b _
  unfold side
  rw [mix]
  constructor
  · have t := add_le_add (mul_le_mul_of_nonneg_left hp.1 hi.le)
      (mul_le_mul_of_nonneg_left hq.1 hj.le)
    rwa [← add_mul, h, one_mul] at t
  · intro e
    obtain ⟨ep,eq⟩ := splitEq hi hj h hp.1 hq.1 e
    exact convex_segment a b (hp.2 ep) (hq.2 eq) hi.le hj.le h

private lemma segX (u : X f a < X f b) (h : p ∈ segment ℝ a b) :
    X f a ≤ X f p ∧ (X f a = X f p → p = a) := by
  obtain ⟨i,j,hi,hj,h,e⟩ := h
  have t : i * X f a + j * X f b = X f p := by
    rw [← e]; simp [X]
  have q : X f p = X f a + j * (X f b - X f a) := by
    rw [← t, show i = 1-j by linarith]; ring
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg hj (sub_nonneg.mpr u.le))).trans q.ge
  · intro he
    have z : j = 0 := by
      by_contra hne
      linarith [mul_pos (lt_of_le_of_ne hj (Ne.symm hne)) (sub_pos.mpr u)]
    subst j; simp at h; simpa [h] using e.symm

private def good (f : Frame) (K : Set (E 2)) (a b : E 2) :=
  exposedEdge K a b ∧ a ∈ K.extremePoints ℝ ∧ b ∈ K ∧ X f a < X f b

private lemma makeGood (d : detOK f) (cv : Convex ℝ K) (ha : a ∈ K) (hb : b ∈ K)
    (u : X f a < X f b) (k : ∀ p ∈ K, side f a b p) : good f K a b := by
  let m := slope f a b
  have pos := sub_pos.mpr u
  have idt (p : E 2) : turn a b p =
      (X f b - X f a) * (test f m p - test f m a) := by
    rw [← d]
    unfold m test slope
    field_simp [pos.ne']
    unfold X Y turn
    ring
  refine ⟨⟨fun e => u.ne (congrArg (X f) e), ?_, ?_⟩, ?_, hb, u⟩
  · intro p hp
    rw [idt]
    exact mul_nonneg pos.le (sub_nonneg.mpr (k p hp).1)
  · ext p
    simp only [Set.mem_ofPred_eq, idt, mul_eq_zero, pos.ne', false_or, sub_eq_zero]
    constructor
    · exact fun h => (k p h.1).2 h.2.symm
    · intro hp
      refine ⟨cv.segment_subset ha hb hp, ?_⟩
      obtain ⟨i,j,_,_,h,rfl⟩ := hp
      rw [mix, show test f m b = test f m a from line_eq u, ← add_mul, h, one_mul]
  · apply mem_extremePoints_iff_left.mpr
    refine ⟨ha, ?_⟩
    rintro p hp q hq ⟨i,j,hi,hj,h,e⟩
    have et : test f m a = i * test f m p + j * test f m q := by rw [← mix, e]
    obtain ⟨ep,eq⟩ := splitEq hi hj h (k p hp).1 (k q hq).1 et
    have vp := segX u ((k p hp).2 ep)
    have vq := segX u ((k q hq).2 eq)
    apply vp.2
    apply (splitEq hi hj h vp.1 vq.1 _).1
    rw [← e]; simp [X]

private lemma goodChain (d : detOK f) (cv : Convex ℝ K)
    (o : ordered f s) (r : rising f s) (hs : ∀ p ∈ s, p ∈ K)
    (liftP : ∀ q ∈ K, ∃ p ∈ path s, X f p = X f q ∧ Y f p ≤ Y f q) :
    s.IsChain (fun b a => good f K a b) := by
  cases s with
  | nil => simp
  | cons c s =>
    obtain ⟨M,hM⟩ : ∃ M, capped f c M s := by
      cases s with
      | nil => exact ⟨0,trivial⟩
      | cons a s => exact ⟨_,le_rfl⟩
    apply (edges o r M hM).imp_of_mem_imp
    rintro b a hb ha ⟨u,_,k⟩
    apply makeGood d cv (hs a ha) (hs b hb) u
    intro q hq
    obtain ⟨p,hp,ex,ey⟩ := liftP q hq
    have v : side f a b p := pathSubset (convexSide f a b) k hp
    have le : test f (slope f a b) p ≤ test f (slope f a b) q := by
      simp [test, ex, ey]
    refine ⟨v.1.trans le, fun eq => ?_⟩
    have e := le_antisymm le (eq ▸ v.1 : test f (slope f a b) q ≤ test f (slope f a b) p)
    have pq := sameXY ex (show Y f p = Y f q by simpa [test, ex] using e)
    exact pq ▸ v.2 (eq.trans e.symm)

private lemma onPath (hs : ∀ p ∈ s, p ∈ K) (hp : p ∈ K.extremePoints ℝ)
    (h : p ∈ path s) : p ∈ s := by
  induction s with
  | nil => simp [path] at h
  | cons b s ih =>
    cases s with
    | nil => simpa [path] using h
    | cons a s =>
      rw [path] at h
      rcases h with h|h
      · rcases (mem_extremePoints_iff_forall_segment.mp hp).2 a (hs a (by simp)) b
          (hs b (by simp)) h with rfl|rfl <;> simp
      · exact .tail _ (ih (fun x hx => hs x (.tail _ hx)) h)

private lemma vertical (ex : X f a = X f p) (ey : X f b = X f p)
    (u : Y f a ≤ Y f p) (v : Y f p ≤ Y f b) : p ∈ segment ℝ a b := by
  obtain ⟨i,j,hi,hj,h,e⟩ : Y f p ∈ segment ℝ (Y f a) (Y f b) := by
    rw [segment_eq_Icc (u.trans v)]; exact ⟨u,v⟩
  refine ⟨i,j,hi,hj,h,sameXY (f := f) ?_ ?_⟩
  · unfold X at *
    simp [ex,ey,← add_mul,h]
  · simpa [Y] using e

private lemma allVertices {g : Frame} {t : List (E 2)} (neg : ∀ p, g p = -f p) (cv : Convex ℝ K)
    (hs : ∀ p ∈ s, p ∈ K) (ht : ∀ p ∈ t, p ∈ K)
    (lo : ∀ q ∈ K, ∃ p ∈ path s, X f p = X f q ∧ Y f p ≤ Y f q)
    (up : ∀ q ∈ K, ∃ p ∈ path t, X g p = X g q ∧ Y g p ≤ Y g q)
    (hp : p ∈ K.extremePoints ℝ) : p ∈ s ∨ p ∈ t := by
  obtain ⟨a,ha,ex,u⟩ := lo p (extremePoints_subset hp)
  obtain ⟨b,hb,ey,v⟩ := up p (extremePoints_subset hp)
  have cvpath : a ∈ K ∧ b ∈ K := by
    exact ⟨pathSubset cv hs ha, pathSubset cv ht hb⟩
  have e : X f b = X f p := by simpa [X,neg] using ey
  have w : Y f p ≤ Y f b := by simpa [Y,neg] using v
  rcases (mem_extremePoints_iff_forall_segment.mp hp).2 a cvpath.1 b cvpath.2
    (vertical ex e u w) with rfl|rfl
  · exact Or.inl (onPath hs hp ha)
  · exact Or.inr (onPath ht hp hb)

private lemma outgoing (h : (s ++ [b]).IsChain (good f K)) (hp : p ∈ s) :
    ∃ q, good f K p q := by
  induction s with
  | nil => simp at hp
  | cons a s ih =>
    cases s with
    | nil => exact List.mem_singleton.mp hp ▸ ⟨b, List.isChain_pair.mp h⟩
    | cons c s =>
      obtain ⟨k,l⟩ := List.isChain_cons_cons.mp h
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨c,k⟩
      · exact ih l hp

private lemma separate {g : Frame} (neg : ∀ p, g p = -f p)
    (h : good f K p a) (k : good g K p b) : False := by
  have v : X f b < X f p := by simpa [X,neg] using k.2.2.2
  have z : turn p a b = 0 := by
    have e : turn p a b = -turn p b a := by unfold turn; ring
    linarith [h.1.2.1 b k.2.2.1, k.1.2.1 a h.2.2.1]
  have mem : b ∈ segment ℝ p a := by rw [← h.1.2.2]; exact ⟨k.2.2.1,z⟩
  exact v.not_ge (segX h.2.2.2 mem).1

private lemma bottom (c a : E 2) (s : List (E 2)) :
    ∃ t, trim c (s ++ [a]) = t ++ [a] := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons b s ih =>
    cases s with
    | nil =>
      simp only [List.cons_append,List.nil_append,trim]
      split
      · exact ih
      · exact ⟨[b],rfl⟩
    | cons d s =>
      simp only [List.cons_append,trim]
      split
      · exact ih
      · exact ⟨b::d::s,rfl⟩

private lemma ends (a b : E 2) (s : List (E 2)) :
    ∃ t, scan (a :: s ++ [b]) = (a :: t) ++ [b] := by
  have h : ∃ t, (a :: s).foldl push [] = t ++ [a] := by
    induction s using List.reverseRecOn with
    | nil => exact ⟨[],rfl⟩
    | append_singleton s c ih =>
      obtain ⟨t,ht⟩ := ih
      rw [← List.cons_append,List.foldl_append,ht]
      obtain ⟨u,hu⟩ := bottom c a t
      exact ⟨c::u, by simp [push,hu]⟩
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := bottom b a t
  exact ⟨u.reverse, by simp only [scan,List.foldl_append,ht,List.foldl_cons,List.foldl_nil,
    push,hu,List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append]⟩

private lemma same : samePoint a b ↔ a = b := by
  simp only [samePoint]
  split
  · rename_i h
    simp only [decide_eq_true_eq]
    constructor
    · intro e; ext i; fin_cases i <;> assumption
    · rintro rfl; rfl
  · rename_i h; simp; exact fun e => h (e ▸ rfl)

private lemma uniqMem (s : List (E 2)) (p : E 2) : p ∈ unique s ↔ p ∈ s := by
  induction s using unique.induct with
  | case1 a b s h ih =>
    rw [unique, ite_eq_left h, ih, same.mp h]
    simp
  | case2 a b s h ih =>
    rw [unique, ite_eq_right h, List.mem_cons,ih,← List.mem_cons]
  | case3 s h =>
    cases s with
    | nil => rfl
    | cons a s => cases s with
      | nil => rfl
      | cons b s => exact (h a b s rfl).elim

private lemma lex (a b : E 2) :
    lexLE a b ↔ a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 ≤ b 1 := by
  unfold lexLE
  split_ifs <;> simp_all

private lemma transLex (a b c : E 2) (h : lexLE a b) (k : lexLE b c) : lexLE a c := by
  rw [lex] at *
  rcases h with h|⟨h,i⟩ <;> rcases k with k|⟨k,j⟩
  · exact .inl (h.trans k)
  · exact .inl (h.trans_eq k)
  · exact .inl (h ▸ k)
  · exact .inr ⟨h.trans k,i.trans j⟩

private lemma totalLex (a b : E 2) : lexLE a b || lexLE b a := by
  simp only [Bool.or_eq_true,lex]
  rcases lt_trichotomy (a 0) (b 0) with h|h|h
  · exact .inl (.inl h)
  · rcases le_total (a 1) (b 1) with k|k
    · exact .inl (.inr ⟨h,k⟩)
    · exact .inr (.inr ⟨h.symm,k⟩)
  · exact .inr (.inl h)

private lemma sortedUnique (s : List (E 2)) (h : s.Pairwise (fun a b => lexLE a b)) :
    (unique s).Pairwise strictLex := by
  induction s using unique.induct with
  | case1 a b s e ih =>
    rw [unique,ite_eq_left e]
    exact ih (List.pairwise_cons.mp h).2
  | case2 a b s e ih =>
    rw [unique,ite_eq_right e]
    obtain ⟨k,r⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_,ih r⟩
    intro p hp
    have v : lexLE b p := by
      rcases List.mem_cons.mp ((uniqMem _ _).mp hp) with rfl|hp
      · simp [lex]
      · exact (List.pairwise_cons.mp r).1 p hp
    have u := k b (by simp)
    have ne := mt same.mpr e
    rw [lex] at v u
    unfold strictLex
    rcases u with u|⟨u,i⟩ <;> rcases v with v|⟨v,j⟩
    · exact .inl (u.trans v)
    · exact .inl (u.trans_eq v)
    · exact .inl (u.trans_lt v)
    · have lt := i.lt_of_ne (fun eq => ne (by ext l; fin_cases l <;> assumption))
      exact .inr ⟨u.trans v,lt.trans_le j⟩
  | case3 s hn =>
    cases s with
    | nil => simp [unique]
    | cons a s => cases s with
      | nil => simp [unique]
      | cons b s => exact (hn a b s rfl).elim

private lemma fullChain (d : detOK f) (inv : chainInvariant f s)
    (eq : K = convexHull ℝ {p | p ∈ s}) :
    (scan s).IsChain (good f K) ∧ (scan s).Nodup ∧
    (∀ p ∈ (scan s).reverse, p ∈ K) ∧
    (∀ q ∈ K, ∃ p ∈ path (scan s).reverse, X f p = X f q ∧ Y f p ≤ Y f q) := by
  subst K
  obtain ⟨sub,o,r,_,l⟩ := inv
  have hs : ∀ p ∈ (scan s).reverse, p ∈ convexHull ℝ {p | p ∈ s} :=
    fun _ h => subset_convexHull ℝ _ (sub.subset (List.mem_reverse.mp h))
  refine ⟨List.isChain_reverse.mp ?_, o.imp ?_,hs,l⟩
  · exact goodChain d (convex_convexHull ℝ _) (List.pairwise_reverse.mpr o) r hs l
  · exact fun h e => h.ne (congrArg (X f) e)

private def collinear (P : Set (E 2)) :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, turn a b c = 0

private def correct (P : Set (E 2)) (vs : List (E 2)) :=
  cyclicHull P vs ∧ (P = ∅ → vs = []) ∧ (∀ a, P = {a} → vs = [a]) ∧
    (collinear P → P.Nontrivial →
      ∃ a b, vs = [a,b] ∧ a ≠ b ∧ convexHull ℝ P = segment ℝ a b)

private lemma finish {P : Set (E 2)} (nd : (a :: b :: s).Nodup)
    (eq : {p | p ∈ a :: b :: s} = (convexHull ℝ P).extremePoints ℝ)
    (ch : ((a :: b :: s) ++ [a]).IsChain (exposedEdge (convexHull ℝ P))) :
    correct P (a :: b :: s) := by
  have edge := (List.isChain_cons_cons.mp ch).1
  have ne := edge.1
  have mem (p) (hp : p ∈ a :: b :: s) : p ∈ (convexHull ℝ P).extremePoints ℝ :=
    eq ▸ (show p ∈ {p | p ∈ a :: b :: s} from hp)
  have ha : a ∈ P := extremePoints_convexHull_subset (mem a (by simp))
  have hb : b ∈ P := extremePoints_convexHull_subset (mem b (by simp))
  have empty : P = ∅ → a :: b :: s = [] := by
    intro h; rw [h] at ha; contradiction
  have single : ∀ x, P = {x} → a :: b :: s = [x] := by
    intro x h; rw [h] at ha hb
    exact (ne ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)).elim
  cases s with
  | nil =>
    have rev : exposedEdge (convexHull ℝ P) b a := (List.isChain_cons_cons.mp ch).2 |> List.isChain_pair.mp
    have seg : convexHull ℝ P = segment ℝ a b := by
      rw [← edge.2.2]
      refine Set.Subset.antisymm (fun p hp => ⟨hp, ?_⟩) (fun _ h => h.1)
      have e : turn a b p = -turn b a p := by unfold turn; ring
      linarith [edge.2.1 p hp,rev.2.1 p hp]
    exact ⟨⟨nd,eq,ne,seg⟩,empty,single,fun _ _ => ⟨a,b,rfl,ne,seg⟩⟩
  | cons c s =>
    refine ⟨⟨nd,eq,ch⟩,empty,single,?_⟩
    intro col _
    have hc := mem c (by simp)
    have t : c ∈ segment ℝ a b := by
      rw [← edge.2.2]
      exact ⟨extremePoints_subset hc,col a ha b hb c (extremePoints_convexHull_subset hc)⟩
    rcases (mem_extremePoints_iff_forall_segment.mp hc).2 a (subset_convexHull ℝ P ha) b
      (subset_convexHull ℝ P hb) t with rfl|rfl <;> simp at nd

private lemma joinGood {P : Set (E 2)} {g : Frame} {t : List (E 2)}
    (neg : ∀ p, g p = -f p)
    (lo : ((a :: s) ++ [b]).IsChain (good f (convexHull ℝ P)))
    (up : ((b :: t) ++ [a]).IsChain (good g (convexHull ℝ P)))
    (nl : ((a :: s) ++ [b]).Nodup) (nu : ((b :: t) ++ [a]).Nodup)
    (cover : ∀ p ∈ (convexHull ℝ P).extremePoints ℝ,
      p ∈ (a :: s) ++ [b] ∨ p ∈ (b :: t) ++ [a]) :
    correct P ((a :: s) ++ (b :: t)) := by
  have nd : ((a :: s) ++ (b :: t)).Nodup := by
    refine List.nodup_append'.mpr ⟨(List.nodup_append'.mp nl).1,
      (List.nodup_append'.mp nu).1,?_⟩
    intro p hp hq
    obtain ⟨x,hx⟩ := outgoing lo hp
    obtain ⟨y,hy⟩ := outgoing up hq
    exact separate neg hx hy
  have eq : {p | p ∈ (a :: s) ++ (b :: t)} = (convexHull ℝ P).extremePoints ℝ := by
    ext p
    constructor
    · intro h
      rcases List.mem_append.mp h with h|h
      · exact (outgoing lo h).choose_spec.2.1
      · exact (outgoing up h).choose_spec.2.1
    · intro h
      have k := cover p h
      simp only [Set.mem_ofPred_eq,List.mem_append,List.mem_cons] at k ⊢
      tauto
  have ch : (((a :: s) ++ (b :: t)) ++ [a]).IsChain (exposedEdge (convexHull ℝ P)) := by
    rw [List.append_assoc,List.cons_append,List.cons_append]
    exact List.isChain_cons_split.mpr ⟨lo.imp (fun _ _ h => h.1),up.imp (fun _ _ h => h.1)⟩
  cases s with
  | nil => exact finish nd eq ch
  | cons c s => exact finish nd eq ch

private lemma joinSorted (s : List (E 2)) (ord : s.Pairwise strictLex) :
    correct {p | p ∈ s} (joinChains s) := by
  cases s with
  | nil => simp [correct, cyclicHull, joinChains, extremePoints_empty]
  | cons a s =>
    cases s using List.reverseRecOn with
    | nil => simp [correct, cyclicHull, joinChains, extremePoints_singleton]
    | append_singleton s b =>
      let ps := (a :: s) ++ [b]
      let K := convexHull ℝ {p | p ∈ ps}
      have j : joinChains ps = (scan ps).dropLast ++ (scan ps.reverse).dropLast := by
        unfold ps; cases s <;> rfl
      obtain ⟨_,_,_,f,g,hs,df,dg,_,il,iu⟩ := scanInvariant ps ord 1 one_pos
      obtain ⟨lo,nl,ml,cl⟩ := fullChain df.1 (il ps (by exact List.prefix_refl _)) (K := K) rfl
      have ke : K = convexHull ℝ {p | p ∈ ps.reverse} := by simp [K]
      obtain ⟨up,nu,mu,cu⟩ := fullChain dg.1 (iu ps.reverse (List.prefix_refl _)) ke
      have neg : ∀ p, g p = -f p := fun p => (hs p).2.2
      have cov (p) (hp : p ∈ K.extremePoints ℝ) :
          p ∈ scan ps ∨ p ∈ scan ps.reverse := by
        simpa only [List.mem_reverse] using
          allVertices neg (convex_convexHull ℝ _) ml mu cl cu hp
      obtain ⟨t,et⟩ := ends a b s
      change scan ps = _ at et
      obtain ⟨u,eu⟩ := ends b a s.reverse
      have er : ps.reverse = (b :: s.reverse) ++ [a] := by simp [ps]
      rw [← er] at eu
      change correct {p | p ∈ ps} (joinChains ps)
      rw [j,et,eu,List.dropLast_concat,List.dropLast_concat]
      rw [et] at lo nl
      rw [eu] at up nu
      simp only [et,eu] at cov
      exact joinGood neg lo up nl nu cov

private theorem scanCorrect (xs : List (E 2)) :
    (unique (sort xs)).Pairwise strictLex ∧ {p | p ∈ unique (sort xs)} = {p | p ∈ xs} ∧
    correct {p | p ∈ xs} (hull xs) := by
  have o := sortedUnique (sort xs) (List.pairwise_mergeSort transLex totalLex xs)
  have e : {p | p ∈ unique (sort xs)} = {p | p ∈ xs} := by
    ext p
    simp [uniqMem,sort]
  exact ⟨o,e,e ▸ joinSorted _ o⟩

theorem monotoneScan : A056.D03_04Spec.monotoneScan := by
  constructor
  · intro xs
    obtain ⟨o,e,h,empty,single,col⟩ := scanCorrect xs
    exact ⟨o,e,h,empty,single,col,GScanCost.listBound xs⟩
  · intro P n fin hn
    classical
    let xs := fin.toFinset.toList
    have nd : xs.Nodup := Finset.nodup_toList _
    have eq : {p | p ∈ xs} = P := by ext; simp [xs]
    refine ⟨xs,nd,eq,?_,GScanCost.setBound P n fin hn xs nd eq⟩
    rw [← eq]
    exact (scanCorrect xs).2.2.1

end A056.GScan
