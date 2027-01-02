import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EffectivePerfect
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FastCodes

namespace PC2D1.FND06.EffectivePerfect
open FND05 SequenceTrees Presented FastCodes MetricNames PrefixOpen RationalCodes
open C05_01 Lightface FND04.PairData FND04.Pair StringCodes Filter Topology
noncomputable section
universe u
set_option maxHeartbeats 1200000
variable {X : Type u} [t : TopologicalSpace X] (D : Data X)
open private small from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen

def cen (q : ℕ) := D.centers q.unpair.1
def rad (q : ℕ) := error (q.unpair.2+2)
/-- The next child q lies close to the parent center, inside a radius
determined by the previous sibling s. Its own radius is at most one
quarter of its distance from the parent center. -/
def Good (p s q : ℕ) : Prop :=
  letI := D.metric
  s.unpair.2 < q.unpair.2 ∧
  dist (cen D p) (cen D q) < error (s.unpair.2+3) ∧
  ¬ dist (cen D p) (cen D q) < error q.unpair.2

lemma pos (n) : 0 < error n := by unfold error; positivity
lemma anti : Antitone error := by
  intro a b h
  simpa [error,one_div] using one_div_pow_le_one_div_pow_of_le (show (1:ℝ) ≤ 2 by norm_num) h
lemma twice (n) : error n = 2 * error (n+1) := by
  simp only [error,pow_succ]; field_simp
variable (H : Perfect (Set.univ : Set X))
lemma nearby {Y : Type u} [MetricSpace Y] (a : ℕ → Y) (d : DenseRange a)
    (hp : Perfect (Set.univ : Set Y)) (x : Y) (R : ℝ) (hr : 0 < R) :
    ∃ i, 0 < dist x (a i) ∧ dist x (a i) < R := by
  obtain ⟨y,⟨hy,_⟩,hne⟩ := preperfect_iff_nhds.mp hp.acc x (Set.mem_univ _)
    _ (Metric.ball_mem_nhds _ hr)
  change dist y x < R at hy
  obtain ⟨i,hi⟩ := d.exists_dist_lt y (lt_min (dist_pos.mpr hne) (sub_pos.mpr hy))
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hi
  have ne : a i ≠ x := by intro he; rw [he] at ha; exact lt_irrefl _ ha
  exact ⟨i,dist_pos.mpr ne.symm,by linarith [dist_triangle x y (a i),dist_comm y x]⟩

include H in
lemma existsGood (p s : ℕ) : ∃ q, Good D p s q := by
  letI := D.metric
  have hp : @Perfect X D.metric.toUniformSpace.toTopologicalSpace Set.univ := by
    rw [D.compatible]; exact H
  obtain ⟨i,ha,hb⟩ := @nearby X D.metric D.centers D.dense hp (cen D p) _ (pos (s.unpair.2+3))
  obtain ⟨n,hn⟩ := small ha
  refine ⟨Nat.pair i (n+s.unpair.2+1),?_⟩
  simp only [Good,cen,Nat.unpair_pair]
  exact ⟨by omega,hb,not_lt.mpr ((anti (show n ≤ n+s.unpair.2+1 by omega)).trans hn.le)⟩

open Classical in
def pick (h : Perfect (Set.univ : Set X)) (p s : ℕ) := Nat.find (existsGood D h p s)

def row (h : Perfect (Set.univ : Set X)) (p : ℕ) : ℕ → ℕ
  | 0 => p
  | k+1 => pick D h p (row h p k)

def child (h : Perfect (Set.univ : Set X)) (p k : ℕ) := row D h p (k+1)

lemma good (p k) : Good D p (row D H p k) (child D H p k) := by
  classical
  exact Nat.find_spec (existsGood D H p (row D H p k))

lemma grows (p) : StrictMono (fun k => (row D H p k).unpair.2) :=
  strictMono_nat_of_lt_succ fun k => (good D H p k).1

lemma deeper (p k) : p.unpair.2 < (child D H p k).unpair.2 :=
  grows D H p (Nat.zero_lt_succ k)

def Inside (x : X) (p : ℕ) := Eligible D x (p.unpair.2+2) p.unpair.1

lemma nested (p k) :
    letI := D.metric
    dist (cen D p) (cen D (child D H p k)) + rad (child D H p k) < rad p := by
  letI := D.metric
  have a : p.unpair.2 ≤ (row D H p k).unpair.2 := (grows D H p).monotone (Nat.zero_le k)
  have b := deeper D H p k
  unfold rad
  have c := (good D H p k).2.1
  have d := anti (show p.unpair.2+3 ≤ (row D H p k).unpair.2+3 by omega)
  have e := anti (show p.unpair.2+3 ≤ (child D H p k).unpair.2+2 by omega)
  linarith [twice (p.unpair.2+2)]

lemma separate (p i j) (h : i < j) (x : X)
    (hi : Inside D x (child D H p i)) (hj : Inside D x (child D H p j)) : False := by
  letI := D.metric
  let q := child D H p i
  let r := child D H p j
  change dist (cen D q) x < error (q.unpair.2+2) at hi
  change dist (cen D r) x < error (r.unpair.2+2) at hj
  have a : q.unpair.2 ≤ (row D H p j).unpair.2 := (grows D H p).monotone h
  have b : q.unpair.2 < r.unpair.2 := grows D H p (Nat.succ_lt_succ h)
  have c : error q.unpair.2 ≤ dist (cen D p) (cen D q) := le_of_not_gt (good D H p i).2.2
  have d : dist (cen D p) (cen D r) < error (q.unpair.2+2) :=
    (good D H p j).2.1.trans_le (anti (by omega))
  have e := hj.trans_le (anti (show q.unpair.2+2 ≤ r.unpair.2+2 by omega))
  linarith [dist_triangle (cen D p) (cen D r) (cen D q), dist_triangle_right (cen D r) (cen D q) x,
    twice q.unpair.2, twice (q.unpair.2+1), pos (q.unpair.2+2)]

def walk (h : Perfect (Set.univ : Set X)) (y : Baire) : ℕ → ℕ
  | 0 => 0
  | n+1 => child D h (walk h y n) (y n)

lemma walkBound (y : Baire) (n) : rad (walk D H y n) ≤ error n := by
  have h : StrictMono (fun i => (walk D H y i).unpair.2) :=
    strictMono_nat_of_lt_succ fun i => deeper D H _ (y i)
  exact anti (le_trans (h.id_le n) (Nat.le_add_right _ _))

lemma below (y : Baire) {n m : ℕ} (hm : n ≤ m) :
    letI := D.metric
    dist (cen D (walk D H y n)) (cen D (walk D H y m)) + rad (walk D H y m) ≤
      rad (walk D H y n) := by
  letI := D.metric
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have e := nested D H (walk D H y m) (y m)
    rw [walk]
    linarith [dist_triangle (cen D (walk D H y n)) (cen D (walk D H y m))
      (cen D (child D H (walk D H y m) (y m)))]

lemma ancestor (y : Baire) {n m : ℕ} (hm : n ≤ m) {x}
    (hx : Inside D x (walk D H y m)) : Inside D x (walk D H y n) := by
  letI := D.metric
  change dist (cen D (walk D H y m)) x < rad _ at hx
  change dist (cen D (walk D H y n)) x < rad _
  linarith [below D H y hm,dist_triangle (cen D (walk D H y n)) (cen D (walk D H y m)) x]

def Along (h : Perfect (Set.univ : Set X)) (y : Baire) (x : X) :=
  ∀ n, Inside D x (walk D h y n)

lemma branch (y : Baire) : ∃ x, Along D H y x := by
  letI := D.metric
  let w := walk D H y
  let p : Baire := fun i => (w i).unpair.1
  have hc : coherent D .arbitrary p := by
    refine ⟨fun i => ⟨p i,rfl⟩,?_⟩
    intro i a j b ha hb
    change p i = a at ha
    change p j = b at hb
    subst a b
    change dist (cen D (w i)) (cen D (w j)) < error i + error j
    have lt (k l) (h : k ≤ l) : dist (cen D (w k)) (cen D (w l)) < error k + error l := by
      have he : dist (cen D (w k)) (cen D (w l)) + rad (w l) ≤ error k :=
        (below D H y h).trans (walkBound D H y k)
      linarith [pos l,show 0 < rad (w l) from pos _]
    rcases le_total i j with h|h
    · exact lt i j h
    · rw [dist_comm,add_comm]; exact lt j i h
  obtain ⟨x,hx⟩ := limitPoint D hc
  have bound (i) : dist (cen D (w i)) x ≤ rad (w i) := by
    have v := tendsto_const_nhds (x := rad (w i)) |>.add limError
    rw [add_zero] at v
    apply le_of_tendsto_of_tendsto tendsto_const_nhds v
    filter_upwards [eventually_ge_atTop i] with j hj
    have b : dist (cen D (w i)) (cen D (w j)) + rad (w j) ≤ rad (w i) := below D H y hj
    have a : dist (cen D (w j)) x ≤ error j := hx j (p j) rfl
    linarith [dist_triangle (cen D (w i)) (cen D (w j)) x,show 0 < rad (w j) from pos _]
  refine ⟨x,fun n => ?_⟩
  have e : dist (cen D (w n)) (cen D (w (n+1))) + rad (w (n+1)) < rad (w n) :=
    nested D H (w n) (y n)
  exact lt_of_le_of_lt (dist_triangle _ (cen D (w (n+1))) _)
    (lt_of_le_of_lt (add_le_add le_rfl (bound (n+1))) e)

lemma along_unique {y x z} (a : Along D H y x) (b : Along D H y z) : x = z := by
  letI := D.metric
  by_contra ne
  obtain ⟨n,hn⟩ := small (half_pos (dist_pos.mpr ne))
  let c := cen D (walk D H y n)
  have ha : dist c x < error n := lt_of_lt_of_le (a n) (walkBound D H y n)
  have hb : dist c z < error n := lt_of_lt_of_le (b n) (walkBound D H y n)
  linarith [dist_triangle_left x z c]

lemma tabulate (y : Baire) (n : ℕ) : ∃ u, ∀ i ≤ n, read u i = y i := by
  refine ⟨StringCodes.code ((List.range (n+1)).map y),fun i hi => ?_⟩
  simp [read_code,List.getD,List.getElem?_range (show i < n+1 by omega)]

lemma agree {y z : Baire} {n} (e : ∀ i < n, y i = z i) :
    walk D H y n = walk D H z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,walk,ih (fun i hi => e i (by omega)),e n (by omega)]

lemma sameDigit {x y z n}
    (a : Inside D x (walk D H y (n+1))) (b : Inside D x (walk D H z (n+1))) :
    y n = z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := agree D H (y := y) (z := z) (n := n) fun i hi =>
      ih i hi (ancestor D H y (by omega) a) (ancestor D H z (by omega) b)
    rw [walk,he] at a
    rw [walk] at b
    rcases lt_trichotomy (y n) (z n) with h|h|h
    · exact (separate D H _ _ _ h x a b).elim
    · exact h
    · exact (separate D H _ _ _ h x b a).elim

def Digit (h : Perfect (Set.univ : Set X)) (p : Baire) (n k : ℕ) :=
  ∃ u q, read u n = k ∧ walk D h (read u) (n+1) = q ∧
    hitBall D .canon p (dyBall q.unpair.1 (q.unpair.2+2))

lemma digit_iff (x : X) (n k) : Digit D H (canonical D x) n k ↔
    ∃ y, y n = k ∧ Inside D x (walk D H y (n+1)) := by
  have E (q : ℕ) : hitBall D .canon (canonical D x) (dyBall q.unpair.1 (q.unpair.2+2)) ↔
      Inside D x q := by
    have h : Names D .canon (canonical D x) x := rfl
    rw [hit_iff D (total h) (x := x) (fun _ _ s => (sound h s).le),← diag]
    exact dy D x _ _
  constructor
  · rintro ⟨u,_,a,rfl,b⟩
    exact ⟨_,a,(E _).mp b⟩
  · rintro ⟨y,rfl,b⟩
    obtain ⟨u,hu⟩ := tabulate y n
    exact ⟨u,_,hu n le_rfl,agree D H (fun i hi => hu i (by omega)),(E _).mpr b⟩

lemma digits (x : X) (y : Baire) :
    (∀ n, Digit D H (canonical D x) n (y n)) ↔ Along D H y x := by
  simp only [digit_iff]
  constructor
  · intro h n
    obtain ⟨z,_,hz⟩ := h n
    have e : walk D H y n = walk D H z n := by
      apply agree
      intro i hi
      obtain ⟨v,hv,a⟩ := h i
      rw [← hv]
      exact sameDigit D H a (ancestor D H z (by omega) hz)
    rw [e]
    exact ancestor D H z (by omega) hz
  · exact fun h n => ⟨y,rfl,h _⟩

variable {m r : ℕ} {f g b : Args m r → ℕ}
lemma addN (h : N none f) (i : ℕ) : N none (fun a => f a + i) :=
  h.bin (C.const _ i) Primrec.nat_add
lemma fstN (h : N none f) : N none (fun a => (f a).unpair.1) :=
  h.map (Primrec.fst.comp Primrec.unpair)
lemma sndN (h : N none f) : N none (fun a => (f a).unpair.2) :=
  h.map (Primrec.snd.comp Primrec.unpair)

lemma iterA (v : ℕ → ℕ → ℕ) (step : ℕ → ℕ → ℕ → ℕ)
    (ev : ∀ p i, v p (i+1) = step p i (v p i))
    (base : ∀ {m r} {p : Args m r → ℕ}, N none p → N none (fun a => v (p a) 0))
    (next : ∀ {m r} {p i s q : Args m r → ℕ}, N none p → N none i → N none s → N none q →
      A none (fun a => step (p a) (i a) (s a) = q a))
    (u : N none f) (w : N none g) (z : N none b) :
    A none (fun a => v (f a) (g a) = b a) := by
  let T (p n q : ℕ) := ∃ l, read l 0 = v p 0 ∧ read l n = q ∧
    ∀ i, i < n → step p i (read l i) = read l (i+1)
  have e (p n q) : T p n q ↔ v p n = q := by
    constructor
    · rintro ⟨l,h0,hq,hs⟩
      have h (i) (hi : i ≤ n) : v p i = read l i := by
        induction i with
        | zero => exact h0.symm
        | succ i ih => rw [ev,ih (by omega),hs i hi]
      exact (h n le_rfl).trans hq
    · rintro rfl
      obtain ⟨l,h⟩ := tabulate (v p) n
      refine ⟨l,h 0 (by omega),h n le_rfl,fun i hi => ?_⟩
      rw [h i hi.le,h (i+1) hi,ev]
  refine A.iff (P := fun a => T (f a) (g a) (b a)) ?_ fun a => e _ _ _
  unfold T
  apply exA
  refine (relA Primrec.eq (hdHead.bin (C.const _ 0) read_pr) (base (up u))).and ?_
  refine (relA Primrec.eq (hdHead.bin (up w) read_pr) (up z)).and ?_
  apply allA
  exact (relA Primrec.nat_lt hdHead (up (up w))).imp
    (next (up (up u)) hdHead ((up hdHead).bin hdHead read_pr)
      ((up hdHead).bin (addN hdHead 1) read_pr))

variable (R : Recursive none D)
include R in
lemma dyA (u : N none f) (v : N none g) (w : N none b) :
    A none (fun a => @dist X D.metric.toDist (cen D (f a)) (cen D (g a)) < error (b a)) := by
  apply (centerA D (.inl R) (fstN u) (fstN v) (w.map dyadicTheorem.2.2.1)).iff
  intro a
  simp [cen,rat_code,error]

include R in
lemma goodA (u : N none f) (v : N none g) (w : N none b) :
    A none (fun a => Good D (f a) (g a) (b a)) :=
  (relA Primrec.nat_lt (sndN v) (sndN w)).and
    ((dyA D R u w (addN (sndN v) 3)).and (dyA D R u w (sndN w)).not)

include R in
lemma pickA (u : N none f) (v : N none g) (w : N none b) :
    A none (fun a => pick D H (f a) (g a) = b a) := by
  classical
  refine A.iff (P := fun a => Good D (f a) (g a) (b a) ∧
    ∀ i, i < b a → ¬ Good D (f a) (g a) i) ?_ ?_
  · refine (goodA D R u v w).and ?_
    apply allA
    exact (relA Primrec.nat_lt hdHead (up w)).imp (goodA D R (up u) (up v) hdHead).not
  · intro a
    exact (Nat.find_eq_iff (existsGood D H (f a) (g a))).symm

include R in
lemma childA (u : N none f) (v : N none g) (w : N none b) :
    A none (fun a => child D H (f a) (g a) = b a) :=
  iterA (row D H) (fun p _ s => pick D H p s) (fun _ _ => rfl)
    (fun h => h) (fun p _ s q => pickA D H R p s q) u (addN v 1) w

include R in
lemma walkA (u : N none f) (v : N none g) (w : N none b) :
    A none (fun a => walk D H (read (f a)) (g a) = b a) :=
  iterA (fun p => walk D H (read p)) (fun p i s => child D H s (read p i))
    (fun _ _ => rfl) (fun _ => C.const _ 0)
    (fun p i s q => childA D H R s (p.bin i read_pr) q) u v w

include R in
lemma digitA (j : Fin r) (u : N none f) (v : N none g) :
    A none (fun a => Digit D H (a.2 j) (f a) (g a)) := by
  unfold Digit
  apply exA
  apply exA
  refine (relA Primrec.eq ((up hdHead).bin (up (up u)) read_pr) (up (up v))).and ?_
  exact (walkA D H R (up hdHead) (addN (up (up u)) 1) hdHead).and
    (hitA D (.inl R) .canon j ((fstN hdHead).bin (addN (sndN hdHead) 2) dyPR))

def emb (h : Perfect (Set.univ : Set X)) (y : Baire) := (branch D h y).choose

lemma emb_inj : Function.Injective (emb D H) := by
  intro y z e
  have a : Along D H y (emb D H y) := (branch D H y).choose_spec
  rw [e] at a
  funext n
  exact sameDigit D H (a (n+1)) ((branch D H z).choose_spec (n+1))

lemma canon_inj : Function.Injective (canonical D) := by
  intro x y e
  exact FastCodes.unique (D := D) (k := .canon) (p := canonical D y) (x := x) e rfl

def Matches (h : Perfect (Set.univ : Set X)) (p y : Baire) :=
  ∀ n, Digit D h p n (y n)

lemma matches_iff (x y) : Matches D H (canonical D x) y ↔ emb D H y = x := by
  rw [Matches,digits]
  exact ⟨along_unique D H (branch D H y).choose_spec,fun e => e ▸
    (show Along D H y (emb D H y) from (branch D H y).choose_spec)⟩

def Spare (h : Perfect (Set.univ : Set X)) (p : Baire) :=
  (∃ x, canonical D x = p) ∧ ¬ ∀ n, ∃ k, Digit D h p n k

lemma spare_iff (x) : Spare D H (canonical D x) ↔ x ∉ Set.range (emb D H) := by
  unfold Spare
  rw [and_iff_right (show ∃ z, canonical D z = canonical D x from ⟨x,rfl⟩)]
  apply not_congr
  constructor
  · intro h
    choose y hy using h
    exact ⟨y,(matches_iff D H x y).mp hy⟩
  · rintro ⟨y,hy⟩ n
    exact ⟨y n,(matches_iff D H x y).mpr hy n⟩

def rest (y : Baire) : Baire := fun i => y (i+1)
def put (n : ℕ) (p : Baire) : Baire := fun i => if i = 0 then n else p (i-1)
@[simp] lemma rest_put (n p) : rest (put n p) = p := by funext i; simp [rest,put]
@[simp] lemma put_zero (n p) : put n p 0 = n := rfl
@[simp] lemma put_rest (y : Baire) : put (y 0) (rest y) = y := by
  funext i
  cases i <;> simp [put,rest]

/-- For each canonical name p outside the embedded copy, shift the
branches with tail p up one first digit. This leaves (0,p) for the
point named by p. All other branches retain their original labels. -/
def Graph (h : Perfect (Set.univ : Set X)) (p y : Baire) :=
  (¬ Spare D h (rest y) ∧ Matches D h p y) ∨
  (Spare D h (rest y) ∧ ((y 0 = 0 ∧ p = rest y) ∨
    (y 0 ≠ 0 ∧ Matches D h p (put (y 0 - 1) (rest y)))))

open Classical in
lemma graph_emb (z y) : Graph D H (canonical D (emb D H z)) y ↔
    y = (if Spare D H (rest z) then put (z 0+1) (rest z) else z) := by
  classical
  simp only [Graph,matches_iff,(emb_inj D H).eq_iff]
  constructor
  · rintro (⟨h,rfl⟩|⟨h,⟨_,e⟩|⟨hn,rfl⟩⟩)
    · simp [h]
    · rw [← e,spare_iff] at h
      exact (h ⟨z,rfl⟩).elim
    · simp [h,Nat.sub_add_cancel (show 1 ≤ y 0 by omega)]
  · split
    · rename_i h
      rintro rfl
      simp [h]
    · rename_i h
      rintro rfl
      simp [h]

lemma graph_other (x) (h : x ∉ Set.range (emb D H)) (y) :
    Graph D H (canonical D x) y ↔ y = put 0 (canonical D x) := by
  simp only [Graph,matches_iff]
  constructor
  · rintro (⟨_,e⟩|⟨_,⟨hz,e⟩|⟨_,e⟩⟩)
    · exact (h ⟨_,e⟩).elim
    · rw [e,← hz,put_rest]
    · exact (h ⟨_,e⟩).elim
  · rintro rfl
    simp [spare_iff,h]

lemma graph_total (y) : ∃! x, Graph D H (canonical D x) y := by
  simp only [Graph,matches_iff]
  by_cases h : Spare D H (rest y)
  · by_cases z : y 0 = 0
    · obtain ⟨x,hx⟩ := h.1
      simp [h,z]
      exact ⟨x,hx,fun a ha => canon_inj D (ha.trans hx.symm)⟩
    · simp [h,z]
  · simp [h]

lemma equiv_graph : ∃ e : X ≃ Baire, ∀ x y, Graph D H (canonical D x) y ↔ e x = y := by
  classical
  have tot (x) : ∃! y, Graph D H (canonical D x) y := by
    by_cases hx : x ∈ Set.range (emb D H)
    · obtain ⟨z,rfl⟩ := hx
      simp only [graph_emb]
      exact ⟨_,rfl,fun _ e => e⟩
    · simp only [graph_other D H x hx]
      exact ⟨_,rfl,fun _ e => e⟩
  choose f hf using fun x => (tot x).exists
  choose g hg using fun y => (graph_total D H y).exists
  let e : X ≃ Baire := ⟨f,g,fun x => (graph_total D H _).unique (hg _) (hf x),
    fun y => (tot _).unique (hf _) (hg y)⟩
  exact ⟨e,fun x y => ⟨fun h => (tot x).unique (hf x) h,fun h => h ▸ hf x⟩⟩

lemma orA {P Q : Args m r → Prop} (a : A none P) (b : A none Q) :
    A none (fun t => P t ∨ Q t) :=
  (a.not.and b.not).not.iff fun _ => by tauto

include R in
lemma spareA : A (m := 0) (r := 1) none (fun a => Spare D H (a.2 0)) := by
  unfold Spare
  apply A.and
  · exact (FastCodes.arithmetic none D (.inl R) .canon .canon).1
  · apply A.not
    apply allA
    apply exA
    exact digitA D H R 0 (up hdHead) hdHead

include R in
lemma restA : A (m := 0) (r := 2) none (fun a => Spare D H (rest (a.2 0))) := by
  have hr : RC (ctx none 0 2) (fun a => rest (a.2 0)) := by
    let E := ctx none 0 2
    have h : RC E.more (fun a => a.1.2 0) :=
      (parts none 0 2 0).pull Prod.fst (fun _ => rfl) (C.input E).lift
    exact h.atIndex ((C.last E).bin (C.const _ 1) Primrec.nat_add)
  exact arithSub (m := 0) (r := 2) (P := fun (_ : Numbers 0) (x : Reals 1) => Spare D H (x 0))
    (spareA D H R) Prod.fst (fun a _ => rest (a.2 0)) (C.input _) (combine fun _ => hr)

include R in
lemma graphA : A (m := 0) (r := 2) none (fun a => Graph D H (a.2 1) (a.2 0)) := by
  have s := restA D H R
  have h := (parts none 0 2 0).atIndex (C.const _ 0)
  have z := relA Primrec.eq h (C.const _ 0)
  have y := parts none 1 2 0
  unfold Graph
  apply orA
  · refine s.not.and ?_
    unfold Matches
    apply allA
    exact digitA D H R 1 hdHead (y.atIndex hdHead)
  · refine s.and (orA (z.and ?_) (z.not.and ?_))
    · simp only [funext_iff,rest]
      apply allA
      exact relA Primrec.eq ((parts none 1 2 1).atIndex hdHead) (y.atIndex (addN hdHead 1))
    · unfold Matches
      apply allA
      apply digitA D H R 1 hdHead
      have u := (up h).bin (C.const _ 1) Primrec.nat_sub
      exact hdHead.pick u (y.atIndex (addN (hdHead.bin (C.const _ 1) Primrec.nat_sub) 1))

theorem isomorphism : EffectivePerfect.Expected.isomorphism.{u} := by
  intro X t D R H
  obtain ⟨e,he⟩ := equiv_graph D H
  let G : Lightface.Relation 0 2 := fun _ a => Graph D H (a 1) (a 0)
  have ha : Arithmetic none G := graphA D H R
  exact ⟨e,G,⟨sigmaArith ha,sigmaArith (Arith.neg ha)⟩,he⟩

end
end PC2D1.FND06.EffectivePerfect
