import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.CantorGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Set
namespace PC2D1.TOP01.CantorGaps

theorem base : (∀ w : Word 0, retained w = Icc 0 1) ∧ preCantorSet 0 = Icc 0 1 := by
  simp [retained, left, width]

theorem intersection : cantorSet = (⋂ n, preCantorSet n) ∧
    cantorSet ⊆ Icc 0 1 ∧ IsClosed cantorSet :=
  ⟨rfl, cantorSet_subset_unitInterval, isClosed_cantorSet⟩

lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

lemma width_succ (n : ℕ) : width (n+1) = width n / 3 := by
  rw [width, width, pow_succ, div_div]

theorem lengths (i : Index) : hi i - lo i = width (i.1 + 1) ∧ lo i < hi i := by
  unfold lo hi
  constructor <;> linarith [width_pos (i.1 + 1)]

variable {n : ℕ}

private def branch (b : Bool) (x : ℝ) := ((if b then 2 else 0) + x) / 3

private lemma left_cons (b : Bool) (w : Word n) :
    left (Fin.cons b w) = branch b (left w) := by
  unfold left branch
  rw [Fin.sum_univ_succ, add_div, div_eq_mul_inv (∑ _ : Fin n, _), Finset.sum_mul]
  simp only [Fin.cons_zero, Fin.val_zero, zero_add, pow_one, Fin.cons_succ, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ _ (j.val + 1), ← div_div, div_eq_mul_inv _ (3 : ℝ)]

private lemma retained_cons (b : Bool) (w : Word n) :
    retained (Fin.cons b w) = branch b '' retained w := by
  ext x
  simp only [retained, left_cons, width_succ, mem_Icc, mem_image, branch]
  constructor
  · intro h
    exact ⟨3*x - (if b then 2 else 0), ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨y, hy, rfl⟩
    constructor <;> linarith

theorem stages (n : ℕ) : preCantorSet n = ⋃ w : Word n, retained w := by
  induction n with
  | zero => rw [preCantorSet_zero]; simp_rw [base.1]; exact (iUnion_const (ι := Word 0) _).symm
  | succ n ih =>
    have h : preCantorSet (n+1) =
        branch false '' preCantorSet n ∪ branch true '' preCantorSet n := by
      unfold branch
      simp [preCantorSet_succ]
    rw [h, ih, image_iUnion, image_iUnion]
    ext x
    simp only [mem_union, mem_iUnion, ← retained_cons]
    constructor
    · rintro (⟨w, hw⟩ | ⟨w, hw⟩) <;> exact ⟨_, hw⟩
    · rintro ⟨w, hw⟩
      rw [← Fin.cons_self_tail w] at hw
      cases hb : w 0
      · exact Or.inl ⟨Fin.tail w, by rwa [hb] at hw⟩
      · exact Or.inr ⟨Fin.tail w, by rwa [hb] at hw⟩

lemma left_snoc (w : Word n) (b : Bool) :
    left (Fin.snoc w b) = left w + (if b then 2 else 0) * width (n+1) := by
  unfold left
  rw [Fin.sum_univ_castSucc]
  simp [width, div_eq_mul_inv]

variable {x : ℝ}

lemma child_subset (w : Word n) (b : Bool) :
    retained (Fin.snoc w b) ⊆ retained w := by
  intro x hx
  cases b <;> simp [retained, left_snoc, width_succ] at hx ⊢ <;>
    constructor <;> linarith [width_pos n]

lemma unique_word (u v : Word n) (hu : x ∈ retained u) (hv : x ∈ retained v) : u = v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨a,b,rfl⟩ : ∃ (a : Word n) (b : Bool), Fin.snoc a b = u :=
      ⟨_, _, Fin.snoc_init_self u⟩
    obtain ⟨c,d,rfl⟩ : ∃ (c : Word n) (d : Bool), Fin.snoc c d = v :=
      ⟨_, _, Fin.snoc_init_self v⟩
    obtain rfl := ih a c (child_subset a b hu) (child_subset c d hv)
    cases b <;> cases d <;> first | rfl | (simp [retained, left_snoc] at hu hv; linarith [width_pos (n+1)])

theorem separated (n : ℕ) : Pairwise (fun u v : Word n => Disjoint (retained u) (retained v)) :=
  fun u v h => disjoint_left.mpr fun _ hu hv => h (unique_word u v hu hv)

lemma gap_parent (w : Word n) (hx : x ∈ gap ⟨n,w⟩) : x ∈ retained w := by
  simp [gap, lo, hi, width_succ, retained] at hx ⊢
  constructor <;> linarith [width_pos n]

lemma gap_removed (w : Word n) (hx : x ∈ gap ⟨n,w⟩) : x ∉ preCantorSet (n+1) := by
  rw [stages, mem_iUnion]
  rintro ⟨v,hv⟩
  obtain ⟨a,b,rfl⟩ : ∃ (a : Word n) (b : Bool), Fin.snoc a b = v :=
    ⟨_, _, Fin.snoc_init_self v⟩
  obtain rfl := unique_word w a (gap_parent w hx) (child_subset a b hv)
  cases b <;> simp [gap, lo, hi, retained, left_snoc] at hx hv <;> linarith

lemma removed_gap (hx : x ∈ preCantorSet n) (h : x ∉ preCantorSet (n+1)) :
    ∃ w : Word n, x ∈ gap ⟨n,w⟩ := by
  rw [stages, mem_iUnion] at hx h
  obtain ⟨w,hw⟩ := hx
  have hl : x ∉ retained (Fin.snoc w false) := fun e => h ⟨_,e⟩
  have hr : x ∉ retained (Fin.snoc w true) := fun e => h ⟨_,e⟩
  refine ⟨w, ?_⟩
  simp [retained, left_snoc, width_succ, gap, lo, hi] at hw hl hr ⊢
  constructor
  · exact hl hw.1
  · by_contra! he
    linarith [hr he]

lemma gap_stage (i : Index) (h : x ∈ gap i) : x ∈ preCantorSet i.1 := by
  rw [stages]
  exact mem_iUnion.mpr ⟨i.2, gap_parent i.2 h⟩

theorem complement : Icc 0 1 \ cantorSet = ⋃ i : Index, gap i := by
  ext x
  rw [mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨hx,h⟩
    by_contra hn
    apply h
    apply mem_iInter.mpr
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      by_contra he
      obtain ⟨w,hw⟩ := removed_gap ih he
      exact hn ⟨⟨n,w⟩,hw⟩
  · rintro ⟨i,hi⟩
    exact ⟨preCantorSet_subset_unitInterval (gap_stage i hi),
      fun hc => gap_removed i.2 hi (mem_iInter.mp hc (i.1+1))⟩

theorem disjointGaps : Pairwise (fun i j : Index => Disjoint (gap i) (gap j)) := by
  rintro ⟨n,u⟩ ⟨m,v⟩ h
  apply disjoint_left.mpr
  intro x hu hv
  rcases lt_trichotomy n m with hl|rfl|hg
  · exact gap_removed u hu (preCantorSet_antitone hl (gap_stage _ hv))
  · exact h (by rw [unique_word u v (gap_parent u hu) (gap_parent v hv)])
  · exact gap_removed v hv (preCantorSet_antitone hg (gap_stage _ hu))

lemma retained_endpoints (w : Word n) :
    left w ∈ cantorSet ∧ left w + width n ∈ cantorSet := by
  have aux (k : ℕ) (v : Word k) : left v ∈ preCantorSet k ∧
      left v + width k ∈ preCantorSet k := by
    rw [stages]
    have h := le_add_of_nonneg_right (a := left v) (width_pos k).le
    exact ⟨mem_iUnion.mpr ⟨v, le_rfl, h⟩, mem_iUnion.mpr ⟨v, h, le_rfl⟩⟩
  have later (k : ℕ) : left w ∈ preCantorSet (n+k) ∧
      left w + width n ∈ preCantorSet (n+k) := by
    induction k generalizing n with
    | zero => exact aux n w
    | succ k ih =>
      have hl := (ih (Fin.snoc w false)).1
      have hr := (ih (Fin.snoc w true)).2
      rw [show n+k.succ = n+1+k by omega]
      simp only [left_snoc, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hl hr
      rw [show left w + 2 * width (n+1) + width (n+1) = left w + width n by
        rw [width_succ]; ring] at hr
      exact ⟨hl,hr⟩
  exact ⟨mem_iInter.mpr fun k => preCantorSet_antitone (Nat.le_add_left k n) (later k).1,
    mem_iInter.mpr fun k => preCantorSet_antitone (Nat.le_add_left k n) (later k).2⟩

theorem endpoints (i : Index) : lo i ∈ cantorSet ∧ hi i ∈ cantorSet := by
  constructor
  · simpa [lo, left_snoc] using (retained_endpoints (Fin.snoc i.2 false)).2
  · simpa [hi, left_snoc] using (retained_endpoints (Fin.snoc i.2 true)).1

theorem finiteLarge (t : ℝ) (ht : 0 < t) : {i : Index | t ≤ hi i - lo i}.Finite := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one ht (show (1:ℝ)/3 < 1 by norm_num)
  have h : (⋃ n ∈ Iio N, Set.range (fun w : Word n => (⟨n,w⟩ : Index))).Finite :=
    (finite_Iio N).biUnion fun n _ => finite_range _
  apply h.subset
  rintro ⟨n,w⟩ hw
  refine mem_iUnion₂.mpr ⟨n, ?_, w, rfl⟩
  change n < N
  by_contra! he
  change t ≤ hi _ - lo _ at hw
  rw [(lengths _).1] at hw
  have hle : (1 / 3 : ℝ) ^ (n+1) ≤ (1 / 3 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [div_pow, one_pow] at hle
  exact (not_lt_of_ge hw) (hle.trans_lt hN)

end PC2D1.TOP01.CantorGaps
