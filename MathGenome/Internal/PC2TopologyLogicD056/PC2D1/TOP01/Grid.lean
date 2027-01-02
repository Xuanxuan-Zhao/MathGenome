import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Grid
import Mathlib.Tactic.Linarith

noncomputable section
namespace PC2D1.TOP01.Grid
variable {n : ℕ} {h : ℝ} {p q : Index n} {x y : Fin n → ℝ}

private theorem floor_bounds (hh : 0 < h) (t : ℝ) :
    (⌊t/h⌋ : ℝ) * h ≤ t ∧ t < ((⌊t/h⌋ : ℝ) + 1) * h :=
  ⟨(le_div_iff₀ hh).mp (Int.floor_le _), (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)⟩

private theorem coord (hx : x ∈ piece h p) (i : Fin n) :
    if (p i).2 then (p i).1 * h < x i ∧ x i < ((p i).1 + 1 : ℝ) * h
    else x i = (p i).1 * h := hx i

private theorem cell_bounds (hh : 0 < h) (hx : x ∈ piece h p) (i : Fin n) :
    (p i).1 * h ≤ x i ∧ x i < ((p i).1 + 1 : ℝ) * h := by
  have a := coord hx i
  split at a
  · exact ⟨a.1.le, a.2⟩
  · rw [a, add_mul, one_mul]
    exact ⟨le_rfl, lt_add_of_pos_right _ hh⟩

private theorem cell_floor (hh : 0 < h) (hx : x ∈ piece h p) (i : Fin n) :
    ⌊x i / h⌋ = (p i).1 := by
  obtain ⟨l,u⟩ := cell_bounds hh hx i
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hh).mpr l, (div_lt_iff₀ hh).mpr u⟩

private theorem flag (hx : x ∈ piece h p) (i : Fin n) :
    (p i).2 = true ↔ (p i).1 * h < x i := by
  have a := coord hx i
  split at a
  · exact iff_of_true (by assumption) a.1
  · exact iff_of_false (by assumption) (by rw [a]; exact lt_irrefl _)

theorem partition {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (∀ p : Index n, (piece h p).Nonempty) ∧
    ∀ x : Fin n → ℝ, ∃! p, x ∈ piece h p := by
  constructor
  · intro p
    refine ⟨fun i => (p i).1 * h + (if (p i).2 then h/2 else 0), ?_⟩
    intro i
    dsimp
    split
    · rw [add_mul, one_mul]
      constructor <;> linarith
    · exact add_zero _
  intro x
  let p : Index n := fun i => (⌊x i/h⌋, decide ((⌊x i/h⌋ : ℝ) * h < x i))
  have hp : x ∈ piece h p := by
    intro i
    obtain ⟨l,u⟩ := floor_bounds hh (x i)
    simp only [p, decide_eq_true_eq]
    split
    · exact ⟨by assumption, u⟩
    · exact le_antisymm (le_of_not_gt (by assumption)) l
  refine ⟨p,hp,?_⟩
  intro q hq
  funext i
  have e := (cell_floor hh hq i).symm.trans (cell_floor hh hp i)
  refine Prod.ext e ?_
  rw [Bool.eq_iff_iff, flag hq, flag hp, e]

private theorem margin_pos (hh : 0 < h) (t : ℝ) : 0 < margin h t := by
  obtain ⟨l,u⟩ := floor_bounds hh t
  unfold margin
  dsimp
  split
  · exact half_pos hh
  · apply lt_min
    · exact sub_pos.mpr (lt_of_le_of_ne l (Ne.symm (by assumption)))
    · rw [add_mul, one_mul] at u
      exact sub_pos.mpr u

theorem bounds {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ) :
    0 < delta h x ∧ delta h x ≤ h / 2 := by
  unfold delta
  dsimp
  constructor
  · generalize_proofs H
    have a := Finset.min'_mem _ H
    rcases Finset.mem_insert.mp a with e|a
    · rw [e]; exact half_pos hh
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp a
    rw [← e]
    exact margin_pos hh _
  · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)

private theorem delta_le (x : Fin n → ℝ) (i : Fin n) : delta h x ≤ margin h (x i) :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private theorem close_eq (hh : 0 < h) (hk : kind p = kind q)
    (hx : x ∈ piece h p) (hy : y ∈ piece h q) (hd : dist x y < delta h x) :
    p = q := by
  have near (i : Fin n) := (dist_le_pi_dist x y i).trans_lt hd
  simp only [Real.dist_eq, abs_lt] at near
  have stay (i : Fin n) (hi : (p i).2 = true) :
      (p i).1 = (q i).1 ∧ (q i).2 = true := by
    have l := (flag hx i).mp hi
    have m := delta_le (h := h) x i
    simp only [margin, cell_floor hh hx i, ite_eq_right l.ne'] at m
    have a : (p i).1 * h < y i := by linarith [(near i).2, m.trans (min_le_left _ _)]
    have b : y i < ((p i).1 + 1 : ℝ) * h := by
      rw [add_mul, one_mul]
      linarith [(near i).1, m.trans (min_le_right _ _)]
    have e : (p i).1 = (q i).1 := by
      rw [← cell_floor hh hy i, eq_comm, Int.floor_eq_iff]
      exact ⟨(le_div_iff₀ hh).mpr a.le, (div_lt_iff₀ hh).mpr b⟩
    exact ⟨e, (flag hy i).mpr (e ▸ a)⟩
  have sub : intervals p ⊆ intervals q := by
    intro i hi
    simp only [intervals, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (stay i hi).2
  have eq := Finset.eq_of_subset_of_card_le sub (le_of_eq (congrArg Fin.val hk).symm)
  funext i
  have f : (p i).2 = (q i).2 := by
    rw [Bool.eq_iff_iff]
    simpa [intervals] using (show i ∈ intervals p ↔ i ∈ intervals q by rw [eq])
  refine Prod.ext ?_ f
  by_cases hi : (p i).2 = true
  · exact (stay i hi).1
  have a := coord hx i
  have b := coord hy i
  rw [ite_eq_right hi] at a
  rw [← f, ite_eq_right hi] at b
  have d := near i
  rw [a,b] at d
  have gap {j k : ℤ} (lt : j < k) : (j : ℝ) * h + h ≤ k * h := by
    have step : (j : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt lt
    simpa [add_mul] using mul_le_mul_of_nonneg_right step hh.le
  rcases lt_trichotomy (p i).1 (q i).1 with lt|e|gt
  · linarith [gap lt, (bounds hh x).2]
  · exact e
  · linarith [gap gt, (bounds hh x).2]

theorem separation {n : ℕ} {h : ℝ} (hh : 0 < h) {p q : Index n}
    (hk : kind p = kind q) (hne : p ≠ q) {x y} (hx : x ∈ piece h p) (hy : y ∈ piece h q) :
    max (delta h x) (delta h y) ≤ dist x y := by
  apply max_le
  · exact le_of_not_gt fun hd => hne (close_eq hh hk hx hy hd)
  · rw [dist_comm]
    exact le_of_not_gt fun hd => hne.symm (close_eq hh hk.symm hy hx hd)

private theorem piece_dist (hh : 0 < h) (hx : x ∈ piece h p) (hy : y ∈ piece h p) :
    dist x y ≤ h := by
  apply (dist_pi_le_iff hh.le).mpr
  intro i
  obtain ⟨a,b⟩ := cell_bounds hh hx i
  obtain ⟨c,d⟩ := cell_bounds hh hy i
  rw [add_mul, one_mul] at b d
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private theorem center (hx : x ∈ thick h p) :
    ∃ a ∈ piece h p, dist x a < delta h a / 2 := by
  obtain ⟨a,ha,hd⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨a,ha,Metric.mem_ball.mp hd⟩

theorem cover {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (∀ p : Index n, IsOpen (thick h p)) ∧
    (⋃ p : Index n, thick h p) = Set.univ ∧
    (∀ p q : Index n, kind p = kind q → p ≠ q → Disjoint (thick h p) (thick h q)) ∧
    ∀ p : Index n, ∀ x ∈ thick h p, ∀ y ∈ thick h p, dist x y ≤ 3 * h / 2 := by
  refine ⟨fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball,
    Set.eq_univ_of_forall ?_, ?_, ?_⟩
  · intro x
    obtain ⟨p,hp,_⟩ := (partition hh).2 x
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion₂.mpr
      ⟨x,hp,Metric.mem_ball_self (half_pos (bounds hh x).1)⟩⟩
  · intro p q hk hne
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨a,ha,za⟩ := center hz
    obtain ⟨b,hb,zb⟩ := center hw
    obtain ⟨da,db⟩ := max_le_iff.mp (separation hh hk hne ha hb)
    rw [dist_comm z a] at za
    linarith [dist_triangle a z b]
  · intro p x hx y hy
    obtain ⟨a,ha,xa⟩ := center hx
    obtain ⟨b,hb,yb⟩ := center hy
    rw [dist_comm y b] at yb
    linarith [dist_triangle4 x a b y, piece_dist hh ha hb, (bounds hh a).2, (bounds hh b).2]

end PC2D1.TOP01.Grid
