import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.EulerPaths

noncomputable section
namespace FourVolumeAnalysis.AN09
universe u

abbrev EulerPartition := Specs.FourVolumeAnalysis.AN09.EulerPartition
abbrev eulerMesh := Specs.FourVolumeAnalysis.AN09.eulerMesh
abbrev eulerIndex := Specs.FourVolumeAnalysis.AN09.eulerIndex
abbrev eulerStep := @Specs.FourVolumeAnalysis.AN09.eulerStep
abbrev eulerLinear := @Specs.FourVolumeAnalysis.AN09.eulerLinear

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Set (X × X)} {t s : ℕ → ℝ} {N M i : ℕ} {b r : ℝ}

theorem eulerMesh_succ (t : ℕ → ℝ) (i : ℕ) :
    eulerMesh t (i+1) = max (eulerMesh t i) (t (i+1) - t i) := rfl

theorem eulerMesh_nonneg (t : ℕ → ℝ) (N : ℕ) : 0 ≤ eulerMesh t N := by
  induction N with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem eulerMesh_bound (t : ℕ → ℝ) (hi : i < N) :
    t (i+1) - t i ≤ eulerMesh t N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [eulerMesh_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · subst i; exact le_max_right _ _
    · exact (ih h).trans (le_max_left _ _)

theorem eulerIndex_le (t : ℕ → ℝ) (N : ℕ) (r : ℝ) : eulerIndex t N r ≤ N :=
  Nat.findGreatest_le (P := fun j => t j ≤ r) N

theorem eulerIndex_time (ht : EulerGrid t N) (hr : 0 ≤ r) :
    t (eulerIndex t N r) ≤ r :=
  Nat.findGreatest_spec (P := fun j => t j ≤ r) (Nat.zero_le N) (ht.1.trans_le hr)

theorem eulerIndex_next (hi : eulerIndex t N r < N) :
    r < t (eulerIndex t N r + 1) := by
  by_contra! h
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (P := fun j => t j ≤ r) hi h)

theorem eulerIndex_end (ht : EulerPartition t N b) : eulerIndex t N b = N :=
  Nat.findGreatest_eq (P := fun j => t j ≤ b) ht.2.le

theorem eulerIndex_gap (ht : EulerPartition t N b) (hr : r ∈ Set.Icc 0 b) :
    r - t (eulerIndex t N r) ≤ eulerMesh t N := by
  rcases (eulerIndex_le t N r).eq_or_lt with h|h
  · rw [h, ht.2]
    exact (sub_nonpos.mpr hr.2).trans (eulerMesh_nonneg _ _)
  · exact (sub_le_sub (eulerIndex_next h).le le_rfl).trans (eulerMesh_bound t h)

theorem euler_sum_sq (ht : EulerPartition t N b) (hi : i ≤ N) :
    (∑ p ∈ Finset.range i, (t (p+1) - t p)^2) ≤ t i * eulerMesh t N := by
  induction i with
  | zero => simp [ht.1.1]
  | succ i ih =>
    rw [Finset.sum_range_succ, sq]
    exact (add_le_add (ih (Nat.le_of_succ_le hi))
      (mul_le_mul_of_nonneg_left (eulerMesh_bound t hi) (ht.1.2 i hi).le)).trans_eq (by ring)

theorem euler_step_comparison (hb : MAccretive B) {x a : X} (ha : (x,a) ∈ B)
    {t : ℕ → ℝ} {N : ℕ} {b : ℝ} (ht : EulerPartition t N b)
    {s : ℕ → ℝ} {M : ℕ} (hs : EulerPartition s M b) (r : ℝ) (hr : r ∈ Set.Icc 0 b) :
    ‖eulerStep B x t N r - eulerStep B x s M r‖ ≤
      ‖a‖ * Real.sqrt ((eulerMesh t N + eulerMesh s M)^2 + b * (eulerMesh t N + eulerMesh s M)) := by
  have it := eulerIndex_le t N r
  have js := eulerIndex_le s M r
  have tr := eulerIndex_time ht.1 hr.1
  have sr := eulerIndex_time hs.1 hr.1
  have dt := eulerMesh_nonneg t N
  have ds := eulerMesh_nonneg s M
  have gap : |t (eulerIndex t N r) - s (eulerIndex s M r)| ≤ eulerMesh t N + eulerMesh s M := by
    rw [abs_le]
    constructor <;> linarith [eulerIndex_gap ht hr, eulerIndex_gap hs hr]
  refine (euler_comparison hb ha ht.1 hs.1 _ it _ js).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
  rw [add_assoc, mul_add]
  exact add_le_add (sq_le_sq.mpr (gap.trans (le_abs_self _))) (add_le_add
    ((euler_sum_sq ht it).trans (mul_le_mul_of_nonneg_right (tr.trans hr.2) dt))
    ((euler_sum_sq hs js).trans (mul_le_mul_of_nonneg_right (sr.trans hr.2) ds)))

theorem eulerValue_between (hb : MAccretive B) {x a : X} (ha : (x,a) ∈ B)
    (ht : EulerGrid t N) {j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    ‖eulerValue B x t j - eulerValue B x t i‖ ≤ ‖a‖ * (t j - t i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (eulerValue B x t j) _).trans ?_
    exact (add_le_add (euler_increment hb ha ht j hj).1
      (ih (Nat.le_of_succ_le hj))).trans_eq (by ring)

theorem euler_step_modulus (hb : MAccretive B) {x a : X} (ha : (x,a) ∈ B)
    {t : ℕ → ℝ} {N : ℕ} {b : ℝ} (ht : EulerPartition t N b)
    (r : ℝ) (hr : r ∈ Set.Icc 0 b) (q : ℝ) (hq : q ∈ Set.Icc 0 b) :
    ‖eulerStep B x t N r - eulerStep B x t N q‖ ≤ ‖a‖ * (|r-q| + eulerMesh t N) := by
  rcases le_total (eulerIndex t N q) (eulerIndex t N r) with h|h
  · refine (eulerValue_between hb ha ht.1 h (eulerIndex_le _ _ _)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    linarith [eulerIndex_time ht.1 hr.1, eulerIndex_gap ht hq, le_abs_self (r-q)]
  · rw [norm_sub_rev]
    refine (eulerValue_between hb ha ht.1 h (eulerIndex_le _ _ _)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    linarith [eulerIndex_time ht.1 hq.1, eulerIndex_gap ht hr, neg_le_abs (r-q)]

theorem eulerValue_contraction (hb : MAccretive B) (ht : EulerGrid t N)
    (hi : i ≤ N) (x y : X) :
    ‖eulerValue B x t i - eulerValue B y t i‖ ≤ ‖x-y‖ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have h := LipschitzWith.dist_le_mul (resolvent_contraction hb (ht.2 i hi))
      (eulerValue B x t i) (eulerValue B y t i)
    simp only [dist_eq_norm, NNReal.coe_one, one_mul] at h
    exact h.trans (ih (Nat.le_of_succ_le hi))

theorem euler_step_contraction (hb : MAccretive B)
    {t : ℕ → ℝ} {N : ℕ} {b : ℝ} (ht : EulerPartition t N b)
    (r : ℝ) (_hr : r ∈ Set.Icc 0 b) (x y : X) :
    ‖eulerStep B x t N r - eulerStep B y t N r‖ ≤ ‖x-y‖ :=
  eulerValue_contraction hb ht.1 (eulerIndex_le t N r) x y

private theorem weight_bounds (ht : EulerGrid t N) (hr : 0 ≤ r)
    (hi : eulerIndex t N r < N) :
    (r - t (eulerIndex t N r)) / (t (eulerIndex t N r + 1) - t (eulerIndex t N r))
      ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr (eulerIndex_time ht hr)) (ht.2 _ hi).le,
    (div_le_one (ht.2 _ hi)).mpr (sub_le_sub (eulerIndex_next hi).le le_rfl)⟩

private theorem linear_error {u v : X} {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) :
    ‖(1-w) • u + w • v - u‖ ≤ ‖v-u‖ := by
  rw [show (1-w) • u + w • v - u = w • (v-u) by module,
    norm_smul, Real.norm_of_nonneg hw.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hw.2

theorem euler_linear_error (hb : MAccretive B) {x a : X} (ha : (x,a) ∈ B)
    {t : ℕ → ℝ} {N : ℕ} {b : ℝ} (ht : EulerPartition t N b)
    (r : ℝ) (hr : r ∈ Set.Icc 0 b) :
    ‖eulerLinear B x t N r - eulerStep B x t N r‖ ≤ ‖a‖ * eulerMesh t N := by
  simp only [eulerLinear, Specs.FourVolumeAnalysis.AN09.eulerLinear, eulerStep,
    Specs.FourVolumeAnalysis.AN09.eulerStep]
  split
  next h =>
    exact (linear_error (weight_bounds ht.1 hr.1 h)).trans
      ((euler_increment hb ha ht.1 _ h).1.trans
        (mul_le_mul_of_nonneg_left (eulerMesh_bound t h) (norm_nonneg _)))
  next =>
    rw [sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (eulerMesh_nonneg _ _)

private theorem linear_contract {u v z p : X} {w c : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1)
    (h : ‖u-z‖ ≤ c) (k : ‖v-p‖ ≤ c) :
    ‖(1-w) • u + w • v - ((1-w) • z + w • p)‖ ≤ c := by
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  have h' := sub_nonneg.mpr hw.2
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h', Real.norm_of_nonneg hw.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h h')
    (mul_le_mul_of_nonneg_left k hw.1)).trans_eq (by ring)

theorem euler_linear_contraction (hb : MAccretive B)
    {t : ℕ → ℝ} {N : ℕ} {b : ℝ} (ht : EulerPartition t N b)
    (r : ℝ) (hr : r ∈ Set.Icc 0 b) (x y : X) :
    ‖eulerLinear B x t N r - eulerLinear B y t N r‖ ≤ ‖x-y‖ := by
  have h := eulerValue_contraction hb ht.1 (eulerIndex_le t N r) x y
  simp only [eulerLinear, Specs.FourVolumeAnalysis.AN09.eulerLinear]
  split
  next hi =>
    exact linear_contract (weight_bounds ht.1 hr.1 hi) h
      (eulerValue_contraction hb ht.1 hi x y)
  next => exact h

theorem eulerStep_end (ht : EulerPartition t N b) (B : Set (X × X)) (x : X) :
    eulerStep B x t N b = eulerValue B x t N :=
  congrArg (eulerValue B x t) (eulerIndex_end ht)

theorem eulerLinear_end (ht : EulerPartition t N b) (B : Set (X × X)) (x : X) :
    eulerLinear B x t N b = eulerValue B x t N := by
  have h : Specs.FourVolumeAnalysis.AN09.eulerIndex t N b = N := eulerIndex_end ht
  simp [eulerLinear, Specs.FourVolumeAnalysis.AN09.eulerLinear, h, eulerValue]

theorem euler_step_sup_le (hb : MAccretive B) {x a : X} (ha : (x,a) ∈ B)
    (ht : EulerPartition t N b) (hs : EulerPartition s M b) (h0 : 0 ≤ b) :
    (⨆ r : Set.Icc (0:ℝ) b, ‖eulerStep B x t N r - eulerStep B x s M r‖) ≤
      ‖a‖ * Real.sqrt ((eulerMesh t N + eulerMesh s M)^2 + b * (eulerMesh t N + eulerMesh s M)) := by
  let : Nonempty (Set.Icc (0:ℝ) b) := ⟨⟨0, le_rfl, h0⟩⟩
  exact ciSup_le fun r => euler_step_comparison hb ha ht hs r r.property

end FourVolumeAnalysis.AN09
