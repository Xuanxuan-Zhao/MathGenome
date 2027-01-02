import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesCellDisks
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.JamesCellDisks
open JamesCellDisksSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {i j : Fin n}
def across (A : Cut n) := A.val ×ˢ A.valᶜ

lemma nonempty (A : Cut n) : (across A).Nonempty :=
  A.property.1.product A.property.2

def gap (x : Fin n → ℝ) (A : Cut n) :=
  max 0 ((across A).inf' (nonempty A) fun z => x z.1 - x z.2)

lemma gap_cont (A : Cut n) : Continuous (fun x => gap x A) := by
  apply continuous_const.max
  exact Continuous.finset_inf'_apply (f := fun (z : Fin n × Fin n) (x : Fin n → ℝ) =>
    x z.1 - x z.2) (nonempty A) fun _ _ =>
      (continuous_apply _).sub (continuous_apply _)

lemma gap_nn (x : Fin n → ℝ) (A : Cut n) : 0 ≤ gap x A := le_max_left _ _

lemma gap_pair (x : Fin n → ℝ) (A : Cut n) :
    ∃ i ∈ A.val, ∃ j ∉ A.val, gap x A = max 0 (x i - x j) := by
  obtain ⟨⟨i,j⟩,h,e⟩ := Finset.exists_mem_eq_inf' (nonempty A)
    (fun z => x z.1 - x z.2)
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
  exact ⟨i,hi,j,Finset.mem_compl.mp hj,congrArg (max 0) e⟩

lemma gap_le {x : Fin n → ℝ} {A : Cut n} (h : 0 < gap x A)
    (hi : i ∈ A.val) (hj : j ∉ A.val) : gap x A ≤ x i - x j := by
  unfold gap at h ⊢
  rw [max_eq_right (by exact ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le)]
  exact Finset.inf'_le _ (show (i,j) ∈ across A from
    Finset.mem_product.mpr ⟨hi,Finset.mem_compl.mpr hj⟩)

lemma nested (x : Fin n → ℝ) : Nested (gap x) := by
  intro A B ha hb
  by_cases h : A.val ⊆ B.val
  · exact Or.inl h
  obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp h
  right
  intro j hj
  by_contra hnj
  linarith [gap_le ha hi hnj,gap_le hb hj hni]

def coord (g : Cut n → ℝ) (i : Fin n) :=
  ∑ A, if i ∈ A.val then g A else 0

lemma coord_cont : Continuous (coord (n := n)) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun A _ => ?_
  by_cases h : i ∈ A.val
  · simp only [ite_eq_left h]; exact continuous_apply A
  · simp only [ite_eq_right h]; exact continuous_const

lemma diff {g : Cut n → ℝ} (nn : ∀ A, 0 ≤ g A) (nest : Nested g)
    {A : Cut n} (hp : 0 < g A) (hi : i ∈ A.val) (hj : j ∉ A.val) :
    g A ≤ coord g i - coord g j := by
  unfold coord
  rw [← Finset.sum_sub_distrib]
  let f (B : Cut n) := (if i ∈ B.val then g B else 0) - (if j ∈ B.val then g B else 0)
  have h (B : Cut n) : 0 ≤ f B := by
    by_cases p : 0 < g B
    · rcases nest A B hp p with h|h
      · have := h hi
        unfold f
        rw [ite_eq_left this]
        split <;> linarith
      · unfold f
        rw [ite_eq_right (mt (@h j) hj)]
        split <;> linarith
    · simp [f,le_antisymm (not_lt.mp p) (nn B)]
  have e : g A = f A := by simp [f,hi,hj]
  exact e.le.trans (Finset.single_le_sum (f := f) (fun B _ => h B) (Finset.mem_univ _))

lemma unique_separator {x : Fin n → ℝ} {A B : Cut n}
    (ha : 0 < gap x A) (h : gap x A = x i - x j) (hi : i ∈ A.val) (hj : j ∉ A.val)
    (hb : 0 < gap x B) (hbi : i ∈ B.val) (hbj : j ∉ B.val) : A = B := by
  apply Subtype.ext
  apply Finset.Subset.antisymm
  · intro l hl
    by_contra hn
    linarith [gap_le ha hl hj,gap_le hb hbi hn]
  · intro l hl
    by_contra hn
    linarith [gap_le ha hi hn,gap_le hb hl hbj]

theorem recover {g : Cut n → ℝ} (nn : ∀ A, 0 ≤ g A) (nest : Nested g) :
    gap (coord g) = g := by
  have lower (A : Cut n) : g A ≤ gap (coord g) A := by
    obtain ⟨i,hi,j,hj,e⟩ := gap_pair (coord g) A
    rw [e]
    rcases (nn A).eq_or_lt with h|h
    · exact h.ge.trans (le_max_left _ _)
    · exact le_max_of_le_right (diff nn nest h hi hj)
  funext A
  refine le_antisymm ?_ (lower A)
  by_cases hp : 0 < gap (coord g) A
  · obtain ⟨i,hi,j,hj,e⟩ := gap_pair (coord g) A
    have hh : gap (coord g) A = coord g i - coord g j :=
      e.trans (max_eq_right (by linarith [gap_le hp hi hj]))
    rw [hh]
    unfold coord
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem A (Finset.mem_univ _)]
    · simp [hi,hj]
    · intro B _ hne
      rcases (nn B).eq_or_lt with h|h
      · simp [← h]
      have hb := h.trans_le (lower B)
      split <;> split
      · exact sub_self _
      · exact (hne (unique_separator hp hh hi hj hb (by assumption) (by assumption)).symm).elim
      · exfalso
        linarith [gap_le hb (i := j) (j := i) (by assumption) (by assumption)]
      · exact sub_self _
  · exact (not_lt.mp hp).trans (nn A)


def inside (x : Fin n → ℝ) (i j : Fin n) :=
  Finset.univ.filter (fun k => x j < x k ∧ x k < x i)

lemma adjacent (x : Fin n → ℝ) (h : x j < x i) (e : ¬ (inside x i j).Nonempty) :
    ∃ A : Cut n, i ∈ A.val ∧ j ∉ A.val ∧ gap x A = x i - x j := by
  let B := Finset.univ.filter fun k => x i ≤ x k
  have hi : i ∈ B := by simp [B]
  have hj : j ∉ B := by simp [B,h.not_ge]
  let A : Cut n := ⟨B,⟨i,hi⟩,⟨j,Finset.mem_compl.mpr hj⟩⟩
  have lower : x i - x j ≤ gap x A := by
    obtain ⟨k,hk,l,hl,eq⟩ := gap_pair x A
    have a := (Finset.mem_filter.mp (show k ∈ B from hk)).2
    have b : x l < x i := lt_of_not_ge fun c =>
      hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c⟩)
    have c : x l ≤ x j := le_of_not_gt fun d =>
      e ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,b⟩⟩
    rw [eq]
    exact le_max_of_le_right (sub_le_sub a c)
  exact ⟨A,hi,hj,le_antisymm (gap_le ((sub_pos.mpr h).trans_le lower) hi hj) lower⟩

lemma reconstruct_lt {i j : Fin n} (x : Fin n → ℝ) (h : x j < x i) :
    coord (gap x) i - coord (gap x) j = x i - x j := by
  by_cases e : (inside x i j).Nonempty
  · obtain ⟨k,hk⟩ := e
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp hk).2
    have left : (inside x i k).card < (inside x i j).card := by
      apply Finset.card_lt_card
      refine ⟨fun l hl => ?_,fun hn => ?_⟩
      · obtain ⟨u,v⟩ := (Finset.mem_filter.mp hl).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.trans u,v⟩
      · exact (lt_irrefl _) (Finset.mem_filter.mp (hn hk)).2.1
    have right : (inside x k j).card < (inside x i j).card := by
      apply Finset.card_lt_card
      refine ⟨fun l hl => ?_,fun hn => ?_⟩
      · obtain ⟨u,v⟩ := (Finset.mem_filter.mp hl).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,v.trans b⟩
      · exact (lt_irrefl _) (Finset.mem_filter.mp (hn hk)).2.2
    have he := reconstruct_lt x b
    have hf := reconstruct_lt x a
    linarith
  · obtain ⟨A,hi,hj,ha⟩ := adjacent x h e
    have pos : 0 < gap x A := ha.symm ▸ sub_pos.mpr h
    unfold coord
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem A (Finset.mem_univ _)]
    · simp [hi,hj,ha]
    · intro B _ hne
      rcases (gap_nn x B).eq_or_lt with h0|hb
      · simp [← h0]
      split <;> split
      · exact sub_self _
      · exact (hne (unique_separator pos ha hi hj hb (by assumption) (by assumption)).symm).elim
      · exfalso
        linarith [gap_le hb (i := j) (j := i) (by assumption) (by assumption)]
      · exact sub_self _
termination_by (inside x i j).card

lemma reconstruct (x : Fin n → ℝ) (i j : Fin n) :
    coord (gap x) i - coord (gap x) j = x i - x j := by
  rcases lt_trichotomy (x j) (x i) with h|h|h
  · exact reconstruct_lt x h
  · rw [h,sub_self,sub_eq_zero]
    apply Finset.sum_congr rfl
    intro A _
    rcases (gap_nn x A).eq_or_lt with h0|ha
    · simp [← h0]
    split <;> split
    · rfl
    · linarith [gap_le ha (i := i) (j := j) (by assumption) (by assumption)]
    · linarith [gap_le ha (i := j) (j := i) (by assumption) (by assumption)]
    · rfl
  · linarith [reconstruct_lt x h]

lemma scale_gap (x : Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r) (A : Cut n) :
    gap (fun i => r * x i) A = r * gap x A := by
  by_cases h : r = 0
  · subst r
    obtain ⟨i,_,j,_,e⟩ := gap_pair (fun i => 0*x i) A
    simpa using e
  have pos := lt_of_le_of_ne hr (Ne.symm h)
  let y := fun i => r*x i
  have one (x : Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r) :
      gap (fun i => r*x i) A ≤ r * gap x A := by
    rcases (gap_nn (fun i => r*x i) A).eq_or_lt with z|z
    · exact z.ge.trans (mul_nonneg hr (gap_nn x A))
    obtain ⟨i,hi,j,hj,e⟩ := gap_pair x A
    have le : gap (fun i => r*x i) A ≤ r*x i - r*x j := gap_le z hi hj
    rw [← mul_sub] at le
    exact le.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans e.ge) hr)
  apply le_antisymm (one _ _ hr)
  have e := one y r⁻¹ (inv_nonneg.mpr hr)
  simp only [y,inv_mul_cancel_left₀ h] at e
  exact (le_inv_mul_iff₀ pos).mp e


def pin (x : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons 0 x
def unpin (g : Cut (n+1) → ℝ) (i : Fin n) := coord g i.succ - coord g 0

lemma unpin_gap (x : Fin n → ℝ) : unpin (gap (pin x)) = x := by
  funext i
  rw [unpin,reconstruct]
  simp [pin]

lemma gap_unpin {g : Cut (n+1) → ℝ} (nn : ∀ A, 0 ≤ g A) (nest : Nested g) :
    gap (pin (unpin g)) = g := by
  have e (i : Fin (n+1)) : pin (unpin g) i = coord g i - coord g 0 := by
    cases i using Fin.cases <;> simp [pin,unpin]
  refine Eq.trans ?_ (recover nn nest)
  funext A
  unfold gap
  simp only [e,sub_sub_sub_cancel_right]

lemma pin_scale (x : Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    gap (pin (r • x)) = r • gap (pin x) := by
  have e : pin (r • x) = fun i => r * pin x i := by
    funext i
    cases i using Fin.cases <;> simp [pin]
  rw [e]
  exact funext (scale_gap (pin x) r hr)

lemma pin_cont : Continuous (fun x : Fin n → ℝ => gap (pin x)) := by
  have h : Continuous (pin (n := n)) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i =>
      simp only [pin,Fin.cons_succ]
      exact continuous_apply _
  exact continuous_pi fun A => (gap_cont A).comp h

/-- Stretch each ray so the maximum gap equals the sup norm. -/
def radial (x : Fin n → ℝ) : Cut (n+1) → ℝ :=
  (‖x‖ / ‖gap (pin x)‖) • gap (pin x)

lemma gap_ne {x : Fin n → ℝ} (h : x ≠ 0) : gap (pin x) ≠ 0 := by
  intro e
  apply h
  rw [← unpin_gap x,e]
  funext i
  simp [unpin,coord]

lemma radial_norm (x : Fin n → ℝ) : ‖radial x‖ = ‖x‖ := by
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases h : x = 0
  · simp [h]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (gap_ne h))

lemma radial_cont : Continuous (radial (n := n)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε he
    refine ⟨ε,he,fun y hy => ?_⟩
    have e : radial (0 : Fin n → ℝ) = 0 := by simp [radial]
    rwa [e,dist_zero_right,radial_norm,← dist_zero_right]
  · exact (continuousAt_id.norm.div pin_cont.continuousAt.norm
      (norm_ne_zero_iff.mpr (gap_ne h))).smul pin_cont.continuousAt

lemma radial_scale (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    radial (r • x) = r • radial x := by
  unfold radial
  rw [pin_scale x r hr.le,norm_smul,norm_smul,Real.norm_of_nonneg hr.le,
    mul_div_mul_left _ _ hr.ne',smul_comm]

lemma radial_injective : Function.Injective (radial (n := n)) := by
  intro x y h
  have e : ‖x‖ = ‖y‖ := by rw [← radial_norm x,← radial_norm y,h]
  by_cases hx : x = 0
  · rw [hx,norm_zero] at e
    exact hx.trans (norm_eq_zero.mp e.symm).symm
  have hy := norm_ne_zero_iff.mp (e ▸ norm_ne_zero_iff.mpr hx : ‖y‖ ≠ 0)
  let a := ‖x‖ / ‖gap (pin x)‖
  let b := ‖y‖ / ‖gap (pin y)‖
  have ha : 0 < a := div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr (gap_ne hx))
  have hb : 0 < b := div_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr (gap_ne hy))
  have eq : a • x = b • y := by
    rw [← unpin_gap (a • x),← unpin_gap (b • y),pin_scale _ _ ha.le,pin_scale _ b hb.le]
    exact congrArg unpin h
  have t := congrArg norm eq
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le,e] at t
  rw [mul_right_cancel₀ (norm_ne_zero_iff.mpr hy) t] at eq
  exact smul_right_injective _ hb.ne' eq



lemma radial_mem (x : Fin n → ℝ) (h : ‖x‖ ≤ 1) : radial x ∈ chamber (n+1) := by
  refine ⟨?_,?_,(radial_norm x).le.trans h⟩
  · intro A
    exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (gap_nn _ _)
  · intro A B ha hb
    have pos (A : Cut (n+1)) (h : 0 < radial x A) : 0 < gap (pin x) A := by
      rcases (gap_nn (pin x) A).eq_or_lt with e|e
      · simp [radial,← e] at h
      · exact e
    exact nested (pin x) A B (pos A ha) (pos B hb)

lemma radial_onto {g : Cut (n+1) → ℝ} (h : g ∈ chamber (n+1)) :
    ∃ x, radial x = g := by
  let y := unpin g
  have e : gap (pin y) = g := gap_unpin h.1 h.2.1
  by_cases hg : g = 0
  · exact ⟨0,by simp [hg,radial]⟩
  have hy : y ≠ 0 := by
    intro he
    apply hg
    rw [← e,he]
    simpa using pin_scale (0 : Fin n → ℝ) 0 le_rfl
  refine ⟨(‖g‖ / ‖y‖) • y,?_⟩
  rw [radial_scale y (div_pos (norm_pos_iff.mpr hg) (norm_pos_iff.mpr hy)),radial,e,
    smul_smul,div_mul_div_cancel₀ (norm_ne_zero_iff.mpr hy),div_self (norm_ne_zero_iff.mpr hg),
    one_smul]


def chamberMap (n : ℕ) (x : Disk n) : chamber (n+1) :=
  ⟨radial x.val,radial_mem _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property)⟩

def chamberHomeo (n : ℕ) : Disk n ≃ₜ chamber (n+1) := by
  have bij : Function.Bijective (chamberMap n) := by
    constructor
    · exact fun _ _ h => Subtype.ext (radial_injective (congrArg Subtype.val h))
    · intro g
      obtain ⟨x,hx⟩ := radial_onto g.property
      have hx' : ‖x‖ ≤ 1 := by rw [← radial_norm x,hx]; exact g.property.2.2
      exact ⟨⟨x,by simpa only [Metric.mem_closedBall,dist_zero_right] using hx'⟩,Subtype.ext hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bij)
    ((radial_cont.comp continuous_subtype_val).subtype_mk _)

lemma boundary (x : Disk n) :
    ‖x.val‖ = 1 ↔ ∃ A, (chamberHomeo n x).val A = 1 := by
  let g := chamberHomeo n x
  have e : ‖g.val‖ = ‖x.val‖ := radial_norm x.val
  rw [← e]
  change ‖g.val‖ = 1 ↔ ∃ A, g.val A = 1
  have norm (A) : ‖g.val A‖ = g.val A := by
    rw [Real.norm_eq_abs,abs_of_nonneg (g.property.1 A)]
  have le := g.property.2.2
  constructor
  · intro he
    by_contra hn
    have lt : ‖g.val‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun A => by
      rw [norm]
      exact lt_of_le_of_ne ((norm A).ge.trans ((norm_le_pi_norm _ _).trans le))
        (fun ha => hn ⟨A,ha⟩)
    exact lt.ne he
  · rintro ⟨A,ha⟩
    exact le_antisymm le (ha.ge.trans ((norm A).ge.trans (norm_le_pi_norm _ _)))

lemma same_reindex (s : Equiv.Perm (Fin n)) (g : chamber n) :
    Same (reindex s g) i j ↔ Same g (s i) (s j) := by
  constructor
  · intro h A ha
    obtain ⟨A,rfl⟩ := (cuts s).surjective A
    rw [cuts_mem,cuts_mem]
    exact h A ha
  · intro h A ha
    simpa only [cuts_mem] using h (cuts s A) ha

lemma chamberCompact (n : ℕ) : CompactSpace (chamber (n+1)) := by
  have : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (chamberHomeo n).compactSpace

def walls (g : chamber n) : Finset (Cut n) := Finset.univ.filter fun A => g.val A = 1

@[simp] lemma mem_walls (g : chamber n) (A : Cut n) : A ∈ walls g ↔ g.val A = 1 := by
  simp [walls]

lemma walls_map (g : chamber n) (s : Equiv.Perm (Fin n)) :
    (walls (reindex s g)).map (cuts s).toEmbedding = walls g := by
  ext A
  obtain ⟨A,rfl⟩ := (cuts s).surjective A
  change (cuts s).toEmbedding A ∈ _ ↔ _
  rw [Finset.mem_map' (cuts s).toEmbedding,mem_walls,mem_walls]
  rfl

lemma walls_bound (g : chamber n) : (walls g).card ≤ n-1 := by
  have sub (A : Cut n) : A.val.card < n := by
    obtain ⟨i,hi⟩ := A.property.2
    have h : A.val ⊂ Finset.univ :=
      ⟨Finset.subset_univ _,fun e => (Finset.mem_compl.mp hi) (e (Finset.mem_univ i))⟩
    simpa using Finset.card_lt_card h
  rw [← Finset.card_range (n-1)]
  apply Finset.card_le_card_of_injOn (fun A : Cut n => A.val.card-1)
  · intro A _
    apply Finset.mem_range.mpr
    have := sub A
    have := Finset.card_pos.mpr A.property.1
    change A.val.card - 1 < n-1
    omega
  · intro A ha B hb e
    have h₁ := Finset.card_pos.mpr A.property.1
    have h₂ := Finset.card_pos.mpr B.property.1
    change A.val.card - 1 = B.val.card - 1 at e
    have pa : 0 < g.val A := by rw [(mem_walls _ _).mp ha]; norm_num
    have pb : 0 < g.val B := by rw [(mem_walls _ _).mp hb]; norm_num
    apply Subtype.ext
    rcases g.property.2.1 A B pa pb with h|h
    · exact Finset.eq_of_subset_of_card_le h (by omega)
    · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm

lemma closed_depth (n d : ℕ) : IsClosed {g : chamber n | d ≤ (walls g).card} := by
  have e : {g : chamber n | d ≤ (walls g).card} =
      ⋃ S : {S : Finset (Cut n) // d ≤ S.card},
        ⋂ A : S.val, {g : chamber n | g.val A.val = 1} := by
    ext g
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨walls g,h⟩,Set.mem_iInter.mpr fun A =>
        (mem_walls g _).mp A.property⟩
    · intro h
      obtain ⟨S,hs⟩ := Set.mem_iUnion.mp h
      exact S.property.trans (Finset.card_le_card fun A ha =>
        (mem_walls g _).mpr (Set.mem_iInter.mp hs ⟨A,ha⟩))
  rw [e]
  exact isClosed_iUnion_of_finite fun S => isClosed_iInter fun A =>
    isClosed_eq ((continuous_apply A.val).comp continuous_subtype_val) continuous_const

def Canonical (g : chamber n) :=
  ∀ A ∈ walls g, ∀ i j : Fin n, i ≤ j → i ∈ A.val → j ∈ A.val

def tally (g : chamber n) (i : Fin n) :=
  ((walls g).filter fun A => i ∈ A.val).card

lemma tally_lt (g : chamber n) (A : Cut n) (ha : A ∈ walls g)
    (hi : i ∉ A.val) (hj : j ∈ A.val) : tally g i < tally g j := by
  apply Finset.card_lt_card
  constructor
  · intro B hb
    obtain ⟨hb,hbi⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨hb,?_⟩
    have pa : 0 < g.val A := by rw [(mem_walls _ _).mp ha]; norm_num
    have pb : 0 < g.val B := by rw [(mem_walls _ _).mp hb]; norm_num
    exact (g.property.2.1 A B pa pb).resolve_right (fun e => hi (e hbi)) hj
  · exact fun h => hi (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨ha,hj⟩))).2

lemma normalization (g : chamber n) :
    ∃ s, Canonical (reindex s g) ∧ Shuffle g s := by
  let s := Tuple.sort (tally g)
  have m := (Tuple.eq_sort_iff («σ» := s) (f := tally g)).mp rfl
  refine ⟨s,?_,?_⟩
  · intro A ha i j hij hi
    by_contra hj
    exact (tally_lt g (cuts s A) ((mem_walls g (cuts s A)).mpr ((mem_walls (reindex s g) A).mp ha))
      (mt (cuts_mem s A j).mp hj) ((cuts_mem s A i).mpr hi)).not_ge (m.1 hij)
  · intro i j h
    have he : tally g (s i) = tally g (s j) := by
      unfold tally
      congr 1
      exact Finset.filter_congr fun A ha =>
        (same_reindex _ _).mp h A ((mem_walls _ _).mp ha)
    exact ⟨fun e => lt_of_not_ge fun hj => e.not_ge
      (hj.eq_or_lt.elim (fun r => (congrArg s r).le) fun l => (m.2 _ _ l he.symm).le),
      fun e => m.2 _ _ e he⟩


variable {Q : BasedSpace.{0}} (Cq : Chart n Q)
include Cq in
lemma canonical_unique (g h : chamber n) (x y : Label n)
    (hx : ∀ i, x i ≠ (Spaces.sphere 1).point) (hg : Canonical g) (hh : Canonical h)
    (e : Cq.chart (g,x) = Cq.chart (h,y)) : g = h ∧ x = y := by
  obtain ⟨s,rfl,rfl,hs⟩ := (Cq.chart_eq _ _ _ _ hx).mp e
  have m : StrictMono s := by
    intro i j hij
    by_contra! h
    have he : Same (reindex s g) i j := by
      intro A ha
      refine ⟨hh A ((mem_walls _ _).mpr ha) i j hij.le,fun hj => ?_⟩
      exact (cuts_mem s A i).mp (hg (cuts s A) ((mem_walls _ _).mpr ha)
        _ _ h ((cuts_mem s A j).mpr hj))
    exact ((hs _ _ he).mpr hij).not_ge h
  have eq : s = Equiv.refl _ := by
    have u : id ∘ s = id ∘ Tuple.sort (id : Fin n → Fin n) :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr m.monotone
    rw [Tuple.sort_eq_refl_iff_monotone.mpr monotone_id] at u
    exact Equiv.ext (congrFun u)
  subst s
  refine ⟨Subtype.ext (funext fun A => congrArg g.val ?_),rfl⟩
  exact Subtype.ext (Finset.ext fun i => (cuts_mem (Equiv.refl _) A i).symm)

def start (A : Cut n) : Fin (n+1) := (A.val.min' A.property.1).castSucc

def suffixAt (A : Cut n) (b : Fin (n+1)) :=
  ∀ i : Fin n, i ∈ A.val ↔ b.val ≤ i.val

lemma canonical_suffix {g : chamber n} (h : Canonical g) {A} (ha : A ∈ walls g) :
    suffixAt A (start A) := by
  intro i
  exact ⟨fun hi => Finset.min'_le _ _ hi,fun he =>
    h A ha _ i he (Finset.min'_mem _ _)⟩

lemma suffix_start {A : Cut n} {b} (h : suffixAt A b) : start A = b := by
  have le := (h _).mp (Finset.min'_mem _ A.property.1)
  let i : Fin n := ⟨b.val,le.trans_lt (Fin.isLt _)⟩
  exact Fin.ext (le_antisymm (Finset.min'_le _ i ((h i).mpr le_rfl)) le)

lemma suffix_exists (b : Fin (n+1)) (h : b ≠ 0) (h' : b ≠ Fin.last n) :
    ∃ A, suffixAt A b := by
  have h₁ : b.val ≠ n := fun e => h' (Fin.ext e)
  have h₂ : b.val ≠ 0 := fun e => h (Fin.ext e)
  have hb : b.val < n := by omega
  let s := Finset.univ.filter fun i : Fin n => b.val ≤ i.val
  have he (i : Fin n) : i ∈ s ↔ b.val ≤ i.val := by simp [s]
  exact ⟨⟨s,⟨⟨b.val,hb⟩,(he _).mpr le_rfl⟩,⟨⟨0,by omega⟩,Finset.mem_compl.mpr
    (mt (he _).mp (by change ¬ b.val ≤ 0; omega))⟩⟩,he⟩

def shape (g : chamber n) : Composition n :=
  (compositionEquiv n).symm ⟨insert 0 (insert (Fin.last n) ((walls g).image start)),
    Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

lemma shape_boundaries (g : chamber n) : (shape g).boundaries =
    insert 0 (insert (Fin.last n) ((walls g).image start)) :=
  congrArg CompositionAsSet.boundaries ((compositionEquiv n).apply_symm_apply _)

lemma shape_length (hn : 0 < n) {g : chamber n} (hg : Canonical g) :
    (shape g).length = (walls g).card + 1 := by
  have inj : Set.InjOn start (↑(walls g) : Set (Cut n)) := by
    intro A ha B hb e
    apply Subtype.ext
    ext i
    rw [canonical_suffix hg ha i,canonical_suffix hg hb i,e]
  have hz : (0 : Fin (n+1)) ∉ (walls g).image start := by
    intro h
    obtain ⟨A,ha,e⟩ := Finset.mem_image.mp h
    obtain ⟨i,hi⟩ := A.property.2
    exact (Finset.mem_compl.mp hi) ((canonical_suffix hg ha i).mpr (by rw [e]; simp))
  have hl : Fin.last n ∉ (walls g).image start := by
    intro h
    obtain ⟨A,ha,e⟩ := Finset.mem_image.mp h
    have := congrArg Fin.val e
    simp [start] at this
    exact (A.val.min' A.property.1).isLt.ne this
  have h := (shape g).card_boundaries_eq_succ_length
  rw [shape_boundaries,Finset.card_insert_of_notMem (by simp [hz,show (0 : Fin (n+1)) ≠ Fin.last n by simp [hn.ne']]),
    Finset.card_insert_of_notMem hl,Finset.card_image_of_injOn inj] at h
  omega

def flag (c : Composition n) : Finset (Cut n) := by
  classical
  exact Finset.univ.filter fun A => ∃ b ∈ c.boundaries, suffixAt A b

lemma mem_flag {c : Composition n} {A : Cut n} :
    A ∈ flag c ↔ ∃ b ∈ c.boundaries, suffixAt A b := by
  classical
  simp [flag]

lemma flag_shape {g : chamber n} (hg : Canonical g) : flag (shape g) = walls g := by
  ext A
  rw [mem_flag,shape_boundaries]
  constructor
  · rintro ⟨b,hb,h⟩
    simp only [Finset.mem_insert,Finset.mem_image] at hb
    rcases hb with rfl|rfl|⟨B,hB,rfl⟩
    · obtain ⟨i,hi⟩ := A.property.2
      exact ((Finset.mem_compl.mp hi) ((h i).mpr (by simp))).elim
    · obtain ⟨i,hi⟩ := A.property.1
      exact (i.isLt.not_ge ((h i).mp hi)).elim
    · have e : A = B := by
        apply Subtype.ext
        ext i
        rw [h i,canonical_suffix hg hB i]
      rwa [e]
  · exact fun ha => ⟨start A,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ ha)),canonical_suffix hg ha⟩

lemma flag_injective : Function.Injective (flag (n := n)) := by
  intro c d h
  apply (compositionEquiv n).injective
  apply CompositionAsSet.ext
  change c.boundaries = d.boundaries
  ext b
  by_cases hz : b = 0
  · subst b
    exact iff_of_true c.toCompositionAsSet.zero_mem d.toCompositionAsSet.zero_mem
  by_cases hl : b = Fin.last n
  · subst b
    exact iff_of_true c.toCompositionAsSet.getLast_mem d.toCompositionAsSet.getLast_mem
  obtain ⟨A,ha⟩ := suffix_exists b hz hl
  have iff (x : Composition n) : b ∈ x.boundaries ↔ A ∈ flag x := by
    rw [mem_flag]
    exact ⟨fun hb => ⟨b,hb,ha⟩,fun ⟨u,hu,h'⟩ =>
      ((suffix_start h').symm.trans (suffix_start ha)) ▸ hu⟩
  rw [iff c,iff d,h]

lemma canonical_of_flag {g : chamber n} {c : Composition n} (h : walls g = flag c) :
    Canonical g := by
  intro A ha i j hij hi
  rw [h,mem_flag] at ha
  obtain ⟨_,_,he⟩ := ha
  exact (he j).mpr (((he i).mp hi).trans hij)

lemma shape_eq {g : chamber n} {c : Composition n} (h : walls g = flag c) :
    shape g = c :=
  flag_injective ((flag_shape (canonical_of_flag h)).trans h)
/-- The expected k-skeleton. A chamber with d walls has horizontal
dimension n-1-d and n additional label dimensions. -/
def skeleton (k : ℕ) : Set Q :=
  insert Q.point (Cq.chart '' {a | 2*n-1-k ≤ (walls a.1).card})

lemma skeleton_closed [T2Space Q] (hn : 0 < n) (k : ℕ) : IsClosed (skeleton Cq k) := by
  obtain _|n := n
  · omega
  have := chamberCompact n
  have : CompactSpace (Spaces.sphere 1) :=
    inferInstanceAs (CompactSpace (P202.Cellular.Sphere (1+1)))
  exact ((((closed_depth _ _).preimage continuous_fst).isCompact.image
    Cq.chart.continuous).insert _).isClosed

lemma skeleton_mem (g : chamber n) (x : Label n)
    (hx : ∀ i, x i ≠ (Spaces.sphere 1).point) (k : ℕ) :
    Cq.chart (g,x) ∈ skeleton Cq k ↔ 2*n-1-k ≤ (walls g).card := by
  constructor
  · rintro (e|⟨⟨h,y⟩,hh,e⟩)
    · obtain ⟨i,hi⟩ := (Cq.chart_base _ _).mp e
      exact (hx i hi).elim
    · obtain ⟨s,rfl,rfl,_⟩ := (Cq.chart_eq _ _ _ _ hx).mp e.symm
      rw [← walls_map g s,Finset.card_map]
      exact hh
  · exact fun h => Or.inr ⟨(g,x),h,rfl⟩

lemma skeleton_start (k : ℕ) (h : k < n) : skeleton Cq k = {Q.point} := by
  ext x
  constructor
  · rintro (e|⟨a,ha,rfl⟩)
    · exact e
    · change 2*n-1-k ≤ (walls a.1).card at ha
      have := walls_bound a.1
      omega
  · exact fun e => Or.inl e

lemma skeleton_end (k : ℕ) (h : 2*n-1 ≤ k) : skeleton Cq k = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨a,rfl⟩ := Cq.quotient.surjective x
  exact Or.inr ⟨a,show 2*n-1-k ≤ (walls a.1).card by omega,rfl⟩

lemma skeleton_mono : Monotone (skeleton Cq) := by
  intro k l h x hx
  rcases hx with e|⟨a,ha,rfl⟩
  · exact Or.inl e
  · exact Or.inr ⟨a,(Nat.sub_le_sub_left h _).trans ha,rfl⟩

lemma diskCompact (d : ℕ) : CompactSpace (Disk d) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

lemma edgeClosed (d : ℕ) : IsClosed (edge d) :=
  isClosed_eq continuous_subtype_val.norm continuous_const

lemma rimCG (k : ℕ) : IsCGWH (Rim (k+1)) := by
  have := diskCompact (k+1)
  have : CompactSpace (edge (k+1)) := isCompact_iff_compactSpace.mp (edgeClosed _).isCompact
  exact ⟨inferInstanceAs (UCompactlyGeneratedSpace.{0} (edge (k+1))),
    weakHausdorff_of_t2 (A := edge (k+1))⟩

lemma sphereT2 (d : ℕ) : T2Space (Quotient (collapse d)) := by
  let w (x : Disk d) := 1 - ‖x.val‖
  let f (x : Disk d) := (w x, w x • x.val)
  have hw (x : Disk d) : w x = 0 ↔ x ∈ edge d := sub_eq_zero.trans eq_comm
  let F := Quotient.lift (s := collapse d) f (by
    rintro x y (rfl|⟨hx,hy⟩)
    · rfl
    · simp [f,(hw x).mpr hx,(hw y).mpr hy])
  have hc : Continuous F := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous f
    unfold f w
    fun_prop
  refine T2Space.of_injective_continuous ?_ hc
  intro x y
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  intro e
  change f x = f y at e
  have h : w x = w y := congrArg Prod.fst e
  apply Quotient.sound
  by_cases hz : w x = 0
  · exact Or.inr ⟨(hw x).mp hz,(hw y).mp (h.symm.trans hz)⟩
  have eq : w x • x.val = w y • y.val := congrArg Prod.snd e
  rw [← h] at eq
  exact Or.inl (Subtype.ext (smul_right_injective _ hz eq))

lemma sphereCG (k : ℕ) : IsCGWH (BallSphere (k+1)) := by
  have := diskCompact (k+1)
  have := sphereT2 (k+1)
  exact ⟨inferInstanceAs (UCompactlyGeneratedSpace.{0} (Quotient (collapse (k+1)))),
    weakHausdorff_of_t2 (A := Quotient (collapse (k+1)))⟩

lemma stageCG [T2Space Q] [CompactSpace Q] (hn : 0 < n) (k : ℕ) :
    IsCGWH (stage (skeleton Cq k) (Set.mem_insert Q.point _)) := by
  have : CompactSpace (skeleton Cq k) :=
    isCompact_iff_compactSpace.mp (skeleton_closed Cq hn k).isCompact
  exact ⟨inferInstanceAs (UCompactlyGeneratedSpace.{0} (skeleton Cq k)),
    weakHausdorff_of_t2 (A := skeleton Cq k)⟩

def stratum (c : Composition n) : Set (chamber n × Label n) :=
  {z | walls z.1 = flag c ∧ ∀ i, z.2 i ≠ (Spaces.sphere 1).point}

lemma stratum_dim (hn : 0 < n) {k : ℕ} (j : CellIndex n (k+1))
    {z} (h : z ∈ stratum j.val) :
    Cq.chart z ∈ skeleton Cq (k+1) \ skeleton Cq k := by
  have hl := shape_length hn (canonical_of_flag h.1)
  rw [shape_eq h.1] at hl
  have := j.property
  exact ⟨(skeleton_mem Cq _ _ h.2 _).mpr (by omega),
    fun e => by have := (skeleton_mem Cq _ _ h.2 _).mp e; omega⟩

include Cq in
lemma stratum_unique {k : ℕ} {i j : CellIndex n k} {z w}
    (hz : z ∈ stratum i.val) (hw : w ∈ stratum j.val)
    (e : Cq.chart z = Cq.chart w) : i = j ∧ z = w := by
  obtain ⟨hg,hx⟩ := canonical_unique Cq _ _ _ _ hz.2
    (canonical_of_flag hz.1) (canonical_of_flag hw.1) e
  exact ⟨Subtype.ext (flag_injective (hz.1.symm.trans
    ((congrArg walls hg).trans hw.1))),Prod.ext hg hx⟩

lemma stratum_cover (hn : 0 < n) {k : ℕ} {x : Q}
    (hx : x ∈ skeleton Cq (k+1) \ skeleton Cq k) :
    ∃ j : CellIndex n (k+1), ∃ z ∈ stratum j.val, Cq.chart z = x := by
  obtain ⟨⟨g,y⟩,rfl⟩ := Cq.quotient.surjective x
  have hy : ∀ i, y i ≠ (Spaces.sphere 1).point := fun i e =>
    hx.2 (Or.inl ((Cq.chart_base _ _).mpr ⟨i,e⟩))
  obtain ⟨s,hg,hs⟩ := normalization g
  have he := (Cq.chart_eq g (reindex s g) y (y ∘ s) hy).mpr ⟨s,rfl,rfl,hs⟩
  have lo := (skeleton_mem Cq _ _ hy _).mp hx.1
  have hi := mt (skeleton_mem Cq _ _ hy k).mpr hx.2
  refine ⟨⟨shape (reindex s g),?_⟩,(reindex s g,y ∘ s),
    ⟨(flag_shape hg).symm,fun i => hy _⟩,he.symm⟩
  rw [shape_length hn hg,← Finset.card_map (f := (cuts s).toEmbedding),walls_map]
  omega

/-- Data to be constructed in chamber coordinates before descending to Q. -/
structure Param (n k : ℕ) where
  rep : CellIndex n (k+1) → C(Disk (k+1), chamber n × Label n)
  face : ∀ j x, flag j.val ⊆ walls (rep j x).1
  fat : ∀ j, ∃ i, (rep j (corner (k+1)).val).2 i = (Spaces.sphere 1).point
  bij : ∀ j, Set.BijOn (rep j) (edge (k+1))ᶜ (stratum j.val)
  boundary : ∀ j x, x ∈ edge (k+1) → rep j x ∉ stratum j.val

variable {k : ℕ} (R : Param n k)

include R in
lemma flag_size (hn : 0 < n) (j : CellIndex n (k+1)) :
    (flag j.val).card + 1 = j.val.length := by
  have hz : (0 : Fin (k+1) → ℝ) ∈ Disk (k+1) := by simp [Disk]
  have he : (⟨_,hz⟩ : Disk (k+1)) ∉ edge (k+1) := by simp [edge]
  have h := ((R.bij j).mapsTo he).1
  have hl := shape_length hn (canonical_of_flag h)
  rw [shape_eq h,h] at hl
  exact hl.symm

lemma rep_mem (hn : 0 < n) (j : CellIndex n (k+1)) (x : Disk (k+1)) :
    Cq.chart (R.rep j x) ∈ skeleton Cq (k+1) := by
  have := Finset.card_le_card (R.face j x)
  have := flag_size R hn j
  have := j.property
  exact Or.inr ⟨_,show 2*n-1-(k+1) ≤ (walls (R.rep j x).1).card by omega,rfl⟩

lemma rep_edge (hn : 0 < n) (j : CellIndex n (k+1)) (x : edge (k+1)) :
    Cq.chart (R.rep j x.val) ∈ skeleton Cq k := by
  by_cases hy : ∀ i, (R.rep j x.val).2 i ≠ (Spaces.sphere 1).point
  · have hs : flag j.val ⊂ walls (R.rep j x.val).1 :=
      ⟨R.face j _, fun h => R.boundary _ _ x.property
        ⟨Finset.Subset.antisymm h (R.face j _),hy⟩⟩
    have := Finset.card_lt_card hs
    have := flag_size R hn j
    have := j.property
    exact (skeleton_mem Cq _ _ hy _).mpr (show 2*n-1-k ≤ (walls (R.rep j x.val).1).card by omega)
  · push Not at hy
    exact Or.inl ((Cq.chart_base _ _).mpr hy)

def cell (hn : 0 < n) (j : CellIndex n (k+1)) :
    C(Disk (k+1), skeleton Cq (k+1)) :=
  ⟨fun x => ⟨_,rep_mem Cq R hn j x⟩,
    (Cq.chart.continuous.comp (R.rep j).continuous).subtype_mk _⟩

abbrev X (k : ℕ) := stage (skeleton Cq k) (Set.mem_insert Q.point _)

def attaching (hn : 0 < n) (j : CellIndex n (k+1)) :
    BasedMap (Rim (k+1)) (X Cq k) :=
  ⟨⟨fun x => ⟨_,rep_edge Cq R hn j x⟩,
    ((Cq.chart.continuous.comp (R.rep j).continuous).comp
      continuous_subtype_val).subtype_mk _⟩,
    Subtype.ext ((Cq.chart_base _ _).mpr (R.fat j))⟩

lemma cell_bij (hn : 0 < n) : Set.BijOn
    (fun z : CellIndex n (k+1) × Disk (k+1) => (cell Cq R hn z.1 z.2).val)
    {z | z.2 ∉ edge (k+1)} (skeleton Cq (k+1) \ skeleton Cq k) := by
  refine ⟨fun z hz => stratum_dim Cq hn z.1 ((R.bij _).mapsTo hz),?_,?_⟩
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy e
    obtain ⟨rfl,h⟩ := stratum_unique Cq ((R.bij i).mapsTo hx) ((R.bij j).mapsTo hy) e
    exact Prod.ext rfl ((R.bij i).injOn hx hy h)
  · intro x hx
    obtain ⟨j,z,hz,rfl⟩ := stratum_cover Cq hn hx
    obtain ⟨y,hy,rfl⟩ := (R.bij j).surjOn hz
    exact ⟨(j,y),hy,rfl⟩

structure Projection (hn : 0 < n) (i : CellIndex n (k+1)) where
  p : BasedMap (X Cq (k+1)) (BallSphere (k+1))
  old : ∀ x : skeleton Cq (k+1), x.val ∈ skeleton Cq k → p x = (BallSphere (k+1)).point
  other : ∀ j, i ≠ j → ∀ x, p (cell Cq R hn j x) = (BallSphere (k+1)).point
  own : ∀ x, p (cell Cq R hn i x) = diskMap (k+1) x

variable [CompactSpace Q] [T2Space Q]

def projection (hn : 0 < n) (i : CellIndex n (k+1)) : Projection Cq R hn i := by
  classical
  let J := CellIndex n (k+1)
  letI : TopologicalSpace J := ⊥
  letI : DiscreteTopology J := ⟨rfl⟩
  letI : CompactSpace (skeleton Cq k) :=
    isCompact_iff_compactSpace.mp (skeleton_closed Cq hn k).isCompact
  have := diskCompact (k+1)
  let A := (skeleton Cq k) ⊕ (J × Disk (k+1))
  let inc : skeleton Cq k → skeleton Cq (k+1) :=
    Set.inclusion (skeleton_mono Cq (Nat.le_succ k))
  let f : C(A,skeleton Cq (k+1)) :=
    ⟨Sum.elim inc (fun z => cell Cq R hn z.1 z.2),
      continuous_sum_dom.mpr ⟨continuous_inclusion (skeleton_mono Cq (Nat.le_succ k)),
        continuous_prod_of_discrete_left.mpr fun j => (cell Cq R hn j).continuous⟩⟩
  have hf : Topology.IsQuotientMap f := by
    apply Topology.IsQuotientMap.of_surjective_continuous _ f.continuous
    intro x
    by_cases h : x.val ∈ skeleton Cq k
    · exact ⟨.inl ⟨_,h⟩,rfl⟩
    obtain ⟨z,_,hz⟩ := (cell_bij Cq R hn).surjOn ⟨x.property,h⟩
    exact ⟨.inr z,Subtype.ext hz⟩
  let b := (BallSphere (k+1)).point
  let t (j : J) : C(Disk (k+1),BallSphere (k+1)) :=
    if i = j then diskMap _ else ContinuousMap.const _ b
  let g : C(A,BallSphere (k+1)) :=
    ⟨Sum.elim (fun _ => b) (fun z => t z.1 z.2),
      continuous_sum_dom.mpr ⟨continuous_const,
        continuous_prod_of_discrete_left.mpr fun j => (t j).continuous⟩⟩
  have gb (z : A) (h : (f z).val ∈ skeleton Cq k) : g z = b := by
    rcases z with z|⟨j,x⟩
    · rfl
    have he : x ∈ edge (k+1) := by
      by_contra hx
      exact ((cell_bij Cq R hn).mapsTo (x := (j,x)) hx).2 h
    change t j x = b
    unfold t
    split
    · exact Quotient.sound (Or.inr ⟨he,(corner (k+1)).property⟩)
    · rfl
  have hg : Function.FactorsThrough g f := by
    intro z w e
    by_cases h : (f z).val ∈ skeleton Cq k
    · exact (gb z h).trans (gb w (e ▸ h)).symm
    have hw : (f w).val ∉ skeleton Cq k := by rwa [← e]
    rcases z with z|⟨j,x⟩
    · exact (h z.property).elim
    rcases w with w|⟨l,y⟩
    · exact (hw w.property).elim
    have eq : (j,x) = (l,y) := (cell_bij Cq R hn).injOn
      (fun hx => h (rep_edge Cq R hn j ⟨x,hx⟩))
      (fun hy => hw (rep_edge Cq R hn l ⟨y,hy⟩)) (congrArg Subtype.val e)
    exact congrArg (fun z : J × Disk (k+1) => g (.inr z)) eq
  have lift (z : A) : hf.lift g hg (f z) = g z :=
    DFunLike.congr_fun (hf.lift_comp g hg) z
  refine ⟨⟨hf.lift g hg,lift (.inl ⟨_,Set.mem_insert Q.point _⟩)⟩,
    fun x h => lift (.inl ⟨_,h⟩),?_,?_⟩
  · intro j hj x
    exact (lift (.inr (j,x))).trans (show t j x = b by simp [t,hj])
  · intro x
    exact (lift (.inr (i,x))).trans (show t i x = diskMap _ x by simp [t])

def adjacentMap (hn : 0 < n) (T : ∀ k, Param n k) (k : ℕ)
    (i : CellIndex n (k+1)) (j : CellIndex n (k+2)) :=
  (projection Cq (T k) hn i).p.comp (attaching Cq (T (k+1)) hn j)

def assemble (hn : 0 < n) (T : ∀ k, Param n k)
    (inc : ∀ k i j, ∃ m, Sheets m (adjacentMap Cq hn T k i j) ∧
      (∀ b, Split j.val.blocks i.val.blocks b → m = b) ∧
      (m ≠ 0 → Split j.val.blocks i.val.blocks m)) : Diagram n Q where
  X := skeleton Cq
  pt _ := Set.mem_insert _ _
  closed := skeleton_closed Cq hn
  mono := skeleton_mono Cq
  start := skeleton_start Cq 0 hn
  finish := skeleton_end Cq
  cg := stageCG Cq hn
  rimCG := rimCG
  sphereCG := sphereCG
  cell k := cell Cq (T k) hn
  a k := attaching Cq (T k) hn
  attach _ _ _ := rfl
  interiors k := cell_bij Cq (T k) hn
  p k i := (projection Cq (T k) hn i).p
  old k i := (projection Cq (T k) hn i).old
  other k i := (projection Cq (T k) hn i).other
  own k i := (projection Cq (T k) hn i).own
  incidence := inc

namespace Face
variable (c : Composition n)

def Up (A : Cut n) := ∀ x ∈ A.val, ∀ y, c.index x < c.index y → y ∈ A.val

lemma suffix_iff (b : Fin (c.length+1)) (x : Fin n) :
    (c.boundary b).val ≤ x.val ↔ b.val ≤ (c.index x).val := by
  change c.sizeUpTo b.val ≤ x.val ↔ _
  refine ⟨fun h => le_of_not_gt fun e => ?_,
    fun h => (c.monotone_sizeUpTo h).trans (c.sizeUpTo_index_le _)⟩
  exact (c.lt_sizeUpTo_index_succ x).not_ge ((c.monotone_sizeUpTo e).trans h)

lemma flag_iff (A : Cut n) : A ∈ flag c ↔
    ∀ x ∈ A.val, ∀ y, c.index x ≤ c.index y → y ∈ A.val := by
  rw [mem_flag]
  constructor
  · rintro ⟨b,hb,h⟩ x hx y he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hb
    exact (h y).mpr ((suffix_iff c i y).mpr (((suffix_iff c i x).mp
      ((h x).mp hx)).trans he))
  · intro h
    obtain ⟨x,hx,hm⟩ := Finset.exists_min_image A.val c.index A.property.1
    refine ⟨c.boundary (c.index x).castSucc,Finset.mem_map.mpr
      ⟨_,Finset.mem_univ _,rfl⟩,fun y => ?_⟩
    rw [suffix_iff]
    exact ⟨hm y,h x hx y⟩

lemma positive_up {g : chamber n} (hg : flag c ⊆ walls g)
    (A : Cut n) (ha : 0 < g.val A) : Up c A := by
  intro x hx y h
  let b := (c.index y).castSucc
  let s := Finset.univ.filter (fun z : Fin n => c.index y ≤ c.index z)
  have hs (z) : z ∈ s ↔ c.index y ≤ c.index z := by simp [s]
  let B : Cut n := ⟨s,⟨y,(hs y).mpr le_rfl⟩,⟨x,Finset.mem_compl.mpr
    (mt (hs x).mp h.not_ge)⟩⟩
  have hb : B ∈ flag c := (flag_iff c B).mpr fun i hi j he =>
    (hs j).mpr (((hs i).mp hi).trans he)
  have hp : 0 < g.val B := by rw [(mem_walls _ _).mp (hg hb)]; exact zero_lt_one
  exact (g.property.2.1 A B ha hp).resolve_left
    (fun e => h.not_ge ((hs x).mp (e hx))) ((hs y).mpr le_rfl)

abbrev LocalCut := Σ i : Fin c.length, Cut (c.blocksFun i)

def extend (i : Fin c.length) (a : Cut (c.blocksFun i)) : Cut n := by
  let s := Finset.univ.filter fun x =>
    i < c.index x ∨ ∃ u ∈ a.val, c.embedding i u = x
  refine ⟨s,?_,?_⟩
  · obtain ⟨u,hu⟩ := a.property.1
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨u,hu,rfl⟩⟩⟩
  · obtain ⟨u,hu⟩ := a.property.2
    refine ⟨c.embedding i u,Finset.mem_compl.mpr fun h => ?_⟩
    rcases (Finset.mem_filter.mp h).2 with h|⟨v,hv,e⟩
    · simp [c.index_embedding] at h
    · exact (Finset.mem_compl.mp hu) ((c.embedding i).injective e ▸ hv)

def extCut (z : LocalCut c) := extend c z.1 z.2

variable {c} {i j : Fin c.length} {a : Cut (c.blocksFun i)} {b : Cut (c.blocksFun j)}

lemma mem_ext (x : Fin n) : x ∈ (extend c i a).val ↔
    i < c.index x ∨ ∃ u ∈ a.val, c.embedding i u = x := by simp [extend]

@[simp] lemma mem_block (u : Fin (c.blocksFun i)) :
    c.embedding i u ∈ (extend c i a).val ↔ u ∈ a.val := by
  simp [mem_ext,c.index_embedding]

lemma index_ge {x : Fin n} (h : x ∈ (extend c i a).val) : i ≤ c.index x := by
  rcases (mem_ext _).mp h with e|⟨u,_,rfl⟩
  · exact e.le
  · rw [c.index_embedding]

lemma ext_lt (h : i < j) : (extend c j b).val ⊆ (extend c i a).val :=
  fun _ hx => (mem_ext _).mpr (.inl (h.trans_le (index_ge hx)))

lemma ext_sub {a' : Cut (c.blocksFun i)} :
    (extend c i a).val ⊆ (extend c i a').val ↔ a.val ⊆ a'.val := by
  refine ⟨fun h u hu => (mem_block _).mp (h ((mem_block _).mpr hu)),fun h x hx => ?_⟩
  rcases (mem_ext _).mp hx with e|⟨u,hu,rfl⟩
  · exact (mem_ext _).mpr (.inl e)
  · exact (mem_block _).mpr (h hu)

lemma ext_not_flag : extend c i a ∉ flag c := by
  obtain ⟨u,hu⟩ := a.property.1
  obtain ⟨v,hv⟩ := a.property.2
  intro h
  exact (Finset.mem_compl.mp hv) ((mem_block _).mp ((flag_iff c _).mp h _
    ((mem_block _).mpr hu) (c.embedding i v) (by simp [c.index_embedding])))

lemma ext_inj (c : Composition n) : Function.Injective (extCut c) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  change extend c i a = extend c j b at e
  obtain ⟨u,hu⟩ := a.property.1
  obtain ⟨v,hv⟩ := b.property.1
  have hvv : c.embedding j v ∈ (extend c i a).val := by rw [e]; exact (mem_block _).mpr hv
  have huu : c.embedding i u ∈ (extend c j b).val := by rw [← e]; exact (mem_block _).mpr hu
  have h : i = j := le_antisymm ((index_ge hvv).trans_eq (c.index_embedding j v))
    ((index_ge huu).trans_eq (c.index_embedding i u))
  subst j
  have : a = b := Subtype.ext (Finset.ext fun x => by
    rw [← mem_block (a := a),← mem_block (a := b),e])
  subst b
  rfl

lemma classify {A : Cut n} (hu : Up c A) (hf : A ∉ flag c) :
    ∃ z : LocalCut c, extCut c z = A := by
  rw [flag_iff] at hf
  push Not at hf
  obtain ⟨x,hx,y,hxy,hy⟩ := hf
  have e := hxy.eq_or_lt.resolve_right (fun h => hy (hu _ hx _ h))
  let i := c.index x
  have emb (z : Fin n) (hz : c.index z = i) : ∃ v, c.embedding i v = z := by
    unfold i at *
    rw [← hz]
    exact c.mem_range_embedding z
  obtain ⟨u,eu⟩ := emb x rfl
  obtain ⟨v,ev⟩ := emb y e.symm
  let a : Cut (c.blocksFun i) :=
    ⟨Finset.univ.filter (fun t => c.embedding i t ∈ A.val),
      ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eu.symm ▸ hx⟩⟩,
      ⟨v,Finset.mem_compl.mpr fun h => hy (ev ▸ (Finset.mem_filter.mp h).2)⟩⟩
  refine ⟨⟨i,a⟩,Subtype.ext (Finset.ext fun z => ?_)⟩
  change z ∈ (extend c i a).val ↔ _
  rw [mem_ext]
  constructor
  · rintro (h|⟨w,hw,rfl⟩)
    · exact hu _ hx _ h
    · exact (Finset.mem_filter.mp hw).2
  · intro hz
    rcases lt_trichotomy i (c.index z) with h|h|h
    · exact .inl h
    · obtain ⟨w,rfl⟩ := emb z h.symm
      exact .inr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,rfl⟩
    · exact (hy (hu _ hz _ (h.trans_eq e))).elim

lemma comparable {A B : Cut n} (ha : A ∈ flag c) (hb : Up c B) :
    A.val ⊆ B.val ∨ B.val ⊆ A.val := by
  by_cases h : B.val ⊆ A.val
  · exact .inr h
  obtain ⟨x,hx,hxa⟩ := Finset.not_subset.mp h
  exact .inl fun y hy => hb _ hx _ (lt_of_not_ge fun e =>
    hxa ((flag_iff c A).mp ha _ hy x e))

abbrev Factors (c : Composition n) := ∀ i, chamber (c.blocksFun i)
open scoped Classical

def weight (r : Factors c) (A : Cut n) : ℝ :=
  if A ∈ flag c then 1 else
    if h : ∃ z, extCut c z = A then
      (r h.choose.1).val h.choose.2 else 0

lemma wt_flag (r : Factors c) {A} (h : A ∈ flag c) : weight r A = 1 :=
  ite_eq_left h

lemma wt_ext (r : Factors c) (z : LocalCut c) :
    weight r (extCut c z) = (r z.1).val z.2 := by
  have h : ∃ w, extCut c w = extCut c z := ⟨z,rfl⟩
  have hn : extCut c z ∉ flag c := ext_not_flag
  unfold weight
  rw [ite_eq_right hn,dite_eq_left h,ext_inj c h.choose_spec]

lemma wt_cases (r : Factors c) (A : Cut n) (h : weight r A ≠ 0) :
    A ∈ flag c ∨ ∃ z, extCut c z = A := by
  by_contra! he
  exact h (by rw [weight,ite_eq_right he.1,dite_eq_right (not_exists.mpr he.2)])

lemma wt_up (r : Factors c) {A} (h : 0 < weight r A) : Up c A := by
  rcases wt_cases r A h.ne' with hf|⟨⟨i,a⟩,rfl⟩
  · exact fun x hx y e => (flag_iff _ _).mp hf x hx y e.le
  · exact fun x hx y e => (mem_ext _).mpr (.inl ((index_ge hx).trans_lt e))

lemma wt_nested (r : Factors c) : Nested (weight r) := by
  intro A B ha hb
  rcases wt_cases r A ha.ne' with hf|⟨⟨i,a⟩,rfl⟩
  · exact comparable hf (wt_up r hb)
  rcases wt_cases r B hb.ne' with hf|⟨⟨j,b⟩,rfl⟩
  · exact (comparable hf (wt_up r ha)).symm
  rcases lt_trichotomy i j with h|rfl|h
  · exact .inr (ext_lt h)
  · rw [wt_ext] at ha hb
    exact ((r i).property.2.1 a b ha hb).imp ext_sub.mpr ext_sub.mpr
  · exact .inl (ext_lt h)

abbrev ClosedFace (c : Composition n) := {g : chamber n // flag c ⊆ walls g}

def join (r : Factors c) : ClosedFace c := by
  refine ⟨⟨weight r,?_,wt_nested r,?_⟩,fun A ha => (mem_walls _ _).mpr (wt_flag r ha)⟩
  · intro A
    by_cases h : weight r A = 0
    · exact h.ge
    rcases wt_cases r A h with hf|⟨z,rfl⟩
    · rw [wt_flag r hf]; exact zero_le_one
    · rw [wt_ext]; exact (r _).property.1 _
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro A
    by_cases h : weight r A = 0
    · simp [h]
    rcases wt_cases r A h with hf|⟨z,rfl⟩
    · simp [wt_flag r hf]
    · rw [wt_ext]
      exact (norm_le_pi_norm _ _).trans (r z.1).property.2.2

def restrict (g : ClosedFace c) : Factors c := by
  intro i
  refine ⟨fun a => g.val.val (extend c i a),fun _ => g.val.property.1 _,?_,?_⟩
  · intro a b ha hb
    exact (g.val.property.2.1 _ _ ha hb).imp ext_sub.mp ext_sub.mp
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a =>
      (norm_le_pi_norm g.val.val _).trans g.val.property.2.2

def homeo (c : Composition n) : Factors c ≃ₜ ClosedFace c where
  toFun := join
  invFun := restrict
  left_inv r := funext fun i => Subtype.ext (funext fun a => wt_ext r ⟨i,a⟩)
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext A
    change weight (restrict g) A = g.val.val A
    by_cases h : A ∈ flag c
    · exact (wt_flag _ h).trans ((mem_walls _ _).mp (g.property h)).symm
    by_cases he : ∃ z, extCut c z = A
    · obtain ⟨z,rfl⟩ := he
      exact wt_ext _ _
    · rw [weight,ite_eq_right h,dite_eq_right he]
      exact (g.val.property.1 A).eq_or_lt.resolve_right fun hp =>
        he (classify (positive_up c g.property A hp) h)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun A => ?_) _) _
    change Continuous (fun r : Factors c => weight r A)
    unfold weight
    split
    · exact continuous_const
    split
    · exact (continuous_apply _).comp (continuous_subtype_val.comp (continuous_apply _))
    · exact continuous_const
  continuous_invFun := by
    refine continuous_pi fun i => Continuous.subtype_mk (continuous_pi fun a => ?_) _
    change Continuous (fun g : ClosedFace c => g.val.val (extend c i a))
    exact (continuous_apply (extend c i a)).comp (continuous_subtype_val.comp
      (continuous_subtype_val : Continuous (fun g : ClosedFace c => g.val)))

lemma walls_join (r : Factors c) : walls (join r).val = flag c ↔
    ∀ i, ∀ a, (r i).val a ≠ 1 := by
  constructor
  · intro h i a e
    have hm : extend c i a ∈ walls (join r).val :=
      (mem_walls _ _).mpr ((wt_ext r ⟨i,a⟩).trans e)
    exact ext_not_flag (h ▸ hm)
  · intro h
    refine Finset.Subset.antisymm (fun A ha => ?_) (join r).property
    have e : weight r A = 1 := (mem_walls _ _).mp ha
    rcases wt_cases r A (e.trans_ne one_ne_zero) with hf|⟨z,rfl⟩
    · exact hf
    · exact (h _ _ ((wt_ext _ _).symm.trans e)).elim

end Face

namespace CircleParam

abbrev S := Spaces.sphere 1
def den (t : ℝ) := t^2 + (1 - |t|)^2

lemma pos (t : ℝ) : 0 < den t := by
  unfold den
  by_cases h : t = 0
  · simp [h]
  · positivity

def vec (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(t^2 - (1 - |t|)^2) / den t, 2*t*(1 - |t|) / den t]

def loop (t : ℝ) : S := by
  refine ⟨vec t,?_⟩
  rw [Metric.mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  change ((t^2 - (1 - |t|)^2) / den t)^2 + (2*t*(1 - |t|) / den t)^2 = _
  have := (pos t).ne'
  field_simp
  unfold den
  ring

lemma cont : Continuous loop := by
  refine Continuous.subtype_mk ?_ _
  change Continuous vec
  unfold vec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  have h : Continuous den := by unfold den; fun_prop
  fin_cases i
  · change Continuous (fun t : ℝ => (t^2 - (1 - |t|)^2) / den t)
    exact Continuous.div (by fun_prop) h fun t => (pos t).ne'
  · change Continuous (fun t : ℝ => 2*t*(1 - |t|) / den t)
    exact Continuous.div (by fun_prop) h fun t => (pos t).ne'

lemma eq_iff (t : ℝ) (y : S) : loop t = y ↔
    t^2 - (1 - |t|)^2 = y.val 0 * den t ∧ 2*t*(1 - |t|) = y.val 1 * den t := by
  rw [← div_eq_iff (pos t).ne',← div_eq_iff (pos t).ne']
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · intro h
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h.1
    · exact h.2

lemma base (t : ℝ) : loop t = S.point ↔ |t| = 1 := by
  rw [eq_iff]
  have h0 : S.point.val 0 = 1 := by simp [S,Spaces.sphere,based,EuclideanSpace.single]
  have h1 : S.point.val 1 = 0 := by simp [S,Spaces.sphere,based,EuclideanSpace.single]
  rw [h0,h1]
  unfold den
  exact ⟨fun h => by nlinarith [h.1],fun h => by simp [h]⟩

lemma ratio {t : ℝ} (h : |t| < 1) :
    (loop t).val 1 / (1 - (loop t).val 0) = t / (1 - |t|) := by
  change (2*t*(1 - |t|) / den t) / (1 - (t^2 - (1 - |t|)^2) / den t) = _
  have hd := pos t
  have hu := sub_pos.mpr h
  have hne : 0 < 1 - (t^2 - (1 - |t|)^2) / den t := sub_pos.mpr
    ((div_lt_iff₀ hd).mpr (by unfold den; nlinarith [sq_pos_of_pos hu]))
  rw [div_eq_div_iff hne.ne' hu.ne']
  field_simp
  unfold den
  ring

lemma inj {t u : ℝ} (ht : |t| < 1) (hu : |u| < 1) (e : loop t = loop u) :
    t = u := by
  have eq := ratio ht
  rw [e,ratio hu] at eq
  have h := (div_eq_div_iff (sub_pos.mpr hu).ne' (sub_pos.mpr ht).ne').mp eq
  have h' := congrArg abs h
  rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hu),abs_of_pos (sub_pos.mpr ht)] at h'
  have he : |u| = |t| := by nlinarith
  rw [he] at h
  exact (mul_right_cancel₀ (sub_pos.mpr ht).ne' h).symm

lemma onto (y : S) (hy : y ≠ S.point) : ∃ t, |t| < 1 ∧ loop t = y := by
  have h : (y.val 0)^2 + (y.val 1)^2 = 1 := by
    have e := EuclideanSpace.real_norm_sq_eq y.val
    rw [Fin.sum_univ_two,show ‖y.val‖ = 1 by simp] at e
    exact e.symm.trans (one_pow _)
  have hp : 0 < 1 - y.val 0 := by
    by_contra! he
    have h0 : y.val 0 = 1 := by nlinarith [sq_nonneg (y.val 1)]
    have h1 : y.val 1 = 0 := by nlinarith
    apply hy
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [S,Spaces.sphere,based,EuclideanSpace.single,h0,h1]
  let d := 1 - y.val 0 + |y.val 1|
  have hd : 0 < d := add_pos_of_pos_of_nonneg hp (abs_nonneg _)
  refine ⟨y.val 1 / d,?_,?_⟩
  · rw [abs_div,abs_of_pos hd,div_lt_iff₀ hd]
    unfold d
    linarith
  · rw [eq_iff]
    unfold den
    rw [abs_div,abs_of_pos hd,show 1 - |y.val 1| / d = (1 - y.val 0) / d by
      field_simp; unfold d; ring]
    constructor
    · field_simp
      linear_combination (1 - y.val 0) * h
    · field_simp
      linear_combination -y.val 1 * h
end CircleParam

namespace Parameters

def block (m : ℕ) (hm : 1 ≤ m) : Disk (m-1) ≃ₜ chamber m := by
  cases m with
  | zero => omega
  | succ m => exact chamberHomeo m

lemma block_edge (m : ℕ) (hm : 1 ≤ m) (x : Disk (m-1)) :
    ‖x.val‖ = 1 ↔ ∃ A, (block m hm x).val A = 1 := by
  cases m with
  | zero => omega
  | succ m => exact boundary x

abbrev Coord (c : Composition n) := Fin n ⊕ Σ i, Fin (c.blocksFun i - 1)

variable {d : ℕ} (j : CellIndex n d)

def positions : Coord j.val ≃ Fin d := by
  apply Fintype.equivOfCardEq
  simp only [Coord,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  have h : ∑ i, (j.val.blocksFun i - 1 + 1) = n := by
    convert j.val.sum_blocksFun using 1
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (j.val.one_le_blocksFun i)
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  have := j.property
  omega

lemma bound (x : Disk d) (i : Fin d) : |x.val i| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (by simpa only [Metric.mem_closedBall,dist_zero_right]
    using x.property)

lemma inside_iff (x : Disk d) : x ∉ edge d ↔ ∀ i, |x.val i| < 1 := by
  have h : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  change ‖x.val‖ ≠ 1 ↔ _
  exact ⟨fun e i => by simpa using (pi_norm_lt_iff zero_lt_one).mp (lt_of_le_of_ne h e) i,
    fun e => ((pi_norm_lt_iff zero_lt_one).mpr fun i => by simpa using e i).ne⟩

def slice (x : Disk d) (i : Fin j.val.length) : Disk (j.val.blocksFun i - 1) :=
  ⟨fun a => x.val (positions j (.inr ⟨i,a⟩)),by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => by
      simpa using bound x (positions j (.inr ⟨i,a⟩))⟩

def pieces (x : Disk d) : Face.Factors j.val :=
  fun i => block _ (j.val.one_le_blocksFun i) (slice j x i)

def rep : C(Disk d,chamber n × Label n) := by
  refine ⟨fun x => ((Face.homeo j.val (pieces j x)).val,
    fun i => CircleParam.loop (x.val (positions j (.inl i)))),?_⟩
  apply Continuous.prodMk
  · apply continuous_subtype_val.comp
    apply (Face.homeo _).continuous.comp
    refine continuous_pi fun i => (block _ (j.val.one_le_blocksFun i)).continuous.comp ?_
    change Continuous (fun x : Disk d => slice j x i)
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact (continuous_apply (positions j (.inr ⟨i,a⟩))).comp continuous_subtype_val
  · exact continuous_pi fun i => CircleParam.cont.comp
      ((continuous_apply (positions j (.inl i))).comp continuous_subtype_val)

lemma open_iff (x : Disk d) : rep j x ∈ stratum j.val ↔ x ∉ edge d := by
  change (walls (Face.join (pieces j x)).val = flag j.val ∧
    ∀ i, CircleParam.loop (x.val (positions j (.inl i))) ≠ CircleParam.S.point) ↔ _
  rw [Face.walls_join,inside_iff]
  constructor
  · rintro ⟨h,y⟩ a
    obtain ⟨i,rfl⟩ := (positions j).surjective a
    rcases i with i|⟨i,u⟩
    · exact lt_of_le_of_ne (bound _ _) (mt (CircleParam.base _).mpr (y i))
    · apply (inside_iff (slice j x i)).mp _ u
      exact mt (block_edge _ (j.val.one_le_blocksFun i) _).mp
        (not_exists.mpr (h i))
  · intro h
    constructor
    · intro i a ha
      exact (inside_iff (slice j x i)).mpr (fun u => h (positions j (.inr ⟨i,u⟩)))
        ((block_edge _ (j.val.one_le_blocksFun i) _).mpr ⟨a,ha⟩)
    · exact fun i => mt (CircleParam.base _).mp (h _).ne

lemma inj : Set.InjOn (rep j) (edge d)ᶜ := by
  intro x hx y hy e
  have he : pieces j x = pieces j y := (Face.homeo _).injective
    (Subtype.ext (congrArg Prod.fst e))
  apply Subtype.ext
  funext a
  obtain ⟨z,rfl⟩ := (positions j).surjective a
  rcases z with i|⟨i,u⟩
  · exact CircleParam.inj ((inside_iff x).mp hx _) ((inside_iff y).mp hy _)
      (congrFun (congrArg Prod.snd e) i)
  · have es : slice j x i = slice j y i :=
      (block _ (j.val.one_le_blocksFun i)).injective (congrFun he i)
    exact congrFun (congrArg Subtype.val es) u

lemma onto : Set.SurjOn (rep j) (edge d)ᶜ (stratum j.val) := by
  rintro ⟨g,y⟩ ⟨hg,hy⟩
  choose t ht he using fun i => CircleParam.onto (y i) (hy i)
  let G : Face.ClosedFace j.val := ⟨g,(show walls g = flag j.val from hg).symm.le⟩
  let r := (Face.homeo j.val).symm G
  let s (i : Fin j.val.length) := (block _ (j.val.one_le_blocksFun i)).symm (r i)
  let f : Coord j.val → ℝ := Sum.elim t (fun z => (s z.1).val z.2)
  have hf (z : Coord j.val) : |f z| ≤ 1 := by
    rcases z with i|⟨i,u⟩
    · exact (ht i).le
    · exact bound (s i) u
  let x : Disk d := ⟨f ∘ (positions j).symm,by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => by
      rw [Real.norm_eq_abs]; exact hf _⟩
  have eval (z : Coord j.val) : x.val (positions j z) = f z :=
    congrArg f ((positions j).symm_apply_apply z)
  have hp : pieces j x = r := by
    funext i
    have hs : slice j x i = s i := Subtype.ext (funext fun u => eval (.inr ⟨i,u⟩))
    unfold pieces
    rw [hs]
    exact (block _ _).apply_symm_apply _
  have eq : rep j x = (g,y) := by
    apply Prod.ext
    · change (Face.homeo j.val (pieces j x)).val = g
      rw [hp]
      exact congrArg Subtype.val ((Face.homeo _).apply_symm_apply G)
    · funext i
      change CircleParam.loop (x.val (positions j (.inl i))) = y i
      rw [eval]
      exact he i
  exact ⟨x,(open_iff j x).mp (eq.symm ▸ (show (g,y) ∈ stratum j.val from ⟨hg,hy⟩)),eq⟩

def params (hn : 0 < n) (k : ℕ) : Param n k where
  rep := rep
  face j x := (Face.homeo j.val (pieces j x)).property
  fat _j := ⟨⟨0,hn⟩,(CircleParam.base 1).mpr (abs_one)⟩
  bij j := ⟨fun x hx => (open_iff j x).mpr hx,inj j,onto j⟩
  boundary j x hx h := (open_iff j x).mp h hx

end Parameters

/-- The open parts of finitely many closed pieces over a punctured sphere.
Compactness upgrades the sheet bijections to homeomorphisms. -/
lemma sheets_closed {d : ℕ} [NeZero d] {m : ℕ}
    (f : BasedMap (Rim (d+1)) (BallSphere d)) (K : Fin m → Set (Rim (d+1)))
    (cl : ∀ i, IsClosed (K i))
    (cov : ∀ x, f x ≠ (BallSphere d).point → ∃! i, x ∈ K i)
    (bij : ∀ i y, y ≠ (BallSphere d).point → ∃! x, x ∈ K i ∧ f x = y)
    (move : ∀ i j, ∃ e : Rim (d+1) ≃ₜ Rim (d+1),
      ContinuousMap.Homotopic (ContinuousMap.id _) ⟨e,e.continuous⟩ ∧
      e '' (K i ∩ {x | f x ≠ (BallSphere d).point}) =
        K j ∩ {x | f x ≠ (BallSphere d).point} ∧
      ∀ x ∈ K i ∩ {x | f x ≠ (BallSphere d).point}, f (e x) = f x) :
    Sheets m f := by
  have := diskCompact (d+1)
  have : CompactSpace (Rim (d+1)) :=
    isCompact_iff_compactSpace.mp (edgeClosed (d+1)).isCompact
  have : T2Space (BallSphere d) := sphereT2 d
  let b := (BallSphere d).point
  let U (i) := K i ∩ {x | f x ≠ b}
  refine ⟨U,?_,?_,?_,?_,move⟩
  · intro i
    have eq : U i = {x | f x ≠ b} \ ⋃ j : {j // j ≠ i}, K j.val := by
      ext x
      constructor
      · rintro ⟨hx,he⟩
        refine ⟨he,fun h => ?_⟩
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
        exact j.property ((cov x he).unique hj hx)
      · rintro ⟨he,h⟩
        obtain ⟨j,hj,_⟩ := cov x he
        have e : j = i := by
          by_contra e
          exact h (Set.mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)
        exact ⟨e ▸ hj,he⟩
    rw [eq]
    exact (isOpen_ne_fun f.hom.continuous continuous_const).sdiff
      (isClosed_iUnion_of_finite fun j => cl j.val)
  · intro i j h
    exact Set.disjoint_left.mpr fun x hi hj => h ((cov x hi.2).unique hi.1 hj.1)
  · ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_,h⟩ => h.2,fun h => (cov x h).exists.imp fun _ hi => ⟨hi,h⟩⟩
  · intro i
    let g : U i → {y : BallSphere d // y ≠ b} := fun x => ⟨f x.val,x.property.2⟩
    have hg : IsHomeomorph g := by
      rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
      refine ⟨(f.hom.continuous.comp continuous_subtype_val).subtype_mk _,?_,?_,?_⟩
      · intro s hs
        obtain ⟨t,ht,rfl⟩ := isClosed_induced_iff.mp hs
        refine isClosed_induced_iff.mpr ⟨f '' (K i ∩ t),
          ((cl i).inter ht).isCompact.image f.hom.continuous |>.isClosed,?_⟩
        ext y
        constructor
        · rintro ⟨x,⟨hx,hxt⟩,he⟩
          exact ⟨⟨x,hx,he.trans_ne y.property⟩,hxt,Subtype.ext he⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨x.val,⟨x.property.1,hx⟩,rfl⟩
      · intro x y e
        exact Subtype.ext ((bij i _ (g y).property).unique
          ⟨x.property.1,congrArg Subtype.val e⟩ ⟨y.property.1,rfl⟩)
      · intro y
        obtain ⟨x,⟨hx,he⟩,_⟩ := bij i _ y.property
        exact ⟨⟨x,hx,he.trans_ne y.property⟩,Subtype.ext he⟩
    exact ⟨hg.homeomorph g,fun _ => rfl⟩

namespace Incidence
open Parameters

lemma disk_base {d : ℕ} [NeZero d] (x : Disk d) :
    diskMap d x = (BallSphere d).point ↔ x ∈ edge d := by
  constructor
  · intro h
    have e : x = (corner d).val ∨ x ∈ edge d ∧ (corner d).val ∈ edge d :=
      Quotient.exact h
    exact e.elim (fun he => he.symm ▸ (corner d).property) And.left
  · exact fun h => Quotient.sound (.inr ⟨h,(corner d).property⟩)

lemma disk_lift {d : ℕ} [NeZero d] (y : BallSphere d) (hy : y ≠ (BallSphere d).point) :
    ∃! x : Disk d, diskMap d x = y := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep y
  refine ⟨x,rfl,fun z hz => ?_⟩
  have h : z = x ∨ z ∈ edge d ∧ x ∈ edge d := Quotient.exact hz
  exact h.resolve_right fun he => hy ((disk_base x).mpr he.2)

lemma slice_unique {d : ℕ} (i : CellIndex n d) {x y : Disk d}
    (e : rep i x = rep i y)
    (h : ∀ a, (rep i x).2 a ≠ (Spaces.sphere 1).point) : x = y := by
  have he : pieces i x = pieces i y := (Face.homeo _).injective
    (Subtype.ext (congrArg Prod.fst e))
  have h' : ∀ a, (rep i y).2 a ≠ (Spaces.sphere 1).point := e ▸ h
  apply Subtype.ext
  funext a
  obtain ⟨z,rfl⟩ := (positions i).surjective a
  rcases z with l|⟨l,u⟩
  · exact CircleParam.inj
      (lt_of_le_of_ne (bound _ _) (mt (CircleParam.base _).mpr (h l)))
      (lt_of_le_of_ne (bound _ _) (mt (CircleParam.base _).mpr (h' l)))
      (congrFun (congrArg Prod.snd e) l)
  · have es : slice i x l = slice i y l :=
      (block _ (i.val.one_le_blocksFun l)).injective (congrFun he l)
    exact congrFun (congrArg Subtype.val es) u

lemma rep_onto {d : ℕ} (j : CellIndex n d) (g : chamber n) (y : Label n)
    (hg : flag j.val ⊆ walls g) (hy : ∀ i, y i ≠ (Spaces.sphere 1).point) :
    ∃ x, rep j x = (g,y) := by
  choose t ht he using fun i => CircleParam.onto (y i) (hy i)
  let G : Face.ClosedFace j.val := ⟨g,hg⟩
  let r := (Face.homeo j.val).symm G
  let s (i : Fin j.val.length) := (block _ (j.val.one_le_blocksFun i)).symm (r i)
  let f : Coord j.val → ℝ := Sum.elim t (fun z => (s z.1).val z.2)
  have hf (z : Coord j.val) : |f z| ≤ 1 := by
    rcases z with i|⟨i,u⟩
    · exact (ht i).le
    · exact bound (s i) u
  let x : Disk d := ⟨f ∘ (positions j).symm,by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => by
      rw [Real.norm_eq_abs]; exact hf _⟩
  have eval (z : Coord j.val) : x.val (positions j z) = f z :=
    congrArg f ((positions j).symm_apply_apply z)
  have hp : pieces j x = r := by
    funext i
    have hs : slice j x i = s i := Subtype.ext (funext fun u => eval (.inr ⟨i,u⟩))
    unfold pieces
    rw [hs]
    exact (block _ _).apply_symm_apply _
  have eq : rep j x = (g,y) := by
    apply Prod.ext
    · change (Face.homeo j.val (pieces j x)).val = g
      rw [hp]
      exact congrArg Subtype.val ((Face.homeo _).apply_symm_apply G)
    · funext i
      change CircleParam.loop (x.val (positions j (.inl i))) = y i
      rw [eval]
      exact he i
  exact ⟨x,eq⟩

variable (hn : 0 < n) (i : CellIndex n (k+1)) (j : CellIndex n (k+2))

abbrev F := adjacentMap Cq hn (params hn) k i j

lemma projected (x : Rim (k+2)) (y : BallSphere (k+1))
    (hy : y ≠ (BallSphere (k+1)).point) :
    F Cq hn i j x = y ↔ ∃ u, diskMap (k+1) u = y ∧
      Cq.chart (rep j x.val) = Cq.chart (rep i u) := by
  let P := projection Cq (params hn k) hn i
  let z := attaching Cq (params hn (k+1)) hn j x
  change P.p z = y ↔ _
  constructor
  · intro e
    have hz : z.val ∉ skeleton Cq k := fun h => hy (e.symm.trans (P.old z h))
    obtain ⟨⟨l,u⟩,_,hu⟩ := (cell_bij Cq (params hn k) hn).surjOn ⟨z.property,hz⟩
    have he : cell Cq (params hn k) hn l u = z := Subtype.ext hu
    rw [← he] at e
    by_cases h : i = l
    · subst l
      exact ⟨u,(P.own u).symm.trans e,hu.symm⟩
    · exact (hy (e.symm.trans (P.other l h u))).elim
  · rintro ⟨u,hu,e⟩
    have he : z = cell Cq (params hn k) hn i u := Subtype.ext e
    rw [he,P.own,hu]

include Cq in
omit [CompactSpace Q] [T2Space Q] in
lemma same_walls {g h : chamber n} {x y : Label n}
    (hx : ∀ i, x i ≠ (Spaces.sphere 1).point) (hw : walls g = walls h)
    (e : Cq.chart (g,x) = Cq.chart (h,y)) : (g,x) = (h,y) := by
  have hy : ∀ i, y i ≠ (Spaces.sphere 1).point := fun i hi =>
    let ⟨a,ha⟩ := (Cq.chart_base _ _).mp (e.trans ((Cq.chart_base _ _).mpr ⟨i,hi⟩))
    hx a ha
  obtain ⟨s,hg,hs⟩ := normalization g
  have he : walls (reindex s g) = walls (reindex s h) := by
    ext A
    rw [mem_walls,mem_walls]
    change g.val (cuts s A) = 1 ↔ h.val (cuts s A) = 1
    rw [← mem_walls,← mem_walls,hw]
  have hh : Canonical (reindex s h) := by unfold Canonical; rwa [← he]
  have ht : Shuffle h s := by
    intro a b hab
    apply hs
    intro A ha
    exact hab A ((mem_walls _ _).mp (he ▸ ((mem_walls _ _).mpr ha)))
  have eg := (Cq.chart_eq _ _ _ _ hx).mpr ⟨s,rfl,rfl,hs⟩
  have eh := (Cq.chart_eq _ _ _ _ hy).mpr ⟨s,rfl,rfl,ht⟩
  obtain ⟨u,v⟩ := canonical_unique Cq _ _ _ _ (fun a => hx (s a)) hg hh
    (eg.symm.trans (e.trans eh))
  refine Prod.ext (Subtype.ext (funext fun A => ?_)) (funext fun a => ?_)
  · obtain ⟨B,rfl⟩ := (cuts s).surjective A
    exact congrFun (congrArg Subtype.val u) B
  · obtain ⟨b,rfl⟩ := s.surjective a
    exact congrFun v b

def Eligible (W : Finset (Cut n)) : Prop :=
  flag j.val ⊆ W ∧ ∃ s : Equiv.Perm (Fin n),
    W.map (cuts s).toEmbedding = flag i.val ∧
    ∀ a b, (∀ A ∈ W, a ∈ A.val ↔ b ∈ A.val) → (s a < s b ↔ a < b)

abbrev SheetIndex := {W // Eligible i j W}

def K (W : SheetIndex i j) : Set (Rim (k+2)) :=
  {x | W.val ⊆ walls (rep j x.val).1}

lemma K_closed (W : SheetIndex i j) : IsClosed (K i j W) := by
  have e : K i j W = ⋂ A : W.val, {x : Rim (k+2) | (rep j x.val).1.val A.val = 1} := by
    ext x
    exact ⟨fun h => Set.mem_iInter.mpr fun A => (mem_walls _ _).mp (h A.property),
      fun h A ha => (mem_walls _ _).mpr (Set.mem_iInter.mp h ⟨A,ha⟩)⟩
  rw [e]
  exact isClosed_iInter fun A => isClosed_eq ((continuous_apply A.val).comp
    (continuous_subtype_val.comp ((rep j).continuous.comp continuous_subtype_val).fst))
    continuous_const

lemma size (W : SheetIndex i j) : W.val.card = (flag i.val).card := by
  obtain ⟨s,e,_⟩ := W.property.2
  rw [← e,Finset.card_map]

lemma eligible_of_hit (x : Rim (k+2)) (h : F Cq hn i j x ≠ (BallSphere (k+1)).point) :
    Eligible i j (walls (rep j x.val).1) ∧
    ∀ a, (rep j x.val).2 a ≠ (Spaces.sphere 1).point := by
  obtain ⟨u,hu,e⟩ := (projected Cq hn i j x _ h).mp rfl
  have hs := (open_iff i u).mpr (mt (disk_base u).mpr (hu.trans_ne h))
  obtain ⟨s,hg,hy,ht⟩ := (Cq.chart_eq (rep i u).1 (rep j x.val).1
    (rep i u).2 (rep j x.val).2 hs.2).mp e.symm
  refine ⟨⟨(params hn _).face j x.val,s,?_,?_⟩,?_⟩
  · rw [hg,walls_map,hs.1]
  · rw [hg]
    exact fun a b hab => ht _ _ fun A ha => hab A ((mem_walls _ _).mpr ha)
  · rw [hy]
    exact fun a => hs.2 _

lemma K_cover (x : Rim (k+2)) (h : F Cq hn i j x ≠ (BallSphere (k+1)).point) :
    ∃! W, x ∈ K i j W := by
  let V : SheetIndex i j := ⟨_,(eligible_of_hit Cq hn i j x h).1⟩
  exact ⟨V,Finset.Subset.refl _,fun W hw => Subtype.ext (Finset.eq_of_subset_of_card_le hw
    ((size i j V).trans (size i j W).symm).le)⟩

lemma K_exact (W : SheetIndex i j) (x : Rim (k+2))
    (h : F Cq hn i j x ≠ (BallSphere (k+1)).point) (hx : x ∈ K i j W) :
    walls (rep j x.val).1 = W.val :=
  congrArg Subtype.val (((K_cover Cq hn i j x h).unique
    (y₁ := ⟨_,(eligible_of_hit Cq hn i j x h).1⟩) (Finset.Subset.refl _) hx))

lemma K_bij (W : SheetIndex i j) (y : BallSphere (k+1))
    (hy : y ≠ (BallSphere (k+1)).point) :
    ∃! x, x ∈ K i j W ∧ F Cq hn i j x = y := by
  obtain ⟨u,hu,huniq⟩ := disk_lift y hy
  have hs := (open_iff i u).mpr (mt (disk_base u).mpr (hu.trans_ne hy))
  obtain ⟨s,he,ht⟩ := W.property.2
  let g := reindex s (rep i u).1
  let v := (rep i u).2 ∘ s
  have hw : walls g = W.val := by
    apply Finset.map_injective (cuts s).toEmbedding
    exact (walls_map _ _).trans (hs.1.trans he.symm)
  have hv : ∀ a, v a ≠ (Spaces.sphere 1).point := fun a => hs.2 _
  have hg : Shuffle (rep i u).1 s :=
    fun a b hab => ht a b fun A ha => hab A ((mem_walls g A).mp (hw.symm ▸ ha))
  obtain ⟨x,hx⟩ := rep_onto j g v (hw.symm ▸ W.property.1) hv
  have hb : x ∈ edge (k+2) := by
    by_contra h
    have heq := ((open_iff j x).mpr h).1
    rw [hx] at heq
    have heq' := (hw.symm.trans heq)
    have := size i j W
    have := flag_size (params hn _) hn i
    have := flag_size (params hn _) hn j
    have := i.property
    have := j.property
    have := congrArg Finset.card heq'
    omega
  let z : Rim (k+2) := ⟨x,hb⟩
  have eq : Cq.chart (rep j x) = Cq.chart (rep i u) := by
    rw [hx]
    exact ((Cq.chart_eq _ _ _ _ hs.2).mpr ⟨s,rfl,rfl,hg⟩).symm
  refine ⟨z,⟨?_,(projected Cq hn i j z y hy).mpr ⟨u,hu,eq⟩⟩,?_⟩
  · change W.val ⊆ walls (rep j x).1
    rw [hx]
    exact hw.ge
  · rintro w ⟨hw',ew⟩
    obtain ⟨t,ht',et⟩ := (projected Cq hn i j w y hy).mp ew
    rw [huniq t ht'] at et
    have hn' := ew.trans_ne hy
    have hnf := (eligible_of_hit Cq hn i j w hn').2
    have hwall : walls (rep j w.val).1 = walls (rep j x).1 := by
      rw [K_exact Cq hn i j W w hn' hw',hx]
      exact hw.symm
    exact Subtype.ext (slice_unique j (same_walls Cq hnf hwall (et.trans eq.symm)) hnf)

/-- Prefix lengths as a set, including both endpoints. -/
def Prefix (v : List ℕ) (t : ℕ) := ∃ k : ℕ, (v.take k).sum = t

lemma pref_cons (b : ℕ) (v : List ℕ) (t : ℕ) :
    Prefix (b::v) t ↔ t = 0 ∨ ∃ s, Prefix v s ∧ t = b+s := by
  constructor
  · rintro ⟨_|k,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,⟨k,rfl⟩,by simp⟩
  · rintro (rfl|⟨_,⟨k,rfl⟩,rfl⟩)
    · exact ⟨0,by simp⟩
    · exact ⟨k+1,by simp⟩

lemma pref_split (u v : List ℕ) (l r t : ℕ) :
    Prefix (u ++ l::r::v) t ↔ t = u.sum + l ∨ Prefix (u ++ (l+r)::v) t := by
  induction u generalizing t with
  | nil =>
    simp only [List.nil_append,List.sum_nil,zero_add,pref_cons,add_assoc]
    grind
  | cons a u ih =>
    rw [List.cons_append,List.cons_append,pref_cons,pref_cons,List.sum_cons]
    simp only [ih]
    grind

lemma pref_mem (c : Composition n) (t : ℕ) :
    Prefix c.blocks t ↔ ∃ b ∈ c.boundaries, b.val = t := by
  constructor
  · rintro ⟨k,rfl⟩
    by_cases h : k ≤ c.length
    · let a : Fin (c.length+1) := ⟨k,by omega⟩
      exact ⟨_,Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩,rfl⟩
    · exact ⟨_,c.toCompositionAsSet.getLast_mem,(c.sizeUpTo_ofLength_le k (by omega)).symm⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hb
    exact ⟨a.val,rfl⟩

lemma pref_inj {c d : Composition n} (h : ∀ t, Prefix c.blocks t ↔ Prefix d.blocks t) :
    c = d := by
  apply (compositionEquiv n).injective
  apply CompositionAsSet.ext
  change c.boundaries = d.boundaries
  ext b
  simpa only [pref_mem,Fin.val_inj,exists_eq_right] using h b.val

def rank (A : Cut n) := A.valᶜ.card

lemma rank_bounds (A : Cut n) : 0 < rank A ∧ rank A < n := by
  have h := Finset.card_pos.mpr A.property.1
  refine ⟨Finset.card_pos.mpr A.property.2,?_⟩
  simp only [rank,Finset.card_compl,Fintype.card_fin]
  have := Finset.card_le_univ A.val
  rw [Fintype.card_fin] at this
  omega

lemma rank_perm (s : Equiv.Perm (Fin n)) (A : Cut n) :
    rank (cuts s A) = rank A := by
  simp only [rank,Finset.card_compl]
  exact congrArg _ (Finset.card_map s.toEmbedding)

lemma rank_suffix {A : Cut n} {b} (h : suffixAt A b) : rank A = b.val := by
  obtain ⟨x,hx⟩ := A.property.1
  let t : Fin n := ⟨b.val,((h x).mp hx).trans_lt x.isLt⟩
  have e : A.valᶜ = Finset.Iio t := by
    ext z
    rw [Finset.mem_compl,h,not_le,Finset.mem_Iio]
    rfl
  rw [rank,e,Fin.card_Iio]

lemma rank_flag (c : Composition n) (A : Cut n) (h : A ∈ flag c) :
    Prefix c.blocks (rank A) := by
  obtain ⟨b,hb,e⟩ := mem_flag.mp h
  exact (pref_mem _ _).mpr ⟨b,hb,(rank_suffix e).symm⟩

lemma prefix_code (c : Composition n) (t : ℕ) :
    Prefix c.blocks t ↔ t = 0 ∨ t = n ∨ ∃ A ∈ flag c, rank A = t := by
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := (pref_mem _ _).mp h
    by_cases h0 : b = 0
    · exact .inl (congrArg Fin.val h0)
    by_cases hn : b = Fin.last n
    · exact .inr (.inl (congrArg Fin.val hn))
    obtain ⟨A,hA⟩ := suffix_exists b h0 hn
    exact .inr (.inr ⟨A,mem_flag.mpr ⟨b,hb,hA⟩,rank_suffix hA⟩)
  · rintro (rfl|rfl|⟨A,hA,rfl⟩)
    · exact ⟨0,by simp⟩
    · exact ⟨c.length,c.sizeUpTo_length⟩
    · exact rank_flag _ _ hA

def Chain (W : Finset (Cut n)) :=
  ∀ A ∈ W, ∀ B ∈ W, A.val ⊆ B.val ∨ B.val ⊆ A.val

lemma flag_chain (c : Composition n) : Chain (flag c) := by
  intro A ha B hb
  exact Face.comparable ha fun x hx y h => (Face.flag_iff c B).mp hb x hx y h.le

lemma ordered {W : Finset (Cut n)} (hc : Chain W) {A B : Cut n}
    (ha : A ∈ W) (hb : B ∈ W) (h : rank A ≤ rank B) : A.valᶜ ⊆ B.valᶜ := by
  rcases hc A ha B hb with e|e
  · exact (Finset.eq_of_subset_of_card_le (compl_le_compl e) h).ge
  · exact compl_le_compl e

lemma chain_rank_inj {W : Finset (Cut n)} (hc : Chain W) :
    Set.InjOn rank (W : Set (Cut n)) :=
  fun _ ha _ hb e => Subtype.ext (compl_injective
    (Finset.Subset.antisymm (ordered hc ha hb e.le) (ordered hc hb ha e.ge)))

lemma ranks_map (s : Equiv.Perm (Fin n)) (W : Finset (Cut n)) :
    (W.map (cuts s).toEmbedding).image rank = W.image rank := by
  ext t
  simp only [Finset.mem_image,Finset.mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_,⟨A,hA,rfl⟩,rfl⟩
    exact ⟨A,hA,(rank_perm s A).symm⟩
  · rintro ⟨A,hA,rfl⟩
    exact ⟨_,⟨A,hA,rfl⟩,rank_perm s A⟩

lemma cuts_inverse (s : Equiv.Perm (Fin n)) (A : Cut n) :
    cuts s.symm (cuts s A) = A := by
  apply Subtype.ext
  ext a
  simpa only [s.symm_apply_apply] using
    ((cuts_mem s.symm (cuts s A) (s a)).trans (cuts_mem s A a))

lemma perm_chain (s : Equiv.Perm (Fin n)) {W : Finset (Cut n)}
    (h : Chain (W.map (cuts s).toEmbedding)) : Chain W := by
  intro A ha B hb
  have hm {A B : Cut n} (h : (cuts s A).val ⊆ (cuts s B).val) : A.val ⊆ B.val :=
    fun a hx => (cuts_mem s B a).mp (h ((cuts_mem s A a).mpr hx))
  exact (h _ (Finset.mem_map_of_mem _ ha) _ (Finset.mem_map_of_mem _ hb)).imp hm hm

lemma characterization (W : Finset (Cut n)) : Eligible i j W ↔
    flag j.val ⊆ W ∧ Chain W ∧ W.image rank = (flag i.val).image rank := by
  constructor
  · rintro ⟨h,s,he,_⟩
    exact ⟨h,perm_chain s (he.symm ▸ flag_chain i.val),
      (ranks_map s W).symm.trans (congrArg (Finset.image rank) he)⟩
  · rintro ⟨h,hc,he⟩
    let g : chamber n := ⟨fun A => if A ∈ W then 1 else 0,by
      refine ⟨fun A => by dsimp only; split <;> norm_num,?_,?_⟩
      · intro A B ha hb
        exact hc A (by by_contra e; simp [e] at ha) B (by by_contra e; simp [e] at hb)
      · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun A => by split <;> simp⟩
    have hw : walls g = W := by ext; simp [g]
    obtain ⟨s,hg,hs⟩ := normalization g
    have hi : shape (reindex s g) = i.val := by
      apply pref_inj
      intro t
      rw [prefix_code,prefix_code,flag_shape hg]
      have hr : (walls (reindex s g)).image rank = (flag i.val).image rank := by
        rw [← ranks_map s,walls_map,hw,he]
      simp only [← Finset.mem_image,hr]
    have hw' := walls_map g s
    rw [← flag_shape hg,hi,hw] at hw'
    refine ⟨h,s.symm,?_,?_⟩
    · rw [← hw',Finset.map_map]
      ext A
      rw [Finset.mem_map]
      exact ⟨fun ⟨B,hb,e⟩ => ((cuts_inverse s B).symm.trans e) ▸ hb,
        fun ha => ⟨A,ha,cuts_inverse s A⟩⟩
    · intro a b hab
      have e : Same g a b := fun A ha => hab A (hw ▸ (mem_walls g A).mpr ha)
      have e' : Same (reindex s g) (s.symm a) (s.symm b) :=
        (same_reindex _ _).mpr (by simpa only [s.apply_symm_apply] using e)
      simpa only [s.apply_symm_apply] using (hs _ _ e').symm

lemma extra (hn : 0 < n) (W : SheetIndex i j) :
    ∃ A ∉ flag j.val, insert A (flag j.val) = W.val := by
  refine Finset.exists_eq_insert_iff.mpr ⟨W.property.1,?_⟩
  rw [size]
  have := flag_size (params hn _) hn i
  have := flag_size (params hn _) hn j
  have := i.property
  have := j.property
  omega

lemma pref_extra (W : SheetIndex i j) {A} (h : insert A (flag j.val) = W.val) (t : ℕ) :
    Prefix i.val.blocks t ↔ t = rank A ∨ Prefix j.val.blocks t := by
  have e := ((characterization i j W.val).mp W.property).2.2
  rw [← h,Finset.image_insert] at e
  rw [prefix_code,prefix_code]
  simp only [← Finset.mem_image,← e,Finset.mem_insert]
  tauto

lemma location {v : List ℕ} {t : ℕ} (ht : t < v.sum) (h : ¬ Prefix v t) :
    ∃ u b w, v = u ++ b::w ∧ u.sum < t ∧ t < u.sum + b := by
  induction v generalizing t with
  | nil => simp at ht
  | cons a v ih =>
    rw [pref_cons] at h
    rw [List.sum_cons] at ht
    by_cases e : t < a
    · exact ⟨[],a,v,rfl,by simp; omega,by simpa⟩
    have hh : ¬ Prefix v (t-a) := fun he => h (.inr ⟨_,he,by omega⟩)
    obtain ⟨u,b,w,hu,hl,hr⟩ := ih (by omega) hh
    exact ⟨a::u,b,w,by simp [hu],by simp; omega,by simp; omega⟩

lemma nonzero_split (hn : 0 < n) (W : SheetIndex i j) :
    ∃ m, Split j.val.blocks i.val.blocks m := by
  obtain ⟨A,ha,h⟩ := extra i j hn W
  have hr := rank_bounds A
  have hno : ¬ Prefix j.val.blocks (rank A) := by
    rw [prefix_code]
    rintro (e|e|⟨B,hb,e⟩)
    · omega
    · omega
    have hc := ((characterization i j W.val).mp W.property).2.1
    rw [← h] at hc
    have he := chain_rank_inj hc (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) e
    exact ha (he ▸ hb)
  obtain ⟨u,b,v,e,hl,hr'⟩ := location (show rank A < j.val.blocks.sum by
    rw [j.val.blocks_sum]; exact hr.2) hno
  let l := rank A - u.sum
  let r := b - l
  have hp : 0 < l := Nat.sub_pos_of_lt hl
  have hq : 0 < r := by unfold r l; omega
  have he : b = l+r := by unfold r l; omega
  let c : Composition n := ⟨u ++ l::r::v,by
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with h|rfl|rfl|h
    · exact j.val.blocks_pos (by rw [e]; simp [h])
    · exact hp
    · exact hq
    · exact j.val.blocks_pos (by rw [e]; simp [h])
    ,by
      have hh := j.val.blocks_sum
      rw [e,List.sum_append,List.sum_cons] at hh
      rw [List.sum_append,List.sum_cons,List.sum_cons]
      omega⟩
  have eq : i.val = c := by
    apply pref_inj
    intro t
    rw [pref_extra i j W h,e,he]
    change _ ↔ Prefix (u ++ l::r::v) _
    rw [pref_split,show u.sum + l = rank A by unfold l; omega]
  exact ⟨_,u,v,b,l,r,hp,hq,he,e,congrArg Composition.blocks eq,rfl⟩

def initial (n t : ℕ) := Finset.univ.filter fun a : Fin n => a.val < t

lemma init_card {t : ℕ} (h : t ≤ n) : (initial n t).card = t := by
  rcases h.eq_or_lt with rfl|h
  · simp [initial]
  · have e : initial n t = Finset.Iio (⟨t,h⟩ : Fin n) := by
      ext a; simp [initial,Fin.lt_def]
    rw [e,Fin.card_Iio]

lemma init_mono {a b : ℕ} (h : a ≤ b) : initial n a ⊆ initial n b :=
  fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hx).2.trans_le h)⟩

lemma init_flag {c : Composition n} {A : Cut n} (h : A ∈ flag c) :
    initial n (rank A) = A.valᶜ := by
  obtain ⟨b,_,hb⟩ := mem_flag.mp h
  ext a
  simp [initial,rank_suffix hb,hb a]

lemma pref_gap (u v : List ℕ) (b : ℕ) :
    Prefix (u ++ b::v) u.sum ∧ Prefix (u ++ b::v) (u.sum+b) ∧
    ∀ t, Prefix (u ++ b::v) t → t ≤ u.sum ∨ u.sum+b ≤ t := by
  induction u with
  | nil =>
    simp only [List.nil_append,List.sum_nil,zero_add,pref_cons]
    exact ⟨.inl trivial,.inr ⟨0,⟨0,by simp⟩,by simp⟩,by rintro t (rfl|⟨s,_,rfl⟩) <;> omega⟩
  | cons a u ih =>
    simp only [List.cons_append,List.sum_cons,pref_cons]
    refine ⟨.inr ⟨_,ih.1,rfl⟩,.inr ⟨_,ih.2.1,by omega⟩,?_⟩
    rintro t (rfl|⟨s,hs,rfl⟩)
    · omega
    · have hh := ih.2.2 s hs
      omega

lemma init_le {W : Finset (Cut n)} {c : Composition n} {A : Cut n}
    (h : flag c ⊆ W) (hc : Chain W) (ha : A ∈ W) {t : ℕ}
    (hp : Prefix c.blocks t) (ht : t ≤ rank A) : initial n t ⊆ A.valᶜ := by
  rcases (prefix_code c t).mp hp with rfl|rfl|⟨B,hb,rfl⟩
  · simp [initial]
  · exact ((rank_bounds A).2.not_ge ht).elim
  · rw [init_flag hb]; exact ordered hc (h hb) ha ht

lemma le_init {W : Finset (Cut n)} {c : Composition n} {A : Cut n}
    (h : flag c ⊆ W) (hc : Chain W) (ha : A ∈ W) {t : ℕ}
    (hp : Prefix c.blocks t) (ht : rank A ≤ t) : A.valᶜ ⊆ initial n t := by
  rcases (prefix_code c t).mp hp with rfl|rfl|⟨B,hb,rfl⟩
  · exact ((rank_bounds A).1.not_ge ht).elim
  · simp [initial]
  · rw [init_flag hb]; exact ordered hc ha (h hb) ht

lemma chain_insert {A : Cut n} {c : Composition n} (h : ∀ B ∈ flag c,
    A.valᶜ ⊆ B.valᶜ ∨ B.valᶜ ⊆ A.valᶜ) : Chain (insert A (flag c)) := by
  intro B hb D hd
  have hm (U V : Cut n) (he : U.valᶜ ⊆ V.valᶜ) : V.val ⊆ U.val := by
    simpa using compl_le_compl he
  rcases Finset.mem_insert.mp hb with rfl|hb' <;>
    rcases Finset.mem_insert.mp hd with rfl|hd
  · exact .inl (Finset.Subset.refl _)
  · exact ((h D hd).imp (hm _ _) (hm _ _)).symm
  · exact (h B hb').imp (hm _ _) (hm _ _)
  · exact flag_chain c _ hb' _ hd

lemma count_split (hn : 0 < n) {m : ℕ} (h : Split j.val.blocks i.val.blocks m) :
    Nat.card (SheetIndex i j) = m := by
  classical
  obtain ⟨u,v,b,l,r,hl,hr,rfl,hj,hi,rfl⟩ := h
  let p := u.sum
  let q := p + (l+r)
  let t := p + l
  have hq : q ≤ n := by
    have e := j.val.blocks_sum
    rw [hj,List.sum_append,List.sum_cons] at e
    unfold q p
    omega
  have hp : p < t := by unfold t; omega
  have ht : t < q := by unfold q t; omega
  have gap : Prefix j.val.blocks p ∧ Prefix j.val.blocks q ∧
      ∀ a, Prefix j.val.blocks a → a ≤ p ∨ q ≤ a := by
    rw [hj]; exact pref_gap u v _
  have hnop : ¬ Prefix j.val.blocks t := fun h => by have := gap.2.2 _ h; omega
  have code (a : ℕ) : Prefix i.val.blocks a ↔ a = t ∨ Prefix j.val.blocks a := by
    rw [hi,hj]; exact pref_split u v l r a
  let L := initial n p
  let R := initial n q
  let D := (R \ L).powersetCard l
  have hL : L.card = p := init_card (by omega)
  have hR : R.card = q := init_card hq
  have hLR : L ⊆ R := init_mono (by omega)
  have make (s : D) : ∃ A : Cut n, A.valᶜ = L ∪ s.val ∧
      A ∉ flag j.val ∧ Eligible i j (insert A (flag j.val)) := by
    obtain ⟨hs,hs'⟩ := Finset.mem_powersetCard.mp s.property
    have hd : Disjoint L s.val := Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp (hs h2)).2 h1
    have hc : (L ∪ s.val).card = t := by rw [Finset.card_union_of_disjoint hd,hL,hs']
    have hne : (L ∪ s.val)ᶜ.Nonempty := by
      rw [← Finset.card_pos,Finset.card_compl,Fintype.card_fin,hc]
      omega
    let A : Cut n := ⟨(L ∪ s.val)ᶜ,hne,by
      rw [compl_compl,← Finset.card_pos,hc]; omega⟩
    have he : A.valᶜ = L ∪ s.val := compl_compl _
    have ha : rank A = t := congrArg Finset.card he |>.trans hc
    have hno : A ∉ flag j.val := fun h => hnop (ha ▸ rank_flag _ A h)
    refine ⟨A,he,hno,(characterization i j _).mpr
      ⟨Finset.subset_insert _ _,chain_insert ?_,?_⟩⟩
    · intro B hb
      rw [he,← init_flag hb]
      rcases gap.2.2 _ (rank_flag _ B hb) with e|e
      · exact .inr ((init_mono e).trans Finset.subset_union_left)
      · exact .inl ((Finset.union_subset hLR
          (hs.trans Finset.sdiff_subset)).trans (init_mono e))
    · rw [Finset.image_insert,ha]
      ext a
      rw [Finset.mem_insert]
      by_cases e : a = 0 ∨ a = n
      · have hm (c : Composition n) : a ∉ (flag c).image rank := by
          intro h
          obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp h
          have := rank_bounds B
          omega
        simp only [hm,or_false,iff_false]
        omega
      · have hh := code a
        rw [prefix_code,prefix_code] at hh
        simp only [← Finset.mem_image] at hh
        tauto
  choose A hA using make
  let f : D → SheetIndex i j := fun s => ⟨insert (A s) (flag j.val),(hA s).2.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro s z e
      have hmem : A s ∈ (f z).val := e ▸ (show A s ∈ (f s).val from Finset.mem_insert_self _ _)
      have eq := (Finset.mem_insert.mp hmem).resolve_right (hA s).2.1
      have he := (hA s).1.symm.trans ((congrArg (fun a : Cut n => a.valᶜ) eq).trans (hA z).1)
      have hdis (s : D) : Disjoint L s.val := Finset.disjoint_left.mpr fun _ hx hy =>
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp s.property).1 hy)).2 hx
      exact Subtype.ext (by
        have := congrArg (fun S => S \ L) he
        simpa only [Finset.union_sdiff_cancel_left (hdis s),
          Finset.union_sdiff_cancel_left (hdis z)] using this)
    · intro W
      obtain ⟨B,_,hb⟩ := extra i j hn W
      have htB : t = rank B := ((pref_extra i j W hb t).mp
        ((code t).mpr (.inl rfl))).resolve_right hnop
      have hc := ((characterization i j _).mp W.property).2.1
      have hm : B ∈ W.val := hb ▸ Finset.mem_insert_self _ _
      have hlo : L ⊆ B.valᶜ := init_le W.property.1 hc hm gap.1 (by omega)
      have hhi : B.valᶜ ⊆ R := le_init W.property.1 hc hm gap.2.1 (by omega)
      let s : D := ⟨B.valᶜ \ L,Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff hhi (Finset.Subset.refl _),by
          rw [Finset.card_sdiff_of_subset hlo,hL,← rank,← htB]
          unfold t; omega⟩⟩
      have he : A s = B := Subtype.ext (compl_injective
        ((hA s).1.trans (Finset.union_sdiff_of_subset hlo)))
      exact ⟨s,Subtype.ext ((congrArg (fun a => insert a (flag j.val)) he).trans hb)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,
    Fintype.card_coe,Finset.card_powersetCard,Finset.card_sdiff_of_subset hLR,hR,hL,
    show q - p = l+r by unfold q; omega]

lemma cuts_trans (s t : Equiv.Perm (Fin n)) (A : Cut n) :
    cuts (s.trans t) A = cuts t (cuts s A) := by
  apply Subtype.ext
  ext i
  obtain ⟨i,rfl⟩ := (s.trans t).surjective i
  exact (cuts_mem _ _ _).trans (((cuts_mem t _ (s i)).trans (cuts_mem s A i)).symm)

lemma reindex_trans (s t : Equiv.Perm (Fin n)) (g : chamber n) :
    reindex s (reindex t g) = reindex (s.trans t) g :=
  Subtype.ext (funext fun A => congrArg g.val (cuts_trans s t A).symm)

def Action {d : ℕ} [NeZero d] (j : CellIndex n d) (s : Equiv.Perm (Fin n)) :=
  ∃ e : Rim d ≃ₜ Rim d,
    ContinuousMap.Homotopic (ContinuousMap.id _) ⟨e,e.continuous⟩ ∧
    ∀ x, rep j (e x).val = (reindex s (rep j x.val).1,(rep j x.val).2 ∘ s)

lemma action_trans {d : ℕ} [NeZero d] {j : CellIndex n d}
    {s t : Equiv.Perm (Fin n)} (hs : Action j s) (ht : Action j t) :
    Action j (s.trans t) := by
  obtain ⟨e,h,he⟩ := hs
  obtain ⟨f,g,hf⟩ := ht
  refine ⟨f.trans e,h.comp g,fun x => ?_⟩
  rw [Homeomorph.trans_apply,he,hf,reindex_trans]
  rfl

def Preserves (c : Composition n) (s : Equiv.Perm (Fin n)) :=
  ∀ A ∈ flag c, cuts s A = A

lemma action_all (sw : ∀ a b : Fin n, a ≠ b → j.val.index a = j.val.index b →
    Action j (Equiv.swap a b)) (s : Equiv.Perm (Fin n))
    (h : Preserves j.val s) : Action j s := by
  classical
  by_cases e : ∀ a, s a = a
  · have he : s = Equiv.refl _ := Equiv.ext e
    subst s
    refine ⟨Homeomorph.refl _,ContinuousMap.Homotopic.refl _,fun x => Prod.ext ?_ rfl⟩
    exact Subtype.ext (funext fun A => congrArg (rep j x.val).1.val
      (Subtype.ext (Finset.ext fun a => (cuts_mem (Equiv.refl _) A a).symm)))
  push Not at e
  obtain ⟨a,ha⟩ := e
  let t := (Equiv.swap a (s a)).trans s
  have fixed (x : Fin n) (hx : s x = x) : t x = x := by
    have h1 : x ≠ a := by rintro rfl; contradiction
    have h2 : x ≠ s a := fun e => h1 (s.injective (hx.trans e))
    simp [t,Equiv.swap_apply_of_ne_of_ne h1 h2,hx]
  have hmem (A) (hA : A ∈ flag j.val) : s a ∈ A.val ↔ a ∈ A.val := by
    simpa only [h A hA] using cuts_mem s A a
  have eq : j.val.index a = j.val.index (s a) := by
    have aux (x y : Fin n) (xy : j.val.index x < j.val.index y)
        (e : ∀ A ∈ flag j.val, y ∈ A.val ↔ x ∈ A.val) : False := by
      let U := Finset.univ.filter (fun z => j.val.index y ≤ j.val.index z)
      have hu (z) : z ∈ U ↔ j.val.index y ≤ j.val.index z := by simp [U]
      let A : Cut n := ⟨U,⟨y,(hu y).mpr le_rfl⟩,⟨x,Finset.mem_compl.mpr
        (mt (hu x).mp xy.not_ge)⟩⟩
      have hm := (Face.flag_iff j.val A).mpr (fun i hi l hl =>
        (hu l).mpr (((hu i).mp hi).trans hl))
      exact xy.not_ge ((hu x).mp ((e A hm).mp ((hu y).mpr le_rfl)))
    exact le_antisymm (le_of_not_gt fun e => aux _ _ e fun A ha => (hmem A ha).symm)
      (le_of_not_gt fun e => aux _ _ e hmem)
  have hp : Preserves j.val t := by
    intro A hA
    have he : cuts (Equiv.swap a (s a)) A = A := by
      apply Subtype.ext
      ext x
      obtain ⟨x,rfl⟩ := (Equiv.swap a (s a)).surjective x
      rw [cuts_mem]
      by_cases e : x = a
      · rw [e,Equiv.swap_apply_left,hmem _ hA]
      by_cases e' : x = s a
      · rw [e',Equiv.swap_apply_right,hmem _ hA]
      rw [Equiv.swap_apply_of_ne_of_ne e e']
    unfold t
    rw [cuts_trans,he,h A hA]
  have smaller : (Finset.univ.filter fun x => t x ≠ x).card <
      (Finset.univ.filter fun x => s x ≠ x).card := by
    apply Finset.card_lt_card
    constructor
    · exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,mt (fixed x)
        (Finset.mem_filter.mp hx).2⟩
    · intro e
      have hh := (Finset.mem_filter.mp (e (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (s a),(fun h => ha (s.injective h))⟩))).2
      exact hh (by simp [t])
  have he : (Equiv.swap a (s a)).trans t = s := by
    ext x
    simp [t]
  exact he ▸ action_trans (sw a _ ha.symm eq) (action_all sw t hp)
termination_by (Finset.univ.filter fun x => s x ≠ x).card

lemma fixes (W : SheetIndex i j) (s : Equiv.Perm (Fin n))
    (hs : W.val.map (cuts s).toEmbedding = flag i.val) : Preserves j.val s := by
  intro A hA
  have hm : cuts s A ∈ flag i.val := hs ▸ Finset.mem_map_of_mem _ (W.property.1 hA)
  have hu := ((characterization i j _).mp W.property).2.2
  have he : rank A ∈ (flag i.val).image rank := hu ▸ Finset.mem_image_of_mem _ (W.property.1 hA)
  obtain ⟨B,hb,hr⟩ := Finset.mem_image.mp he
  have eq : B = A := by
    apply Subtype.ext
    apply compl_injective
    rw [← init_flag hb,← init_flag hA,hr]
  subst B
  exact chain_rank_inj (flag_chain i.val) hm hb (rank_perm s A)

def part (W : SheetIndex i j) :=
  K i j W ∩ {x | F Cq hn i j x ≠ (BallSphere (k+1)).point}

lemma movement (all : ∀ s, Preserves j.val s → Action j s)
    (W V : SheetIndex i j) :
    ∃ e : Rim (k+2) ≃ₜ Rim (k+2),
      ContinuousMap.Homotopic (ContinuousMap.id _) ⟨e,e.continuous⟩ ∧
      e '' part Cq hn i j W = part Cq hn i j V ∧
      ∀ x ∈ part Cq hn i j W, F Cq hn i j (e x) = F Cq hn i j x := by
  obtain ⟨s,hs,hss⟩ := W.property.2
  obtain ⟨t,ht,htt⟩ := V.property.2
  let p := t.trans s.symm
  have hp : Preserves j.val p := by
    intro A ha
    unfold p
    rw [cuts_trans,fixes i j V t ht A ha]
    exact (congrArg (cuts s.symm) (fixes i j W s hs A ha).symm).trans (cuts_inverse _ _)
  obtain ⟨e,he,heq⟩ := all p hp
  have hmap (A : Cut n) : cuts p A ∈ W.val ↔ A ∈ V.val := by
    have ee : cuts s (cuts p A) = cuts t A := by
      rw [show p = t.trans s.symm from rfl,cuts_trans]
      exact cuts_inverse s.symm _
    rw [← Finset.mem_map' (cuts s).toEmbedding,hs,← ht]
    change cuts s (cuts p A) ∈ _ ↔ _
    rw [ee]
    exact Finset.mem_map' (cuts t).toEmbedding
  have aux (x) (hx : x ∈ part Cq hn i j W) :
      e x ∈ part Cq hn i j V ∧ F Cq hn i j (e x) = F Cq hn i j x := by
    let g := (rep j x.val).1
    have hw : walls g = W.val := K_exact Cq hn i j W x hx.2 hx.1
    have hv : walls (reindex p g) = V.val := by
      ext A
      rw [← hmap,← hw,mem_walls,mem_walls]
      rfl
    have sh : Shuffle g p := by
      intro a b hab
      have h1 : ∀ A ∈ V.val, a ∈ A.val ↔ b ∈ A.val :=
        fun A ha => hab A ((mem_walls _ _).mp (hv.symm ▸ ha))
      have h2 : ∀ A ∈ W.val, p a ∈ A.val ↔ p b ∈ A.val := by
        intro A
        obtain ⟨A,rfl⟩ := (cuts p).surjective A
        rw [cuts_mem,cuts_mem,hmap]
        exact h1 A
      have h3 := hss _ _ h2
      simp only [p,Equiv.trans_apply,s.apply_symm_apply] at h3
      exact h3.symm.trans (htt _ _ h1)
    have eg : Cq.chart (rep j x.val) = Cq.chart (rep j (e x).val) := by
      rw [heq]
      exact (Cq.chart_eq _ _ _ _ (eligible_of_hit Cq hn i j x hx.2).2).mpr ⟨p,rfl,rfl,sh⟩
    have ef : F Cq hn i j (e x) = F Cq hn i j x :=
      congrArg (projection Cq (params hn k) hn i).p (Subtype.ext eg.symm)
    exact ⟨⟨show V.val ⊆ walls (rep j (e x).val).1 by rw [heq]; exact hv.ge,
      ef.trans_ne hx.2⟩,ef⟩
  refine ⟨e,he,Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx =>
    (aux x hx).1) ?_,fun x hx => (aux x hx).2⟩
  intro y hy
  obtain ⟨x,⟨h1,h2⟩,_⟩ := K_bij Cq hn i j W _ hy.2
  have hx : x ∈ part Cq hn i j W := ⟨h1,h2.trans_ne hy.2⟩
  exact ⟨x,hx,(K_bij Cq hn i j V _ hy.2).unique
    ⟨(aux x hx).1.1,(aux x hx).2.trans h2⟩ ⟨hy.1,rfl⟩⟩

lemma incidence (sw : ∀ a b : Fin n, a ≠ b → j.val.index a = j.val.index b →
    Action j (Equiv.swap a b)) :
    ∃ m, Sheets m (F Cq hn i j) ∧
      (∀ b, Split j.val.blocks i.val.blocks b → m = b) ∧
      (m ≠ 0 → Split j.val.blocks i.val.blocks m) := by
  classical
  let M := SheetIndex i j
  let e := (Finite.equivFin M).symm
  refine ⟨Nat.card M,sheets_closed _ (fun a => K i j (e a))
    (fun a => K_closed _ _ _) ?_ (fun a => K_bij Cq hn i j _) ?_,
    fun _ h => count_split i j hn h,?_⟩
  · intro x hx
    obtain ⟨W,hw,hu⟩ := K_cover Cq hn i j x hx
    exact ⟨e.symm W,by simpa only [e.apply_symm_apply],fun a ha =>
      e.injective ((hu _ ha).trans (e.apply_symm_apply W).symm)⟩
  · exact fun a b => movement Cq hn i j (action_all j sw) _ _
  · intro h
    obtain ⟨W⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
    obtain ⟨m,hm⟩ := nonzero_split i j hn W
    exact (count_split i j hn hm).symm ▸ hm

end Incidence

namespace Rotation
open Parameters Incidence
lemma gap_perm (s : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (A : Cut n) :
    gap (x ∘ s) A = gap x (cuts s A) := by
  apply le_antisymm
  · rcases (gap_nn (x ∘ s) A).eq_or_lt with e|e
    · exact e.ge.trans (gap_nn _ _)
    obtain ⟨i,hi,j,hj,h⟩ := gap_pair x (cuts s A)
    obtain ⟨i,rfl⟩ := s.surjective i
    obtain ⟨j,rfl⟩ := s.surjective j
    rw [h]
    exact (gap_le e ((cuts_mem _ _ _).mp hi) (mt (cuts_mem _ _ _).mpr hj)).trans
      (le_max_right _ _)
  · rcases (gap_nn x (cuts s A)).eq_or_lt with e|e
    · exact e.ge.trans (gap_nn _ _)
    obtain ⟨i,hi,j,hj,h⟩ := gap_pair (x ∘ s) A
    rw [h]
    exact (gap_le e ((cuts_mem s A i).mpr hi) (mt (cuts_mem s A j).mp hj)).trans
      (le_max_right _ _)

abbrev Vec (d : ℕ) := Fin d → ℝ
open scoped unitInterval
variable {d : ℕ}
section Rays
variable [NeZero d]

def raw (x : Rim d) : Vec d := x.val.val
lemma raw_cont : Continuous (raw (d := d)) :=
  continuous_subtype_val.comp continuous_subtype_val
lemma raw_norm (x : Rim d) : ‖raw x‖ = 1 := x.property
lemma raw_ne (x : Rim d) : raw x ≠ 0 := norm_ne_zero_iff.mp ((raw_norm x).trans_ne one_ne_zero)

def unit (x : Vec d) (h : x ≠ 0) : Rim d := by
  have e : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  exact ⟨⟨_,by rw [Metric.mem_closedBall,dist_zero_right]; exact e.le⟩,e⟩

lemma unit_raw (x : Rim d) : unit (raw x) (raw_ne x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  change ‖raw x‖⁻¹ • raw x = raw x
  simp [raw_norm]

lemma unit_cont {X : Type} [TopologicalSpace X] (f : X → Vec d) (h : Continuous f)
    (hne : ∀ x, f x ≠ 0) : Continuous (fun x => unit (f x) (hne x)) :=
  ((h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul h).subtype_mk _ |>.subtype_mk _

lemma via_rays (e : Rim d ≃ₜ Rim d)
    (P T : I × Rim d → Vec d) (hp : Continuous P) (ht : Continuous T)
    (np : ∀ z, P z ≠ 0) (nt : ∀ z, T z ≠ 0)
    (h0 : ∀ x, P (0,x) = raw x) (h1 : ∀ x, T (1,x) = raw (e x))
    (he : ∀ x, P (1,x) = T (0,x)) :
    ContinuousMap.Homotopic (ContinuousMap.id _) ⟨e,e.continuous⟩ := by
  let f : C(Rim d,Rim d) := ⟨fun x => unit (T (0,x)) (nt _),
    (unit_cont T ht nt).comp (continuous_const.prodMk continuous_id)⟩
  refine ContinuousMap.Homotopic.trans (g := f)
    ⟨⟨⟨_,unit_cont P hp np⟩,?_,?_⟩⟩ ⟨⟨⟨_,unit_cont T ht nt⟩,?_,?_⟩⟩
  · intro x
    change unit (P (0,x)) (np _) = x
    simp only [h0,unit_raw]
  · intro x
    change unit (P (1,x)) (np _) = unit (T (0,x)) (nt _)
    simp only [he]
  · exact fun _ => rfl
  · intro x
    change unit (T (1,x)) (nt _) = e x
    simp only [h1,unit_raw]

def turn (a b : Vec d →ₗ[ℝ] ℝ) (u v : Vec d) (t : ℝ) (x : Vec d) :=
  x - (t*a x + t*(1-t)*b x) • u - (t*b x - t*(1-t)*a x) • v

omit [NeZero d] in
lemma turn_ne (a b : Vec d →ₗ[ℝ] ℝ) (u v : Vec d)
    (au : a u = 2) (av : a v = 0) (bu : b u = 0) (bv : b v = 2)
    (t : ℝ) {x : Vec d} (hx : x ≠ 0) : turn a b u v t x ≠ 0 := by
  intro h
  have ha := congrArg a h
  have hb := congrArg b h
  simp only [turn,map_sub,map_smul,au,av,bu,bv,smul_eq_mul,map_zero] at ha hb
  have det : 0 < (1-2*t)^2 + (2*t*(1-t))^2 := by
    by_cases ht : 1 - 2*t = 0
    · rw [show t = 1/2 by linarith]; norm_num
    · positivity
  have h1 : a x = 0 := by
    apply mul_left_cancel₀ det.ne'
    linear_combination (1-2*t)*ha + (2*t*(1-t))*hb
  have h2 : b x = 0 := by
    apply mul_left_cancel₀ det.ne'
    linear_combination (1-2*t)*hb - (2*t*(1-t))*ha
  exact hx (by simpa [turn,h1,h2] using h)

lemma turn_hom (e : Rim d ≃ₜ Rim d) (a b : Vec d →ₗ[ℝ] ℝ) (u v : Vec d)
    (au : a u = 2) (av : a v = 0) (bu : b u = 0) (bv : b v = 2)
    (ray : ∀ x i, ∃ c : ℝ, 0 < c ∧
      raw (e x) i = c * (raw x - a (raw x) • u - b (raw x) • v) i) :
    ContinuousMap.Homotopic (ContinuousMap.id _) ⟨e,e.continuous⟩ := by
  let P (z : I × Rim d) := turn a b u v z.1 (raw z.2)
  have hp : Continuous P := by
    have := a.continuous_of_finiteDimensional
    have := b.continuous_of_finiteDimensional
    have := raw_cont (d := d)
    unfold P turn
    fun_prop
  let T (z : I × Rim d) := (1-z.1.val) • P (1,z.2) + z.1.val • raw (e z.2)
  have he (x : Rim d) : P (1,x) = raw x - a (raw x) • u - b (raw x) • v := by
    simp [P,turn]
  have np (z : I × Rim d) : P z ≠ 0 := turn_ne _ _ _ _ au av bu bv _ (raw_ne _)
  refine via_rays e P T hp ?_ np ?_ (fun x => by simp [P,turn])
    (fun x => by simp [T]) (fun x => by simp [T])
  · have := raw_cont (d := d)
    unfold T
    fun_prop
  · intro z hz
    apply np (1,z.2)
    funext i
    obtain ⟨c,hc,hr⟩ := ray z.2 i
    rw [← he] at hr
    have hi := congrFun hz i
    simp only [T,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr,Pi.zero_apply] at hi
    have pos : 0 < 1-z.1.val+z.1.val*c := by
      rcases z.1.property.1.eq_or_lt with h|h
      · rw [← h]; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr z.1.property.2) (mul_pos h hc)
    exact (mul_eq_zero.mp (show (1-z.1.val+z.1.val*c) * P (1,z.2) i = 0 by
      linarith)).resolve_left pos.ne'

end Rays
variable {m : ℕ}

def delta (a b : Fin m) (x : Fin m) : ℝ :=
  if x = a then 1 else if x = b then -1 else 0

lemma swap_formula (a b : Fin m) (x : Vec m) (p : Fin m) :
    x (Equiv.swap a b p) = x p - (x a - x b) * delta a b p := by
  by_cases h : p = a
  · simp [h,delta]
  by_cases e : p = b
  · simp [e,delta,show b ≠ a by exact e ▸ h]
  simp [delta,h,e,Equiv.swap_apply_of_ne_of_ne h e]

def raiseVec : ∀ m : ℕ, Vec (m-1) → Vec m
  | 0 => fun _ => 0
  | _+1 => pin

def direction : ∀ {m : ℕ}, Fin m → Fin m → Vec (m-1)
  | 0, a, _ => Fin.elim0 a
  | _+1, a, b => fun z => delta a b z.succ - delta a b 0

def diffForm (a b : Fin m) : Vec (m-1) →ₗ[ℝ] ℝ where
  toFun x := raiseVec m x a - raiseVec m x b
  map_add' x y := by
    cases m with
    | zero => exact Fin.elim0 a
    | succ m =>
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp [raiseVec,pin] <;> ring
  map_smul' r x := by
    cases m with
    | zero => exact Fin.elim0 a
    | succ m =>
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp [raiseVec,pin]; ring

lemma diff_dir {a b : Fin m} (h : a ≠ b) : diffForm a b (direction a b) = 2 := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    have e (i : Fin (m+1)) :
        pin (direction a b) i = delta a b i - delta a b 0 := by
      cases i using Fin.cases <;> simp [direction,pin]
    change pin (direction a b) a - pin (direction a b) b = 2
    rw [e,e,sub_sub_sub_cancel_right]
    norm_num [delta,h.symm]

def flipBlock (hm : 1 ≤ m) (a b : Fin m) (x : Disk (m-1)) :=
  (block m hm).symm (reindex (Equiv.swap a b) (block m hm x))

lemma flip_cont (hm : 1 ≤ m) (a b : Fin m) : Continuous (flipBlock hm a b) := by
  apply (block m hm).symm.continuous.comp
  apply Continuous.subtype_mk
  exact continuous_pi fun A => (continuous_apply (cuts (Equiv.swap a b) A)).comp
    (continuous_subtype_val.comp (block m hm).continuous)

lemma flip_flip (hm : 1 ≤ m) (a b : Fin m) (x : Disk (m-1)) :
    flipBlock hm a b (flipBlock hm a b x) = x := by
  unfold flipBlock
  rw [Homeomorph.apply_symm_apply]
  apply (block m hm).symm_apply_eq.mpr
  exact Subtype.ext (funext fun A => congrArg (block m hm x).val
    (cuts_inverse (Equiv.swap a b) A))

lemma flip_edge (hm : 1 ≤ m) (a b : Fin m) (x : Disk (m-1)) :
    ‖(flipBlock hm a b x).val‖ = 1 ↔ ‖x.val‖ = 1 := by
  rw [block_edge m hm,block_edge m hm,flipBlock,Homeomorph.apply_symm_apply]
  exact ((cuts (Equiv.swap a b)).surjective.exists (p := fun A => (block m hm x).val A = 1)).symm

lemma radial_multiple (x : Vec m) : ∃ c : ℝ, 0 < c ∧
    radial x = gap (fun i => c * pin x i) := by
  by_cases h : x = 0
  · subst x
    refine ⟨1,one_pos,?_⟩
    have e : pin (0 : Vec m) = 0 := by
      ext i; cases i using Fin.cases <;> simp [pin]
    have h0 : gap (0 : Vec (m+1)) = 0 := by
      ext A; simp [gap]
    simp [radial,e,h0]
    exact h0.symm
  let c := ‖x‖ / ‖gap (pin x)‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr h) (norm_pos_iff.mpr (gap_ne h))
  exact ⟨c,hc,funext fun A => (scale_gap (pin x) c hc.le A).symm⟩

lemma flip_ray (hm : 1 ≤ m) (a b : Fin m) (x : Disk (m-1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, (flipBlock hm a b x).val u =
      c * (x.val u - diffForm a b x.val * direction a b u) := by
  cases m with
  | zero => omega
  | succ m =>
    let y := flipBlock hm a b x
    have h : radial y.val = radial x.val ∘ cuts (Equiv.swap a b) :=
      congrArg Subtype.val ((block _ hm).apply_symm_apply (reindex (Equiv.swap a b) (block _ hm x)))
    obtain ⟨p,hp,he⟩ := radial_multiple x.val
    obtain ⟨q,hq,hf⟩ := radial_multiple y.val
    rw [he,hf,← show gap ((fun i => p * pin x.val i) ∘ Equiv.swap a b) =
      gap (fun i => p * pin x.val i) ∘ cuts (Equiv.swap a b) from funext (gap_perm _ _)] at h
    refine ⟨p/q,div_pos hp hq,fun u => ?_⟩
    have e := congrArg (fun g => coord g u.succ - coord g 0) h
    rw [reconstruct,reconstruct] at e
    simp only [Function.comp_apply,swap_formula, pin,Fin.cons_zero,Fin.cons_succ] at e
    change y.val u = p/q * (x.val u - (pin x.val a - pin x.val b) *
      (delta a b u.succ - delta a b 0))
    field_simp
    unfold pin
    linear_combination e

section Twist
variable (j : CellIndex n d) (l : Fin j.val.length)
    (a b : Fin (j.val.blocksFun l))

def ix (u : Fin (j.val.blocksFun l - 1)) := positions j (.inr ⟨l,u⟩)
def iy (i : Fin n) := positions j (.inl i)
def lab (i : Fin (j.val.blocksFun l)) := iy j (j.val.embedding l i)

lemma ix_inj : Function.Injective (ix j l) := by
  intro u v h
  simpa [ix] using h

lemma lab_inj : Function.Injective (lab j l) :=
  (positions j).injective.comp (Sum.inl_injective.comp (j.val.embedding l).injective)

lemma ix_iy (u i) : ix j l u ≠ iy j i := by simp [ix,iy]

def labelSwap := Equiv.swap (lab j l a) (lab j l b)

lemma fixed_ix (u) : labelSwap j l a b (ix j l u) = ix j l u :=
  Equiv.swap_apply_of_ne_of_ne (ix_iy j l u _) (ix_iy j l u _)

def twist (x : Disk d) : Disk d := by
  let y := flipBlock (j.val.one_le_blocksFun l) a b (slice j x l)
  refine ⟨Function.extend (ix j l) y.val (x.val ∘ labelSwap j l a b),?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_cases h : ∃ u, ix j l u = i
  · obtain ⟨u,rfl⟩ := h
    rw [(ix_inj _ _).extend_apply]
    exact bound y _
  · rw [Function.extend_apply' _ _ _ h]
    exact bound x _

lemma twist_ix (x : Disk d) (u) : (twist j l a b x).val (ix j l u) =
    (flipBlock (j.val.one_le_blocksFun l) a b (slice j x l)).val u :=
  (ix_inj j l).extend_apply _ _ _

lemma twist_out (x : Disk d) {i} (h : ¬∃ u, ix j l u = i) :
    (twist j l a b x).val i = x.val (labelSwap j l a b i) :=
  Function.extend_apply' _ _ _ h

lemma slice_twist (x : Disk d) : slice j (twist j l a b x) l =
    flipBlock (j.val.one_le_blocksFun l) a b (slice j x l) :=
  Subtype.ext (funext (twist_ix _ _ _ _ x))

lemma swap_out {i} (h : ¬∃ u, ix j l u = i) :
    ¬∃ u, ix j l u = labelSwap j l a b i := by
  rintro ⟨u,hu⟩
  exact h ⟨u,(labelSwap j l a b).injective ((fixed_ix _ _ _ _ _).trans hu)⟩

lemma twist_twist (x : Disk d) : twist j l a b (twist j l a b x) = x := by
  apply Subtype.ext
  funext i
  by_cases h : ∃ u, ix j l u = i
  · obtain ⟨u,rfl⟩ := h
    rw [twist_ix,slice_twist,flip_flip]
    rfl
  · rw [twist_out _ _ _ _ _ h,twist_out _ _ _ _ _ (swap_out _ _ _ _ h)]
    simp [labelSwap]

lemma twist_cont : Continuous (twist j l a b) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  change Continuous (fun x : Disk d => (twist j l a b x).val i)
  by_cases h : ∃ u, ix j l u = i
  · obtain ⟨u,rfl⟩ := h
    simp only [twist_ix]
    have hs : Continuous (fun x : Disk d => slice j x l) :=
      Continuous.subtype_mk (continuous_pi fun z =>
        (continuous_apply (ix j l z)).comp (continuous_subtype_val (p := fun x => x ∈ Disk d))) _
    exact (continuous_apply u).comp (continuous_subtype_val.comp
      ((flip_cont _ _ _).comp hs))
  · simp only [twist_out j l a b _ h]
    exact (continuous_apply _).comp continuous_subtype_val

lemma twist_inside (x : Disk d) (h : x ∉ edge d) : twist j l a b x ∉ edge d := by
  rw [inside_iff] at h ⊢
  intro i
  by_cases he : ∃ u, ix j l u = i
  · obtain ⟨u,rfl⟩ := he
    rw [twist_ix]
    apply (inside_iff _).mp _ u
    exact mt (flip_edge _ _ _ _).mp ((inside_iff (slice j x l)).mpr
      fun v => h (ix j l v))
  · rw [twist_out _ _ _ _ _ he]
    exact h _

section OnRim
variable [NeZero d]
def move (x : Rim d) : Rim d :=
  ⟨twist j l a b x.val,by
    by_contra h
    have ht := twist_inside j l a b _ h
    rw [twist_twist] at ht
    exact ht x.property⟩

def homeo : Rim d ≃ₜ Rim d where
  toFun := move j l a b
  invFun := move j l a b
  left_inv _x := Subtype.ext (twist_twist _ _ _ _ _)
  right_inv _x := Subtype.ext (twist_twist _ _ _ _ _)
  continuous_toFun := ((twist_cont _ _ _ _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((twist_cont _ _ _ _).comp continuous_subtype_val).subtype_mk _
def extract : Vec d →ₗ[ℝ] Vec (j.val.blocksFun l - 1) where
  toFun x := x ∘ ix j l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma twist_hom (h : a ≠ b) : ContinuousMap.Homotopic (ContinuousMap.id _)
    (⟨homeo j l a b,(homeo j l a b).continuous⟩ : C(Rim d,Rim d)) := by
  let A := (diffForm a b).comp (extract j l)
  let B : Vec d →ₗ[ℝ] ℝ := {
    toFun := fun x => x (lab j l a) - x (lab j l b)
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  let u := Function.extend (ix j l) (direction a b) (0 : Vec d)
  let v := delta (lab j l a) (lab j l b)
  have hu (i) : u (ix j l i) = direction a b i := (ix_inj _ _).extend_apply _ _ _
  have hv (i) : v (ix j l i) = 0 := by simp [v,delta,lab,ix_iy]
  have ho (i) : u (lab j l i) = 0 :=
    Function.extend_apply' _ _ _ (not_exists.mpr fun z => ix_iy j l z _)
  have he := (lab_inj j l).ne h
  refine turn_hom _ A B u v ?_ ?_ ?_ ?_ ?_
  · change diffForm a b (extract j l u) = 2
    rw [show extract j l u = direction a b from funext hu,diff_dir h]
  · change diffForm a b (extract j l v) = 0
    rw [show extract j l v = 0 from funext hv,map_zero]
  · change u (lab j l a) - u (lab j l b) = 0
    rw [ho,ho,sub_zero]
  · change v (lab j l a) - v (lab j l b) = 2
    norm_num [v,delta,he.symm]
  · intro x i
    by_cases hi : ∃ w, ix j l w = i
    · obtain ⟨w,rfl⟩ := hi
      obtain ⟨c,hc,hr⟩ := flip_ray (j.val.one_le_blocksFun l) a b (slice j x.val l)
      refine ⟨c,hc,?_⟩
      change (twist j l a b x.val).val (ix j l w) = _
      simp only [twist_ix,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hu,hv,mul_zero,sub_zero]
      exact hr w
    · refine ⟨1,one_pos,?_⟩
      change (twist j l a b x.val).val i = _
      have eq : u i = 0 := Function.extend_apply' _ _ _ hi
      rw [twist_out _ _ _ _ _ hi,one_mul]
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eq,mul_zero,sub_zero]
      exact swap_formula _ _ x.val i


end OnRim
def perm := Equiv.swap (j.val.embedding l a) (j.val.embedding l b)

lemma perm_local (i) :
    perm j l a b (j.val.embedding l i) = j.val.embedding l (Equiv.swap a b i) := by
  by_cases h : i = a
  · rw [h,perm,Equiv.swap_apply_left,Equiv.swap_apply_left]
  by_cases e : i = b
  · rw [e,perm,Equiv.swap_apply_right,Equiv.swap_apply_right]
  rw [perm,Equiv.swap_apply_of_ne_of_ne ((j.val.embedding l).injective.ne h)
    ((j.val.embedding l).injective.ne e),Equiv.swap_apply_of_ne_of_ne h e]

lemma perm_index (x) : j.val.index (perm j l a b x) = j.val.index x := by
  unfold perm
  rw [Equiv.swap_apply_def]
  split
  · subst x; simp
  split
  · subst x; simp
  · rfl

lemma perm_fixed (x) (h : j.val.index x ≠ l) : perm j l a b x = x :=
  Equiv.swap_apply_of_ne_of_ne (by rintro rfl; simp at h) (by rintro rfl; simp at h)

lemma flag_fixed : Preserves j.val (perm j l a b) := by
  intro A ha
  have h := (Face.flag_iff j.val A).mp ha
  apply Subtype.ext
  ext x
  obtain ⟨x,rfl⟩ := (perm j l a b).surjective x
  rw [cuts_mem]
  exact ⟨fun e => h x e _ (perm_index _ _ _ _ _).ge,
    fun e => h _ e x (perm_index _ _ _ _ _).le⟩

lemma cuts_local (U : Cut (j.val.blocksFun l)) :
    cuts (perm j l a b) (Face.extend j.val l U) =
      Face.extend j.val l (cuts (Equiv.swap a b) U) := by
  apply Subtype.ext
  ext x
  obtain ⟨x,rfl⟩ := (perm j l a b).surjective x
  rw [cuts_mem]
  by_cases h : j.val.index x = l
  · have h' := j.val.mem_range_embedding x
    rw [h] at h'
    obtain ⟨i,rfl⟩ := h'
    rw [perm_local,Face.mem_block,Face.mem_block,cuts_mem]
  · have hn (u) : j.val.embedding l u ≠ x := by rintro rfl; simp at h
    rw [perm_fixed _ _ _ _ x h,Face.mem_ext,Face.mem_ext]
    simp only [hn,and_false,exists_false,or_false]

lemma cuts_out {r : Fin j.val.length} (h : r ≠ l) (U : Cut (j.val.blocksFun r)) :
    cuts (perm j l a b) (Face.extend j.val r U) = Face.extend j.val r U := by
  apply Subtype.ext
  ext x
  obtain ⟨x,rfl⟩ := (perm j l a b).surjective x
  rw [cuts_mem,Face.mem_ext,Face.mem_ext,perm_index]
  have e (u) : j.val.embedding r u = perm j l a b x ↔ j.val.embedding r u = x := by
    have hf := perm_fixed j l a b (j.val.embedding r u) (by simpa using h)
    exact ⟨fun he => (perm j l a b).injective (hf.trans he),
      fun he => hf.symm.trans (congrArg (perm j l a b) he)⟩
  simp only [e]

lemma slice_out (x : Disk d) {r : Fin j.val.length} (h : r ≠ l) :
    slice j (twist j l a b x) r = slice j x r := by
  apply Subtype.ext
  funext u
  change (twist j l a b x).val (ix j r u) = x.val (ix j r u)
  have he : ¬∃ w, ix j l w = ix j r u := by
    rintro ⟨w,hw⟩
    exact h (congrArg Sigma.fst (Sum.inr.inj ((positions j).injective hw))).symm
  rw [twist_out _ _ _ _ _ he]
  exact congrArg x.val (Equiv.swap_apply_of_ne_of_ne (ix_iy _ _ _ _) (ix_iy _ _ _ _))

lemma twist_rep (x : Disk d) :
    rep j (twist j l a b x) =
      (reindex (perm j l a b) (rep j x).1,(rep j x).2 ∘ perm j l a b) := by
  apply Prod.ext
  · let s := perm j l a b
    let g := (rep j x).1
    have hg : flag j.val ⊆ walls g := (Face.join (pieces j x)).property
    have hf : flag j.val ⊆ walls (reindex s g) := by
      intro A ha
      apply (mem_walls _ _).mpr
      change g.val (cuts (perm j l a b) A) = 1
      rw [flag_fixed _ _ _ _ A ha]
      exact (mem_walls _ _).mp (hg ha)
    let G : Face.ClosedFace j.val := ⟨reindex s g,hf⟩
    have he : pieces j (twist j l a b x) = (Face.homeo _).symm G := by
      funext r
      apply Subtype.ext
      funext U
      change (block _ (j.val.one_le_blocksFun r) (slice j (twist j l a b x) r)).val U =
        Face.weight (pieces j x) (cuts (perm j l a b) (Face.extend j.val r U))
      by_cases h : r = l
      · subst r
        rw [slice_twist,flipBlock,Homeomorph.apply_symm_apply,cuts_local]
        exact (Face.wt_ext (pieces j x) ⟨l,cuts (Equiv.swap a b) U⟩).symm
      · rw [slice_out _ _ _ _ _ h,cuts_out _ _ _ _ h]
        exact (Face.wt_ext (pieces j x) ⟨r,U⟩).symm
    exact congrArg Subtype.val ((Face.homeo j.val).eq_symm_apply.mp he)
  · funext i
    apply congrArg CircleParam.loop
    change (twist j l a b x).val (iy j i) = x.val (iy j (perm j l a b i))
    rw [twist_out _ _ _ _ _ (not_exists.mpr fun z => ix_iy _ _ z i)]
    apply congrArg x.val
    have inj : Function.Injective (iy j) := (positions j).injective.comp Sum.inl_injective
    simp only [labelSwap,lab,perm,Equiv.swap_apply_def,inj.eq_iff,apply_ite (iy j)]

variable [NeZero d]
lemma swap_action (h : a ≠ b) : Action j (perm j l a b) :=
  ⟨homeo j l a b,twist_hom j l a b h,fun x => twist_rep j l a b x.val⟩

lemma swap_general (x y : Fin n) (h : x ≠ y) (he : j.val.index x = j.val.index y) :
    Action j (Equiv.swap x y) := by
  let r := j.val.index x
  obtain ⟨a,ha⟩ : x ∈ Set.range (j.val.embedding r) := j.val.mem_range_embedding x
  have hy := j.val.mem_range_embedding y
  rw [← he] at hy
  obtain ⟨b,hb⟩ := hy
  have hab : a ≠ b := fun e => h (ha.symm.trans ((congrArg _ e).trans hb))
  rw [← ha,← hb]
  exact swap_action j r a b hab

end Twist
end Rotation

theorem result : JamesCellDisksSpec.result := by
  intro n hn Q hc ht Cq
  have h : 0 < n := by omega
  exact ⟨assemble Cq h (Parameters.params h) fun k i j =>
    Incidence.incidence Cq h i j (Rotation.swap_general j)⟩

end IndexGeometry.TOP05.JamesCellDisks

