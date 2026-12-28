import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ResolventRange
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_03

open Filter Topology
namespace FourVolumeAnalysis.AN09

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Set (H × H)}

theorem monotoneRelation_iff_accretive : MonotoneRelation B ↔ Accretive B := by
  constructor
  · intro hm x a y b hx hy h hh
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
      real_inner_smul_right, real_inner_comm (a - b)]
    linarith [mul_nonneg hh.le (hm hx hy), sq_nonneg ‖h • (a - b)‖]
  · intro ha x a y b hx hy
    have ht : Tendsto (fun h : ℝ => 2 * inner ℝ (a - b) (x - y) + h * ‖a - b‖ ^ 2)
        (𝓝[>] 0) (𝓝 (2 * inner ℝ (a - b) (x - y) + 0 * ‖a - b‖ ^ 2)) :=
      tendsto_const_nhds.add (((tendsto_id : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul_const _)
    have hn : 0 ≤ 2 * inner ℝ (a - b) (x - y) + 0 * ‖a - b‖ ^ 2 := by
      apply ge_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      have he := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (ha hx hy h hh)
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (a - b),
        norm_smul, Real.norm_eq_abs, abs_of_pos hh] at he
      apply nonneg_of_mul_nonneg_right _ hh
      linarith
    linarith

private theorem cayley_le_iff (x a y b : H) :
    ‖(x - a) - (y - b)‖ ≤ ‖(x + a) - (y + b)‖ ↔
      0 ≤ inner ℝ (a - b) (x - y) := by
  rw [sub_sub_sub_comm, add_sub_add_comm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real, norm_add_sq_real, real_inner_comm (a - b)]
  constructor <;> intro h <;> linarith

private theorem mem_of_related (hm : MaximalMonotone B) (x a : H)
    (hr : ∀ y b, (y,b) ∈ B → 0 ≤ inner ℝ (a - b) (x - y)) : (x,a) ∈ B := by
  have he := hm.2 (insert (x,a) B) (Set.subset_insert _ _) (by
    intro u c v d hu hv
    rcases Set.mem_insert_iff.mp hu with h | hu <;>
      rcases Set.mem_insert_iff.mp hv with k | hv
    · cases h
      cases k
      simp
    · cases h
      exact hr _ _ hv
    · cases k
      rw [← neg_sub a c, ← neg_sub x u, inner_neg_left, inner_neg_right, neg_neg]
      exact hr _ _ hu
    · exact hm.1 hu hv)
  exact he ▸ Set.mem_insert (x,a) B

variable [CompleteSpace H]

private theorem full_unit_range (hm : MaximalMonotone B) : shiftRange B 1 = Set.univ := by
  let D := shiftRange B 1
  have rep (z : D) : ∃ x a, (x,a) ∈ B ∧ z.val = x + a := by
    obtain ⟨x,a,hx,he⟩ := z.property
    exact ⟨x,a,hx,by simpa using he⟩
  choose X A hB hsum using rep
  let F : D → H := fun z => X z - A z
  have hF : ∀ u v : D, ‖F u - F v‖ ≤ ‖u.val - v.val‖ := by
    intro u v
    rw [hsum u, hsum v]
    exact (cayley_le_iff _ _ _ _).2 (hm.1 (hB u) (hB v))
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨G,hG,hext⟩ := onePointExtension D F hF q
  let Q : ↥(D ∪ {q}) := ⟨q, Or.inr rfl⟩
  let p := G Q
  let x := (1/2 : ℝ) • (q + p)
  let a := (1/2 : ℝ) • (q - p)
  have hp : x - a = p := by unfold x a; module
  have hq : x + a = q := by unfold x a; module
  refine ⟨x,a,mem_of_related hm x a ?_,by rw [one_smul,hq]⟩
  intro y b hy
  let z : D := ⟨y + b, y, b, hy, by rw [one_smul]⟩
  have h := hG Q ⟨z.val, Or.inl z.property⟩
  rw [hext z] at h
  have hf : F z = y - b := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    have hl := (cayley_le_iff _ _ _ _).2 (hm.1 (hB z) hy)
    rw [← hsum z, show z.val = y + b from rfl, sub_self, norm_zero] at hl
    exact hl
  rw [hf] at h
  rw [← cayley_le_iff, hp, hq]
  exact h

theorem maximalMonotone_iff_mAccretive {B : Set (H × H)} : MaximalMonotone B ↔ MAccretive B := by
  constructor
  · intro hm
    exact mAccretive_of_shiftRange (monotoneRelation_iff_accretive.mp hm.1)
      zero_lt_one (full_unit_range hm)
  · intro hb
    refine ⟨monotoneRelation_iff_accretive.mpr hb.1, ?_⟩
    intro C hsub hc
    apply Set.Subset.antisymm _ hsub
    rintro ⟨x,a⟩ hx
    obtain ⟨y,_,b,hy,he⟩ := exists_shift hb 1 zero_lt_one (x + a)
    rw [one_smul] at he
    have hl := (cayley_le_iff _ _ _ _).2 (hc hx (hsub hy))
    rw [he, sub_self, norm_zero] at hl
    have hd := sub_eq_zero.mp (norm_le_zero_iff.mp hl)
    have hxy : x = y := by
      apply (smul_right_injective H (show (2 : ℝ) ≠ 0 by norm_num))
      calc
        (2 : ℝ) • x = (x + a) + (x - a) := by module
        _ = (y + b) + (y - b) := by rw [he,hd]
        _ = (2 : ℝ) • y := by module
    subst y
    have hab := add_left_cancel he
    subst b
    exact hy

theorem resolvent_firm {B : Set (H × H)} (hm : MaximalMonotone B) {h : ℝ} (hh : 0 < h) (z w : H) :
    ‖resolvent B h z - resolvent B h w‖ ^ 2 ≤
      inner ℝ (resolvent B h z - resolvent B h w) (z - w) := by
  have hb := maximalMonotone_iff_mAccretive.mp hm
  obtain ⟨a,ha,ea⟩ := (resolvent_iff hb hh z _).mp rfl
  obtain ⟨b,hb',eb⟩ := (resolvent_iff hb hh w _).mp rfl
  have he : z - w = resolvent B h z - resolvent B h w + h • (a - b) := by
    rw [smul_sub, ← add_sub_add_comm, ← ea, ← eb]
  rw [he, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    real_inner_comm (a - b)]
  exact le_add_of_nonneg_right (mul_nonneg hh.le (hm.1 ha hb'))

end FourVolumeAnalysis.AN09
