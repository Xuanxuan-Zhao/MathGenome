import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PicardMap
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Overlap
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology Interval
namespace FourVolumes.EQ02
open private short_eq from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Overlap

theorem picardLindelof_box :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s a : ℝ} {ξ : E} {b M L h : ℝ}
    (hf : BoxBound f s a ξ b M), BoxLipschitz f s a ξ b L →
    ∀ (hh : 0 < h), h ≤ a → M * h ≤ b → L * h < 1 →
    let J := Icc (s - h) (s + h)
    let t₀ : J := ⟨s, sub_le_self _ hh.le, le_add_of_nonneg_right hh.le⟩
    let x₀ : ↥(Metric.closedBall ξ b) := ⟨ξ, Metric.mem_closedBall_self hf.2.1.le⟩
    ∃ H : PicardPreserves f t₀ x₀, ∃ p : BallPath J ξ b,
      ClassicalIVP (ClosedBox s a ξ b) f J (ballPathFun p) s ξ ∧
      (∀ y, ClassicalIVP (ClosedBox s a ξ b) f J y s ξ → EqOn y (ballPathFun p) J) ∧
      ∀ z : BallPath J ξ b, Tendsto (picardIterate f t₀ x₀ H z) atTop (𝓝 p) ∧
        ∀ j : ℕ, ballPathDist (picardIterate f t₀ x₀ H z j) p ≤
          (L * h) ^ j * ballPathDist (picardMap f t₀ x₀ H z) z / (1 - L * h) := by
  intro E _ _ _ f s a ξ b M L h hf hl hh ha hm hq J t₀ x₀
  have ends : s - h < s + h := by linarith
  have hj : SolutionInterval J :=
    ⟨ordConnected_Icc, s - h, left_mem_Icc.mpr ends.le, s + h,
      right_mem_Icc.mpr ends.le, ends.ne⟩
  have sub : J ⊆ Icc (s - a) (s + a) :=
    Icc_subset_Icc (sub_le_sub_left ha s) (add_le_add_right ha s)
  have time (t : ℝ) (ht : t ∈ J) : |t - s| ≤ h := by
    obtain ⟨lo, hi⟩ := ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have room : ‖(x₀ : E) - ξ‖ + M * h ≤ b := by simpa [x₀] using hm
  obtain ⟨H, _, _, solve⟩ := picardMap_estimates (s := t₀) (ξ := x₀) hf hl hj sub time room
  obtain ⟨p, _, _, hp, conv⟩ := solve hq
  refine ⟨H, p, hp, ?_, conv⟩
  intro y hy t ht
  apply short_eq hy.1 hp.1 (s := s) ⟨hy.2.1, hp.2.1⟩
    (hy.2.2.trans hp.2.2.symm) ⟨ht, ht⟩ hl.1
  intro r hr
  have hrJ := hj.1.uIcc_subset hy.2.1 ht hr
  exact ⟨hl.2 r (sub hrJ) _ (hy.1.2.1 r hrJ).2 _ (hp.1.2.1 r hrJ).2,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (time r hrJ) hl.1) hq⟩

theorem picardLindelof_overlap :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E} {s : ℝ},
    IsOpen U → LocalStateLipschitzOnTime univ U f →
    ClassicalSolution U f I x → ClassicalSolution U f J y →
    s ∈ I ∩ J → x s = y s → EqOn x y (I ∩ J) := by
  intro E _ _ _ U f I J x y s _ hl hx hy hs e
  suffices hu : TwoSidedLocalUniqueness U f from hu.eqOn_overlap hx hy hs e
  intro A u B v hu hv r hr eq
  obtain ⟨_, T, hT, V, hV, D, hD, _, _, K, hK, lip⟩ :=
    hl ((r, u r), ()) (hu.2.1 r hr.1)
  change T ∈ 𝓝[univ] r at hT
  rw [nhdsWithin_univ] at hT
  change V ∈ 𝓝 (u r) at hV
  have hnear : ContinuousAt (fun t => K * |t - r|) r := by fun_prop
  have small : {t | K * |t - r| < 1} ∈ 𝓝 r :=
    hnear.preimage_mem_nhds (gt_mem_nhds (by simp))
  have both : {t | u t ∈ V ∧ v t ∈ V} ∈ 𝓝[A ∩ B] r :=
    inter_mem (((hu.2.2.1 r hr.1).mono inter_subset_left).preimage_mem_nhdsWithin hV)
      (((hv.2.2.1 r hr.2).mono inter_subset_right).preimage_mem_nhdsWithin (eq ▸ hV))
  obtain ⟨W, hW, inside⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp both
  obtain ⟨l, d, hrd, sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hW (inter_mem hT small))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hrd.1 hrd.2),
    self_mem_nhdsWithin] with t ht hab
  apply short_eq hu hv hr eq hab hK
  intro z hz
  obtain ⟨zw, zT, zsmall⟩ := sub (ordConnected_Ioo.uIcc_subset hrd ht hz)
  obtain ⟨zu, zv⟩ := inside ⟨zw, (hu.1.1.inter hv.1.1).uIcc_subset hr hab hz⟩
  exact ⟨lip z zT _ zu _ zv () (mem_of_mem_nhds hD), zsmall⟩

end FourVolumes.EQ02
