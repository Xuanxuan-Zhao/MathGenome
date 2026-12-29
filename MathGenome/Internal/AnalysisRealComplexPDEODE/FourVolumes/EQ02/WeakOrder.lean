import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.WeakOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.WeakOrder

private theorem pairBound {T K : Set ℝ} {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    {u v : ℝ → ℝ} (hf : BarrierField T U f) (hl : LocalStateLipschitzOnTime T U f)
    (hk : IsCompact K) (gu : GraphIn U K u) (gv : GraphIn U K v)
    (cu : ContinuousOn u K) (cv : ContinuousOn v K) :
    ∃ L : ℝ, ∀ x ∈ K, |f x (v x) - f x (u x)| ≤ L * |v x - u x| := by
  let F := fun x => |f x (v x) - f x (u x)|
  let G := fun x => |v x - u x|
  have cf : ContinuousOn F K :=
    ((hf.2.2.comp (continuousOn_id.prodMk cv) gv).sub
      (hf.2.2.comp (continuousOn_id.prodMk cu) gu)).abs
  have cg : ContinuousOn G K := (cv.sub cu).abs
  refine hk.induction_on (p := fun S => ∃ L : ℝ, ∀ x ∈ S, F x ≤ L * G x)
    ⟨0, fun _ h => h.elim⟩ ?_ ?_ ?_
  · rintro S R h ⟨L,hL⟩
    exact ⟨L, fun x hx => hL x (h hx)⟩
  · rintro S R ⟨L,hL⟩ ⟨M,hM⟩
    refine ⟨max L M, ?_⟩
    rintro x (hx|hx)
    · exact (hL x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact (hM x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  intro x hx
  by_cases he : v x = u x
  · obtain ⟨_,A,hA,B,hB,D,hD,_,_,L,_,h⟩ := hl ((x,u x),()) (gu x hx)
    have hKT : K ⊆ T := fun y hy => (hf.2.1.1 (gu y hy)).1
    have hu : ∀ᶠ y in 𝓝[K] x, u y ∈ B := cu x hx hB
    have hv : ∀ᶠ y in 𝓝[K] x, v y ∈ B := cv x hx (by rw [he]; exact hB)
    refine ⟨_, inter_mem (nhdsWithin_mono x hKT hA) (inter_mem hv hu), L, ?_⟩
    intro y hy
    simpa only [Real.norm_eq_abs] using h y hy.1 _ hy.2.1 _ hy.2.2 () (mem_of_mem_nhds hD)
  · let L := F x / G x + 1
    have hp : 0 < G x := abs_pos.mpr (sub_ne_zero.mpr he)
    have ht : F x < L * G x := (div_lt_iff₀ hp).mp (lt_add_one _)
    have cm : ContinuousOn (fun y => L * G y) K := continuousOn_const.mul cg
    exact ⟨_, (cf x hx).tendsto.eventually_lt (cm x hx).tendsto ht, L, fun _ h => le_of_lt h⟩

private theorem weighted {a b c : ℝ} {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ r, HasDerivAt d r x ∧ 0 ≤ c * d x + r) :
    MonotoneOn (fun x => Real.exp (c * x) * d x) (Icc a b) := by
  have H : ∀ x ∈ interior (Icc a b), ∃ r, HasDerivAt
      (fun y => Real.exp (c * y) * d y) r x ∧ 0 ≤ r := by
    rw [interior_Icc]
    intro x hx
    obtain ⟨r,hr,hr'⟩ := h x hx
    refine ⟨_, ((hasDerivAt_id' x).const_mul c).exp.mul hr, ?_⟩
    simpa only [mul_one, mul_assoc, mul_add] using
      mul_nonneg (Real.exp_pos (c*x)).le hr'
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hd) ?_ ?_
  · intro x hx
    exact (H x hx).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨r,hr,hr'⟩ := H x hx
    rwa [hr.deriv]

theorem comparison : WeakOrderSpec.comparison := by
  intro T U f I J u v s t hf hl hu hv hst hsub hp hs
  have hi : Icc s t ⊆ I := fun x hx => (hsub hx).1
  have hj : Icc s t ⊆ J := fun x hx => (hsub hx).2
  have cu := hu.2.2.continuousOn.mono hi
  have cv := hv.2.2.continuousOn.mono hj
  obtain ⟨L,hL⟩ := pairBound hf hl isCompact_Icc
    (fun x hx => hu.2.1 x (hi hx)) (fun x hx => hv.2.1 x (hj hx)) cu cv
  let d := fun x => v x - u x
  have cd : ContinuousOn d (Icc s t) := cv.sub cu
  have diff : ∀ x ∈ Ioo s t, ∃ r, HasDerivAt d r x ∧ -(L * |d x|) ≤ r := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have hn := Icc_mem_nhds hx.1 hx.2
    have du := (hu.2.2 x (hi hx')).hasDerivWithinAt.hasDerivAt (mem_of_superset hn hi)
    have dv := (hv.2.2 x (hj hx')).hasDerivWithinAt.hasDerivAt (mem_of_superset hn hj)
    refine ⟨_, dv.sub du, ?_⟩
    have hr := hp x hx
    unfold barrierResidual at hr
    unfold d
    linarith only [hr, (abs_le.mp (hL x hx')).1]
  have weak : ∀ b ∈ Icc s t, 0 ≤ d b := by
    intro b hb
    have sb : Icc s b ⊆ Icc s t := Icc_subset_Icc_right hb.2
    let S := {x ∈ Icc s b | 0 ≤ d x}
    have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const (cd.mono sb)) (fun _ h => h.1)
    obtain ⟨a,ha,hm⟩ := hS.exists_isMaxOn ⟨s,left_mem_Icc.mpr hb.1,sub_nonneg.mpr hs⟩
      continuousOn_id
    have hab : a ≤ b := ha.1.2
    have ab : Icc a b ⊆ Icc s t := Icc_subset_Icc ha.1.1 hb.2
    have m := weighted (c := -L) (cd.mono ab) (by
      intro x hx
      obtain ⟨r,dr,hr⟩ := diff x ⟨ha.1.1.trans_lt hx.1, hx.2.trans_le hb.2⟩
      have hn : d x < 0 := lt_of_not_ge fun h =>
        hx.1.not_ge (hm (show x ∈ S from ⟨⟨ha.1.1.trans hx.1.le,hx.2.le⟩,h⟩))
      rw [abs_of_neg hn] at hr
      exact ⟨r,dr,by linarith⟩)
    have hn := (mul_nonneg (Real.exp_pos _).le ha.2).trans
      (m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
    exact nonneg_of_mul_nonneg_right hn (Real.exp_pos _)
  refine ⟨fun x hx => sub_nonneg.mp (weak x hx), ?_⟩
  intro a ha hgap b hb
  have m := weighted (c := L) cd (by
    intro x hx
    obtain ⟨r,dr,hr⟩ := diff x hx
    rw [abs_of_nonneg (weak x (Ioo_subset_Icc_self hx))] at hr
    exact ⟨r,dr,by linarith⟩)
  have hda : 0 < d a := sub_pos.mpr hgap
  have pos := (mul_pos (Real.exp_pos _) hda).trans_le
    (m ha ⟨ha.1.trans hb.1,hb.2⟩ hb.1)
  exact sub_pos.mp (pos_of_mul_pos_right pos (Real.exp_pos _).le)

end FourVolumes.EQ02.WeakOrder
