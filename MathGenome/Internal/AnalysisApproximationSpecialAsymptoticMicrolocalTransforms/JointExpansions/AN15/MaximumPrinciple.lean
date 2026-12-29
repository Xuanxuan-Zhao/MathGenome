import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.MaximumPrinciple
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

open Set Filter Topology
namespace JointExpansions.AN15

local notation "J" => Icc (0 : ℝ) 1
private noncomputable def D (f : ℝ → ℝ) := derivWithin f J

private lemma max_derivatives {f g h : ℝ → ℝ} {x : ℝ}
    (hf : ∀ t ∈ J, HasDerivWithinAt f (g t) J t)
    (hg : ∀ t ∈ J, HasDerivWithinAt g (h t) J t)
    (hc : ContinuousOn h J) (hx : x ∈ J) (hn : J ∈ 𝓝 x)
    (hm : IsMaxOn f J x) : g x = 0 ∧ h x ≤ 0 := by
  have gz := (hm.isLocalMax hn).hasDerivAt_eq_zero ((hf x hx).hasDerivAt hn)
  refine ⟨gz, ?_⟩
  by_contra! hp
  have hs : J ∩ {t | 0 < h t} ∈ 𝓝 x :=
    inter_mem hn (((hc x hx).continuousAt hn).eventually (lt_mem_nhds hp))
  obtain ⟨y, hy, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hs)
  have sub : Icc x y ⊆ J := hsub.trans inter_subset_left
  have si := interior_subset.trans sub
  have gm : StrictMonoOn g (Icc x y) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := h) (convex_Icc _ _)
      (fun t ht => (hg t (sub ht)).continuousWithinAt.mono sub)
      (fun t ht => (hg t (si ht)).mono si)
      (fun _ ht => (hsub (interior_subset ht)).2)
  have fm : StrictMonoOn f (Icc x y) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g) (convex_Icc _ _)
      (fun t ht => (hf t (sub ht)).continuousWithinAt.mono sub)
      (fun t ht => (hf t (si ht)).mono si) ?_
    intro t ht
    rw [← gz]
    apply gm (left_mem_Icc.mpr hy.le) (interior_subset ht)
    rw [interior_Icc] at ht
    exact ht.1
  exact (hm (sub (right_mem_Icc.mpr hy.le))).not_gt
    (fm (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy)

private lemma twice {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u J) :
    (∀ x ∈ J, HasDerivWithinAt u (D u x) J x) ∧
    (∀ x ∈ J, HasDerivWithinAt (D u) (D (D u) x) J x) ∧
    ContinuousOn (D (D u)) J := by
  have hd : ContDiffOn ℝ 1 (D u) J :=
    hu.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  exact ⟨fun x hx => (hu.differentiableOn (by norm_num) x hx).hasDerivWithinAt,
    fun x hx => (hd.differentiableOn one_ne_zero x hx).hasDerivWithinAt,
    hd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl⟩

theorem maximumPrinciple : MaximumPrincipleSpec := by
  intro η a b ψ hη _ _ hb hψ hp hLψ u hu hLu h0 h1 z hz
  by_contra! hzpos
  -- A single perturbation suffices if u has a positive value.
  let δ := (u z / 2) / ψ z
  have hd : 0 < δ := div_pos (half_pos hzpos) (hp z hz)
  let f := fun t => u t - δ * ψ t
  let g := fun t => D u t - δ * D ψ t
  let h := fun t => D (D u) t - δ * D (D ψ) t
  obtain ⟨du, ddu, cu⟩ := twice hu
  obtain ⟨dp, ddp, cp⟩ := twice hψ
  have df : ∀ t ∈ J, HasDerivWithinAt f (g t) J t :=
    fun t ht => (du t ht).sub ((dp t ht).const_mul δ)
  have dg : ∀ t ∈ J, HasDerivWithinAt g (h t) J t :=
    fun t ht => (ddu t ht).sub ((ddp t ht).const_mul δ)
  have ch : ContinuousOn h J := cu.sub (continuousOn_const.mul cp)
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hz⟩
    (show ContinuousOn f J from fun t ht => (df t ht).continuousWithinAt)
  have fx : 0 < f x := by
    apply lt_of_lt_of_le _ (hm hz)
    dsimp [f, δ]
    rw [div_mul_cancel₀ _ (hp z hz).ne']
    linarith
  have xl : 0 < x := by
    refine hx.1.lt_of_ne ?_
    rintro rfl
    exact (sub_nonpos.mpr (h0.trans (mul_pos hd (hp 0 hx)).le)).not_gt fx
  have xr : x < 1 := by
    refine hx.2.lt_of_ne ?_
    rintro rfl
    exact (sub_nonpos.mpr (h1.trans (mul_pos hd (hp 1 hx)).le)).not_gt fx
  obtain ⟨gx, hxx⟩ := max_derivatives df dg ch hx (Icc_mem_nhds xl xr) hm
  have pos : 0 < η * h x + a x * g x + b x * f x := by
    calc
      0 < scalarOp η a b u x - δ * scalarOp η a b ψ x :=
        sub_pos.mpr ((mul_neg_of_pos_of_neg hd (hLψ x hx)).trans_le (hLu x hx))
      _ = _ := by unfold scalarOp h g f D; ring
  rw [gx, mul_zero, add_zero] at pos
  exact (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hη.le hxx)
    (mul_nonpos_of_nonpos_of_nonneg (hb x hx) fx.le)).not_gt pos

end JointExpansions.AN15
