import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthTailComparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold ContDiff Topology
open Set MeasureTheory Filter Metric
namespace IndexGeometry.GEO12.LengthTailComparison
open Geometry RicciFlow ActionVariation

private lemma uniform {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    {S : Set X} (hs : IsCompact S) {U : Set (X × H)} (hu : IsOpen U)
    (hz : ∀ x ∈ S, (x, (0 : H)) ∈ U) {F : X × H → ℝ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ 1 F z) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ x ∈ S, ∀ h : H, ‖h‖ < ε →
      (x,h) ∈ U ∧ F (x,h) - F (x,0) ≤ A * ‖h‖ := by
  obtain ⟨u,v,_,hv,hsu,hv0,huv⟩ := generalized_tube_lemma hs
    (isCompact_singleton (x := (0 : H))) hu (by
      rintro ⟨x,h⟩ ⟨hx,hh⟩
      change h = 0 at hh
      subst h
      exact hz x hx)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hv0 (mem_singleton _)))
  let B := closedBall (0 : H) (ε/2)
  have hsub : S ×ˢ B ⊆ U := (prod_mono hsu
    ((closedBall_subset_ball (half_lt_self hε)).trans he)).trans huv
  have hl : LocallyLipschitzOn (S ×ˢ B) F := by
    intro z hz'
    obtain ⟨K,t,ht,hK⟩ := (hf z (hsub hz')).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact (hs.prod (isCompact_closedBall _ _))
  refine ⟨ε/2,K+1,half_pos hε,by positivity,?_⟩
  intro x hx h hh
  have h1 : (x,h) ∈ S ×ˢ B := ⟨hx,by simpa [B] using hh.le⟩
  have h0 : (x,(0 : H)) ∈ S ×ˢ B := ⟨hx,mem_closedBall_self (half_pos hε).le⟩
  refine ⟨hsub h1, (le_abs_self _).trans ?_⟩
  have hh' := hK.dist_le_mul _ h1 _ h0
  rw [Real.dist_eq, Prod.dist_eq] at hh'
  exact (show |F (x,h) - F (x,0)| ≤ K * ‖h‖ by simpa using hh').trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

private lemma integrate {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Set X} (hs : IsCompact S) {F : X × H → ℝ} {l R A : ℝ}
    (hr : l < R) {x : ℝ → X} (hc : ContinuousOn x (Ioo l R)) (hm : MapsTo x (Ioo l R) S)
    {h : H} (hf : ∀ k ∈ ({h,0} : Set H), ContinuousOn (fun y => F (y,k)) S)
    (hb : ∀ y ∈ S, F (y,h) - F (y,0) ≤ A * ‖h‖) :
    (∫ r in Icc l R, F (x r,h)) - (∫ r in Icc l R, F (x r,0)) ≤
      ((R-l)*A) * ‖h‖ := by
  have hi (k : H) (hk : k ∈ ({h,0} : Set H)) :
      IntegrableOn (fun r => F (x r,k)) (Icc l R) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (hf k hk)
    exact IntegrableOn.of_bound (measure_Ioo_lt_top)
      (((hf k hk).comp hc hm).aestronglyMeasurable measurableSet_Ioo) B
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hrr => hB _ (hm hrr))
  rw [← integral_sub (hi h (by simp)) (hi 0 (by simp))]
  calc
    _ ≤ ∫ _ in Icc l R, A * ‖h‖ := by
      apply integral_mono_ae ((hi h (by simp)).sub (hi 0 (by simp))) (integrable_const _)
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hrr => hb _ (hm hrr)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hr.le),
      smul_eq_mul, mul_assoc]

variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T : ℝ} {a : M}

private lemma pull {D : Set M} {F : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ F (Ico 0 T ×ˢ D))
    (hm : MapsTo (extChartAt M.model a).symm (extChartAt M.model a).target D)
    {z : ℝ × Model M} (ht : z.1 ∈ Ioo 0 T) (hq : z.2 ∈ interior (extChartAt M.model a).target) :
    ContDiffAt ℝ 1 (fun w : ℝ × Model M => F (w.1,(extChartAt M.model a).symm w.2)) z := by
  let V := Ioo 0 T ×ˢ interior (extChartAt M.model a).target
  have h₁ : ContMDiffWithinAt 𝓘(ℝ, ℝ × Model M) 𝓘(ℝ, ℝ) ∞ Prod.fst V z :=
    contDiffWithinAt_fst.contMDiffWithinAt
  have h₂ : ContMDiffWithinAt 𝓘(ℝ, ℝ × Model M) 𝓘(ℝ, Model M) ∞ Prod.snd V z :=
    contDiffWithinAt_snd.contMDiffWithinAt
  have h₃ := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) a (interior_subset hq)).comp
    z h₂ (fun _ hw => extChartAt_target_subset_range a (interior_subset hw.2))
  apply ContDiffAt.of_le (n := ∞) _ (by simp)
  apply ContDiffWithinAt.contDiffAt _ ((isOpen_Ioo.prod isOpen_interior).mem_nhds
    (show z ∈ V from ⟨ht,hq⟩))
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  exact (hf _ ⟨Ioo_subset_Ico_self ht,hm (interior_subset hq)⟩).comp z (h₁.prodMk h₃)
    (fun _ hw => ⟨Ioo_subset_Ico_self hw.1,hm (interior_subset hw.2)⟩)

private abbrev Data (M : Manifold) := ℝ × ℝ × ℝ × Model M × Model M
private abbrev Param (M : Manifold) := ℝ × Model M
private abbrev Input (M : Manifold) := Data M × Param M

-- The three real entries are b, r, and r-l.
private def radius (z : Input M) := z.1.2.1 + z.1.2.2.1 * z.2.1
private def position (z : Input M) := z.1.2.2.2.1 + z.1.2.2.1 • z.2.2
private def speed (z : Input M) := (1+z.2.1)⁻¹ • (z.1.2.2.2.2 + z.2.2)
private def point (z : Input M) : ℝ × Model M := (z.1.1 - radius z ^ 2, position z)
private def regular (T : ℝ) (a : M) : Set (Input M) :=
  {z | 0 < 1+z.2.1 ∧ (point z).1 ∈ Ioo 0 T ∧ position z ∈ interior (extChartAt M.model a).target}
private def density (g : ℝ → RiemannianMetric M) (a : M) (z : Input M) :=
  (1+z.2.1) * lagrangian (chartMetric g z.1.1 a) (chartPotential g z.1.1 a)
    (radius z) (position z) (speed z)

private lemma regular_open : IsOpen (regular T a) := by
  exact (isOpen_lt continuous_const (by fun_prop : Continuous (fun z : Input M => 1+z.2.1))).inter
    ((isOpen_Ioo.preimage (show Continuous (fun z : Input M => (point z).1) by
      unfold point radius; fun_prop)).inter
    (isOpen_interior.preimage (show Continuous (position (M := M)) by unfold position; fun_prop)))

open Transport.Native
set_option maxHeartbeats 800000 in
private lemma density_smooth (hg : IsFlow g (Ico 0 T))
    (hR : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => scalar (g p.1) p.2) (Ico 0 T ×ˢ univ))
    (z : Input M) (hz : z ∈ regular T a) : ContDiffAt ℝ 1 (density g a) z := by
  have ha : ContDiffAt ℝ 1 (fun w : Input M => 1+w.2.1) z := by fun_prop
  have hr : ContDiffAt ℝ 1 radius z := by unfold radius; fun_prop
  have hq : ContDiffAt ℝ 1 position z := by unfold position; fun_prop
  have hp : ContDiffAt ℝ 1 point z :=
    ((show ContDiffAt ℝ 1 (fun w : Input M => w.1.1) z by fun_prop).sub (hr.pow 2)).prodMk hq
  have hv : ContDiffAt ℝ 1 speed z :=
    (ha.inv hz.1.ne').smul (by fun_prop : ContDiffAt ℝ 1 (fun w : Input M =>
      w.1.2.2.2.2 + w.2.2) z)
  have hv' (i : Fin M.dim) : ContDiffAt ℝ 1 (fun w => speed w i) z :=
    (contDiffAt_apply ℝ (fun _ : Fin M.dim => ℝ) i _).comp z hv
  have hG (i j : Fin M.dim) : ContDiffAt ℝ 1
      (fun w : Input M => chartMetric g w.1.1 a (radius w,position w) i j) z :=
    (pull (a := a) (z := point z)
      (hg.1 _ (isOpen_extChartAt_source (I := M.model) a) _ _
        (extend_smooth a (basis a i)) (extend_smooth a (basis a j)))
      (fun _ hy => (extChartAt M.model a).map_target hy) hz.2.1 hz.2.2).comp z hp
  have hS := (pull (a := a) (z := point z) hR (fun _ _ => mem_univ _) hz.2.1 hz.2.2).comp z hp
  unfold density lagrangian
  apply ha.mul
  apply ContDiffAt.add
  · apply ContDiffAt.div_const
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hG i j).mul (hv' i)).mul (hv' j)
  · exact (contDiffAt_const.mul (hr.pow 2)).mul hS

set_option maxHeartbeats 800000 in
theorem estimate : Estimate := by
  intro M g T a d f K D δ _ hT hg hd _ hf hK hKt hD hδ
  have hn : (Ico 0 T).Nontrivial :=
    ⟨0,⟨le_rfl,hT⟩,T/2,⟨(half_pos hT).le, half_lt_self hT⟩,(half_pos hT).ne⟩
  have hs := density_smooth (a := a) hg (ActionMinimum.scalar_smooth hg (convex_Ico _ _) hn)
  let J := Icc 0 (Real.sqrt T)
  let S : Set (Data M) := (Icc 0 T ×ˢ J ×ˢ J ×ˢ K ×ˢ closedBall 0 D) ∩
    {x | x.1 - x.2.1 ^ 2 ∈ Icc d f}
  have hc : IsCompact S :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (hK.prod (isCompact_closedBall _ _))))).inter_right
        (isClosed_Icc.preimage (show Continuous (fun x : Data M => x.1 - x.2.1 ^ 2) by fun_prop))
  have hz (x : Data M) (hx : x ∈ S) : (x,(0 : Param M)) ∈ regular T a := by
    have ht : x.1 - x.2.1 ^ 2 ∈ Ioo 0 T := ⟨hd.trans_le hx.2.1,hx.2.2.trans_lt hf⟩
    simpa [regular, point, radius, position] using And.intro ht (hKt hx.1.2.2.2.1)
  obtain ⟨ε,A,he,hA,hu⟩ := uniform hc regular_open hz hs
  refine ⟨ε,δ*A,he,mul_pos hδ hA,?_⟩
  intro b l R hb hl hr hR hδ' Q hQ hm ht hv h hh L
  have mem (r : ℝ) (hr' : r ∈ Icc l R) (v : Model M) (hvd : ‖v‖ ≤ D) :
      (b,r,r-l,Q r,v) ∈ S :=
    ⟨⟨⟨hb.1.le,hb.2.le⟩,⟨hl.trans hr'.1,hr'.2.trans hR⟩,
      ⟨sub_nonneg.mpr hr'.1,(sub_le_self _ hl).trans (hr'.2.trans hR)⟩,
      hm hr',by simpa using hvd⟩,ht r hr'⟩
  have hgood (r : ℝ) (hr' : r ∈ Icc l R) :=
    (hu _ (mem r hr' 0 (by simpa using hD.le)) h hh).1
  refine ⟨(hgood l (left_mem_Icc.mpr hr.le)).1, fun r hr' =>
    interior_subset (hgood r hr').2.2, ?_⟩
  let x : ℝ → Data M := fun r => (b,r,r-l,Q r,deriv Q r)
  have hx : MapsTo x (Ioo l R) S := fun r hr' => mem r (Ioo_subset_Icc_self hr') _ (hv r hr')
  have hdq : ContinuousOn (deriv Q) (Ioo l R) := by
    apply ((hQ.continuousOn_derivWithin (uniqueDiffOn_Icc hr) (by simp)).mono
      Ioo_subset_Icc_self).congr
    intro r hr'
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hr'.1 hr'.2)).symm
  have hxc : ContinuousOn x (Ioo l R) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk ((continuousOn_id.sub continuousOn_const).prodMk
      ((hQ.continuousOn.mono Ioo_subset_Icc_self).prodMk hdq)))
  have hcont (k : Param M) (hk : k ∈ ({h,0} : Set (Param M))) :
      ContinuousOn (fun y => density g a (y,k)) S := by
    have hk' : ‖k‖ < ε := by
      rcases hk with rfl | hk
      · exact hh
      · rw [mem_singleton_iff.mp hk,norm_zero]; exact he
    intro y hy
    have hcK : ContinuousAt (fun u : Data M => (u,k)) y := by fun_prop
    exact ((hs _ (hu y hy k hk').1).continuousAt.comp (f := fun u : Data M => (u,k)) hcK).continuousWithinAt
  have H := integrate hc hr hxc hx hcont (fun y hy => (hu y hy h hh).2)
  rw [hδ'] at H
  simpa only [density, x, radius, position, speed, Prod.fst_zero, Prod.snd_zero, mul_zero,
    smul_zero, add_zero, inv_one, one_smul, one_mul, L] using H

end IndexGeometry.GEO12.LengthTailComparison
