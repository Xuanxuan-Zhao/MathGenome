import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DEvenJet
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Interval
namespace JointTopology.EvenJet
noncomputable section
private abbrev P := ℝ × ℝ

section Integration
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set P} {F : P × ℝ → E}

private def dx (F : P × ℝ → E) (z : P × ℝ) : P →L[ℝ] E :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ P ℝ)

private lemma dxSmooth (h : ∀ z ∈ U ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F z) :
    ∀ z ∈ U ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (dx F) z :=
  fun z hz => ((h z hz).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

private lemma integralDeriv (ho : IsOpen U)
    (h : ∀ z ∈ U ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F z) (x : P) (hx : x ∈ U) :
    HasFDerivAt (fun y : P => ∫ t in (0:ℝ)..1, F (y,t))
      (∫ t in (0:ℝ)..1, dx F (x,t)) x := by
  obtain ⟨ε, he, hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x ε).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := dx F) (fun z hz => (dxSmooth h z ⟨hs hz.1,hz.2⟩).continuousAt.continuousWithinAt)
  have hc (y : P) (hy : y ∈ U) : ContinuousOn (fun t => F (y,t)) (Icc 0 1) :=
    fun t ht => ((h (y,t) ⟨hy,ht⟩).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hd : ContinuousOn (fun t => dx F (x,t)) (Icc 0 1) :=
    fun t ht => ((dxSmooth h (x,t) ⟨hx,ht⟩).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun y t => F (y,t)) (F' := fun y t => dx F (y,t)) (bound := fun _ => C)
    (closedBall_mem_nhds x he) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [ho.mem_nhds hx] with y hy
    rw [uIoc_of_le zero_le_one]
    exact ((hc y hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hc x hx)
  · rw [uIoc_of_le zero_le_one]
    exact (hd.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact hC (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact ((h (y,t) ⟨hs hy,Ioc_subset_Icc_self ht⟩).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y t)

private lemma integralSmooth (ho : IsOpen U)
    (h : ∀ z ∈ U ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F z) :
    ContDiffOn ℝ ∞ (fun y : P => ∫ t in (0:ℝ)..1, F (y,t)) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (integralDeriv ho h x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ho.uniqueDiffOn]
    exact ⟨by simp, _, ih (dxSmooth h), fun x hx => (integralDeriv ho h x hx).hasFDerivWithinAt⟩
end Integration

private abbrev rect (a b r : ℝ) := Ioo a b ×ˢ Ioo (-r) r
private lemma negMem {v r : ℝ} (hv : v ∈ Ioo (-r) r) : -v ∈ Ioo (-r) r :=
  ⟨neg_lt_neg hv.2, neg_lt.mpr hv.1⟩

private def partialD (f : P → ℝ) (u x : P) := fderiv ℝ f x u

private lemma partialSmooth {a b r : ℝ} {f : P → ℝ}
    (hf : ContDiffOn ℝ ∞ f (rect a b r)) (u : P) :
    ContDiffOn ℝ ∞ (partialD f u) (rect a b r) :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo)).mp hf).2.clm_apply
    contDiffOn_const

theorem oddDivision : Contracts.oddDivision := by
  intro a b r hr f hf hodd
  have ho : IsOpen (rect a b r) := isOpen_Ioo.prod isOpen_Ioo
  have hz : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  let D := partialD f (0,1)
  let F := fun z : P × ℝ => D (z.1.1,z.2 * z.1.2)
  have hmem (z : P × ℝ) (h : z ∈ rect a b r ×ˢ Icc 0 1) :
      (z.1.1,z.2 * z.1.2) ∈ rect a b r :=
    ⟨h.1.1, (convex_Ioo (-r) r).smul_mem_of_zero_mem hz h.1.2 h.2⟩
  have hF : ∀ z ∈ rect a b r ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F z := by
    intro z h
    exact ((partialSmooth hf (0,1)).contDiffAt (ho.mem_nhds (hmem z h))).comp z
      (f := fun w : P × ℝ => (w.1.1,w.2 * w.1.2)) (by fun_prop)
  let g := fun x : P => ∫ t in (0:ℝ)..1, F (x,t)
  refine ⟨g,integralSmooth ho hF,?_⟩
  intro s hs
  have hzero : f (s,0) = 0 := by
    have H := hodd s hs 0 hz
    rw [neg_zero] at H
    linarith
  have fac (v : ℝ) (hv : v ∈ Ioo (-r) r) : f (s,v) = v * g (s,v) := by
    have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt (fun u => f (s,u*v)) (v * F ((s,v),t)) t := by
      have H := (hf.contDiffAt (ho.mem_nhds (hmem ((s,v),t) ⟨⟨hs,hv⟩,ht⟩))).differentiableAt
        (by simp)
      have L : HasDerivAt (fun u => (s,u*v)) (0,v) t := by
        simpa using! (hasFDerivAt_prodMk_right s (t*v)).comp_hasDerivAt t
          ((hasDerivAt_id' t).mul_const v)
      have eq : v * F ((s,v),t) = fderiv ℝ f (s,t*v) (0,v) := by
        change v • fderiv ℝ f (s,t*v) ((0,1) : P) = _
        rw [← map_smul]
        simp
      rw [eq]
      exact H.hasFDerivAt.comp_hasDerivAt t L
    have hc : ContinuousOn (fun t => v * F ((s,v),t)) (Icc (0:ℝ) 1) :=
      continuousOn_const.mul fun t ht =>
        ((hF ((s,v),t) ⟨⟨hs,hv⟩,ht⟩).continuousAt.comp
          (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    unfold g
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => f (s,u*v))
        (by rw [uIcc_of_le zero_le_one]; exact hd)
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hc))]
    simp [hzero]
  intro v hv
  refine ⟨?_,fac v hv⟩
  by_cases h : v = 0
  · simp [h]
  apply mul_left_cancel₀ h
  have H := fac (-v) (negMem hv)
  rw [hodd s hs v hv,neg_mul,neg_inj] at H
  exact H.symm.trans (fac v hv)

private abbrev half (a b c : ℝ) := Ioo a b ×ˢ Ico 0 c
private lemma upToFace {a b c : ℝ} {g : P → ℝ} {D : P → P →L[ℝ] ℝ}
    (hg : ContinuousOn g (half a b c)) (hD : ContinuousOn D (half a b c))
    (hd : ∀ y ∈ Ioo a b ×ˢ Ioo 0 c, HasFDerivAt g (D y) y) :
    ∀ x ∈ half a b c, HasFDerivWithinAt g (D x) (half a b c) x := by
  intro x hx
  let U := Ioo a b ×ˢ Ioo 0 c
  have sub : U ⊆ half a b c := fun _ h => ⟨h.1,h.2.1.le,h.2.2⟩
  have dens : half a b c ⊆ closure U := by
    unfold U
    rw [closure_prod_eq, closure_Ioo (hx.2.1.trans_lt hx.2.2).ne] -- second factor
    exact fun _ h => ⟨subset_closure h.1,h.2.1,h.2.2.le⟩
  have ho : IsOpen (Ioo a b ×ˢ Iio c) := isOpen_Ioo.prod isOpen_Iio
  obtain ⟨ε,he,heU⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds
    (show x ∈ Ioo a b ×ˢ Iio c from ⟨hx.1,hx.2.2⟩))
  let V := ball x ε ∩ U
  have subV : V ⊆ half a b c := fun _ h => sub h.2
  have cl : closure V ⊆ half a b c := by
    intro y hy
    have hy' := closure_minimal (show V ⊆ closedBall x ε from
      fun _ h => ball_subset_closedBall h.1) isClosed_closedBall hy
    have hy'' := closure_minimal (show V ⊆ univ ×ˢ Ici (0:ℝ) from
      fun _ h => ⟨mem_univ _,(subV h).2.1⟩) (isClosed_univ.prod isClosed_Ici) hy
    exact ⟨(heU hy').1,hy''.2,(heU hy').2⟩
  have hs : closure V ∈ 𝓝[half a b c] x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x he),self_mem_nhdsWithin]
      with y hy h
    exact isOpen_ball.inter_closure ⟨hy,dens h⟩
  apply HasFDerivWithinAt.mono_of_mem_nhdsWithin _ hs
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy.2).differentiableAt.differentiableWithinAt)
    ((convex_ball x ε).inter ((convex_Ioo a b).prod (convex_Ioo 0 c)))
    (isOpen_ball.inter (isOpen_Ioo.prod isOpen_Ioo))
    (fun y hy => (hg y (cl hy)).mono subV) ?_
  apply ((hD x hx).mono subV).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hd y hy.2).fderiv.symm


private lemma reflectDeriv {a b r : ℝ} {f : P → ℝ}
    (hf : ContDiffOn ℝ ∞ f (rect a b r))
    (he : ∀ s ∈ Ioo a b, ∀ v ∈ Ioo (-r) r, f (s,-v) = f (s,v))
    (s : ℝ) (hs : s ∈ Ioo a b) (v : ℝ) (hv : v ∈ Ioo (-r) r) (u : P) :
    partialD f (u.1,-u.2) (s,-v) = partialD f u (s,v) := by
  let L : P →L[ℝ] P := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ho : IsOpen (rect a b r) := isOpen_Ioo.prod isOpen_Ioo
  have h (x : P) (hx : x ∈ rect a b r) :=
    ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have eq : f =ᶠ[𝓝 (s,v)] f ∘ L := by
    filter_upwards [ho.mem_nhds (show (s,v) ∈ rect a b r from ⟨hs,hv⟩)] with y hy
    exact (he y.1 hy.1 y.2 hy.2).symm
  have H := (((h (L (s,v)) ⟨hs,negMem hv⟩).comp (s,v) L.hasFDerivAt).congr_of_eventuallyEq
    eq).unique (h (s,v) ⟨hs,hv⟩)
  exact DFunLike.congr_fun H u

private def root (x : P) : P := (x.1,√x.2)
private def gradient (A B : P → ℝ) (x : P) : P →L[ℝ] ℝ :=
  A x • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (B x * (1/2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma chain (f q : P → ℝ) (x : P) (hx : 0 < x.2)
    (hf : DifferentiableAt ℝ f (root x))
    (hq : partialD f (0,1) (root x) = √x.2 * q (root x)) :
    HasFDerivAt (f ∘ root)
      (gradient (partialD f (1,0) ∘ root) (q ∘ root) x) x := by
  have H := hf.hasFDerivAt.comp x ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk
    (hasFDerivAt_snd.sqrt hx.ne'))
  convert H using 1
  apply ContinuousLinearMap.ext
  intro y
  change partialD f (1,0) (root x) * y.1 + q (root x) * (1/2) * y.2 =
    fderiv ℝ f (root x) (y.1,(1/(2*√x.2))*y.2)
  let w := (1/(2*√x.2))*y.2
  have hw : (y.1,w) = y.1 • ((1,0) : P) + w • ((0,1) : P) := by simp
  rw [hw, map_add, map_smul, map_smul]
  unfold partialD at *
  rw [hq, smul_eq_mul, smul_eq_mul]
  have hn := (Real.sqrt_pos.mpr hx).ne'
  unfold w
  field_simp

theorem evenSqrt : Contracts.evenSqrt := by
  intro a b r hr f hf he
  have hm : MapsTo root (half a b (r^2)) (rect a b r) :=
    fun x hx => ⟨hx.1,(neg_lt_zero.mpr hr).trans_le (Real.sqrt_nonneg _),
      (Real.sqrt_lt' hr).mpr hx.2.2⟩
  have hc : Continuous root := continuous_fst.prodMk continuous_snd.sqrt
  change ContDiffOn ℝ ∞ (f ∘ root) (half a b (r^2))
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hf.continuousOn.comp hc.continuousOn hm
  | succ n ih =>
    have hA := ih (partialD f (1,0)) (partialSmooth hf _) (by
      intro s hs v hv
      simpa using reflectDeriv hf he s hs v hv (1,0))
    obtain ⟨q,hq,hfac⟩ := oddDivision a b r hr (partialD f (0,1)) (partialSmooth hf _) (by
      intro s hs v hv
      have H := reflectDeriv hf he s hs v hv (0,1)
      change partialD f (0,-1) (s,-v) = _ at H
      rw [show ((0,-1) : P) = -((0,1) : P) by simp] at H
      unfold partialD at *
      rw [map_neg,neg_eq_iff_eq_neg] at H
      exact H)
    have hB := ih q hq (fun s hs v hv => (hfac s hs v hv).1)
    have hG : ContDiffOn ℝ (n : ℕ∞ω)
        (gradient (partialD f (1,0) ∘ root) (q ∘ root)) (half a b (r^2)) :=
      (hA.smul contDiffOn_const).add ((hB.mul contDiffOn_const).smul contDiffOn_const)
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Ico _ _))]
    refine ⟨by simp, _, hG, upToFace (hf.continuousOn.comp hc.continuousOn hm)
      hG.continuousOn ?_⟩
    intro x hx
    have h := hm (show x ∈ half a b (r^2) from ⟨hx.1,hx.2.1.le,hx.2.2⟩)
    exact chain f q x hx.2.1
      ((hf.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h)).differentiableAt (by simp))
      (hfac _ h.1 _ h.2).2

end
end JointTopology.EvenJet
