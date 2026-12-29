import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.StateError
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_03
import Mathlib.Topology.MetricSpace.Thickening

open Set Filter D13Unified Metric
open scoped Topology
namespace FourVolumes.EQ02
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem commonGraph (F : ParameterODE E P)
    (hl : LocalStateLipschitz F.domain F.eval)
    (s : ℝ) (ξ : E) (p : P) (hs : ((s,ξ),p) ∈ F.domain)
    (J : Set ℝ) (hc : IsCompact J) (hj : s ∈ J) (hJ : J ⊆ lifespan F s ξ p) :
    ∃ (K : Set ((ℝ × E) × P)) (r : ℝ), IsCompact K ∧ K ⊆ F.domain ∧ 0 < r ∧
      (∀ t ∈ J, closedBall ((t,F.solutionCurve s ξ p t),p) r ⊆ K) ∧
      (∀ᶠ q in 𝓝 ((s,ξ),p), q ∈ F.domain ∧ J ⊆ lifespan F q.1.1 q.1.2 q.2 ∧
        ∀ t ∈ J, ((t,F.solutionCurve q.1.1 q.1.2 q.2 t),q.2) ∈ K) := by
  let := FiniteDimensional.proper_real E
  let := FiniteDimensional.proper_real P
  obtain ⟨ho, hm, _, _, sol⟩ := C02_07.openDomain F hl
  let q₀ := ((s,ξ),p)
  have sub : J ×ˢ {q₀} ⊆ solutionDomain F := by
    rintro ⟨t,q⟩ ⟨ht,hq⟩
    change q = q₀ at hq
    subst q
    exact ⟨hs,hJ ht⟩
  obtain ⟨U,V,_,hv,hu,hq,hbox⟩ := generalized_tube_lemma hc isCompact_singleton ho sub
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hq (mem_singleton q₀)))
  let B := closedBall q₀ (δ/2)
  have box : J ×ˢ B ⊆ solutionDomain F :=
    prod_mono hu ((closedBall_subset_ball (half_lt_self hδ)).trans hb) |>.trans hbox
  let g := fun z : ℝ × ((ℝ × E) × P) => F.solutionCurve z.2.1.1 z.2.1.2 z.2.2 z.1
  have cg : ContinuousOn g (solutionDomain F) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply hm.congr
    intro z
    exact (Canonical.parameter_eval F _ _ _ _ z.property).2.1
  let G := fun z : ℝ × ((ℝ × E) × P) => ((z.1,g z),z.2.2)
  have cG : ContinuousOn G (solutionDomain F) :=
    (continuousOn_fst.prodMk cg).prodMk (continuous_snd.snd.continuousOn)
  have ck := (hc.prod (isCompact_closedBall q₀ (δ/2))).image_of_continuousOn (cG.mono box)
  have sk : G '' (J ×ˢ B) ⊆ F.domain := by
    rintro _ ⟨⟨t,⟨⟨u,y⟩,v⟩⟩,hz,rfl⟩
    obtain ⟨hz₁,hz₂⟩ := box hz
    exact (sol u y v hz₁).1.1.2.1 t hz₂
  obtain ⟨r,hr,hsu⟩ := ck.exists_cthickening_subset_open F.isOpen_domain sk
  refine ⟨_, r, ck.cthickening, hsu, hr, ?_, ?_⟩
  · intro t ht
    exact closedBall_subset_cthickening
      (mem_image_of_mem G (show (t,q₀) ∈ J ×ˢ B from ⟨ht,mem_closedBall_self (by positivity)⟩)) r
  · filter_upwards [closedBall_mem_nhds q₀ (half_pos hδ)] with q hq'
    refine ⟨(box (a := (s,q)) ⟨hj,hq'⟩).1,
      fun t ht => (box (a := (t,q)) ⟨ht,hq'⟩).2, fun t ht => ?_⟩
    exact closedBall_subset_cthickening
      (mem_image_of_mem G (show (t,q) ∈ J ×ˢ B from ⟨ht,hq'⟩)) r (mem_closedBall_self hr.le)

set_option maxHeartbeats 800000 in
theorem stateError : Specs.FourVolumes.EQ02.stateErrorType.{u,v} := by
  intro E _ _ _ P _ _ _ F D hc hd s ξ p hs a b hab hsj hj x Δ
  have cf : ContinuousOn (fun z : (ℝ × E) × P => F.eval z.1.1 z.1.2 z.2) F.domain := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply F.continuous_field.congr
    intro z
    exact (Canonical.parameter_eval_mem F _ _ _ z.property).symm
  have hl := C01_05.derivativeBound _ _ F.isOpen_domain cf D hc hd
  obtain ⟨K,r,hK,sub,hr,tube,near⟩ := commonGraph F hl s ξ p hs _ isCompact_Icc hsj hj
  have uc := hK.uniformContinuousOn_of_continuous (hc.mono sub)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hc.mono sub)
  obtain ⟨N,hN,lip⟩ := C01_05.compactBound _ _ F.isOpen_domain cf hl K sub hK
  let L := max M N
  have hL : 0 ≤ L := hN.trans (le_max_right _ _)
  refine ⟨K,r,L,hK,sub,hr,hL,fun z hz => (hM z hz).trans (le_max_left _ _),uc,tube,near,?_⟩
  have sol := (C02_07.openDomain F hl).2.2.2.2
  have pert : ∀ᶠ h in 𝓝 (0 : E), ((s,ξ+h),p) ∈ F.domain ∧
      Icc a b ⊆ lifespan F s (ξ+h) p ∧
      ∀ t ∈ Icc a b, ((t,F.solutionCurve s (ξ+h) p t),p) ∈ K := by
    have ht : Tendsto (fun h : E => ((s,ξ+h),p)) (𝓝 0) (𝓝 ((s,ξ),p)) := by
      simpa [ContinuousAt] using (show Continuous (fun h : E => ((s,ξ+h),p)) by fun_prop).continuousAt
        (x := 0)
    exact ht.eventually near
  have base := sol s ξ p hs
  have bx := base.1.1
  have mem (t) (ht : t ∈ Icc a b) : ((t,x t),p) ∈ K :=
    tube t ht (mem_closedBall_self hr.le)
  let C := Real.exp (L * (b-a))
  have cp : 0 < C := Real.exp_pos _
  have est : ∀ᶠ h in 𝓝 (0 : E), ∀ t ∈ Icc a b, ‖Δ h t‖ ≤ C * ‖h‖ := by
    filter_upwards [pert] with h hh
    let y := F.solutionCurve s (ξ+h) p
    have sy := sol s (ξ+h) p hh.1
    have by' := sy.1.1
    have cy : ClassicalSolution (DomainSlice F.domain p) (FieldSlice F.eval p) (Icc a b) y :=
      ⟨⟨ordConnected_Icc, a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩,
       fun t ht => by'.2.1 t (hh.2.1 ht), by'.2.2.1.mono hh.2.1,
       by'.2.2.2.1.mono hh.2.1,fun t ht => (by'.2.2.2.2 t (hh.2.1 ht)).mono hh.2.1⟩
    intro t ht
    have bound := (residualEstimate (L := L) (δ := 0) (y := x)
      (dy := fun u => F.eval u (x u) p) isCompact_Icc cy
      (fun u hu => bx.2.1 u (hj hu)) (bx.2.2.2.1.mono hj)
      (fun u hu => (bx.2.2.2.2 u (hj hu)).mono hj) hL le_rfl
      (fun u hu => (lip u _ _ p (hh.2.2 u hu) (mem u hu)).trans
        (mul_le_mul_of_nonneg_right (le_max_right M N) (norm_nonneg _)))
      (fun u _ => by simp [FieldSlice]) s hsj t ht).1
    have dt : |t-s| ≤ b-a := abs_sub_le_iff.mpr
      ⟨sub_le_sub ht.2 hsj.1, sub_le_sub hsj.2 ht.1⟩
    have ye : y s = ξ+h := sy.2.1.2
    have xe : x s = ξ := base.2.1.2
    rw [ye,xe,add_sub_cancel_left,zero_mul,add_zero] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left dt hL)) (norm_nonneg _))
  refine ⟨est, ?_⟩
  intro ε he
  obtain ⟨δ,hδ,modulus⟩ := Metric.uniformContinuousOn_iff.mp uc (ε/C) (div_pos he cp)
  let ρ := min r δ
  have hp : 0 < ρ := lt_min hr hδ
  filter_upwards [pert,est,ball_mem_nhds (0 : E) (div_pos hp cp)] with h hh eh small
  intro t ht
  let y := F.solutionCurve s (ξ+h) p
  have sy := (sol s (ξ+h) p hh.1).1.1
  have dy : HasDerivAt y (F.eval t (y t) p) t :=
    (sy.2.2.2.2 t (hh.2.1 ht)).hasDerivAt
      ((F.maximalInterval s (ξ+h) p).isOpen.mem_nhds (hh.2.1 ht))
  have dx : HasDerivAt x (F.eval t (x t) p) t :=
    (bx.2.2.2.2 t (hj ht)).hasDerivAt
      ((F.maximalInterval s ξ p).isOpen.mem_nhds (hj ht))
  have de : deriv (Δ h) t = F.eval t (y t) p - F.eval t (x t) p :=
    (dy.sub dx).deriv
  rw [de]
  have inside : y t ∈ ball (x t) ρ := by
    rw [mem_ball,dist_eq_norm]
    rw [mem_ball,dist_zero_right] at small
    exact (eh t ht).trans_lt ((mul_comm C ‖h‖) ▸ (lt_div_iff₀ cp).mp small : C * ‖h‖ < ρ)
  have close (z) (hz : z ∈ ball (x t) ρ) :
      ((t,z),p) ∈ K ∧ dist ((t,z),p) ((t,x t),p) < δ := by
    have d : dist ((t,z),p) ((t,x t),p) < ρ := by
      simpa [Prod.dist_eq, max_eq_right (dist_nonneg : 0 ≤ dist z (x t)),
        max_eq_left (dist_nonneg : 0 ≤ dist z (x t))] using (mem_ball.mp hz)
    exact ⟨tube t ht (mem_closedBall.mpr (d.le.trans (min_le_left _ _))),
      d.trans_le (min_le_right _ _)⟩
  have remainder := (convex_ball (x t) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun z => F.eval t z p) (f' := fun z => D ((t,z),p))
    (φ := D ((t,x t),p)) (C := ε/C)
    (fun z hz => (hd _ (sub (close z hz).1)).hasFDerivWithinAt)
    (fun z hz => by
      rw [← dist_eq_norm]
      exact (modulus _ (close z hz).1 _ (mem t ht) (close z hz).2).le)
    (mem_ball_self hp) inside
  refine remainder.trans ?_
  calc
    _ ≤ ε/C * (C * ‖h‖) := mul_le_mul_of_nonneg_left (eh t ht) (div_pos he cp).le
    _ = ε * ‖h‖ := by rw [← mul_assoc,div_mul_cancel₀ _ cp.ne']

end FourVolumes.EQ02
