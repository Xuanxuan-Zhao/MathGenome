import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.LaSalle
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C05_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Overlap
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Topology D13Unified
namespace FourVolumes.EQ02.LaSalle
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : AutonomousODE E} {K : Set E} {V : E → ℝ}

private theorem along {I : Set ℝ} {x : ℝ → E} {t : ℝ}
    (hx : ClassicalSolution F.toODE.domain F.toODE.eval I x)
    (ht : I ∈ 𝓝 t) (hv : ContDiffAt ℝ 1 V (x t)) :
    HasDerivAt (V ∘ x) (dotV F V (x t)) t := by
  have h := hx.2.1 t (mem_of_mem_nhds ht)
  have e : F.toODE.eval 0 (x t) = F.toODE.eval t (x t) := by
    rw [F.toODE.eval_of_mem (show (0,x t) ∈ F.toODE.domain from h),
      F.toODE.eval_of_mem h]
    rfl
  unfold dotV
  rw [e]
  exact (hv.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    ((hx.2.2.2.2 t (mem_of_mem_nhds ht)).hasDerivAt ht)

theorem principle : principleSpec.{u} := by
  intro E _ _ _ F hl K V h hk I x hm h₀
  obtain ⟨hx,hz,mx⟩ := hm
  obtain ⟨_,hs,hi,hv,hd⟩ := h
  have stay := hi I x hx hz h₀
  have sub := closure_minimal stay.image_subset hk.isClosed
  have hu := hl.twoSidedLocalUniqueness (f := F.toODE.eval) F.toODE.isOpen_domain F.toODE.continuousOn_eval
  obtain ⟨fw,ne,_,_,sq,complete,lim⟩ :=
    precompactOrbit F hu I x hx hz mx (hk.of_isClosed_subset isClosed_closure sub) (sub.trans hs)
  rw [inter_eq_self_of_subset_right fw] at sub stay
  have inside : orbitOmega x ⊆ K :=
    fun _ hp => sub (mem_iInter₂.mp hp 0 (mem_Ici.mpr le_rfl))
  have der (t : ℝ) (ht : t ∈ interior (Ici (0 : ℝ))) :
      HasDerivAt (V ∘ x) (dotV F V (x t)) t :=
    along hx (mem_of_superset (mem_interior_iff_mem_nhds.mp ht) fw)
      (hv _ (stay (interior_subset ht)))
  have cv : ContinuousOn V K := fun p hp => (hv p hp).continuousAt.continuousWithinAt
  have anti : AntitoneOn (V ∘ x) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (cv.comp (hx.2.2.1.mono fw) stay)
    · exact fun t ht => (der t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(der t ht).deriv]
      exact hd _ (stay (interior_subset ht))
  have order (p q : E) (hp : p ∈ orbitOmega x) (hq : q ∈ orbitOmega x) : V p ≤ V q := by
    obtain ⟨a,ha,ta,la⟩ := (sq p).mp hp
    obtain ⟨b,hb,_,lb⟩ := (sq q).mp hq
    apply ge_of_tendsto ((hv q (inside hq)).continuousAt.tendsto.comp lb)
    apply Eventually.of_forall
    intro n
    apply le_of_tendsto ((hv p (inside hp)).continuousAt.tendsto.comp la)
    filter_upwards [ta.eventually (eventually_ge_atTop (b n))] with m hmn
    exact anti (hb n) (ha m) hmn
  have incl : orbitOmega x ⊆ core F K V := by
    intro p hp
    obtain ⟨y,⟨hy,_,ey⟩,sy⟩ := complete p hp
    refine ⟨y,hy,⟨0,ey⟩,?_⟩
    have mem (t : ℝ) := sy (mem_range_self t)
    have eq : V ∘ y = fun _ => V p := funext fun t =>
      le_antisymm (order _ _ (mem t) hp) (order _ _ hp (mem t))
    intro t
    refine ⟨inside (mem t),?_⟩
    have dy := along hy (t := t) univ_mem (hv _ (inside (mem t)))
    rw [eq] at dy
    exact dy.unique (hasDerivAt_const t (V p))
  have approach : Tendsto (fun t => Metric.infDist (x t) (core F K V)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => Metric.infDist_nonneg) (fun _ => Metric.infDist_le_infDist_of_subset incl ne)
  refine ⟨fw,ne.mono incl,approach,?_⟩
  intro p ep
  rw [ep] at approach
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Metric.infDist_singleton] using approach)

theorem globalAttraction : globalSpec.{u} := by
  intro E _ _ _ F hl V p cover I x hm
  obtain ⟨K,h₀,h,hk,e⟩ := cover (x 0) (hm.1.2.1 0 hm.2.1)
  obtain ⟨fw,_,_,conv⟩ := principle F hl K V h hk I x hm h₀
  exact ⟨fw,conv p e⟩

private theorem drift_eval (t x : ℝ) : drift.toODE.eval t x = 1 :=
  drift.toODE.eval_of_mem (show (t,x) ∈ drift.toODE.domain from mem_univ _)

theorem closedExample : closedSpec := by
  let V := fun x : ℝ => Real.exp (-x)
  have neg (x : ℝ) : dotV drift V x < 0 := by
    have d : HasDerivAt V (Real.exp (-x) * (-1)) x := (hasDerivAt_id' x).neg.exp
    rw [dotV,drift_eval,fderiv_apply_one_eq_deriv,d.deriv,mul_neg_one]
    exact neg_lt_zero.mpr (Real.exp_pos _)
  refine ⟨?_,⟨univ_nonempty,Subset.rfl,?_,?_,fun x _ => (neg x).le⟩,isClosed_univ,
    ⟨?_,mem_univ _,fun _ _ _ _ => subset_univ _⟩,?_,?_⟩
  · intro z _
    refine ⟨mem_univ _,univ,univ_mem,univ,univ_mem,univ,univ_mem,Subset.rfl,
      fun _ _ => mem_univ _,0,le_rfl,?_⟩
    intro t _ x _ y _ p _
    dsimp only
    rw [drift_eval,drift_eval,sub_self,norm_zero,zero_mul]
  · exact fun _ _ _ _ _ _ _ => mem_univ _
  · intro x _
    exact (contDiff_id.neg.exp : ContDiff ℝ 1 V).contDiffAt
  · refine ⟨⟨ordConnected_univ,⟨0,mem_univ _,1,mem_univ _,zero_ne_one⟩⟩,fun _ _ => mem_univ _,
      continuousOn_id,?_,?_⟩
    · simp only [drift_eval]
      exact continuousOn_const
    · intro t _
      rw [drift_eval]
      exact (hasDerivAt_id t).hasDerivWithinAt
  · apply eq_empty_of_forall_notMem
    intro p hp
    have h := mem_iInter₂.mp hp (max 0 (p+1)) (mem_Ici.mpr (le_max_left _ _))
    rw [image_id,isClosed_Ici.closure_eq] at h
    exact (lt_add_one p).not_ge ((le_max_right _ _).trans (mem_Ici.mp h))
  · apply eq_empty_of_forall_notMem
    rintro p ⟨y,_,_,hy⟩
    exact (neg (y 0)).ne (hy 0).2

end FourVolumes.EQ02.LaSalle
