import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.OmegaTopology
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.TopologicalFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_10
import Batteries.Tactic.OpenPrivate

open Set Filter Topology D13Unified
namespace FourVolumes.EQ02
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : AutonomousODE E} {I : Set ℝ} {x : ℝ → E} {K : Set E}

open private TopologicalFlow.depend from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.TopologicalFlow

private theorem trappedRight
    (h : MaximalClassicalSolution F.toODE.domain F.toODE.eval I x) (hz : 0 ∈ I)
    (hk : IsCompact K) (hs : K ⊆ F.domain) (hm : MapsTo x (I ∩ Ici 0) K) :
    Ici 0 ⊆ I := by
  intro t ht
  by_contra hn
  have hb : IsLUB I (sSup I) := isLUB_csSup ⟨0,hz⟩ ⟨t, fun a ha =>
    le_of_not_gt fun hta => hn (h.1.1.1.out hz ha ⟨ht,hta.le⟩)⟩
  have ho := h.isOpen F.toODE.isOpen_domain F.toODE.continuousOn_eval
  obtain ⟨a,ha,ha'⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ I from
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)).and self_mem_nhdsWithin).exists
  have pos : 0 < sSup I := lt_of_lt_of_le ha' (hb.1 ha)
  have he := Escape.escapeRight (f := F.toODE.eval) F.toODE.isOpen_domain F.toODE.continuousOn_eval
    h.1 hb (Escape.maximalNoRight h hb) (Icc 0 (sSup I) ×ˢ K)
    (isCompact_Icc.prod hk) (fun _ hp => hs hp.2)
  obtain ⟨r,hr,hr'⟩ := (he.and (show ∀ᶠ r in 𝓝[<] (sSup I), r ∈ Ioo 0 (sSup I)
    from Ioo_mem_nhdsLT pos)).exists
  obtain ⟨s,hs',hrs⟩ := hb.exists_between hr'.2
  exact hr ⟨⟨hr'.1.le,hr'.2.le⟩,hm ⟨h.1.1.1.out hz hs' ⟨hr'.1.le,hrs.1.le⟩,hr'.1.le⟩⟩

private theorem trappedLeft
    (h : MaximalClassicalSolution F.toODE.domain F.toODE.eval I x) (hz : 0 ∈ I)
    (hk : IsCompact K) (hs : K ⊆ F.domain) (hm : MapsTo x I K) :
    Iic 0 ⊆ I := by
  intro t ht
  by_contra hn
  have hb : IsGLB I (sInf I) := isGLB_csInf ⟨0,hz⟩ ⟨t, fun a ha =>
    le_of_not_gt fun hat => hn (h.1.1.1.out ha hz ⟨hat.le,ht⟩)⟩
  have ho := h.isOpen F.toODE.isOpen_domain F.toODE.continuousOn_eval
  obtain ⟨a,ha,ha'⟩ := ((show ∀ᶠ a in 𝓝[<] (0:ℝ), a ∈ I from
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)).and self_mem_nhdsWithin).exists
  have neg : sInf I < 0 := lt_of_le_of_lt (hb.1 ha) ha'
  have he := Escape.escapeLeft (f := F.toODE.eval) F.toODE.isOpen_domain F.toODE.continuousOn_eval
    h.1 hb (Escape.maximalNoLeft h hb) (Icc (sInf I) 0 ×ˢ K)
    (isCompact_Icc.prod hk) (fun _ hp => hs hp.2)
  obtain ⟨r,hr,hr'⟩ := (he.and (show ∀ᶠ r in 𝓝[>] (sInf I), r ∈ Ioo (sInf I) 0
    from Ioo_mem_nhdsGT neg)).exists
  obtain ⟨s,hs',hrs⟩ := hb.exists_between hr'.1
  exact hr ⟨⟨hr'.1.le,hr'.2.le⟩,hm (h.1.1.1.out hs' hz ⟨hrs.2.le,hr'.2.le⟩)⟩

theorem precompactOrbit : precompactOrbitSpec.{u} := by
  intro E _ _ _ F hu I x hx hz hmax hk hs
  have h₀ : x 0 ∈ F.domain := hx.2.1 0 hz
  have c := Canonical.canonical F.toODE 0 (x 0) hu h₀
  have ex := c.2.2.2.2.2.1 I x ⟨hx,hz,rfl⟩
  have sub := hmax _ _ c.1.1 ex
  have fw : Ici 0 ⊆ autonomousInterval F (x 0) := by
    apply trappedRight (F := F) c.1 c.2.1.1 hk hs
    intro t ht
    rw [ex.2 (sub ht)]
    exact subset_closure (mem_image_of_mem x ⟨sub ht,ht.2⟩)
  have all : Ici 0 ⊆ I := fun _ ht => sub ⟨fw ht,ht⟩
  rw [inter_eq_self_of_subset_right all] at hk hs
  obtain ⟨ne,co,cn,sq,di⟩ := omegaTopology x (hx.2.2.1.mono all) hk
  refine ⟨all,ne,co,cn,sq,?_,di⟩
  have inside : orbitOmega x ⊆ F.domain :=
    fun _ h => hs (mem_iInter₂.mp h 0 (mem_Ici.mpr le_rfl))
  have ev (s : ℝ) (h : 0 ≤ s) : autonomousTimeMap F s (x 0) = x s :=
    (Canonical.ode_eval F.toODE 0 (x 0) s ⟨h₀,fw h⟩).trans (ex.2 (all h))
  intro p hp
  obtain ⟨t,ht,htop,lim⟩ := (sq p).mp hp
  obtain ⟨maxp,basep,evalp⟩ := Canonical.autonomous_canonical F p hu (inside hp)
  have stays : MapsTo (F.toODE.solutionCurve 0 p) (autonomousInterval F p) (orbitOmega x) := by
    intro r hr
    have top : Tendsto (fun n => t n + r) atTop atTop :=
      tendsto_atTop_add_const_right atTop r htop
    have surv := (evalp r).1.mpr hr
    have dep := (TopologicalFlow.depend F.toODE hu (s := 0) (t := r) (x := p)
      surv (x ∘ t) lim).2
    rw [← (evalp r).2 surv]
    apply mem_orbitOmega_iff.mpr
    suffices h : Tendsto (x ∘ fun n => t n + r) atTop (𝓝 (autonomousTimeMap F r p)) from
      h.mapClusterPt.of_comp top
    apply dep.congr'
    filter_upwards [top.eventually (eventually_ge_atTop 0)] with n hn
    change autonomousTimeMap F r (x (t n)) = x (t n + r)
    rw [← ev (t n) (ht n)]
    exact ((TopologicalFlow.shift F hu _ h₀ _ (fw (ht n))).2.2 r (fw hn)).trans
      (ev _ hn)
  have right := trappedRight (F := F) maxp basep.1 co inside
    (fun _ h => stays h.1)
  have left := trappedLeft (F := F) maxp basep.1 co inside stays
  have whole : autonomousInterval F p = univ := eq_univ_of_forall fun r =>
    (le_total 0 r).elim (fun h => right h) (fun h => left h)
  refine ⟨F.toODE.solutionCurve 0 p, ?_, ?_⟩
  · rw [← whole]
    exact ⟨maxp.1,basep⟩
  · rintro _ ⟨r,rfl⟩
    exact stays (whole.symm ▸ mem_univ r)

end FourVolumes.EQ02
