import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C02_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.FredholmPole

namespace FourVolumeAnalysis.AN09.C02_07
open Filter
open scoped Topology

private theorem meromorphicAt_pole {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : ℂ → X →L[ℂ] X} {a : ℂ} (h : FredholmPole.Pole F a) :
    MeromorphicAt (fun z => Ring.inverse (F z)) a := by
  obtain ⟨_, _, m, c, H, hH, _, he⟩ := h
  let P : ℕ → ℂ → X →L[ℂ] X := fun k z => ((z - a) ^ (k+1))⁻¹ • c k
  have hp (k : ℕ) : MeromorphicAt (P k) a := by
    have ha : AnalyticAt ℂ (fun z => (z - a) ^ (k+1)) a :=
      (analyticAt_id.sub analyticAt_const).pow _
    exact ha.meromorphicAt.inv.smul (MeromorphicAt.const (c k) a)
  have hs : MeromorphicAt (∑ k ∈ Finset.range m, P k) a :=
    MeromorphicAt.sum fun k _ => hp k
  apply (hH.meromorphicAt.add hs).congr
  filter_upwards [he] with z hz
  rw [Pi.add_apply, Finset.sum_apply]
  exact hz.symm

theorem alternative : Spec.alternative := by
  intro X _ _ _ Ω ho hconn K hk hc F G U
  by_cases hall : ∀ z ∈ Ω, ¬ IsUnit (F z)
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨b,hb,hbu⟩ := hall
  have hf : AnalyticOnNhd ℂ F Ω :=
    ((differentiableOn_const _).sub hk).analyticOnNhd ho
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨ha,ha'⟩
    exact inter_mem (ho.mem_nhds ha)
      ((hf a ha).continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds ha'))
  have hg : AnalyticOnNhd ℂ G U := fun a ha =>
    (analyticAt_inverse (𝕜 := ℂ) ha.2.unit).comp (f := F) (hf a ha.1)
  have pole (a : ℂ) (ha : a ∈ Ω) (hs : ¬ IsUnit (F a)) (hcl : a ∈ closure U) :
      FredholmPole.Pole F a := by
    obtain ⟨hn,_,M,hm,q,_,_,_,r,hr,_,red⟩ :=
      FredholmSchur.localReduction Ω ho K hk hc a ha
    have : CompleteSpace M := hm.isClosed.completeSpace_coe
    exact FredholmPole.pole Metric.isOpen_ball (Metric.mem_ball_self hr) red (hf a ha)
      hs ((mem_closure_iff_frequently.mp hcl).mono fun _ hz => hz.2)
  -- The closure of U is relatively open because each of its singular
  -- points has a punctured neighborhood of units.
  have hd : closure U ∩ Ω ⊆ interior (closure U) := by
    rintro a ⟨hcl,ha⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases h : IsUnit (F a)
    · exact mem_of_superset (hu.mem_nhds (show a ∈ U from ⟨ha,h⟩)) subset_closure
    filter_upwards [ho.mem_nhds ha, eventually_nhdsWithin_iff.mp (pole a ha h hcl).1]
      with z hz hzu
    by_cases he : z = a
    · exact he.symm ▸ hcl
    exact subset_closure (show z ∈ U from ⟨hz,(hzu he).1⟩)
  have dense : Ω ⊆ closure U := by
    refine Set.Subset.trans (hconn.subset_of_closure_inter_subset isOpen_interior
      ⟨b,hb,hd ⟨subset_closure (show b ∈ U from ⟨hb,hbu⟩),hb⟩⟩ ?_) interior_subset
    exact fun a ha => hd ⟨closure_minimal interior_subset isClosed_closure ha.1, ha.2⟩
  refine ⟨hu,hg,?_,fun a ha hs => pole a ha hs (dense ha)⟩
  intro a ha
  by_cases h : IsUnit (F a)
  · exact (hg a ⟨ha,h⟩).meromorphicAt
  exact meromorphicAt_pole (pole a ha h (dense ha))

end FourVolumeAnalysis.AN09.C02_07
