import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.FatouComponents
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Uniform
import Batteries.Tactic.OpenPrivate

open Set Filter Function
open scoped Topology

namespace YeChenII

open FatouComponentsSpec
open GermSpec (Holomorphic)
open LimitSpec (TendstoLocallyUniformlyOn)
open private normalOn_fatouSet pointwise_at iterate_holomorphic iterate_continuous
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private sphere_disk_open sphere_dist_self sphere_dist_symm distToCycle_nonneg distToCycle_le
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private holomorphic_restrict identity_of_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

theorem fatouComponent_proper : fatouComponent_proper_type := by
  intro d f x hx
  have hpre := fatouSet_preimage f
  have hx' : f.val x ∈ DynSpec.fatouSet f := by
    change x ∈ f.val ⁻¹' DynSpec.fatouSet f
    rwa [hpre]
  have hn : ∃ a b, f.val a ≠ f.val b := by
    by_contra! h
    exact rat_nonconstant f ⟨f.val x, funext fun y => h y x⟩
  have h := Proper.iterate_components (f := f.val) (V := DynSpec.fatouSet f) (x := x)
    (j := 1) (k := 1) (rat_holomorphic f) hn (fatouSet_open f) le_rfl
    (by simpa only [iterate_one] using hx')
  simpa only [Nat.sub_self, iterate_zero, preimage_id, iterate_one, hpre, DynSpec.fatouComponent] using h

private theorem fatouComponent_open {d : ℕ} (f : Rat d) (x : S) :
    IsOpen (fatouComponent f x) := by
  let : LocallyConnectedSpace S := D12Complex.Ch15.sphere_locallyConnected
  exact (fatouSet_open f).connectedComponentIn

theorem fatouComponent_diskCover : fatouComponent_diskCover_type := by
  intro d f hd x hx y hy
  have hj := juliaSet_infinite f hd
  obtain ⟨a, ha⟩ := hj.nonempty
  obtain ⟨b, hb, hba⟩ := hj.exists_notMem_finite (finite_singleton a)
  obtain ⟨c, hc, hcab⟩ := hj.exists_notMem_finite ((finite_singleton b).insert a)
  have hout (z : S) (hz : z ∈ juliaSet f) : z ∉ fatouComponent f x :=
    fun h => hz (connectedComponentIn_subset _ _ h)
  refine exists_pointed_disk_cover _ (fatouComponent_open f x)
    (isConnected_connectedComponentIn_iff.mpr hx) ?_ y hy
  exact ⟨a, hout a ha, b, hout b hb, c, hout c hc,
    fun e => hba (by simp [e]), fun e => hcab (by simp [e]), fun e => hcab (by simp [e])⟩

private theorem return_convergence {d : ℕ} (f : Rat d) {a : S} {p : ℕ}
    (hfix : ratIterate f p a = a) (hatt : ‖returnMultiplier f a p‖ < 1)
    (ha : a ∈ fatouSet f) :
    TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => fatouComponent f a)
      (fun n => ratIterate f (p * n)) (fatouComponent f a) (fun _ => a) := by
  let U := fatouComponent f a
  have hU : IsOpen U := fatouComponent_open f a
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hnorm := NormalOn.mono (normalOn_fatouSet f) hU (connectedComponentIn_subset _ _)
  obtain ⟨R, hR, hsmall⟩ := attracting_return_disk f a p hfix hatt
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hlocal := (hsmall r ⟨hr, hrR⟩).2
  let V := U ∩ sphericalDisk a r
  have haV : a ∈ V := ⟨haU, by simpa [sphericalDisk, DiskSpec.sphericalDisk, sphere_dist_self] using hr⟩
  have hV : IsOpen V := hU.inter (sphere_disk_open a r)
  have hVlim : TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => V)
      (fun n => ratIterate f (p * n)) V (fun _ => a) := by
    refine ⟨fun K _ hK => Eventually.of_forall fun _ => hK, ?_⟩
    intro K _ hK ε hε
    exact (hlocal ε hε).mono fun n hn y hy => hn y (le_of_lt (by
      change sphericalDist y a < r
      rw [sphere_dist_symm y a]
      exact (hK hy).2))
  refine ⟨fun K _ hK => Eventually.of_forall fun _ => hK, ?_⟩
  intro K hK hKU ε hε
  by_contra h
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  let F : ℕ → S → S := fun n => ratIterate f (p * σ n)
  obtain ⟨τ, g, hτ, _, hg⟩ := hnorm.2 F (fun n => ⟨p * σ n, rfl⟩)
  have hghol : Holomorphic (M := .sphere) (N := .sphere) U g :=
    holomorphicLimit ⟨hU, Eventually.of_forall fun n =>
      holomorphic_restrict (iterate_holomorphic f (p * σ (τ n))) hU (subset_univ U), hg⟩
  have heV : EqOn g (fun _ => a) V := by
    intro y hy
    exact tendsto_nhds_unique (pointwise_at hg hy.1)
      ((pointwise_at hVlim hy).comp (hσ.tendsto_atTop.comp hτ.tendsto_atTop))
  have heU : EqOn g (fun _ => a) U :=
    identity_of_germ hghol (Germs.holomorphic_const (M := .sphere) (N := .sphere) U a hU)
      isPreconnected_connectedComponentIn Subset.rfl haU
      (mem_of_superset (hV.mem_nhds haV) fun _ hy => heV hy)
  obtain ⟨n, hn⟩ := (hg.2 K hK hKU ε hε).exists
  apply hbad (τ n)
  intro y hy
  have hgood := hn y hy
  rw [heU (hKU hy)] at hgood
  exact hgood

theorem fatouComponent_attracting : fatouComponent_attracting_type := by
  intro d f a p hp hatt
  let C := cycleOf f a ⟨p, hp⟩
  have haC : a ∈ C.val := ⟨0, rfl⟩
  have hC : IsAttractingCycle C := by
    change ‖CyclesSpec.cycleMultiplier C‖ < 1
    rw [← multiplier_cycle C haC hp]
    exact hatt
  obtain ⟨hCb, _, hbf, _⟩ := attracting_basin C hC
  have ha : a ∈ fatouSet f := hbf (hCb haC)
  have hreturn := return_convergence f hp.2.1 hatt ha
  let U := fatouComponent f a
  have hphase (j : ℕ) : TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U)
      (fun n => ratIterate f (p * n + j)) U (fun _ => ratIterate f j a) := by
    let := sphericalSpace
    have hUC := CompactSpace.uniformContinuous_of_continuous (iterate_continuous f j)
    refine ⟨hreturn.1, ?_⟩
    intro K hK hKU ε hε
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.mp hUC ε hε
    filter_upwards [hreturn.2 K hK hKU δ hδ] with n hn y hy
    have hdist : dist (ratIterate f (p * n) y) a < δ := by
      rw [sphericalSpace_dist]
      exact hn y hy
    have h := hδu hdist
    rw [sphericalSpace_dist] at h
    change sphericalDist (f.val^[p * n + j] y) (f.val^[j] a) < ε
    rw [Nat.add_comm (p * n) j, iterate_add_apply]
    exact h
  refine ⟨ha, fun j _ => hphase j, ?_⟩
  intro y hy
  change Tendsto (fun n => sphericalDistToSet (ratIterate f n y) C.val) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply Eventually.atTop_of_arithmetic hp.1.ne'
  intro j _
  have hj : ratIterate f j a ∈ C.val := ⟨j, rfl⟩
  filter_upwards [(hphase j).2 {y} isCompact_singleton (singleton_subset_iff.mpr hy) ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (distToCycle_nonneg C _)]
  exact (distToCycle_le (C := C) _ hj).trans_lt (hn y (mem_singleton y))

end YeChenII
