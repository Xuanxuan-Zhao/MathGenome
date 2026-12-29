import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_IMPLICIT
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Filter Set
open scoped Topology
namespace FourVolumes.AN05

theorem HolomorphicMapOn.smoothOne {n m : ℕ} {U : Set (Cn n)} {f : Cn n → Cn m}
    {a : Cn n} (h : HolomorphicMapOn f U) (ha : a ∈ U) : ContDiffAt ℂ 1 f a := by
  apply contDiffAt_pi.mpr
  intro i
  let g := fun x => f x i
  obtain ⟨r, _, c, hc⟩ := h.2 i a ha
  have hs := Power.base hc
  have hn : polydisc a r ∈ 𝓝 a := by
    unfold polydisc
    simp only [ofPred_forall]
    exact Filter.iInter_mem.mpr fun j =>
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using r.property j)
  let D := fun x => ∑ j, coordinateDeriv j g x •
    (ContinuousLinearMap.proj j : Cn n →L[ℂ] ℂ)
  refine contDiffAt_one_iff.mpr ⟨D, _, hn, ?_, ?_⟩
  · exact continuousOn_finsetSum _ fun j _ =>
      (powerDifferentiable (hs.step j).holo).continuousOn.smul continuousOn_const
  intro x hx
  have hd := (hs.df hx).1
  have eq : D x = ∑' t, fderiv ℂ (fun z => c t * multiPow (z - a) t) x := by
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro j
    simp [D, Pi.single_apply, g, Power.coord hd]
  rw [eq]
  exact hd

private theorem inverseGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : E → E} {a : E} (hc : ContDiffAt ℂ 1 f a)
    (hb : Function.Bijective (fderiv ℂ f a)) :
    ∃ g : E → E, (∀ᶠ x in 𝓝 a, g (f x) = x) ∧
      (∀ᶠ y in 𝓝 (f a), f (g y) = y) ∧ ContDiffAt ℂ 1 g (f a) := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ f a)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasFDerivAt f (L : E →L[ℂ] E) a :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hc.hasStrictFDerivAt' hd one_ne_zero
  exact ⟨_, hs.eventually_left_inverse, hs.eventually_right_inverse,
    hc.to_localInverse hd one_ne_zero⟩

theorem holomorphicInverse : Expected.holomorphicInverse := by
  intro n U f a hf ha hb
  obtain ⟨g, hl, hr, hg⟩ := inverseGerm (hf.smoothOne ha) hb
  obtain ⟨X, hx, ox, ax⟩ := mem_nhds_iff.mp (inter_mem (hf.1.mem_nhds ha) hl)
  have hxU : X ⊆ U := fun _ h => (hx h).1
  have hgX : g ⁻¹' X ∈ 𝓝 (f a) :=
    hg.continuousAt.preimage_mem_nhds (ox.mem_nhds (hl.self_of_nhds.symm ▸ ax))
  obtain ⟨W, hw, ow, aw⟩ := mem_nhds_iff.mp
    (inter_mem hgX (inter_mem hr (hg.eventually (by simp))))
  have df := ((holomorphicMapIff hf.1).mp hf).mono hxU
  have ov := df.continuousOn.isOpen_inter_preimage ox ow
  refine ⟨X ∩ f ⁻¹' W, W, g, ⟨ax, aw⟩, inter_subset_left.trans hxU, aw,
    (holomorphicMapIff ov).mpr (df.mono inter_subset_left),
    (holomorphicMapIff ow).mpr ?_, fun _ h => h.2, ?_, fun _ h => (hx h.1).2,
    fun _ h => (hw h).2.1⟩
  · exact fun y h => ((show ContDiffAt ℂ 1 g y from (hw h).2.2).differentiableAt one_ne_zero).differentiableWithinAt
  · intro y hy
    refine ⟨(hw hy).1, ?_⟩
    change f (g y) ∈ W
    rw [show f (g y) = y from (hw hy).2.1]
    exact hy

theorem productCoordinatesExist (m k : ℕ) :
    Nonempty ((Cn m × Cn k) ≃L[ℂ] Cn (m+k)) := by
  apply FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
  simp [Cn, Module.finrank_prod]

theorem holomorphicImplicit : Expected.holomorphicImplicit := by
  intro m k e U F a b hf hab hz hj
  have hc : ContDiffAt ℂ 1 F (a,b) := by
    simpa [Function.comp_def] using (hf.smoothOne hab).comp (a,b) e.contDiff.contDiffAt
  let H := fun p : Cn m × Cn k => (p.1, F p)
  have hH : ContDiffAt ℂ 1 H (a,b) := contDiffAt_fst.prodMk hc
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt
  have hw : HasFDerivAt (fun w => F (a,w))
      ((fderiv ℂ F (a,b)).comp (ContinuousLinearMap.inr ℂ _ _)) b :=
    hd.comp b (hasFDerivAt_prodMk_right a b)
  rw [hw.fderiv] at hj
  have hi : Function.Injective (fderiv ℂ H (a,b)) := by
    rw [show fderiv ℂ H (a,b) = _ from (hasFDerivAt_fst.prodMk hd).fderiv]
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    have hx : x = u := congrArg Prod.fst h
    subst u
    have hy : fderiv ℂ F (a,b) (x,y) = fderiv ℂ F (a,b) (x,v) := congrArg Prod.snd h
    have he : y - v = 0 := by
      apply hj.1
      rw [map_zero]
      change fderiv ℂ F (a,b) (0,y-v) = 0
      rw [show ((0,y-v) : Cn m × Cn k) = (x,y) - (x,v) by simp [Prod.mk_sub_mk],
        map_sub, hy, sub_self]
    rw [sub_eq_zero.mp he]
  have hs := (LinearMap.injective_iff_surjective
    (f := (fderiv ℂ H (a,b)).toLinearMap)).mp hi
  obtain ⟨G, hl, hr, hG⟩ := inverseGerm hH ⟨hi, hs⟩
  have haG := hl.self_of_nhds
  rw [show H (a,b) = (a,0) by simp [H, hz]] at haG hr hG
  let g := fun z : Cn m => (G (z,0)).2
  have ga : g a = b := congrArg Prod.snd haG
  have cg : ContDiffAt ℂ 1 g a :=
    (hG.comp a (contDiffAt_id.prodMk contDiffAt_const)).snd
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp
    (inter_mem (e.continuous.continuousAt.preimage_mem_nhds (hf.1.mem_nhds hab)) hl)
  obtain ⟨W, sub, ow, bw⟩ := mem_nhds_iff.mp hB
  have gw : g ⁻¹' W ∈ 𝓝 a :=
    cg.continuousAt.preimage_mem_nhds (ow.mem_nhds (ga.symm ▸ bw))
  have hR : ∀ᶠ z in 𝓝 a, H (G (z,0)) = (z,0) :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually hr
  obtain ⟨V, hv, ov, av⟩ := mem_nhds_iff.mp
    (inter_mem hA (inter_mem gw (inter_mem hR (cg.eventually (by simp)))))
  refine ⟨V, W, g, av, bw, ow, fun p hp => (hAB (show p ∈ A ×ˢ B from
    ⟨(hv hp.1).1, sub hp.2⟩)).1, (holomorphicMapIff ov).mpr ?_, ga,
    fun _ h => (hv h).2.1, ?_⟩
  · exact fun z h => ((show ContDiffAt ℂ 1 g z from
      (hv h).2.2.2).differentiableAt one_ne_zero).differentiableWithinAt
  intro z h w hw'
  constructor
  · intro hzero
    have eq : G (H (z,w)) = (z,w) :=
      (hAB (show (z,w) ∈ A ×ˢ B from ⟨(hv h).1, sub hw'⟩)).2
    rw [show H (z,w) = (z,0) by simp [H, hzero]] at eq
    exact (congrArg Prod.snd eq).symm
  · rintro rfl
    have eq : H (G (z,0)) = (z,0) := (hv h).2.2.1
    have fst : (G (z,0)).1 = z := congrArg Prod.fst eq
    have snd : F (G (z,0)) = 0 := congrArg Prod.snd eq
    rwa [show (z, g z) = G (z,0) from Prod.ext fst.symm rfl]
end FourVolumes.AN05
