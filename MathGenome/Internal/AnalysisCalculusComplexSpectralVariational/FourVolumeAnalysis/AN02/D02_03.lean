import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D02_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_01
import MathGenome.Internal.MultivariableAnalysis.D04.C08.MovingEndpoints

open Set D04 D04.MovingEndpoints Filter Topology
namespace FourVolumeAnalysis.AN02

private theorem oriented_coordinates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {k : ℕ} (L : F →L[ℝ] E k) {g : ℝ → F} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) :
    orientedIntegral (fun t => L (g t)) a b = L (∫ t in a..b, g t) :=
  (orientedIntegral_eq_intervalIntegral (L.continuous.comp_continuousOn hg)).2.trans
    (L.intervalIntegral_comp_comm hg.intervalIntegrable)

set_option maxHeartbeats 800000 in
theorem leibnizMovingEndpoints : Specs.FourVolumeAnalysis.AN02.leibnizMovingEndpoints := by
  intro m F _ _ _ I P hI hc hP f A hf hA hd a b ha hb haI hbI
  let := FiniteDimensional.complete ℝ F
  let k := Module.finrank ℝ F
  let e : F ≃L[ℝ] E k := ContinuousLinearEquiv.ofFinrankEq (by simp [E, k])
  let L := e.toContinuousLinearMap
  let R := e.symm.toContinuousLinearMap
  let g := fun t p => L (f t p)
  let B := fun t p => L.comp (A t p)
  have hg : ContinuousOn (fun z : ℝ × E m => g z.1 z.2) (I ×ˢ P) :=
    L.continuous.comp_continuousOn hf
  have hB : ContinuousOn (fun z : ℝ × E m => B z.1 z.2) (I ×ˢ P) :=
    continuousOn_const.clm_comp hA
  have dg : ∀ t ∈ I, ∀ p ∈ P, HasFDerivAt (g t) (B t p) p :=
    fun t ht p hp => L.hasFDerivAt.comp p (hd t ht p hp)
  obtain ⟨_, hG, dG⟩ := moving_endpoints hI hc hP g B hg hB dg a b
    ((finite_iff_crOn 1 P a hP).mp ha) ((finite_iff_crOn 1 P b hP).mp hb) haI hbI
  let G := fun p => orientedIntegral (fun t => g t p) (a p) (b p)
  let Φ := fun p => ∫ t in a p..b p, f t p
  have cG : ContDiffOn ℝ 1 G P := (finite_iff_crOn 1 P G hP).mpr hG
  have eq (p : E m) (hp : p ∈ P) : Φ p = (R ∘ G) p := by
    have hs : ContinuousOn (fun t => f t p) (uIcc (a p) (b p)) :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨hc.uIcc_subset (haI hp) (hbI hp) ht, hp⟩)
    change Φ p = R (orientedIntegral (fun t => L (f t p)) (a p) (b p))
    rw [oriented_coordinates L hs]
    exact (e.symm_apply_apply _).symm
  refine ⟨(R.contDiff.contDiffOn.comp cG (mapsTo_univ _ _)).congr eq, ?_⟩
  intro p hp h
  have he : Φ =ᶠ[𝓝 p] R ∘ G := by
    filter_upwards [hP.mem_nhds hp] with q hq using eq q hq
  have diff : DifferentiableAt ℝ G p := (dG p hp).1
  have der := (R.hasFDerivAt.comp p diff.hasFDerivAt).congr_of_eventuallyEq he
  have hs : ContinuousOn (fun t => A t p) (uIcc (a p) (b p)) :=
    hA.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨hc.uIcc_subset (haI hp) (hbI hp) ht, hp⟩)
  have hv : ContinuousOn (fun t => A t p h) (uIcc (a p) (b p)) :=
    hs.clm_apply continuousOn_const
  have formula : fderiv ℝ G p h =
      orientedIntegral (fun t => L (A t p h)) (a p) (b p) +
        (fderiv ℝ b p h) • L (f (b p) p) - (fderiv ℝ a p h) • L (f (a p) p) :=
    (dG p hp).2 h
  change fderiv ℝ Φ p h = _
  rw [der.fderiv, ContinuousLinearMap.comp_apply, formula, oriented_coordinates L hv,
    map_sub, map_add, map_smul, map_smul]
  simp only [R, L, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

end FourVolumeAnalysis.AN02
