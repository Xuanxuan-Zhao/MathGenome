import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrWitness
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrDefWitness
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShrinkInverse
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRotations
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Mark
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open GermSpec LimitSpec
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private physical_holo physical_inj physical_mapsTo from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShrinkInverse
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist

private theorem pull_eqOn_of_eqOn {D : Set ℂ} {F P : ℂ → S} (hD : IsOpen D)
    (h : EqOn F P D) (μ : S → ℂ) :
    EqOn (CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) F μ)
      (CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) P μ) D := by
  intro z hz
  have he : F =ᶠ[𝓝 z] P :=
    (show ∀ᶠ w in 𝓝 z, w ∈ D from hD.mem_nhds hz).mono (fun w hw => h hw)
  have hder := (he.fun_comp DiskSpec.finiteChart).deriv_eq
  rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1]
  classical
  simp only [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
    h hz, hder]

private theorem witness_pullback {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {L : ℕ}
    {μ : SphereCoefficient univ} (hμ : NormalizedJuliaField hd f μ)
    {U : Set S} {I : S → S} (hI : SphereUnivalentOn U I)
    (hInv : EqOn (ratIterate f L ∘ I) id U)
    {D : Set ℂ} {P T : ℂ → S} {J : ℂ → ℂ}
    (hP : Holomorphic (M := .plane) (N := .sphere) D P) (hiP : InjOn P D)
    (hmap : MapsTo P D U)
    (hT : Holomorphic (M := .plane) (N := .sphere) univ T)
    (hJ : Holomorphic (M := .plane) (N := .plane) D J)
    (heq : EqOn (T ∘ J) (I ∘ P) D) :
    planeSphereBeltramiPull P μ =ᵐ[planeArea.restrict D]
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) J (planeSphereBeltramiPull T μ) := by
  have hF := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hP hI.1 hmap
  have hiF := hI.2.comp hiP hmap
  have hnF := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hP.1 hiF
  have hiJ : InjOn J D := by
    intro z hz w hw h
    apply hiF hz hw
    exact (heq hz).symm.trans ((congrArg T h).trans (heq hw))
  have hnJ := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hJ.1 hiJ
  have hf := iterate_holomorphic f L
  have hinv : EqOn (ratIterate f L ∘ (I ∘ P)) P D := fun _ hz => hInv (hmap hz)
  have hInvAE : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere)
      (ratIterate f L ∘ (I ∘ P)) μ =ᵐ[planeArea.restrict D]
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) P μ :=
    (ae_restrict_mem hP.1.measurableSet).mono (fun _ hz => pull_eqOn_of_eqOn hP.1 hinv μ hz)
  have hChartAE : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere)
      (T ∘ J) μ =ᵐ[planeArea.restrict D]
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (I ∘ P) μ :=
    (ae_restrict_mem hP.1.measurableSet).mono (fun _ hz => pull_eqOn_of_eqOn hP.1 heq μ hz)
  have hInvariant : CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) (ratIterate f L) μ
      =ᵐ[sphericalArea.restrict univ] (μ : S → ℂ) := by
    rw [coefficientPull_coordinates.2.2]
    exact juliaField_iterate hd f μ hμ.1 L
  have h1 := coefficientPull_comp (μ : S → ℂ) hF hnF hf (mapsTo_univ _ _)
  have h2 := coefficientPull_ae hF hnF isOpen_univ (mapsTo_univ _ _) hInvariant
  have h3 := coefficientPull_comp (μ : S → ℂ) hJ hnJ hT (mapsTo_univ _ _)
  have h := hInvAE.symm.trans (h1.trans (h2.trans (hChartAE.symm.trans h3)))
  rwa [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1] at h

private theorem local_coefficient_congr {ι : Type*} {l : Filter ι} {D : Set ℂ}
    {domains src : ι → Set ℂ} {v w : ι → ℂ → ℂ} {ν η : ℂ → ℂ}
    (h : CoefficientTendstoLocallyL1 l domains v D ν)
    (hsrc : EventuallyContainsCompacts l src D)
    (hw : ∀ᶠ i in l, v i =ᵐ[planeArea.restrict D] w i)
    (hη : ν =ᵐ[planeArea.restrict D] η) :
    CoefficientTendstoLocallyL1 l src w D η := by
  refine ⟨hsrc, ?_⟩
  intro K hK hKD
  obtain ⟨hν, hv, ht⟩ := h.2 K hK hKD
  have hηK := ae_restrict_of_ae_restrict_of_subset hKD hη
  have hwK := hw.mono fun _ hi => ae_restrict_of_ae_restrict_of_subset hKD hi
  refine ⟨hν.congr hηK, ?_, ht.congr' ?_⟩
  · filter_upwards [hv, hwK] with i hi he
    exact hi.congr he
  · filter_upwards [hwK] with i hi
    apply integral_congr_ae
    filter_upwards [hi, hηK] with z hz hz'
    rw [hz, hz']

private theorem physical_pull_measurable (c : SphereCoordinate) (v : UnitPhase)
    (p : S) (s : ℝ) (μ : SphereCoefficient univ) :
    AEStronglyMeasurable (planeSphereBeltramiPull (A c v p s) μ) (planeArea.restrict univ) := by
  have hm := coefficientPull_measurable (physical_holo c v p s)
  change AEStronglyMeasurable (fun z =>
    μ (A c v p s z) * CoefficientSpec.planeSphereBeltramiFactor (A c v p s) z) _
  apply ((μ.measurable.comp_aemeasurable hm.1).mul ?_).aestronglyMeasurable
  have heq : CoefficientSpec.planeSphereBeltramiFactor (A c v p s) =
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (A c v p s) (fun _ => 1) := by
    rw [coefficientPull_coordinates.2.1]
    funext z
    exact (one_mul _).symm
  rw [heq]
  exact hm.2

private theorem normalize_regular_coordinate {D : Set ℂ} {g : ℂ → ℂ}
    (hg : UnivalentOn D g) (h0 : 0 ∈ D) (hg0 : g 0 = 0) (ha : ‖deriv g 0‖ = 1)
    {b : ℂ} (hb : ‖b‖ = 1) :
    ∃ (ω : UnitPhase) (G : ℂ → ℂ), UnivalentOn D G ∧ G 0 = 0 ∧ deriv G 0 = 1 ∧
      EqOn (planeBeltramiPull g (fun _ => b)) (planeBeltramiPull G (fun _ => (ω : ℂ))) D := by
  let a := deriv g 0
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (ne_of_eq_of_ne ha one_ne_zero)
  have hstar : star a ≠ 0 := by simpa using ha0
  let ω : UnitPhase := ⟨b * (star a / a), by simp [ha, hb, a]⟩
  let G := fun z => a⁻¹ * g z
  have hDer (z : ℂ) (hz : z ∈ D) : HasDerivAt G (a⁻¹ * deriv g z) z :=
    (hg.1.2 z hz).hasDerivAt.const_mul _
  refine ⟨ω, G, ⟨⟨hg.1.1, fun z hz => (hDer z hz).differentiableAt⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz w hw h
    exact hg.2 hz hw (mul_left_cancel₀ (inv_ne_zero ha0) h)
  · simp [G, hg0]
  · rw [(hDer 0 h0).deriv]
    exact inv_mul_cancel₀ ha0
  · intro z hz
    change CoefficientSpec.beltramiPullValue (deriv g z) b =
      CoefficientSpec.beltramiPullValue (deriv G z) (b * (star a / a))
    rw [(hDer z hz).deriv]
    by_cases hd : deriv g z = 0
    · simp [hd, CoefficientSpec.beltramiPullValue]
    · simp only [CoefficientSpec.beltramiPullValue, star_mul, star_inv₀]
      field_simp [ha0, hstar, hd]

set_option maxHeartbeats 800000 in
theorem weakWitnessRegularLimit : TrWitnessSpec.weakWitnessRegularLimit_type := by
  intro B hB
  obtain ⟨θ, hθ, hθB, hnormalize⟩ := inverseBranchesNormalize B hB
  refine ⟨θ, hθ, ?_⟩
  intro d hd f μ hμ u xStar p s cStar c v a hmark ha hc hs hwitness
  classical
  let l := freeFilter u
  have : l.NeBot := u.val.neBot
  have chooseWitness (n : ℕ) : ∃ (L : ℕ) (I : S → S),
      (∃ (L' : ℕ) (I' : S → S), WeakWitness f xStar p (s n) B L' I') →
      WeakWitness f xStar p (s n) B L I := by
    by_cases h : ∃ (L' : ℕ) (I' : S → S), WeakWitness f xStar p (s n) B L' I'
    · obtain ⟨L, I, hi⟩ := h
      exact ⟨L, I, fun _ => hi⟩
    · exact ⟨0, id, fun hh => False.elim (h hh)⟩
  choose L I hL using chooseWitness
  have hw : ∀ᶠ n in l, WeakWitness f xStar p (s n) B (L n) (I n) :=
    hwitness.mono hL
  obtain ⟨_, _, hpcrit, hpJ, _⟩ := hw.exists
  have hdata : ∀ᶠ n in l, HiShrinkInverseSpec.inverseData f p B (s n) (L n) (I n) := by
    filter_upwards [hw] with n hn
    obtain ⟨_, _, _, hsn, _, hLn, hIn, hInInv, _⟩ := hn
    exact ⟨hsn, hLn, hIn, hInInv⟩
  let σ := fun n => s n * sphereSphericalDeriv (I n) p
  obtain ⟨hpositive, hσ, _⟩ := inverseBranchesShrink f p B hd hB hpcrit hpJ u s L I hs hdata c v hc
  have hpos : ∀ᶠ n in l, 0 < σ n := hpositive.mono fun _ h => h.2
  have hdist : ∀ᶠ n in l, sphericalDist (I n p) xStar ≤ B * σ n := by
    filter_upwards [hw] with n hn
    obtain ⟨_, _, _, _, _, _, _, _, hnear⟩ := hn
    simpa only [σ, mul_assoc] using hnear
  have hx : Tendsto (fun n => I n p) l (𝓝 xStar) := by
    let _ := sphericalSpace
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [sphericalSpace_dist]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hσ.const_mul B)
      (Eventually.of_forall fun n => by rw [← sphericalSpace_dist]; exact dist_nonneg)
      hdist
  obtain ⟨q, _, hq, hcharts⟩ := hnormalize f p hd hpcrit hpJ u s L I hs hdata c v hc
  -- The witness bound identifies the limiting inverse center with the Lebesgue mark.
  have hqx : q = xStar := tendsto_nhds_unique hq hx
  let vStar : UnitPhase := ⟨1, norm_one⟩
  have hqStar : q ∈ (sphereCoordinate cStar).source := hqx.symm ▸ hmark.1
  obtain ⟨himages, g, hg, hg0, hga, hconv⟩ := hcharts cStar vStar hqStar
  let D := disk (0 : ℂ) θ
  let P := fun n => A c v p (s n)
  let T := fun n => A cStar vStar (I n p) (σ n)
  let F := fun n => I n ∘ P n
  let J := fun n => chartInverse univ (T n) ∘ F n
  let b := CoefficientSpec.beltramiPullValue (vStar : ℂ) a
  let w := fun n => planeSphereBeltramiPull (T n) μ
  have hbig : ScaleIsBigO l (fun n => sphericalDist (I n p) xStar) σ := by
    refine ⟨hpos, Asymptotics.isBigO_iff.mpr ⟨B, ?_⟩⟩
    let _ := sphericalSpace
    filter_upwards [hdist, hpos] with n hn hn'
    have hnon : 0 ≤ sphericalDist (I n p) xStar := by
      rw [← sphericalSpace_dist]
      exact dist_nonneg
    simpa [Real.norm_eq_abs, abs_of_nonneg hnon, abs_of_pos hn'] using hn
  have hwlim : CoefficientTendstoLocallyL1 l (fun _ => univ) w univ (fun _ => b) :=
    lebesgueMark_blowup l cStar vStar μ xStar a hμ.2 hmark ha
      (fun n => I n p) σ (himages.mono fun _ h => h.1) hσ hbig
  let W (n : ℕ) : PlaneCoefficient univ :=
    AEEqFun.mk (w n) (physical_pull_measurable cStar vStar (I n p) (σ n) μ)
  let η : PlaneCoefficient univ := AEEqFun.const ℂ b
  have hW (n : ℕ) : (W n : ℂ → ℂ) =ᵐ[planeArea.restrict univ] w n :=
    AEEqFun.coeFn_mk _ _
  have hη : (η : ℂ → ℂ) =ᵐ[planeArea.restrict univ] (fun _ => b) :=
    AEEqFun.coeFn_const ℂ b
  have hwlim' : BaseTransportSpec.ModelCoefficientTendstoLocallyL1 (M := .plane) l
      (fun _ => univ) (fun n x => W n x) univ η :=
    local_coefficient_congr hwlim hwlim.1
      (Eventually.of_forall fun n => (hW n).symm) hη.symm
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in l, ∀ᵐ z ∂(planeArea.restrict univ), ‖W n z‖ ≤ C := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hpos] with n hn
    have hT := physical_holo cStar vStar (I n p) (σ n)
    have hiT := physical_inj cStar vStar (I n p) hn
    have hnT := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere)
      isOpen_univ hiT.injOn
    have hμbound : ∀ᵐ y ∂(sphericalArea.restrict univ), ‖μ y‖ ≤ 1 :=
      hμ.2.mono fun _ h => h.elim (fun h => h ▸ zero_le_one) (fun h => h.le)
    have hb := (coefficientPull_norm μ hT hnT isOpen_univ (mapsTo_univ _ _)).2 1 hμbound
    rw [coefficientPull_coordinates.2.1] at hb
    filter_upwards [hW n, hb] with y hy hb'
    exact hy ▸ hb'
  have hgNon := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hg.1.1 hg.2
  have htransport := baseTransport (M := .plane) (N := .plane) W η hconv hgNon
    isOpen_univ (mapsTo_univ g _) hbound hwlim'
  -- Pullback by the normalized coordinate represents the invariant field on the input disk.
  have hactual : ∀ᶠ n in l, CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (J n) (W n)
      =ᵐ[planeArea.restrict D] planeSphereBeltramiPull (P n) μ := by
    filter_upwards [hdata, himages, hconv.2.1] with n hn him hJ
    have hPU := physical_mapsTo (v := v) hc (B := B) hn.1
    have hmap := hPU.mono_left (Metric.ball_subset_ball hθB.le)
    have hP := holomorphic_restrict (physical_holo c v p (s n)) (U := univ) (V := D)
      Metric.isOpen_ball (subset_univ _)
    have hiP := (physical_inj c v p hn.1).injOn (s := D)
    have hEq : EqOn (T n ∘ J n) (F n) D :=
      fun _ hz => (surjOn_image (T n) univ).rightInvOn_invFunOn (him.2 hz)
    have hinj : InjOn (J n) D := by
      intro z hz w hw he
      exact hiP hz hw (hn.2.2.1.2 (hmap hz) (hmap hw)
        ((hEq hz).symm.trans ((congrArg (T n) he).trans (hEq hw))))
    have hnon := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hJ.1 hinj
    have hrep := coefficientPull_ae hJ hnon isOpen_univ (mapsTo_univ _ _) (hW n)
    exact hrep.trans (witness_pullback hμ hn.2.2.1 hn.2.2.2 hP hiP hmap
      (physical_holo cStar vStar (I n p) (σ n)) hJ hEq).symm
  have hb : ‖b‖ = 1 := by simpa [b, vStar, CoefficientSpec.beltramiPullValue] using ha
  obtain ⟨ω, G, hG, hG0, hG1, hGpull⟩ :=
    normalize_regular_coordinate hg (Metric.mem_ball_self hθ) hg0 hga hb
  have hlimit : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) g η
      =ᵐ[planeArea.restrict D]
      planeBeltramiPull G (fun _ => (ω : ℂ)) := by
    refine (coefficientPull_ae (M := .plane) (N := .plane) hg.1 hgNon isOpen_univ (mapsTo_univ _ _) hη).trans ?_
    rw [coefficientPull_coordinates.1]
    exact (ae_restrict_mem hg.1.1.measurableSet).mono (fun _ hz => hGpull hz)
  have hspos : ∀ᶠ n in l, 0 < s n := hdata.mono fun _ h => h.1
  have hreg : NormalizedRegularLimit l c v p s μ θ := by
    refine ⟨hc, hspos, hθ, ω, G, hG, hG0, hG1, ?_⟩
    exact local_coefficient_congr htransport (fun K _ _ => Eventually.of_forall (fun _ => subset_univ K))
      hactual hlimit
  exact ⟨(criticalRegularField_degree_two_even hμ hpcrit.2 hs hreg).1, hreg⟩

end YeChenII
