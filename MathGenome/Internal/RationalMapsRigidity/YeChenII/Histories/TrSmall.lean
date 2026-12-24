import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiContinuation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
import Mathlib.Analysis.Complex.OpenMapping
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceFill
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.RiemannMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrSmall
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Fiber
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadial
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Instances.EReal.Lemmas

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Fiber
open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec HiRescaledSpec HiRadialDataSpec HiRadialWeightSpec
  TrRadialEstSpec FiberSpec CoverdefsSpec

private theorem composeDiskPairs {U C : Set ℂ} {ψ φ v g : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk C ψ φ)
    (hv : D12Complex.BiholomorphicPair unitDisk U v g)
    (hUD : U ⊆ unitDisk) :
    D12Complex.BiholomorphicPair unitDisk (ψ '' U) (ψ ∘ v) (g ∘ φ) := by
  obtain ⟨hvD, hgU, hvU, hgD, hgv, hvg⟩ := hv
  obtain ⟨hψD, hφC, hψC, hφD, hφψ, hψφ⟩ := hψ
  refine ⟨⟨hvD.1, fun z hz => (hψD.2 _ (hUD (hvU hz))).comp z (hvD.2 _ hz)⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have he : ψ '' U = C ∩ φ ⁻¹' U := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hψC (hUD hx), by
          change φ (ψ x) ∈ U
          rwa [hφψ (hUD hx)]⟩
      · rintro ⟨hz, hx⟩
        exact ⟨φ z, hx, hψφ hz⟩
    rw [he]
    have hcont : ContinuousOn φ C := fun z hz => (hφC.2 z hz).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage hφC.1 hgU.1
  · rintro _ ⟨z, hz, rfl⟩
    exact (hgU.2 _ (by simpa only [hφψ (hUD hz)] using hz)).comp _
      (hφC.2 _ (hψC (hUD hz)))
  · intro z hz
    exact ⟨v z, hvU hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa only [Function.comp_apply, hφψ (hUD hz)] using hgD hz
  · intro z hz
    simpa only [Function.comp_apply, hφψ (hUD (hvU hz))] using hgv hz
  · rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, hφψ (hUD hz), hvg hz]

private theorem diskPairSimplyConnected {C : Set ℂ} {ψ φ : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair unitDisk C ψ φ) : IsSimplyConnected C := by
  obtain ⟨hψ, hφ, hψC, hφD, hφψ, hψφ⟩ := h
  let e : unitDisk ≃ₜ C :=
    { toFun := fun z => ⟨ψ z, hψC z.property⟩
      invFun := fun z => ⟨φ z, hφD z.property⟩
      left_inv := fun z => Subtype.ext (hφψ z.property)
      right_inv := fun z => Subtype.ext (hψφ z.property)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuousOn_iff_continuous_domRestrict.mp
          (fun z hz => (hψ.2 z hz).continuousAt.continuousWithinAt)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuousOn_iff_continuous_domRestrict.mp
          (fun z hz => (hφ.2 z hz).continuousAt.continuousWithinAt) }
  have : ContractibleSpace unitDisk := Metric.contractibleSpace_ball (x := (0 : ℂ)) one_pos
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

private theorem radialLimit_of_nontangential {G : ℂ → ℂ} {θ : ℝ} {y : ℂ}
    (h : HiReflectionSpec.nontangentialLimit G unitDisk (HiRadialWeightSpec.radialPoint 1 θ) y) :
    Tendsto (fun t : ℝ => G (HiRadialWeightSpec.radialPoint t θ)) (𝓝[<] 1) (𝓝 y) := by
  apply (h 2 (by norm_num)).comp
  have hc : Continuous (fun t : ℝ => HiRadialWeightSpec.radialPoint t θ) := by
    unfold HiRadialWeightSpec.radialPoint
    fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hc.continuousAt.continuousWithinAt, ?_⟩
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), t ∈ Ioi 0 :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [ht₀, self_mem_nhdsWithin] with t ht₀ ht₁
  have ht : 0 < t := ht₀
  have ht' : t < 1 := ht₁
  have hnorm : ‖HiRadialWeightSpec.radialPoint t θ‖ = t := by
    simp [HiRadialWeightSpec.radialPoint, Complex.norm_exp_ofReal_mul_I,
      abs_of_pos ht]
  refine ⟨?_, ?_⟩
  · simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball, dist_zero_right, hnorm]
  · change ‖HiRadialWeightSpec.radialPoint t θ - HiRadialWeightSpec.radialPoint 1 θ‖ < 2 * (1 - ‖HiRadialWeightSpec.radialPoint t θ‖)
    have hd : ‖HiRadialWeightSpec.radialPoint t θ - HiRadialWeightSpec.radialPoint 1 θ‖ = 1 - t := by
      unfold HiRadialWeightSpec.radialPoint
      rw [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      norm_cast
      rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht')]
      ring
    rw [hnorm, hd]
    linarith

open private dyadic_tendsto from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadialEst

private theorem liminf_radial_eq_zero {p : ℝ → ℝ} (hp : ∀ t, 0 ≤ p t)
    (h : Tendsto (fun m => p (dyadicRadius m)) atTop (𝓝 0)) :
    liminf (fun t => (p t : EReal)) (𝓝[<] 1) = 0 := by
  have h' : Tendsto (fun m => (p (dyadicRadius m) : EReal)) atTop (𝓝 0) := by
    simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr h
  apply le_antisymm
  · exact (dyadic_tendsto.liminf_le_liminf_comp (u := fun t => (p t : EReal))).trans_eq
      h'.liminf_eq
  · exact le_liminf_of_le (h := Eventually.of_forall fun t => EReal.coe_nonneg.mpr (hp t))

private theorem outerArc_not_angularNull {ξ : ℂ} {δ : ℝ}
    (hξ : ξ ∈ unitCircle) (hδ : 0 < δ) : ¬ HiReflectionSpec.angularNull (outerArc ξ δ) := by
  let e : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have hm (z : ℂ) : z ∈ unitCircle ↔ ‖z‖ = 1 := by
    simp [DiskSpec.unitCircle, DiskSpec.unitDisk, DiskSpec.disk, frontier_ball _ (by norm_num : (0 : ℝ) < 1).ne']
  have heC (θ : ℝ) : e θ ∈ unitCircle := (hm _).mpr (Complex.norm_exp_ofReal_mul_I θ)
  have heξ : e ξ.arg = ξ := by
    simpa [e, (hm _).mp hξ] using Complex.norm_mul_exp_arg_mul_I ξ
  change volume (e ⁻¹' outerArc ξ δ) ≠ 0
  have heq : e ⁻¹' outerArc ξ δ = e ⁻¹' Metric.ball ξ δ := by
    ext θ
    exact ⟨fun h => h.2, fun h => ⟨heC θ, h⟩⟩
  rw [heq]
  exact (Metric.isOpen_ball.preimage he).measure_ne_zero volume
    ⟨ξ.arg, by simp [heξ, Metric.mem_ball, hδ]⟩

/-- The boundary contradiction for a single available univalent sector. -/
private theorem smallerTerminalScale_of_sector
    (sectorBoundary : FiberSpec.fiberSectorBoundary_type)
    {d : ℕ} {f : RatdefsSpec.Rat d} {u : LimitSpec.FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (hs : HiRescaledSpec.IsSmallerRescaledHistory h)
    {ψ φ v g : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk h.kernel ψ φ)
    {ξ : ℂ} {r δ : ℝ} (hξ : ξ ∈ unitCircle) (hr : 0 < r) (hr' : r < 1)
    (hδ : 0 < δ) (hδ' : δ < 1)
    (hF : UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (h.F ∘ ψ))
    (hv : D12Complex.BiholomorphicPair unitDisk (HiSectorsSpec.annularSector ξ r δ) v g) :
    False := by
  let S₀ := HiSectorsSpec.annularSector ξ r δ
  let O := ψ '' S₀
  let p := ψ ∘ v
  have hS : S₀ ⊆ unitDisk := by
    intro z hz
    exact Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hz.2.1)
  have hp : D12Complex.BiholomorphicPair unitDisk O p (g ∘ φ) :=
    composeDiskPairs hψ hv hS
  have hO : O ⊆ h.kernel := by
    rintro _ ⟨z, hz, rfl⟩
    exact hψ.2.2.1 (hS hz)
  have hFhol : HolomorphicOn h.kernel h.F := hs.1.2.2.2.2.2.2.1.1
  let hdata : RadialData h :=
    { domain := O
      subset_kernel := hO
      simply_connected := diskPairSimplyConnected hp
      limit_univalent := ⟨⟨hp.2.1.1, fun z hz => hFhol.2 z (hO hz)⟩, by
        change InjOn h.F (ψ '' S₀)
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ heq
        exact congrArg ψ (hF.2 hx hy heq)⟩
      parametrization := p
      parametrization_univalent := ⟨hp.1, hp.2.2.2.2.1.injOn⟩
      parametrization_image := (show SurjOn p unitDisk O from fun z hz =>
        ⟨(g ∘ φ) z, hp.2.2.2.1 hz, hp.2.2.2.2.2 hz⟩).image_eq_of_mapsTo hp.2.2.1 }
  have hterm (e : h.terminal = .positiveScale) : False := by
    have hh := hs.2
    rw [e] at hh
    exact hh
  have hgapB : HasRescaledRelationGap h h.kernel := by
    have hg := rescaledComponentRelationGap (h := h) 0 (Or.inr hs) (fun e => (hterm e).elim)
    cases e : h.terminal with
    | positiveScale => exact (hterm e).elim
    | smallerScale => simpa only [e] using hg
  obtain ⟨_, σ, hσ, hsep⟩ := hgapB
  have hgap : HasRescaledRelationGap h hdata.domain :=
    ⟨hO, σ, hσ, fun j V a b hj ha hV hmaps hrel =>
      hsep j V a b hj ha (hV.trans hO) (fun z hz => hO (hmaps hz)) hrel⟩
  have hnone := radialBoundaryTest hdata 0 (Or.inr hs) (fun e => (hterm e).elim) hgap
  obtain ⟨_, b, _, _, _, hnull, _, hlimits⟩ :=
    sectorBoundary h.kernel h.F ψ φ hψ ξ r δ hξ hr hr' hδ hδ' hF v g hv
  have hout : ∀ᵐ θ : ℝ ∂volume, HiRadialWeightSpec.radialPoint 1 θ ∉ b '' outerArc ξ δ := by
    filter_upwards [hnone, hlimits] with θ hnb θlimits hθ
    obtain ⟨a, ha, _, x, hx, y, _, _, _, hsrc, htarg, _, _, hdyad⟩ := θlimits hθ
    apply hnb
    refine ⟨x, hx, y, hsrc, radialLimit_of_nontangential htarg, ?_, ?_⟩
    · apply liminf_radial_eq_zero
      · intro t
        apply mul_nonneg _ (norm_nonneg _)
        unfold CoverdefsSpec.planeCoveringRadius
        split <;> positivity
      · exact hdyad
    · cases et : h.terminal with
      | positiveScale => exact (hterm et).elim
      | smallerScale => trivial
  apply outerArc_not_angularNull hξ hδ
  apply (hnull _ Subset.rfl).mp
  unfold HiReflectionSpec.angularNull
  simpa only [ae_iff, not_not, HiRadialWeightSpec.radialPoint, Complex.ofReal_one, one_mul,
    preimage] using hout



private theorem sectorAngleDistance (θ : ℝ) :
    dist (Complex.exp ((θ : ℂ) * Complex.I)) 1 ^ 2 = 2 - 2 * Real.cos θ := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  have hr : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
    rw [Complex.exp_re]; simp
  have hi : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
    rw [Complex.exp_im]; simp
  rw [hr, hi]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem annularSectorDiskPair {ξ : ℂ} {r δ : ℝ}
    (hξ : ξ ∈ unitCircle) (hr : 0 < r) (hr' : r < 1)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ v g, D12Complex.BiholomorphicPair unitDisk (HiSectorsSpec.annularSector ξ r δ) v g := by
  let c := 1 - δ ^ 2 / 2
  let a := Real.arccos c
  have hc : 0 < c := by dsimp [c]; nlinarith
  have hc' : c < 1 := by dsimp [c]; nlinarith
  have ha : 0 < a := Real.arccos_pos.mpr hc'
  have haπ : a < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcos : Real.cos a = c := Real.cos_arccos (by linarith) hc'.le
  have hcut {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
      dist (Complex.exp ((θ : ℂ) * Complex.I)) 1 < δ ↔ |θ| < a := by
    rw [← sq_lt_sq₀ dist_nonneg hδ.le, sectorAngleDistance]
    have hcosabs : Real.cos |θ| = Real.cos θ := by
      by_cases ht : 0 ≤ θ
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg (lt_of_not_ge ht), Real.cos_neg]
    constructor
    · intro h
      by_contra! h'
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi ha.le hθ h'
      rw [hcos, hcosabs] at hle
      dsimp [c] at hle
      linarith
    · intro h
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) haπ.le h
      rw [hcos, hcosabs] at hlt
      dsimp [c] at hlt
      linarith
  have hξn : ‖ξ‖ = 1 := by
    simpa [DiskSpec.unitCircle, DiskSpec.unitDisk, DiskSpec.disk, frontier_ball _ (by norm_num : (0 : ℝ) < 1).ne'] using hξ
  have hξ₀ : ξ ≠ 0 := by
    intro he
    simp [he] at hξn
  let W := Complex.re ⁻¹' Ioo (Real.log r) 0 ∩ Complex.im ⁻¹' Ioo (-a) a
  let T : ℂ → ℂ := fun z => ξ * Complex.exp z
  have hWcv : Convex ℝ W :=
    ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)
  have hWo : IsOpen W :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hWne : W.Nonempty := by
    refine ⟨(Real.log r / 2 : ℝ), ?_⟩
    have hl := Real.log_neg hr hr'
    change ((Real.log r / 2 : ℝ) : ℂ).re ∈ Ioo (Real.log r) 0 ∧
      ((Real.log r / 2 : ℝ) : ℂ).im ∈ Ioo (-a) a
    simp only [Complex.ofReal_re, Complex.ofReal_im, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ha⟩⟩
  have hcoord (z : ℂ) : Complex.exp z =
      (Real.exp z.re : ℂ) * Complex.exp ((z.im : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hcalc (z : ℂ) :
      ‖T z‖ = Real.exp z.re ∧
      dist ((‖T z‖⁻¹ : ℝ) • T z) ξ =
        dist (Complex.exp ((z.im : ℂ) * Complex.I)) 1 := by
    have hn : ‖T z‖ = Real.exp z.re := by simp [T, hξn, Complex.norm_exp]
    refine ⟨hn, ?_⟩
    rw [hn, show T z = ξ * Complex.exp z from rfl, hcoord, Complex.real_smul]
    have he : (((Real.exp z.re)⁻¹ : ℝ) : ℂ) *
        (ξ * (↑(Real.exp z.re) * Complex.exp (↑z.im * Complex.I))) =
          ξ * Complex.exp (↑z.im * Complex.I) := by
      push_cast
      field_simp
    rw [he, dist_eq_norm, ← mul_sub_one, norm_mul, hξn, one_mul, dist_eq_norm]
  have himage : T '' W = HiSectorsSpec.annularSector ξ r δ := by
    ext w
    constructor
    · rintro ⟨z, ⟨⟨hlo, hhi⟩, ⟨himlo, himhi⟩⟩, rfl⟩
      have him : |z.im| < a := abs_lt.mpr ⟨himlo, himhi⟩
      obtain ⟨hn, hd⟩ := hcalc z
      refine ⟨?_, ?_, ?_⟩
      · rw [hn, ← Real.exp_log hr]; exact Real.exp_lt_exp.mpr hlo
      · rw [hn, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr hhi
      · rw [hd]
        exact (hcut (him.le.trans haπ.le)).mpr him
    · rintro ⟨h₁, h₂, h₃⟩
      have hw₀ : w ≠ 0 := by
        intro he
        simp [he] at h₁
        linarith
      let z := Complex.log (w / ξ)
      have hz : T z = w := by
        dsimp [T, z]
        rw [Complex.exp_log (div_ne_zero hw₀ hξ₀)]
        field_simp
      obtain ⟨hn, hd⟩ := hcalc z
      have hre₁ : Real.log r < z.re := by
        apply Real.exp_lt_exp.mp
        rwa [Real.exp_log hr, ← hn, hz]
      have hre₂ : z.re < 0 := by
        apply Real.exp_lt_exp.mp
        rwa [Real.exp_zero, ← hn, hz]
      have him : |z.im| < a := by
        have hb : |z.im| ≤ Real.pi := by
          dsimp only [z]
          rw [Complex.log_im]
          exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg (w / ξ)).le, Complex.arg_le_pi (w / ξ)⟩
        apply (hcut hb).mp
        rwa [← hd, hz]
      exact ⟨z, ⟨⟨hre₁, hre₂⟩, abs_lt.mp him⟩, hz⟩
  have hsub : W ⊆ Complex.expOpenPartialHomeomorph.source := by
    intro z hz
    have him : |z.im| < a := abs_lt.mpr hz.2
    exact abs_lt.mp (him.trans haπ)
  let H := Complex.expOpenPartialHomeomorph.toHomeomorphSourceTarget
  have hEmb : Topology.IsEmbedding (fun z : Complex.expOpenPartialHomeomorph.source =>
      T z) := by
    have hmul : Topology.IsEmbedding (fun w : ℂ => ξ * w) :=
      (Homeomorph.mulLeft₀ ξ hξ₀).isEmbedding
    exact hmul.comp (Topology.IsEmbedding.subtypeVal.comp H.isEmbedding)
  have hWo' : IsOpen (HiSectorsSpec.annularSector ξ r δ) := by
    rw [← himage]
    have hOpenExp : IsOpen (Complex.exp '' W) :=
      Complex.expOpenPartialHomeomorph.isOpen_image_of_subset_source hWo hsub
    rw [show T '' W = (fun w => ξ * w) '' (Complex.exp '' W) by rw [image_image]]
    exact (Homeomorph.mulLeft₀ ξ hξ₀).isOpenMap _ hOpenExp
  have hWsc : IsSimplyConnected W := by
    have : ContractibleSpace W := hWcv.contractibleSpace hWne
    change SimplyConnectedSpace W
    infer_instance
  have hosc : IsSimplyConnected (HiSectorsSpec.annularSector ξ r δ) := by
    rw [← himage, show T '' W = (fun z : Complex.expOpenPartialHomeomorph.source =>
      T z) '' (Subtype.val ⁻¹' W) by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨w, hsub hw⟩, hw, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w, hw, rfl⟩]
    apply hEmb.isSimplyConnected_image.mpr
    apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
    simpa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hsub] using hWsc
  have hod : D12Complex.IsDomain (HiSectorsSpec.annularSector ξ r δ) :=
    ⟨himage ▸ hWne.image T, hWo', hosc.isPathConnected.isConnected.isPreconnected⟩
  have hprop : HiSectorsSpec.annularSector ξ r δ ≠ univ := by
    intro he
    have hzero : (0 : ℂ) ∈ HiSectorsSpec.annularSector ξ r δ := he ▸ mem_univ _
    have hh := hzero.1
    simp only [norm_zero] at hh
    linarith
  obtain ⟨w, hw⟩ := hod.1
  obtain ⟨g, ⟨⟨v, hv⟩, _⟩, _⟩ := D12Complex.RiemannMapping.normalized_riemann_mapping
    _ hod hosc hprop w hw
  exact ⟨v, g, hv.2.1, hv.1, hv.2.2.2.1, hv.2.2.1, hv.2.2.2.2.2, hv.2.2.2.2.1⟩


open private sourceKernel_geometry from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact

private theorem smallerKernelDiskPair {d : ℕ} {f : RatdefsSpec.Rat d}
    {u : LimitSpec.FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    (hs : HiRescaledSpec.IsSmallerRescaledHistory h) :
    ∃ ψ φ, D12Complex.BiholomorphicPair unitDisk h.kernel ψ φ := by
  classical
  let x := fun n => (h.levels.history n).source
  let c : ℕ → D12Complex.SphereCoordinate := fun n =>
    if x n ∈ (D12Complex.sphereCoordinate h.sourceCoord).source then h.sourceCoord
    else if x n = sphereInfty then .reciprocal else .finite
  have hc (n : ℕ) : x n ∈ (D12Complex.sphereCoordinate (c n)).source := by
    dsimp only [c]
    split_ifs with hh hi
    · exact hh
    · change x n ≠ D12Complex.sphereFinite 0
      rw [hi]
      exact (OnePoint.coe_ne_infty (0 : ℂ)).symm
    · exact hi
  have hk := hs.1.2.2.2.1
  have hG : HiSourceCompactSpec.SourceKernelData h.levels c
      (fun _ => h.sourcePhase) h.complementLimit := by
    refine ⟨hc, hk.1, ?_⟩
    obtain ⟨x₀, hx₀, hxlim, hsource⟩ := hs.1.2.2.1
    intro ε hε
    filter_upwards [hk.2.2 ε hε, hsource] with n hn hsn
    have he : c n = h.sourceCoord := ite_eq_left hsn.1
    have hscale : h.sourceScale n = HiSourceCompactSpec.sourceRadius (h.levels.history n) := by
      simp [HiRescaledSpec.RescaledHistory.sourceScale, HiSourceCompactSpec.sourceRadius,
        HiSourceCompactSpec.sourceLevel, HiLevelSequenceSpec.LevelHistory.radius,
        HiLevelSequenceSpec.LevelHistory.mark, RatdefsSpec.ratIterate]
    simpa only [he, ← hscale, HiSourceCompactSpec.sourceLevel] using hn
  obtain ⟨h0, hdom, hhyper⟩ := sourceKernel_geometry hG
  have hm : (0 : ℂ) ∈ h.kernel := mem_connectedComponentIn h0
  obtain ⟨ψ, hψ⟩ := hhyper.2 0 hm
  have hcov := hψ.2.1
  have hcc := hdom.2.2.connectedComponentIn hm
  rw [hcc] at hcov
  have hcov' : LiftSpec.HolomorphicCover (E := .plane) (B := .plane) unitDisk h.kernel ψ :=
    hcov
  have hD : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self one_pos
  have hsc := smallerSourceSimplyConnected h hs
  obtain ⟨φ, hφ, hφD, hφ0, hψφ, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) hsc hcov'
      (show GermSpec.Holomorphic (M := .plane) (N := .plane) h.kernel (id : ℂ → ℂ) from
        ⟨hdom.2.1, fun _ _ => differentiableAt_id⟩)
      (mapsTo_id _) hm hD hψ.2.2
  have hψB := hcov.2.2.1.1
  have hφψ : LeftInvOn φ ψ unitDisk := by
    obtain ⟨g, _, _, _, _, huniq⟩ :=
      Lift.pointed_holomorphic_lift (A := .plane) Lift.unitDisk_simplyConnected hcov'
        hcov'.1 hψB hD hD rfl
    have hcont : ContinuousOn (φ ∘ ψ) unitDisk := fun z hz =>
      ((hφ.2 _ (hψB hz)).comp z (hcov.1.2 _ hz)).continuousAt.continuousWithinAt
    have h₁ := huniq (φ ∘ ψ) hcont (hφD.comp hψB)
      (show φ (ψ 0) = 0 by rw [hψ.2.2, hφ0])
      (fun z hz => hψφ (hψB hz))
    have h₂ := huniq id continuousOn_id (mapsTo_id _) rfl (fun _ _ => rfl)
    exact h₁.trans h₂.symm
  exact ⟨ψ, φ, hcov.1, hφ, hψB, hφD, hφψ, hψφ⟩

open private plane_holomorphic_analytic rescaledKernel_domain
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation

private def affinePermutation (a : ℝ) (b : ℂ) (ha : a ≠ 0) : Equiv.Perm ℂ where
  toFun z := (a : ℂ) * z + b
  invFun z := (a : ℂ)⁻¹ * (z - b)
  left_inv z := by
    have hh : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    field_simp
    ring
  right_inv z := by
    have hh : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    field_simp
    ring

/-- The affine fiber symmetries represented as permutations of the plane. -/
private def fiberPermutations (U : Set ℂ) (F : ℂ → ℂ) :
    HiDiscreteAffineSpec.AffinePermGroup where
  carrier := {g | MapsTo g U U ∧ MapsTo g.symm U U ∧ EqOn F (F ∘ g) U ∧
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ ∀ z, g z = (a : ℂ) * z + b}
  one_mem' := ⟨mapsTo_id _, mapsTo_id _, fun _ _ => rfl, 1, 0, one_ne_zero,
    fun z => by simp⟩
  mul_mem' := by
    rintro g k ⟨hg, hgi, hgF, a, b, ha, hgab⟩ ⟨hk, hki, hkF, c, e, hc, hkce⟩
    refine ⟨hg.comp hk, hki.comp hgi, fun z hz => (hkF hz).trans (hgF (hk hz)),
      a * c, (a : ℂ) * e + b, mul_ne_zero ha hc, ?_⟩
    intro z
    change g (k z) = _
    rw [hgab, hkce, Complex.ofReal_mul]
    ring
  inv_mem' := by
    rintro g ⟨hg, hgi, hgF, a, b, ha, hgab⟩
    refine ⟨hgi, hg, ?_, a⁻¹, -(a : ℂ)⁻¹ * b, inv_ne_zero ha, ?_⟩
    · intro z hz
      simpa using (hgF (hgi hz)).symm
    · intro z
      have he := hgab (g.symm z)
      rw [g.apply_symm_apply] at he
      change g.symm z = _
      push_cast
      have hh : (a : ℂ) ≠ 0 := by exact_mod_cast ha
      field_simp
      linear_combination -he

private theorem fiberPermutations_discrete {U : Set ℂ} {F : ℂ → ℂ}
    (hF : HolomorphicOn U F) {z : ℂ} (hz : z ∈ U) (hreg : deriv F z ≠ 0) :
    HiDiscreteAffineSpec.IsDiscreteRealAffineGroupOn U (fiberPermutations U F) := by
  refine ⟨fun g hg => hg.1, fun g hg => hg.2.2.2, ?_⟩
  have hFa := plane_holomorphic_analytic hF
  let L := (hFa z hz).hasStrictDerivAt.localInverse _ _ _ hreg
  obtain ⟨r, hr, hrL⟩ := Metric.mem_nhds_iff.mp
    ((hFa z hz).hasStrictDerivAt.eventually_left_inverse hreg :
      ∀ᶠ w in 𝓝 z, L (F w) = w)
  refine ⟨r / (‖z‖ + 1), by positivity, ?_⟩
  intro g hg a b he hab
  have hclose : g z ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, he]
    have heq : (a : ℂ) * z + b - z = ((a - 1 : ℝ) : ℂ) * z + b := by push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h₁ := (lt_div_iff₀ (by positivity : 0 < ‖z‖ + 1)).mp hab
    nlinarith [abs_nonneg (a - 1), mul_nonneg (norm_nonneg b) (norm_nonneg z)]
  have hfix : g z = z := by
    have heq : F z = F (g z) := hg.2.2.1 hz
    exact (hrL hclose).symm.trans ((congrArg L heq.symm).trans (hrL (Metric.mem_ball_self hr)))
  have hEq : (F ∘ g) =ᶠ[𝓝 z] F :=
    (show ∀ᶠ w in 𝓝 z, w ∈ U from hF.1.mem_nhds hz).mono fun w hw => (hg.2.2.1 hw).symm
  have hgD : HasDerivAt g (a : ℂ) z := by
    rw [show (g : ℂ → ℂ) = _ from funext he]
    simpa using (((hasDerivAt_id z).const_mul (a : ℂ)).add_const b)
  have hder := ((hF.2 _ (hg.1 hz)).hasDerivAt.comp z hgD).deriv
  rw [hEq.deriv_eq, hfix] at hder
  have ha : (a : ℂ) = 1 := by
    apply mul_left_cancel₀ hreg
    simpa using hder.symm
  have hb : b = 0 := by simpa [he, ha] using hfix
  ext w
  simp [he, ha, hb]

private theorem regularFiberPermutation
    {d : ℕ} {f : RatdefsSpec.Rat d} {u : LimitSpec.FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (hs : IsSmallerRescaledHistory h)
    {x y : ℂ} (hx : x ∈ h.kernel) (hy : y ∈ h.kernel)
    (hxD : deriv h.F x ≠ 0) (hyD : deriv h.F y ≠ 0) (hxy : h.F x = h.F y) :
    ∃ g ∈ fiberPermutations h.kernel h.F, (g : Equiv.Perm ℂ) x = y := by
  have hF := hs.1.2.2.2.2.2.2.1.1
  have hFa := plane_holomorphic_analytic hF
  let I := (hFa y hy).hasStrictDerivAt.localInverse _ _ _ hyD
  have hIa : AnalyticAt ℂ I (h.F y) := (hFa y hy).analyticAt_localInverse hyD
  have hIy : I (h.F y) = y := ((hFa y hy).hasStrictDerivAt.eventually_left_inverse hyD).self_of_nhds
  let T := I ∘ h.F
  have hTx : T x = y := by simpa [T, hxy] using hIy
  have hTa : AnalyticAt ℂ T x := (show AnalyticAt ℂ I (h.F x) by rwa [hxy]).comp (hFa x hx)
  have hregOpen : IsOpen {w ∈ h.kernel | deriv h.F w ≠ 0} :=
    (hFa.deriv.continuousOn).isOpen_inter_preimage hF.1 isOpen_ne
  have htarget := hTa.continuousAt.tendsto
    (hregOpen.mem_nhds (show T x ∈ {w ∈ h.kernel | deriv h.F w ≠ 0} by rw [hTx]; exact ⟨hy, hyD⟩))
  have hright : ∀ᶠ w in 𝓝 x, h.F (T w) = h.F w :=
    (hFa x hx).continuousAt.tendsto (hxy.symm ▸
      (show ∀ᶠ v in 𝓝 (h.F y), h.F (I v) = v from
        (hFa y hy).hasStrictDerivAt.eventually_right_inverse hyD))
  let J := (hFa x hx).hasStrictDerivAt.localInverse _ _ _ hxD
  have hleft : ∀ᶠ w in 𝓝 x, J (h.F w) = w :=
    (hFa x hx).hasStrictDerivAt.eventually_left_inverse hxD
  have hall : ∀ᶠ w in 𝓝 x, w ∈ h.kernel ∧ AnalyticAt ℂ T w ∧
      T w ∈ {v ∈ h.kernel | deriv h.F v ≠ 0} ∧ h.F (T w) = h.F w ∧ J (h.F w) = w := by
    filter_upwards [hF.1.mem_nhds hx, (isOpen_analyticAt ℂ T).mem_nhds hTa, htarget, hright, hleft]
      with w hw hwa hwt hwr hwl
    exact ⟨hw, hwa, hwt, hwr, hwl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall
  let V := Metric.ball x r
  have hsub : V ⊆ h.kernel := fun _ hw => (hball hw).1
  have hmap : MapsTo T V {v ∈ h.kernel | deriv h.F v ≠ 0} :=
    fun _ hw => (hball hw).2.2.1
  have hrel : IsRescaledLocalRelation (RescaledLag.zero h) V T := by
    refine ⟨⟨x, r, hr, rfl⟩, hsub, ⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩,
      hmap, h.F, hs.1.2.2.2.2.2.2.1, fun _ hw => (hball hw).2.2.2.1.symm⟩
    · exact fun _ hw => (hball hw).2.1.differentiableAt
    · intro w hw v hv he
      have e : h.F w = h.F v := (hball hw).2.2.2.1.symm.trans
        ((congrArg h.F he).trans (hball hv).2.2.2.1)
      simpa only [(hball hw).2.2.2.2, (hball hv).2.2.2.2] using congrArg J e
  cases ht : h.terminal with
  | positiveScale =>
      have hh := hs.2
      rw [ht] at hh
      exact hh.elim
  | smallerScale =>
      have hzLag := rescaledZeroLagRelation_automorphism (h := h) 0 (Or.inr hs)
        (by simp [ht]) (V := V) (T := T)
      dsimp only at hzLag
      simp only [ht] at hzLag
      obtain ⟨a, b, ha, hab, hab'⟩ := hzLag hrel hsub (fun z hz => (hmap hz).1)
      let g := affinePermutation a b ha
      have hg : g '' h.kernel = h.kernel := hab'.1
      refine ⟨g, ⟨?_, ?_, hab'.2, a, b, ha, fun _ => rfl⟩, ?_⟩
      · exact fun z hz => hg ▸ mem_image_of_mem g hz
      · intro z hz
        obtain ⟨w, hw, he⟩ := hg.symm ▸ hz
        simpa [← he] using hw
      · exact (hab (Metric.mem_ball_self hr)).symm.trans hTx

/-- A collision at arbitrary points would give a collision of regular points
in disjoint neighborhoods by openness and isolation of critical points. -/
private theorem injectiveOn_of_regularFibers {U O : Set ℂ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (hU : IsPreconnected U) (hUo : IsOpen U)
    (hO : IsOpen O) (hsub : O ⊆ U)
    {z : ℂ} (hz : z ∈ U) (hreg : deriv F z ≠ 0)
    (hinj : InjOn F {w ∈ O | deriv F w ≠ 0}) : InjOn F O := by
  have hUnc : ¬ ∃ v, ∀ w ∈ U, F w = v := by
    rintro ⟨v, hv⟩
    have e : F =ᶠ[𝓝 z] fun _ => v := (show ∀ᶠ w in 𝓝 z, w ∈ U from hUo.mem_nhds hz).mono hv
    exact hreg (e.deriv_eq.trans (deriv_const _ _))
  have hopen := (hF.is_constant_or_isOpen hU).resolve_left hUnc
  have hDopen : IsOpen {w ∈ O | deriv F w ≠ 0} :=
    (hF.deriv.continuousOn.mono hsub).isOpen_inter_preimage hO isOpen_ne
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨V, W, hVo, hWo, hxV, hyW, hVW⟩ := t2_separation hne
  have hnear (p : ℂ) (hp : p ∈ O) :
      ∀ᶠ w in 𝓝[≠] p, deriv F w ≠ 0 := by
    have hd := (hF.deriv p (hsub hp)).eventually_eq_zero_or_eventually_ne_zero
    refine hd.resolve_left fun he => hreg ?_
    exact hF.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU (hsub hp) he hz
  have himage (Q : Set ℂ) (hQ : IsOpen Q) (p : ℂ) (hp : p ∈ Q ∩ O) :
      ∀ᶠ v in 𝓝[≠] (F p), v ∈ F '' (Q ∩ {w ∈ O | deriv F w ≠ 0}) := by
    obtain ⟨N, hN, hNo, hpN⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hnear p hp.2))
    let L := N ∩ (Q ∩ O)
    have hLo : IsOpen L := hNo.inter (hQ.inter hO)
    have hL := (hopen L (fun _ hw => hsub hw.2.2) hLo).mem_nhds
      (mem_image_of_mem F (show p ∈ L from ⟨hpN, hp⟩))
    filter_upwards [nhdsWithin_le_nhds hL, self_mem_nhdsWithin] with v hv hnv
    obtain ⟨w, hw, rfl⟩ := hv
    have hwne : w ≠ p := fun e => hnv (by simp [e])
    exact ⟨w, ⟨hw.2.1, hw.2.2, hN hw.1 hwne⟩, rfl⟩
  have hximg := himage V hVo x ⟨hxV, hx⟩
  have hyimg := himage W hWo y ⟨hyW, hy⟩
  rw [← hxy] at hyimg
  obtain ⟨v, ⟨p, hp, rfl⟩, q, hq, hqF⟩ := (hximg.and hyimg).exists
  have hpq := hinj hp.2 hq.2 hqF.symm
  exact Set.disjoint_left.mp hVW hp.1 (hpq ▸ hq.1)

private theorem annularSector_subset_ball {ξ : ℂ} {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
      HiSectorsSpec.annularSector ξ r δ ⊆ Metric.ball ξ ε := by
  let δ := min (ε / 3) (1 / 3)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ (1 / 3 : ℝ) := min_le_right _ _
  refine ⟨1 - δ, δ, by linarith, by linarith, hd, by linarith, ?_⟩
  intro w hw
  have hwpos : 0 < ‖w‖ := lt_trans (by linarith) hw.1
  let a : ℂ := (‖w‖⁻¹ : ℝ) • w
  have han : ‖a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos), inv_mul_cancel₀ hwpos.ne']
  have he : w = ‖w‖ • a := by simp [a, hwpos.ne']
  have hdist : dist w a = 1 - ‖w‖ := by
    rw [dist_eq_norm, show w - a = (‖w‖ - 1) • a by rw [sub_smul, one_smul, ← he],
      norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hw.2.1), han, mul_one]
    ring
  exact Metric.mem_ball.mpr ((dist_triangle w a ξ).trans_lt
    (by have hw₁ := hw.1; have hw₂ := hw.2.2; change dist a ξ < δ at hw₂
        rw [hdist]; linarith [min_le_left (ε / 3) (1 / 3 : ℝ)]))

private theorem coordinate_zpow {U : Set ℂ} {t : Equiv.Perm ℂ} {Q : ℂ → ℝ} {k : ℝ}
    (ht : MapsTo t U U) (hti : MapsTo t.symm U U)
    (hQ : ∀ z ∈ U, Q (t z) = Q z + k) (n : ℤ) {z : ℂ} (hz : z ∈ U) :
    Q ((t ^ n) z) = Q z + (n : ℝ) * k := by
  have hp (m : ℕ) : Q ((t ^ m) z) = Q z + (m : ℝ) * k := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hQ _ (by simpa only [Equiv.Perm.coe_pow] using ht.iterate m hz), ih]
        push_cast
        ring
  have hi (w : ℂ) (hw : w ∈ U) : Q (t.symm w) = Q w + -k := by
    have hh := hQ _ (hti hw)
    rw [t.apply_symm_apply] at hh
    linarith
  have hn (m : ℕ) : Q ((t⁻¹ ^ m) z) = Q z + (m : ℝ) * -k := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        change Q (t.symm ((t⁻¹ ^ m) z)) = _
        have hm : (t⁻¹ ^ m) z ∈ U := by
          change (t.symm ^ m) z ∈ U
          simpa only [Equiv.Perm.coe_pow] using hti.iterate m hz
        rw [hi _ hm, ih]
        push_cast
        ring
  cases n with
  | ofNat m => simpa using hp m
  | negSucc m =>
      rw [zpow_negSucc, ← inv_pow, hn]
      push_cast
      ring

private theorem no_integer_shift {q p k v : ℝ} (hk : k ≠ 0) (n : ℤ)
    (hq : |q - v| < |k| / 3) (hp : |p - v| < |k| / 3)
    (he : p = q + (n : ℝ) * k) : n = 0 := by
  by_contra hn
  have h₁ : 1 ≤ |(n : ℝ)| := by exact_mod_cast (Int.one_le_abs hn)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg k)
  have h₃ : |p - q| ≤ |p - v| + |q - v| := by
    simpa only [sub_sub_sub_cancel_right] using abs_sub (p - v) (q - v)
  have h₄ : |p - q| = |(n : ℝ)| * |k| := by rw [he, add_sub_cancel_left, abs_mul]
  rw [h₄] at h₃
  linarith [abs_pos.mpr hk]

open D12Complex (BiholomorphicPair upperHalfPlane cayley cayleyInverse)
open D12Complex.HalfplaneAutomorphisms (pair_comp pair_symm)
open HiDiscreteAffineSpec (AffinePermGroup)

private theorem sector_of_neighborhood {U : Set ℂ} {F : ℂ → ℂ}
    (hF : HolomorphicOn U F) (hU : IsPreconnected U)
    {z : ℂ} (hz : z ∈ U) (hreg : deriv F z ≠ 0)
    (hfib : ∀ x ∈ U, ∀ y ∈ U, deriv F x ≠ 0 → deriv F y ≠ 0 → F x = F y →
      ∃ g ∈ fiberPermutations U F, (g : Equiv.Perm ℂ) x = y)
    {ψ φ : ℂ → ℂ} (hψ : BiholomorphicPair unitDisk U ψ φ)
    {ξ : ℂ} {W : Set ℂ} (hW : W ∈ 𝓝 ξ)
    (havoid : ∀ g ∈ fiberPermutations U F, ∀ x ∈ unitDisk ∩ W, ∀ y ∈ unitDisk ∩ W,
      (g : Equiv.Perm ℂ) (ψ x) = ψ y → g = 1) :
    ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
      UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (F ∘ ψ) := by
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨r, δ, hr, hr', hδ, hδ', hSε⟩ := annularSector_subset_ball (ξ := ξ) hε
  let S₀ := HiSectorsSpec.annularSector ξ r δ
  have hSD : S₀ ⊆ unitDisk := fun _ hw => Metric.mem_ball.mpr
    (by simpa only [dist_zero_right] using hw.2.1)
  have hSo : IsOpen S₀ := by
    refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
    have hn : ‖w‖ ≠ 0 := (hr.trans hw.1).ne'
    have h₁ : ∀ᶠ v in 𝓝 w, r < ‖v‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hw.1
    have h₂ : ∀ᶠ v in 𝓝 w, ‖v‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hw.2.1
    have hc : ContinuousAt (fun v : ℂ => dist ((‖v‖⁻¹ : ℝ) • v) ξ) w :=
      (((continuous_norm.continuousAt.inv₀ hn).smul continuousAt_id).dist continuousAt_const)
    exact h₁.and (h₂.and (hc.tendsto (Iio_mem_nhds hw.2.2)))
  let O := ψ '' S₀
  have hOU : O ⊆ U := by rintro _ ⟨x, hx, rfl⟩; exact hψ.2.2.1 (hSD hx)
  have hOo : IsOpen O := by
    have he : O = U ∩ φ ⁻¹' S₀ := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hψ.2.2.1 (hSD hx), ?_⟩
        change φ (ψ x) ∈ S₀
        rwa [hψ.2.2.2.2.1 (hSD hx)]
      · rintro ⟨hw, hx⟩
        exact ⟨φ w, hx, hψ.2.2.2.2.2 hw⟩
    rw [he]
    exact ((plane_holomorphic_analytic hψ.2.1).continuousOn).isOpen_inter_preimage hF.1 hSo
  have hFO : InjOn F O := by
    apply injectiveOn_of_regularFibers (plane_holomorphic_analytic hF) hU hF.1 hOo hOU hz hreg
    intro x hx y hy hxy
    obtain ⟨g, hg, he⟩ := hfib x (hOU hx.1) y (hOU hy.1) hx.2 hy.2 hxy
    obtain ⟨a, ha, rfl⟩ := hx.1
    obtain ⟨b, hb, rfl⟩ := hy.1
    have hgi := havoid g hg a ⟨hSD ha, hεW (hSε ha)⟩ b ⟨hSD hb, hεW (hSε hb)⟩ he
    simpa [hgi] using he
  refine ⟨r, δ, hr, hr', hδ, hδ', ⟨hSo, fun w hw => ?_⟩, ?_⟩
  · exact (hF.2 _ (hψ.2.2.1 (hSD hw))).comp w (hψ.1.2 _ (hSD hw))
  · intro x hx y hy he
    exact hψ.2.2.2.2.1.injOn (hSD hx) (hSD hy)
      (hFO (mem_image_of_mem ψ hx) (mem_image_of_mem ψ hy) he)

private theorem cayley_disk_pair : BiholomorphicPair upperHalfPlane unitDisk cayley cayleyInverse := by
  change BiholomorphicPair upperHalfPlane (Metric.ball (0 : ℂ) 1) cayley cayleyInverse
  rw [← D12Complex.HalfplaneAutomorphisms.unitDisk_eq_ball]
  exact D12Complex.ElementaryMaps.cayley_biholomorphicPair

private theorem halfplane_neighborhood {U : Set ℂ} {C Ci : ℂ → ℂ}
    (hC : BiholomorphicPair U upperHalfPlane C Ci) {W : Set ℂ} (hW : W ∈ 𝓝 (1 : ℂ)) :
    ∃ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk U ψ φ ∧
      ∃ V ∈ 𝓝 (-Complex.I), MapsTo (C ∘ ψ) (unitDisk ∩ V) W := by
  refine ⟨Ci ∘ cayleyInverse, cayley ∘ C, pair_comp (pair_symm cayley_disk_pair) (pair_symm hC),
    cayleyInverse ⁻¹' W, ?_, ?_⟩
  · have hc : ContinuousAt cayleyInverse (-Complex.I) := by
      unfold cayleyInverse
      apply (by fun_prop : ContinuousAt (fun w : ℂ => Complex.I * (1 + w)) (-Complex.I)).div
        (by fun_prop : ContinuousAt (fun w : ℂ => 1 - w) (-Complex.I))
      intro e
      have hei := congrArg Complex.re e
      norm_num [Complex.sub_re] at hei
    have he : cayleyInverse (-Complex.I) = 1 := by
      unfold cayleyInverse
      have hn : 1 - -Complex.I ≠ 0 := by
        intro e
        have hei := congrArg Complex.re e
        norm_num [Complex.sub_re] at hei
      apply (div_eq_iff hn).mpr
      rw [one_mul, mul_add]
      simp [Complex.I_mul_I, add_comm]
    exact hc.tendsto (he.symm ▸ hW)
  · intro z hz
    simpa only [Function.comp_apply, hC.2.2.2.2.2 (cayley_disk_pair.2.2.2.1 hz.1)]
      using (show cayleyInverse z ∈ W from hz.2)

private theorem logNorm_coordinate {U : Set ℂ} {C Ci : ℂ → ℂ}
    (hC : BiholomorphicPair U upperHalfPlane C Ci) {t : Equiv.Perm ℂ} {a : ℝ} (ha : 0 < a)
    (ht : EqOn (C ∘ t) (fun z => (a : ℂ) * C z) U) (z : ℂ) (hz : z ∈ U) :
    Real.log ‖C (t z)‖ = Real.log ‖C z‖ + Real.log a := by
  have hm := hC.2.2.1 hz
  have hCz : C z ≠ 0 := by
    intro hz₀
    change 0 < (C z).im at hm
    simp [hz₀] at hm
  have he : C (t z) = (a : ℂ) * C z := ht hz
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    Real.log_mul ha.ne' (norm_ne_zero_iff.mpr hCz), add_comm]

open private affine_biholo halfTurn_sq from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine

private theorem halfTurn_disk_coordinate {U : Set ℂ} {Γ : AffinePermGroup}
    (hΓ : HiDiscreteAffineSpec.IsDiscreteRealAffineGroupOn U Γ)
    (hU : IsDomain U) (hsc : IsSimplyConnected U) (hproper : U ≠ univ)
    {s : Equiv.Perm ℂ} (hs : s ∈ Γ) (hturn : HiDiscreteAffineSpec.IsInteriorHalfTurn U s) :
    ∃ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk U ψ φ ∧
      ∀ z ∈ unitDisk, φ (s (ψ z)) = -z := by
  obtain ⟨p, hp, hsp⟩ := hturn
  obtain ⟨φ, ψ, hpair, hφ, hψ, _⟩ := normalized_riemann_pair U hU hsc hproper p hp
  have hpair' := pair_comp (pair_comp (pair_symm hpair) (affine_biholo hU.2.1 hΓ hs)) hpair
  have hfix : (φ ∘ (s ∘ ψ)) 0 = 0 := by
    simp only [Function.comp_apply, hψ, hsp p, show 2 * p - p = p by ring, hφ]
  obtain ⟨c, hc, he⟩ := D12Complex.DiskAutomorphisms.rotation_of_pair_fix_zero hpair' hfix
  have hform (w : ℂ) (hw : w ∈ unitDisk) : φ (s (ψ w)) = c * w := he hw
  have hsmall : (1 / 2 : ℂ) ∈ unitDisk := by
    change dist (1 / 2 : ℂ) 0 < 1
    norm_num [dist_zero_right, norm_div, Complex.norm_two]
  have hsmall' : φ (s (ψ (1 / 2))) ∈ unitDisk := hpair'.2.2.1 hsmall
  have htwo := hform _ hsmall'
  have hleft := hpair.2.2.2.2.1 (hΓ.preserves s hs (hpair.2.2.2.1 hsmall))
  have hinv : s (s (ψ (1 / 2))) = ψ (1 / 2) := by rw [hsp, hsp]; ring
  rw [hleft, hinv, hpair.2.2.2.2.2 hsmall, hform _ hsmall] at htwo
  have hcsq : c * c = 1 := by linear_combination -(2 : ℂ) * htwo
  have hnc : c ≠ 1 := by
    intro hc'
    have hfixed : s (ψ (1 / 2)) = ψ (1 / 2) :=
      hpair.2.2.2.2.1.injOn (hΓ.preserves s hs (hpair.2.2.2.1 hsmall))
        (hpair.2.2.2.1 hsmall) (by rw [hform _ hsmall, hc', one_mul,
          hpair.2.2.2.2.2 hsmall])
    rw [hsp] at hfixed
    have hEq : ψ (1 / 2) = p := by linear_combination -(1 / 2 : ℂ) * hfixed
    have hh := hpair.2.2.2.2.2 hsmall
    rw [hEq, hφ] at hh
    norm_num at hh
  have hcn : c = -1 := by
    have hp : (c - 1) * (c + 1) = 0 := by linear_combination hcsq
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hnc))
  exact ⟨ψ, φ, pair_symm hpair, fun w hw => by simpa [hcn] using hform w hw⟩

private theorem zpow_order_two {G : Type*} [Group G] {s : G} (hs : s * s = 1) (n : ℤ) :
    s ^ n = 1 ∨ s ^ n = s := by
  have hnat (m : ℕ) : s ^ m = 1 ∨ s ^ m = s := by
    induction m with
    | zero => exact Or.inl (pow_zero s)
    | succ m ih =>
        rw [pow_succ]
        rcases ih with h | h
        · exact Or.inr (by rw [h, one_mul])
        · exact Or.inl (by rw [h, hs])
  have hi : s⁻¹ = s := by
    calc
      s⁻¹ = s⁻¹ * (s * s) := by rw [hs, mul_one]
      _ = s := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m => rw [zpow_negSucc, ← inv_pow, hi]; exact hnat _

private theorem diskPair_proper {U : Set ℂ} {ψ φ : ℂ → ℂ}
    (hψ : BiholomorphicPair unitDisk U ψ φ) : U ≠ univ := by
  intro he
  have hφ : Differentiable ℂ φ := fun z => hψ.2.1.2 z (he ▸ mem_univ z)
  have hb : Bornology.IsBounded (range φ) := by
    apply (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset
    rintro _ ⟨z, rfl⟩
    exact hψ.2.2.2.1 (he ▸ mem_univ z)
  obtain ⟨v, hv⟩ := hφ.exists_eq_const_of_bounded hb
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self one_pos
  have h1 : (1 / 2 : ℂ) ∈ unitDisk := by
    change dist (1 / 2 : ℂ) 0 < 1
    norm_num [dist_zero_right, norm_div, Complex.norm_two]
  have hz := hψ.2.2.2.2.1 h0
  have hw := hψ.2.2.2.2.1 h1
  rw [hv] at hz hw
  norm_num at hz hw
  rw [hz] at hw
  norm_num at hw

/-- Choose a neighborhood whose real coordinate has width smaller than one
translation step and whose real part is positive. -/
private theorem halfplane_choice {U : Set ℂ} {F C Ci : ℂ → ℂ}
    (hC : BiholomorphicPair U upperHalfPlane C Ci)
    {t : Equiv.Perm ℂ} (ht : t ∈ fiberPermutations U F)
    {Q : ℂ → ℝ} {k : ℝ} (hQ : ContinuousAt Q 1) (hk : k ≠ 0)
    (hshift : ∀ z ∈ U, Q (C (t z)) = Q (C z) + k)
    (horbit : ∀ g ∈ fiberPermutations U F,
      (∃ n : ℤ, g = t ^ n) ∨
        (∀ z ∈ U, 0 < (C z).re → ¬ 0 < (C ((g : Equiv.Perm ℂ) z)).re)) :
    ∃ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk U ψ φ ∧
      ∃ V ∈ 𝓝 (-Complex.I), ∀ g ∈ fiberPermutations U F,
        ∀ x ∈ unitDisk ∩ V, ∀ y ∈ unitDisk ∩ V,
          (g : Equiv.Perm ℂ) (ψ x) = ψ y → g = 1 := by
  let W : Set ℂ := {z | |Q z - Q 1| < |k| / 3 ∧ 0 < z.re}
  have hW : W ∈ 𝓝 (1 : ℂ) := by
    apply inter_mem
    · have hc : ContinuousAt (fun z : ℂ => |Q z - Q 1|) 1 :=
        continuous_abs.continuousAt.comp (hQ.sub continuousAt_const)
      exact hc.tendsto (Iio_mem_nhds (by simpa only [sub_self, abs_zero] using
        (div_pos (abs_pos.mpr hk) (by norm_num : (0 : ℝ) < 3))))
    · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  obtain ⟨ψ, φ, hψ, V, hV, hmap⟩ := halfplane_neighborhood hC hW
  refine ⟨ψ, φ, hψ, V, hV, ?_⟩
  intro g hg x hx y hy he
  have hxW := hmap hx
  have hyW := hmap hy
  rcases horbit g hg with ⟨n, rfl⟩ | hbad
  · have hEq := coordinate_zpow (Q := Q ∘ C) ht.1 ht.2.1 hshift n (hψ.2.2.1 hx.1)
    change Q (C ((t ^ n) (ψ x))) = _ at hEq
    rw [he] at hEq
    have hn := no_integer_shift hk n hxW.1 hyW.1 hEq
    simp [hn]
  · exact (hbad _ (hψ.2.2.1 hx.1) hxW.2 (he.symm ▸ hyW.2)).elim

private theorem smallerBoundarySector
    {d : ℕ} {f : RatdefsSpec.Rat d} {u : LimitSpec.FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (hs : IsSmallerRescaledHistory h) :
    ∃ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk h.kernel ψ φ ∧
      ∃ ξ ∈ unitCircle, ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
        UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (h.F ∘ ψ) := by
  classical
  let U := h.kernel
  let Γ := fiberPermutations U h.F
  have hF := hs.1.2.2.2.2.2.2.1.1
  obtain ⟨z, hz, hzD, _⟩ := hs.1.2.2.2.2.2.2.2.2
  have hd : IsDomain U := ⟨⟨z, hz⟩, (rescaledKernel_domain hs.1).1, (rescaledKernel_domain hs.1).2.isPreconnected⟩
  obtain ⟨ψ₀, φ₀, hψ₀⟩ := smallerKernelDiskPair hs
  have hsc := diskPairSimplyConnected hψ₀
  have hproper := diskPair_proper hψ₀
  have hΓ := fiberPermutations_discrete hF hz hzD
  have finish {ψ φ : ℂ → ℂ} (hψ : BiholomorphicPair unitDisk U ψ φ)
      {ξ : ℂ} (hξ : ‖ξ‖ = 1) {W : Set ℂ} (hW : W ∈ 𝓝 ξ)
      (havoid : ∀ g ∈ Γ, ∀ x ∈ unitDisk ∩ W, ∀ y ∈ unitDisk ∩ W,
        (g : Equiv.Perm ℂ) (ψ x) = ψ y → g = 1) :
      ∃ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk U ψ φ ∧
        ∃ ξ ∈ unitCircle, ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
          UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (h.F ∘ ψ) := by
    refine ⟨ψ, φ, hψ, ξ, ?_, sector_of_neighborhood hF hd.2.2 hz hzD
      (fun _ hx _ hy hxD hyD hxy => regularFiberPermutation hs hx hy hxD hyD hxy)
      hψ hW havoid⟩
    change ξ ∈ frontier (Metric.ball (0 : ℂ) 1)
    rw [frontier_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact mem_sphere_zero_iff_norm.mpr hξ
  have halfplane {C Ci : ℂ → ℂ} (hC : BiholomorphicPair U upperHalfPlane C Ci)
      {t : Equiv.Perm ℂ} (ht : t ∈ Γ) {Q : ℂ → ℝ} {k : ℝ} (hQ : ContinuousAt Q 1) (hk : k ≠ 0)
      (hshift : ∀ z ∈ U, Q (C (t z)) = Q (C z) + k)
      (horbit : ∀ g ∈ Γ, (∃ n : ℤ, g = t ^ n) ∨
        (∀ w ∈ U, 0 < (C w).re → ¬ 0 < (C ((g : Equiv.Perm ℂ) w)).re)) :
      ∃ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk U ψ φ ∧
        ∃ ξ ∈ unitCircle, ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
          UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (h.F ∘ ψ) := by
    obtain ⟨ψ, φ, hψ, V, hV, havoid⟩ := halfplane_choice hC ht hQ hk hshift horbit
    exact finish hψ (by simp : ‖-Complex.I‖ = 1) hV havoid
  rcases discrete_real_affine_classification U Γ hd hsc hproper hΓ with
    htriv | ⟨s, hturn, hsΓ⟩ | ⟨t, htΓ, _, C, Ci, hC, hform⟩ |
    ⟨t, ht, s, hsm, _, _, _, horbit, _, C, Ci, hC, a, b, ha, ha₁, hb, htC, hsC⟩
  · exact finish hψ₀ (norm_one : ‖(1 : ℂ)‖ = 1) (univ_mem : univ ∈ 𝓝 (1 : ℂ))
      (fun _ hg _ _ _ _ _ => by simpa [htriv] using hg)
  · have hsm : s ∈ Γ := hsΓ ▸ Subgroup.mem_zpowers s
    obtain ⟨ψ, φ, hψ, hneg⟩ := halfTurn_disk_coordinate hΓ hd hsc hproper hsm hturn
    obtain ⟨p, hp, hsp⟩ := hturn
    let W : Set ℂ := {w | 0 < w.re}
    have hW : W ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    apply finish hψ (norm_one : ‖(1 : ℂ)‖ = 1) hW
    intro g hg x hx y hy he
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hsΓ ▸ hg)
    subst g
    rcases zpow_order_two (halfTurn_sq hsp) n with h | h
    · exact h
    rw [h] at he
    have he' := hneg x hx.1
    rw [he, hψ.2.2.2.2.1 hy.1] at he'
    have hr := congrArg Complex.re he'
    simp only [Complex.neg_re] at hr
    have hx' : 0 < x.re := hx.2
    have hy' : 0 < y.re := hy.2
    linarith
  · have ht : t ∈ Γ := htΓ ▸ Subgroup.mem_zpowers t
    have ho g (hg : g ∈ Γ) : (∃ n : ℤ, g = t ^ n) := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (htΓ ▸ hg)
      exact ⟨n, hn.symm⟩
    rcases hform with ⟨a, ha, ha₁, htC⟩ | ⟨b, hb, htC⟩
    · exact halfplane hC ht (Q := fun w => Real.log ‖w‖)
        ((Real.continuousAt_log (by simp)).comp (continuous_norm.continuousAt))
        (Real.log_ne_zero_of_pos_of_ne_one ha ha₁) (logNorm_coordinate hC ha htC)
        (fun g hg => Or.inl (ho g hg))
    · apply halfplane hC ht Complex.continuous_re.continuousAt hb
      · intro w hw
        have he : C (t w) = C w + (b : ℂ) := htC hw
        simp [he]
      · exact fun g hg => Or.inl (ho g hg)
  · apply halfplane hC ht (Q := fun w => Real.log ‖w‖)
      ((Real.continuousAt_log (by simp)).comp (continuous_norm.continuousAt))
      (Real.log_ne_zero_of_pos_of_ne_one ha ha₁) (logNorm_coordinate hC ha htC)
    intro g hg
    rcases horbit g hg with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact Or.inl ⟨n, rfl⟩
    · refine Or.inr fun w hw hwpos => ?_
      let Q : ℂ → ℝ := fun v => if 0 < (C v).re then 1 else 0
      have hsign (v : ℂ) (hv : v ∈ U) : Q (t v) = Q v + 0 := by
        have he : C (t v) = (a : ℂ) * C v := htC hv
        simp [Q, he, Complex.mul_re, mul_pos_iff_of_pos_left ha]
      have hneg : ¬ 0 < (C (s w)).re := by
        have he : C (s w) = -(b : ℂ) / C w := hsC hw
        rw [he, Complex.div_re]
        simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          neg_zero, zero_mul, zero_div, add_zero]
        exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hb.le) hwpos.le) (Complex.normSq_nonneg _))
      have hpow := coordinate_zpow ht.1 ht.2.1 hsign n (hsm.1 hw)
      have hh : Q ((t ^ n) (s w)) = 0 := by simpa [Q, hneg] using hpow
      change ¬ 0 < (C ((t ^ n) (s w))).re
      intro hp
      simp [Q, hp] at hh


/-- Proposition 14.7 conditional on the sector boundary theorem. -/
theorem smallerTerminalScale_conditional
    (sectorBoundary : FiberSpec.fiberSectorBoundary_type) :
    TrSmallSpec.smallerTerminalScale_type := by
  intro d f u h hs
  obtain ⟨ψ, φ, hψ, ξ, hξ, r, δ, hr, hr', hδ, hδ', hF⟩ :=
    smallerBoundarySector hs
  obtain ⟨v, g, hv⟩ := annularSectorDiskPair hξ hr hr' hδ hδ'
  exact smallerTerminalScale_of_sector sectorBoundary hs hψ hξ hr hr' hδ hδ' hF hv

end YeChenII

theorem _root_.«YeChenII».«smallerTerminalScale» : _root_.«YeChenII».«TrSmallSpec».«smallerTerminalScale_type» :=
  @_root_.«YeChenII».«smallerTerminalScale_conditional» (@_root_.«YeChenII».«fiberSectorBoundary»)
