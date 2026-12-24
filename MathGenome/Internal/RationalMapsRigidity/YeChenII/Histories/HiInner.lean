import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiInner
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Fiber
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiContinuation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer
import Mathlib.Analysis.Complex.Liouville
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.OpenMapping
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.RiemannMapping
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ClassicalDomains
import Mathlib.Topology.Instances.EReal.Lemmas

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Fiber
open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec HiInnerSpec HiReflectionSpec HiRadialWeightSpec HiRescaledSpec
open FiberSpec HiContinuationSpec HiRadialDataSpec TrRadialEstSpec LimitSpec RatdefsSpec
local notation "planeCoveringRadius" => CoverdefsSpec.planeCoveringRadius

private theorem disk_mem_iff {z : ℂ} {s : ℝ} : z ∈ disk 0 s ↔ ‖z‖ < s := by
  simp [DiskSpec.disk, Metric.mem_ball, dist_zero_right]

private theorem circle_mem_iff {z : ℂ} : z ∈ unitCircle ↔ ‖z‖ = 1 := by
  change z ∈ frontier (Metric.ball (0 : ℂ) 1) ↔ _
  rw [frontier_ball _ one_ne_zero]
  simp

private theorem norm_radial (t θ : ℝ) : ‖HiRadialWeightSpec.radialPoint t θ‖ = |t| := by
  simp [HiRadialWeightSpec.radialPoint, Complex.norm_exp, Complex.mul_re]

private theorem radial_tendsto (θ : ℝ) :
    Tendsto (fun t : ℝ => HiRadialWeightSpec.radialPoint t θ) (𝓝[<] 1) (𝓝 (HiRadialWeightSpec.radialPoint 1 θ)) := by
  exact ((Complex.continuous_ofReal.mul continuous_const).continuousAt :
    ContinuousAt (fun t : ℝ => HiRadialWeightSpec.radialPoint t θ) 1).tendsto.mono_left nhdsWithin_le_nhds

private theorem radial_eventually_disk (θ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, HiRadialWeightSpec.radialPoint t θ ∈ unitDisk := by
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact disk_mem_iff.mpr (by rw [norm_radial, abs_of_pos ht.1]; exact ht.2)

private theorem nontangential_radial {g : ℂ → ℂ} {θ : ℝ} {w : ℂ}
    (h : nontangentialLimit g unitDisk (HiRadialWeightSpec.radialPoint 1 θ) w) :
    Tendsto (fun t : ℝ => g (HiRadialWeightSpec.radialPoint t θ)) (𝓝[<] 1) (𝓝 w) := by
  apply (h 2 (by norm_num)).comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨radial_tendsto θ, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
    radial_eventually_disk θ] with t ht hD
  refine ⟨hD, ?_⟩
  have he : HiRadialWeightSpec.radialPoint t θ - HiRadialWeightSpec.radialPoint 1 θ = HiRadialWeightSpec.radialPoint (t - 1) θ := by
    simp [HiRadialWeightSpec.radialPoint, sub_mul]
  change ‖HiRadialWeightSpec.radialPoint t θ - HiRadialWeightSpec.radialPoint 1 θ‖ < 2 * (1 - ‖HiRadialWeightSpec.radialPoint t θ‖)
  simp only [he, norm_radial, abs_of_pos ht.1,
    abs_of_neg (sub_neg.mpr ht.2)]
  linarith [ht.2]

private theorem positiveComponent_limit_frontier {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {α : ℝ} {x y : ℂ} {l : Filter ℝ} [NeBot l]
    {z : ℝ → ℂ}
    (hF : HolomorphicOn h.kernel h.F) (hx : x ∈ frontier (h.positiveComponent α))
    (hC : ∀ᶠ t in l, z t ∈ h.positiveComponent α)
    (hz : Tendsto z l (𝓝 x)) (hy : Tendsto (h.F ∘ z) l (𝓝 y)) (hyα : y ∈ disk 0 α) :
    x ∈ frontier h.kernel := by
  let D := h.kernel ∩ h.F ⁻¹' disk 0 α
  have hsub : h.positiveComponent α ⊆ h.kernel :=
    connectedComponentIn_subset D 0 |>.trans inter_subset_left
  have hclosure : x ∈ closure h.kernel :=
    (closure_mono hsub) hx.1
  refine ⟨hclosure, ?_⟩
  intro hi
  have hxB := interior_subset hi
  have hyx := tendsto_nhds_unique ((hF.2 x hxB).continuousAt.tendsto.comp hz) hy
  have hcont : ContinuousOn h.F h.kernel :=
    fun a ha => (hF.2 a ha).continuousAt.continuousWithinAt
  have ho : IsOpen D := hcont.isOpen_inter_preimage hF.1 Metric.isOpen_ball
  have hxD : x ∈ D := ⟨hxB, by simpa [hyx] using hyα⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho x hxD
  obtain ⟨t, htC, htball⟩ :=
    (hC.and (hz.eventually (Metric.ball_mem_nhds x hε))).exists
  have hballC : Metric.ball x ε ⊆ h.positiveComponent α := by
    rw [HiRescaledSpec.RescaledHistory.positiveComponent,
      connectedComponentIn_eq htC]
    exact (convex_ball x ε).isPreconnected.subset_connectedComponentIn htball hball
  exact hx.2 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Metric.ball_mem_nhds x hε) hballC))

private theorem positive_inner_shift {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {α : ℝ} {y : ℂ}
    (hp : IsPositiveRescaledHistory h) (hα : α < h.α₀) (hy : y ∈ disk 0 α) :
    HasRadialShift h α y := by
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
  refine ⟨ε, hε, fun _ => 0, ?_⟩
  obtain ⟨lower, upper, htarget⟩ := hp.1.2.2.2.2.2.1
  filter_upwards [htarget] with n hn
  have hbig : disk 0 α ⊆ Metric.closedBall (0 : ℂ) (4 * h.α₀) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hzz := disk_mem_iff.mp hz
    linarith [norm_nonneg z]
  have him : h.terminalChart n '' disk y ε ⊆ h.terminalChart n '' disk 0 α :=
    image_mono hεsub
  refine ⟨him.trans ?_, ?_⟩
  · have heq : h.terminalChart = h.referenceChart := by
      unfold HiRescaledSpec.RescaledHistory.terminalChart
      rw [hp.2.1]
    rw [heq]
    exact (image_mono hbig).trans hn.2.2.2.2.2.2.2.2.2.1
  · intro z hz
    simpa [RatdefsSpec.ratIterate] using him hz

private theorem positiveComponent_maps {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (h : HiRescaledSpec.RescaledHistory f u) (α : ℝ) :
    MapsTo h.F (h.positiveComponent α) (disk 0 α) :=
  fun _ hz => (connectedComponentIn_subset _ _ hz).2

private theorem inner_of_boundary_limits {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {α : ℝ} {ψ φ : ℂ → ℂ}
    (hp : IsPositiveRescaledHistory h) (hα : ‖h.F 0‖ < α)
    (hψ : D12Complex.BiholomorphicPair unitDisk (h.positiveComponent α) ψ φ)
    (hboundary : ∀ᵐ θ : ℝ ∂volume, ∃ y : ℂ, α ≤ ‖y‖ ∧
      nontangentialLimit (h.F ∘ ψ) unitDisk (HiRadialWeightSpec.radialPoint 1 θ) y) :
    let G := fun z => h.F (ψ z) / (α : ℂ)
    HolomorphicOn unitDisk G ∧ MapsTo G unitDisk unitDisk ∧
      ∀ᵐ θ : ℝ ∂volume, ∃ w ∈ unitCircle,
        nontangentialLimit G unitDisk (HiRadialWeightSpec.radialPoint 1 θ) w := by
  dsimp only
  have hαpos : 0 < α := (norm_nonneg _).trans_lt hα
  have hmap := (positiveComponent_maps h α).comp hψ.2.2.1
  have hF : HolomorphicOn h.kernel h.F := hp.1.2.2.2.2.2.2.1.1
  refine ⟨⟨hψ.1.1, fun z hz => ?_⟩, fun z hz => ?_, ?_⟩
  · exact ((hF.2 _ ((connectedComponentIn_subset _ _ (hψ.2.2.1 hz)).1)).comp z
      (hψ.1.2 z hz)).div_const _
  · simpa [DiskSpec.unitDisk, disk_mem_iff, norm_div, Complex.norm_real,
      abs_of_pos hαpos, div_lt_one hαpos] using disk_mem_iff.mp (hmap hz)
  · filter_upwards [hboundary] with θ hθ
    obtain ⟨y, hy, hlim⟩ := hθ
    have hle : ‖y‖ ≤ α :=
      le_of_tendsto (nontangential_radial hlim).norm <|
        (radial_eventually_disk θ).mono fun t ht => (disk_mem_iff.mp (hmap ht)).le
    have hnorm : ‖y‖ = α := le_antisymm hle hy
    refine ⟨y / (α : ℂ), circle_mem_iff.mpr ?_, fun M hM => ?_⟩
    · simp [Complex.norm_real, abs_of_pos hαpos, hnorm, ne_of_gt hαpos]
    · exact (hlim M hM).div_const _


private theorem dyadicRadius_tendsto : Tendsto TrRadialEstSpec.dyadicRadius atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
  · change Tendsto (fun m : ℕ => 1 - ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 1)
    simpa [inv_pow, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
  · exact sub_lt_self _ (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) _))

private theorem radius_liminf_of_dyadic {P Q : ℝ → ℝ} {K : ℝ}
    (hP : ∀ t, 0 ≤ P t)
    (hle : ∀ᶠ t in 𝓝[<] (1 : ℝ), P t ≤ K * Q t)
    (hd : Tendsto (Q ∘ TrRadialEstSpec.dyadicRadius) atTop (𝓝 0)) :
    liminf (fun t => (P t : EReal)) (𝓝[<] (1 : ℝ)) = 0 := by
  have hseq : Tendsto (P ∘ TrRadialEstSpec.dyadicRadius) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => (0 : ℝ)) (h := fun m => K * Q (TrRadialEstSpec.dyadicRadius m))
      tendsto_const_nhds (by simpa using hd.const_mul K)
      (Eventually.of_forall fun m => hP _)
    exact dyadicRadius_tendsto.eventually hle
  have hcoe : Tendsto (fun m => (P (TrRadialEstSpec.dyadicRadius m) : EReal)) atTop (𝓝 0) := by
    simpa using EReal.tendsto_coe.mpr hseq
  apply le_antisymm
  · rw [← hcoe.liminf_eq]
    exact dyadicRadius_tendsto.liminf_le_liminf_comp
  · exact le_liminf_of_le (h := Eventually.of_forall fun t => by exact_mod_cast hP t)

private theorem radial1_arg {a : ℂ} (ha : a ∈ unitCircle) :
    HiRadialWeightSpec.radialPoint 1 (Complex.arg a) = a := by
  simpa [HiRadialWeightSpec.radialPoint, circle_mem_iff.mp ha] using Complex.norm_mul_exp_arg_mul_I a

private theorem nontangential_unique {g : ℂ → ℂ} {a y w : ℂ} (ha : a ∈ unitCircle)
    (hy : nontangentialLimit g unitDisk a y) (hw : nontangentialLimit g unitDisk a w) :
    y = w := by
  rw [← radial1_arg ha] at hy hw
  exact tendsto_nhds_unique (nontangential_radial hy) (nontangential_radial hw)

private theorem planeCoveringRadius_nonneg (B : Set ℂ) (z : ℂ) :
    0 ≤ planeCoveringRadius B z := by
  classical
  unfold CoverdefsSpec.planeCoveringRadius
  split <;> positivity


private theorem simplyConnected_of_disk_pair {O : Set ℂ} {p q : ℂ → ℂ}
    (hp : D12Complex.BiholomorphicPair unitDisk O p q) :
    IsSimplyConnected O := by
  let e : unitDisk ≃ₜ O :=
    { toFun := fun w => ⟨p w, hp.2.2.1 w.2⟩
      invFun := fun w => ⟨q w, hp.2.2.2.1 w.2⟩
      left_inv := fun w => Subtype.ext (hp.2.2.2.2.1 w.2)
      right_inv := fun w => Subtype.ext (hp.2.2.2.2.2 w.2)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        apply continuousOn_iff_continuous_domRestrict.mp
        exact fun w hw => (hp.1.2 w hw).continuousAt.continuousWithinAt
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        apply continuousOn_iff_continuous_domRestrict.mp
        exact fun w hw => (hp.2.1.2 w hw).continuousAt.continuousWithinAt }
  have : SimplyConnectedSpace unitDisk := Lift.unitDisk_simplyConnected
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

set_option maxHeartbeats 800000 in
private theorem positiveSector_angularNull
    (sectorBoundary : fiberSectorBoundary_type)
    (boundaryTest : TrRadialSpec.radialBoundaryTest_type)
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    {α : ℝ} (hp : IsPositiveRescaledHistory h) (hα : α < h.α₀)
    {ψ φ : ℂ → ℂ} {ξ : ℂ} {r δ : ℝ} (hξ : ξ ∈ unitCircle)
    (hr : 0 < r) (hr₁ : r < 1) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hψ : D12Complex.BiholomorphicPair unitDisk (h.positiveComponent α) ψ φ)
    (hG : UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (h.F ∘ ψ))
    {v g : ℂ → ℂ} (hv : D12Complex.BiholomorphicPair unitDisk
      (HiSectorsSpec.annularSector ξ r δ) v g)
    (hgap : HasRescaledRelationGap h (h.positiveComponent α))
    (hcompare : ∀ (θ : ℝ) (y : ℂ), y ∈ disk 0 α →
      Tendsto (fun t : ℝ => h.F (ψ (v (HiRadialWeightSpec.radialPoint t θ)))) (𝓝[<] 1) (𝓝 y) →
      ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[<] 1,
        planeCoveringRadius h.kernel (ψ (v (HiRadialWeightSpec.radialPoint t θ))) ≤
          K * planeCoveringRadius (h.positiveComponent α) (ψ (v (HiRadialWeightSpec.radialPoint t θ)))) :
    angularNull {a ∈ outerArc ξ δ | ∃ y ∈ disk 0 α,
      nontangentialLimit (h.F ∘ ψ) unitDisk a y} := by
  let C := h.positiveComponent α
  let S := HiSectorsSpec.annularSector ξ r δ
  let U := ψ ∘ v
  have hSD : S ⊆ unitDisk := fun z hz => disk_mem_iff.mpr hz.2.1
  have hUC : MapsTo U unitDisk C := hψ.2.2.1.comp ((fun z hz => hSD (hv.2.2.1 hz)))
  have hOC : ψ '' S ⊆ C := fun _ ⟨a, ha, he⟩ => he ▸ hψ.2.2.1 (hSD ha)
  have hCB : C ⊆ h.kernel := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hVinj : InjOn v unitDisk := hv.2.2.2.2.1.injOn
  have hψinj : InjOn ψ unitDisk := hψ.2.2.2.2.1.injOn
  have hOpen : IsOpen (ψ '' S) := by
    have heq : ψ '' S = C ∩ φ ⁻¹' S := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hψ.2.2.1 (hSD hw), by simpa [hψ.2.2.2.2.1 (hSD hw)] using hw⟩
      · rintro ⟨hz, hz'⟩
        exact ⟨φ z, hz', hψ.2.2.2.2.2 hz⟩
    rw [heq]
    have hCopen : IsOpen C := hψ.2.1.1
    have hc : ContinuousOn φ C := fun a ha => (hψ.2.1.2 a ha).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hCopen hv.2.1.1
  have hInj : InjOn h.F (ψ '' S) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg ψ (hG.2 ha hb hab)
  have hImage : U '' unitDisk = ψ '' S := by
    change (ψ ∘ v) '' unitDisk = ψ '' S
    have hVimage : v '' unitDisk = S :=
      Subset.antisymm hv.2.2.1.image_subset
        (fun z hz => ⟨g z, hv.2.2.2.1 hz, hv.2.2.2.2.2 hz⟩)
    rw [image_comp, hVimage]
  have hpair : D12Complex.BiholomorphicPair unitDisk (ψ '' S) U (g ∘ φ) := by
    refine ⟨⟨hv.1.1, fun z hz =>
      (hψ.1.2 _ (hSD (hv.2.2.1 hz))).comp z (hv.1.2 z hz)⟩,
      ⟨hOpen, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact (hv.2.1.2 _ (by simpa only [hψ.2.2.2.2.1 (hSD ha)] using ha)).comp _
        (hψ.2.1.2 _ (hψ.2.2.1 (hSD ha)))
    · rw [mapsTo_iff_image_subset, hImage]
    · rintro _ ⟨a, ha, rfl⟩
      exact hv.2.2.2.1 (by simpa only [hψ.2.2.2.2.1 (hSD ha)] using ha)
    · intro z hz
      simpa only [U, Function.comp_apply, hψ.2.2.2.2.1 (hSD (hv.2.2.1 hz))] using
        hv.2.2.2.2.1 hz
    · rintro _ ⟨a, ha, rfl⟩
      simp only [U, Function.comp_apply, hψ.2.2.2.2.1 (hSD ha), hv.2.2.2.2.2 ha]
  let data : RadialData h :=
    { domain := ψ '' S
      subset_kernel := hOC.trans hCB
      simply_connected := simplyConnected_of_disk_pair hpair
      limit_univalent := ⟨⟨hOpen, fun z hz => hp.1.2.2.2.2.2.2.1.1.2 z (hCB (hOC hz))⟩, hInj⟩
      parametrization := U
      parametrization_univalent := ⟨⟨hv.1.1, fun z hz =>
        (hψ.1.2 _ (hSD (hv.2.2.1 hz))).comp z (hv.1.2 _ hz)⟩,
        hψinj.comp hVinj ((fun z hz => hSD (hv.2.2.1 hz)))⟩
      parametrization_image := hImage }
  obtain ⟨_, b, hb, hbI, _, hbNull, _, hae⟩ :=
    sectorBoundary C h.F ψ φ hψ ξ r δ hξ hr hr₁ hδ hδ₁ hG v g hv
  let A := {a ∈ outerArc ξ δ | ∃ y ∈ disk 0 α,
      nontangentialLimit (h.F ∘ ψ) unitDisk a y}
  have hA : A ⊆ outerArc ξ δ := fun _ ha => ha.1
  apply (hbNull A hA).mp
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hgapO : HasRescaledRelationGap h data.domain := by
    refine ⟨hOC.trans hCB, hgap.2.choose, hgap.2.choose_spec.1, ?_⟩
    intro j V a c hj ha hV hmap hrel
    exact hgap.2.choose_spec.2 j V a c hj ha (hV.trans hOC) (fun _ hz => hOC (hmap hz)) hrel
  have htest := boundaryTest data α (Or.inl hp) (fun _ => hα) hgapO
  filter_upwards [hae, htest] with θ hθ hgood hθA
  change Complex.exp ((θ : ℂ) * Complex.I) ∈ b '' A at hθA
  have hθA' : HiRadialWeightSpec.radialPoint 1 θ ∈ b '' A := by simpa [HiRadialWeightSpec.radialPoint] using hθA
  have hθE := image_mono hA hθA'
  obtain ⟨a, ha, hba⟩ := hθA'
  obtain ⟨a', ha', hba', x, hx, y, _, hFy, _, hux, hUy, _, hd⟩ :=
    hθ hθE
  have haa : a' = a := hbI ha' ha.1 (hba'.trans hba.symm)
  obtain ⟨w, hw, hFw⟩ := ha.2
  have hyw : y = w := nontangential_unique ha.1.1 (haa ▸ hFy) hFw
  have hy : y ∈ disk 0 α := hyw ▸ hw
  have hyRad := nontangential_radial hUy
  obtain ⟨K, hK⟩ := hcompare θ y hy hyRad
  have hfront := positiveComponent_limit_frontier hp.1.2.2.2.2.2.2.1.1 hx
    ((radial_eventually_disk θ).mono fun _ ht => hUC ht) hux hyRad hy
  apply hgood
  refine ⟨x, hfront, y, hux, hyRad, ?_, ?_⟩
  · let P := fun t => planeCoveringRadius h.kernel (U (HiRadialWeightSpec.radialPoint t θ)) *
        ‖deriv h.F (U (HiRadialWeightSpec.radialPoint t θ))‖
    let Q := fun t => planeCoveringRadius C (U (HiRadialWeightSpec.radialPoint t θ)) *
        ‖deriv h.F (U (HiRadialWeightSpec.radialPoint t θ))‖
    change liminf (fun t => (P t : EReal)) _ = 0
    apply radius_liminf_of_dyadic (P := P) (Q := Q) (K := K)
    · exact fun _ => mul_nonneg (planeCoveringRadius_nonneg _ _) (norm_nonneg _)
    · filter_upwards [hK] with t ht
      dsimp [P, Q, U]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    · exact hd.2
  · rw [hp.2.1]
    exact positive_inner_shift hp hα hy



/-- Restrict a pointed source cover to a uniform subdisk when its image
center stays close to an interior point of the target disk. -/
private theorem component_radius_near_target
    {B T : Set ℂ} {F : ℂ → ℂ} {α : ℝ} {y : ℂ}
    (hT : CoverdefsSpec.IsPlaneHyperbolic T)
    (hTc : IsPreconnected T) (hF : HolomorphicOn B F) (hFT : MapsTo F B T)
    (hΔ : disk 0 α ⊆ T) (hy : y ∈ disk 0 α)
    {C : Set ℂ} (hC : CoverdefsSpec.IsPlaneHyperbolic C)
    (hcomp : ∃ z₀, C = connectedComponentIn (B ∩ F ⁻¹' disk 0 α) z₀) :
    ∃ K : ℝ, ∃ V ∈ 𝓝 y, ∀ z ∈ C, F z ∈ V →
      planeCoveringRadius B z ≤ K * planeCoveringRadius C z := by
  obtain ⟨z₀, rfl⟩ := hcomp
  let C := connectedComponentIn (B ∩ F ⁻¹' disk 0 α) z₀
  have hCB : C ⊆ B := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  obtain ⟨q, hq⟩ := hT.2 y (hΔ hy)
  have hq' : RadiusSpec.PointedDiskCover (M := .plane) T y q := hq
  have hT_eq : connectedComponentIn T y = T :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (hTc.subset_connectedComponentIn (hΔ hy) (Subset.rfl))
  have hqcover : LiftSpec.HolomorphicCover (E := .plane) (B := .plane) unitDisk T q := by
    simpa only [hT_eq] using hq'.2.1
  have hqcont : ContinuousAt q 0 := (hq'.2.1.1.2 0 hzero).continuousAt
  have hNb : q ⁻¹' disk 0 α ∈ 𝓝 (0 : ℂ) :=
    hqcont (Metric.isOpen_ball.mem_nhds (show q 0 ∈ disk 0 α from hq'.2.2.symm ▸ hy))
  obtain ⟨ε, hε, hεq⟩ := Metric.mem_nhds_iff.mp hNb
  let ρ := min (ε / 8) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ₁ : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hρε : 3 * ρ ≤ ε := by
    have := min_le_left (ε / 8) (1 / 2 : ℝ)
    dsimp [ρ]
    linarith
  obtain ⟨η, hη, hηsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
  let D := Metric.ball y η
  have hDsc : IsSimplyConnected D := by
    let : ContractibleSpace D :=
      (convex_ball y η).contractibleSpace ⟨y, Metric.mem_ball_self hη⟩
    change SimplyConnectedSpace D
    infer_instance
  obtain ⟨W, g, _, hWD, hg0, hgH, hgW, _, _, hqg⟩ :=
    Lift.holomorphic_sheet (E := .plane) (B := .plane) hqcover (Metric.isOpen_ball : IsOpen D) hDsc
      (hηsub.trans hΔ) (Metric.mem_ball_self hη) hzero hq'.2.2
  have hgN : g ⁻¹' Metric.ball 0 ρ ∈ 𝓝 y :=
    ((hgH.2 y (Metric.mem_ball_self hη)).continuousAt)
      (show Metric.ball (0 : ℂ) ρ ∈ 𝓝 (g y) from hg0.symm ▸ Metric.ball_mem_nhds 0 hρ)
  refine ⟨ρ⁻¹, D ∩ g ⁻¹' Metric.ball 0 ρ,
    inter_mem (Metric.ball_mem_nhds y hη) hgN, ?_⟩
  intro z hz hyz
  by_cases hp : ∃ p, CoverdefsSpec.IsPlanePointedDiskCover B z p
  swap
  · have hzeroRadius : planeCoveringRadius B z = 0 := by
      unfold CoverdefsSpec.planeCoveringRadius
      rw [dite_eq_right hp]
    exact hzeroRadius ▸ mul_nonneg (inv_nonneg.mpr hρ.le) (planeCoveringRadius_nonneg C z)
  obtain ⟨p, hp'⟩ := hp
  have hpB : MapsTo p unitDisk B :=
    fun a ha => connectedComponentIn_subset _ _ (hp'.2.1.2.2.1.choose ha)
  have hFp : HolomorphicOn unitDisk (F ∘ p) :=
    ⟨Metric.isOpen_ball, fun w hw => (hF.2 _ (hpB hw)).comp w (hp'.2.1.1.2 w hw)⟩
  obtain ⟨L, hL, hLD, hL0, hLift, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := .plane) Lift.unitDisk_simplyConnected hqcover
      hFp (hFT.comp hpB) hzero (hWD (hgW hyz.1))
      (by simpa only [Function.comp_apply, hp'.2.2] using hqg hyz.1)
  have hClose (w : ℂ) (hw : w ∈ unitDisk) : dist (L w) (L 0) ≤ 2 * ‖w‖ := by
    have hmaps : MapsTo L unitDisk (Metric.closedBall (L 0) 2) := by
      intro a ha
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        have h₁ := disk_mem_iff.mp (hLD ha)
        have h₂ := disk_mem_iff.mp (hLD hzero)
        linarith)
    simpa [unitDisk, disk, dist_zero_right] using
      Complex.dist_le_div_mul_dist_of_mapsTo_ball
        (fun a ha => (hL.2 a ha).differentiableWithinAt) hmaps hw
  let P := fun a : ℂ => p ((ρ : ℂ) * a)
  have hscale (a : ℂ) (ha : a ∈ unitDisk) : ‖(ρ : ℂ) * a‖ < ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    simpa using mul_lt_mul_of_pos_left (disk_mem_iff.mp ha) hρ
  have hP0 : P 0 = z := by simpa [P] using hp'.2.2
  have hPD : MapsTo P unitDisk (B ∩ F ⁻¹' disk 0 α) := by
    intro a ha
    have hw : (ρ : ℂ) * a ∈ unitDisk := disk_mem_iff.mpr ((hscale a ha).trans hρ₁)
    refine ⟨hpB hw, ?_⟩
    change F (p ((ρ : ℂ) * a)) ∈ disk 0 α
    change (F ∘ p) ((ρ : ℂ) * a) ∈ disk 0 α
    rw [← hLift hw]
    apply hεq
    rw [Metric.mem_ball, dist_zero_right]
    have hLnorm : ‖L 0‖ < ρ := by
      rw [hL0]
      simpa [Metric.mem_ball, dist_zero_right] using hyz.2
    have hc := hClose _ hw
    rw [dist_eq_norm] at hc
    calc
      ‖L ((ρ : ℂ) * a)‖ ≤ ‖L ((ρ : ℂ) * a) - L 0‖ + ‖L 0‖ := norm_le_norm_sub_add _ _
      _ < 3 * ρ := by linarith [hscale a ha]
      _ ≤ ε := hρε
  have hPH : HolomorphicOn unitDisk P :=
    ⟨Metric.isOpen_ball, fun a ha =>
      (hp'.2.1.1.2 _ (disk_mem_iff.mpr ((hscale a ha).trans hρ₁))).comp a
        ((hasDerivAt_id a).const_mul (ρ : ℂ)).differentiableAt⟩
  have hPC : MapsTo P unitDisk C := by
    apply mapsTo_iff_image_subset.mpr
    rw [show C = connectedComponentIn (B ∩ F ⁻¹' disk 0 α) z from connectedComponentIn_eq hz]
    apply ((convex_ball (0 : ℂ) 1).isPreconnected.image P
      (fun a ha => (hPH.2 a ha).continuousAt.continuousWithinAt)).subset_connectedComponentIn
    · exact hP0 ▸ mem_image_of_mem P hzero
    · exact hPD.image_subset
  have hgreat := coveringRadius_isGreatest (M := .plane) hC hz
  have hder : ‖deriv P 0‖ = ρ * ‖deriv p 0‖ := by
    have hs := (hasDerivAt_id (0 : ℂ)).const_mul (ρ : ℂ)
    have hp0 : HasDerivAt p (deriv p 0) ((ρ : ℂ) * 0) := by
      simpa using (hp'.2.1.1.2 0 hzero).hasDerivAt
    have he := hp0.comp (0 : ℂ) hs
    change ‖deriv P 0‖ = ρ * ‖deriv p 0‖
    rw [show deriv P 0 = deriv p 0 * ((ρ : ℂ) * 1) from he.deriv]
    simp [mul_comm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hbound : ‖deriv P 0‖ ≤ planeCoveringRadius C z :=
    hgreat.2 ⟨P, hPH, hPC, hP0, rfl⟩
  have hrad : planeCoveringRadius B z = ‖deriv p 0‖ := (pointedDiskCover_radius (M := .plane) hp').1
  rw [hder, ← hrad] at hbound
  simpa [div_eq_inv_mul] using (le_div_iff₀ hρ).2 (by simpa [mul_comm] using hbound)


private theorem sector_direction_iff {ξ z : ℂ} {δ : ℝ}
    (hξ : ‖ξ‖ = 1) (hz : z ≠ 0) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    dist ((‖z‖⁻¹ : ℝ) • z) ξ < δ ↔
      |Complex.arg (z * (starRingEnd ℂ) ξ)| < Real.arccos (1 - δ ^ 2 / 2) := by
  let w := (‖z‖⁻¹ : ℝ) • z
  let ζ := z * (starRingEnd ℂ) ξ
  have hξ0 : ξ ≠ 0 := by intro he; simp [he] at hξ
  have hζ : ζ ≠ 0 := mul_ne_zero hz (by simpa using hξ0)
  have hzpos := norm_pos_iff.mpr hz
  have hnζ : ‖ζ‖ = ‖z‖ := by simp [ζ, hξ]
  have hnw : ‖w‖ = 1 := by
    rw [show w = (‖z‖⁻¹ : ℝ) • z from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzpos)]
    exact inv_mul_cancel₀ hzpos.ne'
  have hRe : (w * (starRingEnd ℂ) ξ).re = Real.cos (Complex.arg ζ) := by
    rw [Complex.cos_arg hζ, hnζ]
    change (((‖z‖⁻¹ : ℝ) • z) * (starRingEnd ℂ) ξ).re = ζ.re / ‖z‖
    rw [smul_mul_assoc]
    rw [Complex.smul_re, div_eq_inv_mul, smul_eq_mul]
  have hdist : dist w ξ ^ 2 = 2 - 2 * Real.cos (Complex.arg ζ) := by
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, hRe]
    norm_num [Complex.normSq_eq_norm_sq, hnw, hξ]
  let β := Real.arccos (1 - δ ^ 2 / 2)
  have hβ₀ : 0 < β := Real.arccos_pos.mpr (by nlinarith)
  have hβπ : β < Real.pi := Real.arccos_lt_pi.mpr (by nlinarith [sq_nonneg δ])
  have hcosβ : Real.cos β = 1 - δ ^ 2 / 2 :=
    Real.cos_arccos (by nlinarith) (by nlinarith)
  have ha : |ζ.arg| ∈ Icc (0 : ℝ) Real.pi :=
    ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg ζ).le, Complex.arg_le_pi ζ⟩⟩
  have hb : β ∈ Icc (0 : ℝ) Real.pi := ⟨hβ₀.le, hβπ.le⟩
  change dist w ξ < δ ↔ |ζ.arg| < β
  rw [← Real.strictAntiOn_cos.lt_iff_gt hb ha, Real.cos_abs, hcosβ]
  constructor <;> intro hh <;> nlinarith [dist_nonneg (x := w) (y := ξ)]

private theorem annularSector_disk_pair {ξ : ℂ} {r δ : ℝ}
    (hξ : ξ ∈ unitCircle) (hr : 0 < r) (hr₁ : r < 1) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ v g, D12Complex.BiholomorphicPair unitDisk (HiSectorsSpec.annularSector ξ r δ) v g := by
  let S := HiSectorsSpec.annularSector ξ r δ
  let β := Real.arccos (1 - δ ^ 2 / 2)
  have hβ₀ : 0 < β := Real.arccos_pos.mpr (by nlinarith)
  have hβπ : β < Real.pi := Real.arccos_lt_pi.mpr (by nlinarith)
  have hβhalf : β < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by nlinarith)
  have hnξ := circle_mem_iff.mp hξ
  have hmξ : ξ * (starRingEnd ℂ) ξ = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnξ]
  have hn (z : ℂ) : ‖z * (starRingEnd ℂ) ξ‖ = ‖z‖ := by simp [hnξ]
  have hzξ : ξ ≠ 0 := by intro he; simp [he] at hnξ
  let R := Complex.re ⁻¹' Ioo (Real.log r) 0 ∩ Complex.im ⁻¹' Ioo (-β) β
  have hRopen : IsOpen R :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hRv : Convex ℝ R :=
    ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)
  have hlr : Real.log r < 0 := Real.log_neg hr hr₁
  let c : ℂ := ((Real.log r / 2 : ℝ) : ℂ)
  have hc : c ∈ R := by
    change (Real.log r < Real.log r / 2 ∧ Real.log r / 2 < 0) ∧ -β < 0 ∧ 0 < β
    constructor <;> constructor <;> linarith
  have hRsc : IsSimplyConnected R := by
    let : ContractibleSpace R := hRv.contractibleSpace ⟨c, hc⟩
    change SimplyConnectedSpace R
    infer_instance
  have hRproper : R ≠ univ := by
    intro he
    have hh : (1 : ℂ) ∈ R := he ▸ trivial
    exact (show ¬ (1 : ℝ) < 0 by norm_num) hh.1.2
  obtain ⟨F, hF, _⟩ := D12Complex.RiemannMapping.normalized_riemann_mapping R
    ⟨⟨c, hc⟩, hRopen, hRv.isPreconnected⟩ hRsc hRproper c hc
  obtain ⟨G, hG⟩ := hF.1
  let J := fun w : ℂ => Complex.exp w * ξ
  let L := fun z : ℂ => Complex.log (z * (starRingEnd ℂ) ξ)
  have hLmap : MapsTo L S R := by
    intro z hz
    have hz' : z ≠ 0 := norm_pos_iff.mp (hr.trans hz.1)
    have hwarg := (sector_direction_iff hnξ hz' hδ hδ₁).mp hz.2.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Real.log r < (L z).re
      rw [Complex.log_re, hn]
      exact Real.log_lt_log hr hz.1
    · change (L z).re < 0
      rw [Complex.log_re, hn]
      exact Real.log_neg (norm_pos_iff.mpr hz') hz.2.1
    · change -β < (L z).im ∧ (L z).im < β
      simpa only [L, Complex.log_im] using abs_lt.mp hwarg
  have hJnorm (w : ℂ) : ‖J w‖ = Real.exp w.re := by simp [J, hnξ, Complex.norm_exp]
  have hrot (w : ℂ) : J w * (starRingEnd ℂ) ξ = Complex.exp w := by
    simp [J, mul_assoc, hmξ]
  have hLJ : LeftInvOn L J R := by
    intro w hw
    change Complex.log (J w * (starRingEnd ℂ) ξ) = w
    rw [hrot]
    exact Complex.log_exp ((neg_lt_neg hβπ).trans hw.2.1) (hw.2.2.le.trans hβπ.le)
  have hJmap : MapsTo J R S := by
    intro w hw
    have hJ0 : J w ≠ 0 := mul_ne_zero (Complex.exp_ne_zero w) hzξ
    refine ⟨?_, ?_, (sector_direction_iff hnξ hJ0 hδ hδ₁).mpr ?_⟩
    · rw [hJnorm, ← Real.exp_log hr]
      exact Real.exp_lt_exp.mpr hw.1.1
    · rw [hJnorm, ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hw.1.2
    · have hh := congrArg Complex.im (hLJ hw)
      simp only [L, Complex.log_im] at hh
      rw [hh]
      exact abs_lt.mpr hw.2
  have hJL : RightInvOn L J S := by
    intro z hz
    have hz' : z ≠ 0 := norm_pos_iff.mp (hr.trans hz.1)
    have hzstar : (starRingEnd ℂ) ξ ≠ 0 := by simpa using hzξ
    change Complex.exp (Complex.log (z * (starRingEnd ℂ) ξ)) * ξ = z
    rw [Complex.exp_log (mul_ne_zero hz' hzstar), mul_assoc, mul_comm ((starRingEnd ℂ) ξ), hmξ, mul_one]
  have hSopen : IsOpen S := by
    have hcont : ContinuousOn (fun z : ℂ => dist ((‖z‖⁻¹ : ℝ) • z) ξ) {0}ᶜ :=
      fun z hz => by
        have hh : ContinuousAt (fun w : ℂ => (‖w‖⁻¹ : ℝ) • w) z :=
          (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz)).smul continuousAt_id
        have hd : ContinuousAt (fun w : ℂ => dist ((‖w‖⁻¹ : ℝ) • w) ξ) z :=
          hh.dist continuousAt_const
        exact hd.continuousWithinAt
    have ha := hcont.isOpen_inter_preimage isOpen_compl_singleton (isOpen_Iio : IsOpen (Iio δ))
    have heq : S = ((norm : ℂ → ℝ) ⁻¹' Ioo r 1) ∩
        ({0}ᶜ ∩ (fun z : ℂ => dist ((‖z‖⁻¹ : ℝ) • z) ξ) ⁻¹' Iio δ) := by
      ext z
      constructor
      · intro hz
        exact ⟨⟨hz.1, hz.2.1⟩, norm_pos_iff.mp (hr.trans hz.1), hz.2.2⟩
      · rintro ⟨h₁, _, h₂⟩
        exact ⟨h₁.1, h₁.2, h₂⟩
    rw [heq]
    exact (isOpen_Ioo.preimage continuous_norm).inter ha
  have hLH : HolomorphicOn S L := by
    refine ⟨hSopen, fun z hz => ?_⟩
    have hz0 : z * (starRingEnd ℂ) ξ ≠ 0 :=
      mul_ne_zero (norm_pos_iff.mp (hr.trans hz.1)) (by simpa using hzξ)
    have harg : |(z * (starRingEnd ℂ) ξ).arg| < Real.pi / 2 :=
      ((sector_direction_iff hnξ (norm_pos_iff.mp (hr.trans hz.1)) hδ hδ₁).mp hz.2.2).trans hβhalf
    have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.mp harg)
    have hRe : 0 < (z * (starRingEnd ℂ) ξ).re := by
      rw [Complex.cos_arg hz0] at hcos
      exact (div_pos_iff.mp hcos).resolve_right (fun h => (norm_nonneg _).not_gt h.2) |>.1
    have hd : DifferentiableAt ℂ (fun w : ℂ => w * (starRingEnd ℂ) ξ) z :=
      differentiableAt_id.mul_const _
    exact (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hRe))).comp z hd
  have hJR : D12Complex.BiholomorphicPair R S J L :=
    ⟨⟨hRopen, fun _ _ => Complex.differentiableAt_exp.mul_const _⟩,
      hLH, hJmap, hLmap, hLJ, hJL⟩
  exact ⟨J ∘ G, F ∘ L, D12Complex.ClassicalDomains.biholomorphicPair_comp
    ⟨hG.2.1, hG.1, hG.2.2.2.1, hG.2.2.1, hG.2.2.2.2.2, hG.2.2.2.2.1⟩ hJR⟩

private theorem angularNull_countable {A : Set ℂ} (hA : A.Countable) :
    angularNull A := by
  apply Set.Countable.measure_zero
  have hi : Function.Injective (fun t : ℝ => (t : ℂ) * Complex.I) :=
    fun _ _ he => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he)
  exact hA.preimage_cexp.preimage hi

private theorem ae_norm_ge_of_local_angularNull {G : ℂ → ℂ} {α : ℝ}
    {ι : Type} (ξ : ι → ℂ) (δ : ι → ℝ) {E : Set ℂ} (hE : E.Countable)
    (hcover : unitCircle ⊆ E ∪ ⋃ i, outerArc (ξ i) (δ i))
    (hnull : ∀ i, angularNull {a ∈ outerArc (ξ i) (δ i) | ∃ y ∈ disk 0 α,
      nontangentialLimit G unitDisk a y}) :
    ∀ᵐ θ : ℝ ∂volume, ∀ y, nontangentialLimit G unitDisk (HiRadialWeightSpec.radialPoint 1 θ) y → α ≤ ‖y‖ := by
  obtain ⟨T, hT, hUnion⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i => Metric.ball (ξ i) (δ i))
    (fun _ => Metric.isOpen_ball)
  have : Countable T := hT.to_subtype
  let bd := fun i : T => {a ∈ outerArc (ξ i.1) (δ i.1) | ∃ y ∈ disk 0 α,
      nontangentialLimit G unitDisk a y}
  have hbad (i : T) : ∀ᵐ θ : ℝ ∂volume, HiRadialWeightSpec.radialPoint 1 θ ∉ bd i := by
    simpa [HiRadialWeightSpec.radialPoint, bd] using
      (measure_eq_zero_iff_ae_notMem.mp (hnull i.1))
  have hex : ∀ᵐ θ : ℝ ∂volume, HiRadialWeightSpec.radialPoint 1 θ ∉ E := by
    simpa [HiRadialWeightSpec.radialPoint] using (measure_eq_zero_iff_ae_notMem.mp (angularNull_countable hE))
  filter_upwards [ae_all_iff.mpr hbad, hex] with θ hθ hθE y hy
  by_contra! hlt
  have hθC : HiRadialWeightSpec.radialPoint 1 θ ∈ unitCircle :=
    circle_mem_iff.mpr (by simp [norm_radial])
  have hθarc := (hcover hθC).resolve_left hθE
  obtain ⟨i, hi⟩ := mem_iUnion.mp hθarc
  have hθball : HiRadialWeightSpec.radialPoint 1 θ ∈ ⋃ i, Metric.ball (ξ i) (δ i) :=
    mem_iUnion.mpr ⟨i, hi.2⟩
  rw [← hUnion] at hθball
  obtain ⟨j, hj⟩ := mem_iUnion.mp hθball
  obtain ⟨hjT, hjball⟩ := mem_iUnion.mp hj
  exact hθ ⟨j, hjT⟩ ⟨⟨hθC, hjball⟩, y, disk_mem_iff.mpr hlt, hy⟩



open private inverse_pair_cover from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
private theorem hyperbolic_of_disk_pair {C : Set ℂ} {ψ φ : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk C ψ φ) :
    CoverdefsSpec.IsPlaneHyperbolic C := by
  refine ⟨hψ.2.1.1, fun z hz => ?_⟩
  let a := φ z
  have ha : a ∈ unitDisk := hψ.2.2.2.1 hz
  have hm := D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
  let q := ψ ∘ D12Complex.DiskPhiInv a
  let g := D12Complex.DiskPhi a ∘ φ
  have hq : LiftSpec.HolomorphicCover (E := .plane) (B := .plane) unitDisk C q :=
    inverse_pair_cover (g := g)
      ⟨hm.2.1.1, fun w hw => (hψ.1.2 _ (hm.2.2.2.1 hw)).comp w (hm.2.1.2 _ hw)⟩
      ⟨hψ.2.1.1, fun w hw => (hm.1.2 _ (hψ.2.2.2.1 hw)).comp w (hψ.2.1.2 _ hw)⟩
      (hψ.2.2.1.comp hm.2.2.2.1)
      (hm.2.2.1.comp hψ.2.2.2.1)
      (fun w hw => by
        simpa only [g, q, Function.comp_apply, hψ.2.2.2.2.1 (hm.2.2.2.1 hw)] using hm.2.2.2.2.2 hw)
      (fun w hw => by
        simp only [g, q, Function.comp_apply, hm.2.2.2.2.1 (hψ.2.2.2.1 hw), hψ.2.2.2.2.2 hw])
  have hconn : IsPreconnected C :=
    (simplyConnected_of_disk_pair hψ).isPathConnected.isConnected.isPreconnected
  refine ⟨q, hz, ?_, ?_⟩
  · rw [hconn.connectedComponentIn hz]
    exact hq
  · simp [q, D12Complex.DiskPhiInv, a, hψ.2.2.2.2.2 hz]

/-- The global boundary conclusion, given the source and target covering
geometry and a conformally parametrized sector cover. -/
private theorem positiveInner_of_sector_cover
    (sectorBoundary : fiberSectorBoundary_type)
    (fiberBoundary : rescaledFiberBoundary_type)
    (relationGap : rescaledComponentRelationGap_type)
    (boundaryTest : TrRadialSpec.radialBoundaryTest_type)
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    {α : ℝ} (hp : IsPositiveRescaledHistory h) (hα₀ : ‖h.F 0‖ < α) (hα : α < h.α₀)
    {ψ φ : ℂ → ℂ} (hψ : D12Complex.BiholomorphicPair unitDisk (h.positiveComponent α) ψ φ)
    {T : Set ℂ} (hT : CoverdefsSpec.IsPlaneHyperbolic T) (hTc : IsPreconnected T)
    (hFT : MapsTo h.F h.kernel T) (hΔ : disk 0 α ⊆ T)
    {ι : Type} {E : Set ℂ} (hE : E.Countable)
    (ξ : ι → ℂ) (r δ : ι → ℝ)
    (hcover : unitCircle ⊆ E ∪ ⋃ i, outerArc (ξ i) (δ i))
    (hcharts : ∀ i, ξ i ∈ unitCircle ∧ 0 < r i ∧ r i < 1 ∧
      0 < δ i ∧ δ i < 1 ∧
      UnivalentOn (HiSectorsSpec.annularSector (ξ i) (r i) (δ i)) (h.F ∘ ψ) ∧
      ∃ v g, D12Complex.BiholomorphicPair unitDisk
        (HiSectorsSpec.annularSector (ξ i) (r i) (δ i)) v g) :
    let G := fun z => h.F (ψ z) / (α : ℂ)
    HolomorphicOn unitDisk G ∧ MapsTo G unitDisk unitDisk ∧
      ∀ᵐ θ : ℝ ∂volume, ∃ w ∈ unitCircle,
        nontangentialLimit G unitDisk (HiRadialWeightSpec.radialPoint 1 θ) w := by
  have hargs : h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀ :=
    fun _ => ⟨hα₀, hα⟩
  have hgap : HasRescaledRelationGap h (h.positiveComponent α) := by
    have hg := relationGap (h := h) α (Or.inl hp) hargs
    dsimp only at hg
    rwa [hp.2.1] at hg
  have hnone := ae_norm_ge_of_local_angularNull (G := h.F ∘ ψ) (α := α) ξ δ hE hcover
  have hlocal (i : ι) : angularNull {a ∈ outerArc (ξ i) (δ i) | ∃ y ∈ disk 0 α,
      nontangentialLimit (h.F ∘ ψ) unitDisk a y} := by
    obtain ⟨hi, hr, hr₁, hδ, hδ₁, huniv, v, g, hv⟩ := hcharts i
    apply positiveSector_angularNull sectorBoundary boundaryTest hp hα
      hi hr hr₁ hδ hδ₁ hψ huniv hv hgap
    intro θ y hy hlim
    obtain ⟨K, V, hV, hcomp⟩ := component_radius_near_target hT hTc
      hp.1.2.2.2.2.2.2.1.1 hFT hΔ hy (hyperbolic_of_disk_pair hψ) ⟨0, rfl⟩
    refine ⟨K, ?_⟩
    filter_upwards [radial_eventually_disk θ, hlim.eventually hV] with t ht hFv
    exact hcomp _ (hψ.2.2.1 (disk_mem_iff.mpr (hv.2.2.1 ht).2.1)) hFv
  have hboundary := fiberBoundary (h := h) α (Or.inl hp) hargs
  have hψ' : D12Complex.BiholomorphicPair unitDisk
      (HiActionSpec.rescaledFiberDomain_value h α) ψ φ := by
    simpa [HiActionSpec.rescaledFiberDomain_value, hp.2.1] using hψ
  apply inner_of_boundary_limits hp hα₀ hψ
  filter_upwards [hnone hlocal, hboundary ψ φ hψ'] with θ hθ hlim
  obtain ⟨_, _, y, _, hy⟩ := hlim
  exact ⟨y, hθ y hy, hy⟩


open KerneldefsSpec KernelDistanceSpec CoverdefsSpec
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private scaledChart_continuous scaledChart_surjective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance
open private level_mem_family iterate_maps_level excludes_hausdorff_limit
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
open private positive_target_radius_tendsto full_prefix_limit rescaledKernel_domain
  terminalChart_injective prefix_holomorphic rescaledLimit_nonconstant rescaled_prefix_link
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private localCoverage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

/-- A spherical Hausdorff limit along the same ultrafilter as the prefix limit. -/
private theorem target_complement_limit {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (hp : IsPositiveRescaledHistory h) :
    ∃ E : Set S, IsClosed E ∧ TendstoSphericalHausdorff (freeFilter u)
      (fun n => scaledComplement h.targetCoord h.targetPhase h.q (h.r n)
        ((h.levels.history n).level 0)) E := by
  classical
  let := sphericalSpace
  let U := fun n => (h.levels.history n).level 0
  let G := fun n => scaledComplement h.targetCoord h.targetPhase h.q (h.r n) (U n)
  obtain ⟨⟨σ, hσ, htrip⟩, l, b, hl, hb, hthick⟩ := h.levels.uniform_thickness
  have ho (n) : IsOpen (U n) := (hthick _ (level_mem_family h.levels n 0)).1
  have hn (n) : (U n)ᶜ.Nonempty := by
    obtain ⟨x, hx, _⟩ := htrip _ (level_mem_family h.levels n 0)
    exact ⟨x, hx⟩
  let Gc (n : ℕ) : TopologicalSpace.NonemptyCompacts S :=
    if hs : 0 < h.r n then
      { carrier := G n
        isCompact' := ((ho n).isClosed_compl.preimage
          (scaledChart_continuous h.targetCoord h.targetPhase h.q hs)).isCompact
        nonempty' := (hn n).preimage (scaledChart_surjective h.targetCoord h.targetPhase h.q hs) }
    else ⊤
  let Uc := (u.val.map Gc)
  let E := Uc.lim
  have hGc : Tendsto Gc (freeFilter u) (𝓝 E) := by
    change Filter.map Gc ↑u.val ≤ 𝓝 E
    rw [← Ultrafilter.coe_map]
    exact Uc.le_nhds_lim
  refine ⟨(E : Set S), E.isCompact.isClosed, ?_⟩
  intro ε hε
  obtain ⟨l', b', ht⟩ := hp.1.2.2.2.2.2.1
  filter_upwards [Metric.tendsto_nhds.mp hGc ε hε, ht] with n hdist ht
  have hG : (Gc n : Set S) = G n := by
    simp only [Gc, dite_eq_left ht.2.2.2.1]
    rfl
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, hG] at hdist
  have hfinite : Metric.hausdorffEDist (G n) (E : Set S) ≠ ⊤ := by
    rw [← hG]
    exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Gc n).nonempty E.nonempty (Gc n).isCompact.isBounded E.isCompact.isBounded
  change (∀ a ∈ G n, ∃ b ∈ (E : Set S), sphericalDist a b < ε) ∧
    (∀ b ∈ (E : Set S), ∃ a ∈ G n, sphericalDist b a < ε)
  constructor
  · intro a ha
    simpa only [sphericalSpace_dist] using
      Metric.exists_dist_lt_of_hausdorffDist_lt ha hdist hfinite
  · intro b hb
    obtain ⟨a, ha, hab⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hb hdist hfinite
    exact ⟨a, ha, by rwa [← sphericalSpace_dist, dist_comm]⟩

/-- The pointed target kernel is hyperbolic and contains the target disk and
the locally uniform terminal limit on the whole source kernel. -/
private theorem positive_target_kernel {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {α : ℝ} (hp : IsPositiveRescaledHistory h)
    (hα₀ : ‖h.F 0‖ < α) (hα : α < h.α₀) :
    ∃ T : Set ℂ, IsPlaneHyperbolic T ∧ IsPreconnected T ∧
      MapsTo h.F h.kernel T ∧ disk 0 α ⊆ T := by
  have : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨E, hE, hlim⟩ := target_complement_limit hp
  let U := fun n => (h.levels.history n).level 0
  let G := fun n => scaledComplement h.targetCoord h.targetPhase h.q (h.r n) (U n)
  let e := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨a, b, ht⟩ := hp.1.2.2.2.2.2.1
  obtain ⟨n, htn⟩ := ht.exists
  have hn (k : ℕ) : ∃ n, HiTargetDefsSpec.IsTransferTarget f (U n) h.targetCoord
      h.targetPhase h.q (h.r n) h.α₀ a b ∧ dist (h.r n) 0 < e k ∧
      (∀ x ∈ G n, ∃ y ∈ E, sphericalDist x y < e k) ∧
      (∀ y ∈ E, ∃ x ∈ G n, sphericalDist y x < e k) :=
    (ht.and ((Metric.tendsto_nhds.mp (positive_target_radius_tendsto hp) _ (he k)).and
      (hlim _ (he k)))).exists
  choose τ hτ using hn
  have hfamily : IsUniformlyThick (range (U ∘ τ)) := by
    obtain ⟨⟨σ, hσ, htrip⟩, l, m, hl, hm, hU⟩ := h.levels.uniform_thickness
    have hmemb : range (U ∘ τ) ⊆
        range (fun p : ℕ × ℕ => LeveldefsSpec.levelDomain f (h.levels.history p.1).seed p.2) := by
      rintro V ⟨k, rfl⟩
      exact level_mem_family h.levels (τ k) 0
    exact ⟨⟨σ, hσ, fun V hv => htrip V (hmemb hv)⟩, l, m, hl, hm,
      fun V hv => hU V (hmemb hv)⟩
  have htarget (k) := (hτ k).1
  have hq (k) : h.q ∈ U (τ k) := by
    obtain ⟨_, _, hcoord, _, hαpos, _, _, _, _, hball, _⟩ := htarget k
    have hz : (0 : ℂ) ∈ Metric.closedBall 0 (4 * h.α₀) :=
      Metric.mem_closedBall_self (by positivity)
    have hmem := hball (mem_image_of_mem _ hz)
    simpa only [DiskSpec.A, mul_zero, rotationAt_center _ _ _ hcoord] using hmem
  obtain ⟨_, _, _, _, _, ha, hb, _, _, _, _⟩ := htn
  have hsc : PointedScales (U ∘ τ) (fun _ => h.q) (h.r ∘ τ) (fun _ => h.targetCoord) := by
    refine ⟨hfamily, ?_, ?_, a, b, ha, hb, Eventually.of_forall fun k => ?_⟩
    · intro k
      obtain ⟨_, _, hcoord, hr, _, _, _, _, _, _, _⟩ := htarget k
      exact ⟨hq k, hcoord, hr⟩
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [he0.eventually_lt_const hε] with k hk
      exact (hτ k).2.1.trans hk
    · obtain ⟨_, _, _, _, _, _, _, hlo, hhi, _, _⟩ := htarget k
      exact ⟨hlo, hhi⟩
  have hlim' : TendstoSphericalHausdorff atTop (G ∘ τ) E := by
    intro ε hε
    filter_upwards [he0.eventually_lt_const hε] with k hk
    constructor
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := (hτ k).2.2.1 x hx
      exact ⟨y, hy, hxy.trans hk⟩
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := (hτ k).2.2.2 y hy
      exact ⟨x, hx, hyx.trans hk⟩
  have hgeom := pointedLimits _ _ _ _ (fun _ => h.targetPhase) E hsc hE hlim'
  have hD : disk 0 α ⊆ planeComplement E := by
    intro z hz
    apply excludes_hausdorff_limit (Metric.isOpen_ball.mem_nhds hz) hlim
    filter_upwards [ht] with n htn z hz
    rw [← scaledDomain_eq_planeComplement]
    have hz' := disk_mem_iff.mp hz
    obtain ⟨_, _, _, _, _, _, _, _, _, hball, _⟩ := htn
    exact hball ⟨z, by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_nonneg (h.F 0)], rfl⟩
  let L := freeFilter u
  let D := fun n => h.sourceChart n ⁻¹' (h.levels.history n).level (h.levels.history n).length ∩
    h.prefixDomain 0 n
  have hB := rescaledKernel_domain hp.1
  have hK := hp.1.2.2.2.1
  have hpre := full_prefix_limit hp.1
  have hcompact : EventuallyContainsCompacts L
      (fun n => h.sourceChart n ⁻¹' (h.levels.history n).level (h.levels.history n).length)
      h.kernel := by
    convert eventuallyContainsCompacts_pointedKernel hK.1 hK.2.1 hK.2.2 using 1
    · funext n
      exact scaledDomain_eq_planeComplement _ _ _ _ _
    · rfl
  have hopen : ∀ᶠ n in L, IsOpen (h.sourceChart n ⁻¹'
      (h.levels.history n).level (h.levels.history n).length) := by
    obtain ⟨_, l, m, hl, hm, hU⟩ := h.levels.uniform_thickness
    filter_upwards [hp.1.2.2.1.choose_spec.2.2] with n hn
    exact (hU _ (level_mem_family h.levels n _)).1.preimage (by
      have hc := scaledChart_continuous h.sourceCoord h.sourcePhase
        (h.levels.history n).source hn.2
      exact hc.comp D12Complex.continuous_sphereFinite)
  have hconv : CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane)
      L D (h.prefix 0) h.kernel h.F := by
    refine ⟨hB.1, ?_, ⟨fun K hKc hKs => ?_, hpre.2⟩⟩
    · filter_upwards [hopen, terminalChart_injective hp.1] with n ho hi
      have hf := prefix_holomorphic 0 hi
      exact holomorphic_restrict hf (ho.inter hf.1) inter_subset_right
    · filter_upwards [hcompact K hKc hKs, hpre.1 K hKc hKs] with n hn hn'
      exact subset_inter hn hn'
  have hF : MapsTo h.F h.kernel (planeComplement E) := by
    intro z hz
    obtain ⟨V, hV, hlocal⟩ := localCoverage hconv (rescaledLimit_nonconstant hp.1) hz
      (univ_mem : (univ : Set ℂ) ∈ 𝓝 z)
    apply excludes_hausdorff_limit hV hlim
    filter_upwards [hlocal] with n hn w hw
    obtain ⟨x, hx, rfl⟩ := hn hw
    rw [← scaledDomain_eq_planeComplement]
    have hQ : h.terminalChart n = A h.targetCoord h.targetPhase h.q (h.r n) := by
      simp [HiRescaledSpec.RescaledHistory.terminalChart, hp.2.1, HiRescaledSpec.RescaledHistory.referenceChart]
    change A h.targetCoord h.targetPhase h.q (h.r n) (h.prefix 0 n x) ∈ U n
    rw [← hQ, rescaled_prefix_link hx.1.2]
    simpa [HiRescaledSpec.RescaledHistory.physicalPrefix, U] using
      iterate_maps_level (h.levels.history n) (i := 0) (Nat.zero_le _) hx.1.1
  have h0 : (0 : ℂ) ∈ h.kernel := mem_connectedComponentIn hK.2.1
  have hF0 : h.F 0 ∈ disk 0 α := disk_mem_iff.mpr hα₀
  have hFc : ContinuousOn h.F h.kernel :=
    fun z hz => (hp.1.2.2.2.2.2.2.1.1.2 z hz).continuousAt.continuousWithinAt
  have hcon : IsPreconnected (h.F '' h.kernel ∪ disk 0 α) :=
    IsPreconnected.union' ⟨h.F 0, mem_image_of_mem _ h0, hF0⟩
      (hB.2.isPreconnected.image h.F hFc) (convex_ball (0 : ℂ) α).isPreconnected
  have hh := hcon.subset_connectedComponentIn
    (mem_union_right _ (Metric.mem_ball_self (x := (0 : ℂ)) ((norm_nonneg _).trans_lt hα₀)))
    (union_subset hF.image_subset hD)
  exact ⟨pointedKernel E, hgeom.2.2.1, hgeom.2.1.2.2,
    fun z hz => hh (mem_union_left _ (mem_image_of_mem _ hz)),
    fun z hz => hh (mem_union_right _ hz)⟩

open private plane_holomorphic_analytic derivative_regular_degree from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation

/-- The zero-lag continuation gives an affine symmetry taking one regular
preimage to another. -/
private theorem regular_fiber_affine
    (zeroLag : rescaledZeroLagRelation_automorphism_type)
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    {α : ℝ} (hp : IsPositiveRescaledHistory h) (hα₀ : ‖h.F 0‖ < α)
    (hα : α < h.α₀) {x y : ℂ}
    (hx : x ∈ h.positiveComponent α) (hy : y ∈ h.positiveComponent α)
    (hx' : deriv h.F x ≠ 0) (hy' : deriv h.F y ≠ 0) (hxy : h.F x = h.F y) :
    ∃ a : ℝ, ∃ b : ℂ, (a, b) ∈ HiActionSpec.affineFiberGroup_value
      (h.positiveComponent α) h.F ∧ (a : ℂ) * x + b = y := by
  let C := h.positiveComponent α
  have hCB : C ⊆ h.kernel := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hF := hp.1.2.2.2.2.2.2.1.1
  have hnon := rescaledLimit_nonconstant hp.1
  have hC : IsOpen C := by
    apply IsOpen.connectedComponentIn
    exact (ContinuousOn.isOpen_inter_preimage
      (fun z hz => (hF.2 z hz).continuousAt.continuousWithinAt)
      hF.1 Metric.isOpen_ball)
  obtain ⟨rx, X, px, qx, _, _, hX, hXB, hpx, _, hpowX, _⟩ :=
    YeChenII.Germs.power_normal_form (M := .plane) (N := .plane) () () hF hnon
      (hCB hx) trivial trivial
  obtain ⟨ry, Y, py, qy, hry, _, hY, hYB, hpy, hpy0, hpowY, _⟩ :=
    YeChenII.Germs.power_normal_form (M := .plane) (N := .plane) () () hF hnon
      (hCB hy) trivial trivial
  have hdx := derivative_regular_degree hF hnon (hCB hx) hx'
  have hdy := derivative_regular_degree hF hnon (hCB hy) hy'
  have hXeq (z) (hz : z ∈ X) : h.F z - h.F x = px z := by
    have he := hpowX z hz
    change h.F z - h.F x = px z ^ GermSpec.degree (M := .plane) (N := .plane) h.F x at he
    rwa [hdx, pow_one] at he
  have hYeq (z) (hz : z ∈ Y) : h.F z - h.F y = py z := by
    have he := hpowY z hz
    change h.F z - h.F y = py z ^ GermSpec.degree (M := .plane) (N := .plane) h.F y at he
    rwa [hdy, pow_one] at he
  let g := fun z => h.F z - h.F y
  let T := qy ∘ g
  have hgx : g x = 0 := sub_eq_zero.mpr hxy
  have hTx : T x = y := by
    change qy (g x) = y
    rw [hgx, ← hpy0]
    exact hpy.2.2.2.2.1 hY
  have hgA (z : ℂ) (hz : z ∈ h.kernel) : AnalyticAt ℂ g z :=
    (plane_holomorphic_analytic hF z hz).sub analyticAt_const
  have hg : ContinuousAt g x := (hgA x (hCB hx)).continuousAt
  have hq : AnalyticAt ℂ qy (g x) :=
    plane_holomorphic_analytic hpy.2.1 _ (hgx ▸ Metric.mem_ball_self hry)
  have hTc : ContinuousAt T x := hq.continuousAt.comp hg
  have hreg : ∀ᶠ z in 𝓝 y, z ∈ C ∧ deriv h.F z ≠ 0 :=
    (show ∀ᶠ z in 𝓝 y, z ∈ C from hC.mem_nhds hy).and
      (((plane_holomorphic_analytic hF y (hCB hy)).deriv.continuousAt).eventually_ne hy')
  have hpatch : ∀ᶠ z in 𝓝 x, (z ∈ C ∧ z ∈ X) ∧
      g z ∈ Metric.ball 0 ry ∧ T z ∈ C ∧ deriv h.F (T z) ≠ 0 := by
    refine ((show ∀ᶠ z in 𝓝 x, z ∈ C from hC.mem_nhds hx).and (hpx.1.1.mem_nhds hX)).and ?_
    exact (hg.eventually (hgx ▸ Metric.ball_mem_nhds 0 hry)).and (hTc.eventually (hTx ▸ hreg))
  obtain ⟨r, hr, hV⟩ := Metric.nhds_basis_ball.mem_iff.mp hpatch
  let V := Metric.ball x r
  have hmaps : MapsTo T V C := fun z hz => (hV hz).2.2.1
  have hVsub : V ⊆ C := fun z hz => (hV hz).1.1
  have hT : UnivalentOn V T := by
    refine ⟨⟨Metric.isOpen_ball, fun z hz => ?_⟩, ?_⟩
    · exact (hpy.2.1.2 _ (hV hz).2.1).comp z (hgA z (hCB (hVsub hz))).differentiableAt
    · intro z hz w hw he
      have hgw := hpy.2.2.2.2.2.injOn (hV hz).2.1 (hV hw).2.1 he
      have hFzw : h.F z = h.F w := sub_left_inj.mp hgw
      apply hpx.2.2.2.2.1.injOn (hV hz).1.2 (hV hw).1.2
      rw [← hXeq z (hV hz).1.2, ← hXeq w (hV hw).1.2, hFzw]
  have hEq : EqOn h.F (h.F ∘ T) V := by
    intro z hz
    have hYz := hpy.2.2.2.1 (hV hz).2.1
    have he := hYeq (T z) hYz
    rw [show py (T z) = g z from hpy.2.2.2.2.2 (hV hz).2.1] at he
    exact (sub_left_inj.mp he).symm
  have hrel : IsRescaledLocalRelation (HiRescaledSpec.RescaledLag.zero h) V T :=
    ⟨⟨x, r, hr, rfl⟩, hVsub.trans hCB, hT,
      fun z hz => ⟨hCB (hmaps hz), (hV hz).2.2.2⟩, h.F, hp.1.2.2.2.2.2.2.1, hEq⟩
  have hsym := zeroLag (h := h) α (Or.inl hp) (fun _ => ⟨hα₀, hα⟩) (V := V) (T := T)
  dsimp only at hsym
  rw [hp.2.1] at hsym
  obtain ⟨a, b, ha, hab, himage, hsame⟩ := hsym hrel hVsub hmaps
  exact ⟨a, b, ⟨ha, himage, hsame⟩, (hab (Metric.mem_ball_self hr)).symm.trans hTx⟩

/-- Excluding distinct pairs of regular preimages on an open set excludes
all distinct pairs there. -/
private theorem injOn_of_regular_fibers {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (hh : HasRescaledHistory h) {S : Set ℂ}
    (hS : IsOpen S) (hSB : S ⊆ h.kernel)
    (hreg : ∀ x ∈ S, ∀ y ∈ S, deriv h.F x ≠ 0 → deriv h.F y ≠ 0 → h.F x = h.F y → x = y) :
    InjOn h.F S := by
  let B := h.kernel
  have hF := plane_holomorphic_analytic hh.2.2.2.2.2.2.1.1
  have hBc := (rescaledKernel_domain hh).2.isPreconnected
  obtain ⟨p, hp, hp'⟩ := hh.2.2.2.2.2.2.2.2
  have hnorm (z : ℂ) (hz : z ∈ B) :
      (∀ᶠ w in 𝓝[≠] z, deriv h.F w ≠ 0) ∧ 𝓝 (h.F z) ≤ map h.F (𝓝 z) := by
    constructor
    · apply ((hF z hz).deriv.eventually_eq_zero_or_eventually_ne_zero).resolve_left
      intro hzero
      exact hp'.1 (hF.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero hBc hz hzero hp)
    · apply ((hF z hz).eventually_constant_or_nhds_le_map_nhds).resolve_left
      intro hconst
      have hd : deriv h.F =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        simpa using (show h.F =ᶠ[𝓝 z] fun _ => h.F z from hconst).deriv
      exact hp'.1 (hF.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero hBc hz hd hp)
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨A, hAn, D, hDn, hd⟩ := disjoint_nhds_nhds.mpr hne |> Filter.disjoint_iff.mp
  have hsmall (z : ℂ) (hz : z ∈ S) {V : Set ℂ} (hV : V ∈ 𝓝 z) :
      h.F '' (S ∩ V ∩ {w | deriv h.F w ≠ 0 ∨ w = z}) ∈ 𝓝 (h.F z) := by
    apply (hnorm z (hSB hz)).2
    exact Filter.mem_map.mpr (mem_of_superset (inter_mem (inter_mem (hS.mem_nhds hz) hV)
      (eventually_nhdsWithin_iff.mp (hnorm z (hSB hz)).1 |>.mono
        (fun w hw => (eq_or_ne w z).elim Or.inr (fun he => Or.inl (hw he))))) (subset_preimage_image _ _))
  have hNA : ∀ᶠ v in 𝓝 (h.F x), v ∈ h.F '' (S ∩ A ∩ {w | deriv h.F w ≠ 0 ∨ w = x}) :=
    hsmall x hx hAn
  have hND : ∀ᶠ v in 𝓝 (h.F x), v ∈ h.F '' (S ∩ D ∩ {w | deriv h.F w ≠ 0 ∨ w = y}) :=
    hxy.symm ▸ hsmall y hy hDn
  have hN : ∀ᶠ v in 𝓝[≠] (h.F x),
      v ∈ h.F '' (S ∩ A ∩ {w | deriv h.F w ≠ 0 ∨ w = x}) ∧
      v ∈ h.F '' (S ∩ D ∩ {w | deriv h.F w ≠ 0 ∨ w = y}) :=
    nhdsWithin_le_nhds (hNA.and hND)
  obtain ⟨v, ⟨hvx, hvy⟩, hv⟩ :=
    (hN.and (self_mem_nhdsWithin (s := ({h.F x} : Set ℂ)ᶜ))).exists
  obtain ⟨x', hx', rfl⟩ := hvx
  obtain ⟨y', hy', he⟩ := hvy
  have hxreg : deriv h.F x' ≠ 0 := hx'.2.resolve_right fun he =>
    hv (mem_singleton_iff.mpr (congrArg h.F he))
  have hyreg : deriv h.F y' ≠ 0 := hy'.2.resolve_right fun hy =>
    hv (mem_singleton_iff.mpr (he.symm.trans ((congrArg h.F hy).trans hxy.symm)))
  have hsame := hreg x' hx'.1.1 y' hy'.1.1 hxreg hyreg he.symm
  exact Set.disjoint_left.mp hd hx'.1.2 (hsame.symm ▸ hy'.1.2)

/-- Every neighborhood of a unit direction contains an adjoining annular sector. -/
private theorem annularSector_subset_nhds {ξ : ℂ} {V : Set ℂ} (hV : V ∈ 𝓝 ξ) :
    ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
      HiSectorsSpec.annularSector ξ r δ ⊆ V := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
  let k := min (ε / 2) (1 / 2)
  have hk : 0 < k := lt_min (half_pos hε) (by norm_num)
  have hk' : k ≤ 1 / 2 := min_le_right _ _
  have hkε : k ≤ ε / 2 := min_le_left _ _
  refine ⟨1 - k, k, by linarith, by linarith, hk, by linarith, ?_⟩
  intro z hz
  obtain ⟨hr, hr', hdist⟩ := hz
  have hn : 0 < ‖z‖ := by linarith
  let w := (‖z‖⁻¹ : ℝ) • z
  have hw : ‖w‖ = 1 := by simp [w, inv_mul_cancel₀ hn.ne']
  have hz' : z = ‖z‖ • w := by
    unfold w
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hd : dist z w = 1 - ‖z‖ := by
    rw [dist_eq_norm, show z - w = (‖z‖ - 1) • w by rw [sub_smul, one_smul, ← hz'],
      norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr')]
    ring
  apply hsub
  rw [Metric.mem_ball]
  have := dist_triangle z w ξ
  change dist w ξ < k at hdist
  linarith

/-- A patch disjoint from all its nonidentity affine translates is a patch
of univalence for the terminal map. -/
private theorem positive_univalent_of_disjoint_symmetries
    (zeroLag : rescaledZeroLagRelation_automorphism_type)
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    {α : ℝ} (hp : IsPositiveRescaledHistory h) (hα₀ : ‖h.F 0‖ < α)
    (hα : α < h.α₀) {V : Set ℂ} (hV : IsOpen V) (hVC : V ⊆ h.positiveComponent α)
    (hsep : ∀ p ∈ HiActionSpec.affineFiberGroup_value (h.positiveComponent α) h.F,
      p ≠ (1, 0) → Disjoint V ((fun z : ℂ => (p.1 : ℂ) * z + p.2) '' V)) :
    UnivalentOn V h.F := by
  have hVB : V ⊆ h.kernel :=
    hVC.trans ((connectedComponentIn_subset _ _).trans inter_subset_left)
  refine ⟨⟨hV, fun z hz => hp.1.2.2.2.2.2.2.1.1.2 z (hVB hz)⟩,
    injOn_of_regular_fibers hp.1 hV hVB ?_⟩
  intro x hx y hy hx' hy' hxy
  obtain ⟨a, b, hab, hval⟩ := regular_fiber_affine zeroLag hp hα₀ hα
    (hVC hx) (hVC hy) hx' hy' hxy
  by_cases he : (a, b) = (1, 0)
  · have ha : a = 1 := congrArg Prod.fst he
    have hb : b = 0 := congrArg Prod.snd he
    simpa [ha, hb] using hval
  · exact (Set.disjoint_left.mp (hsep (a, b) hab he) hy ⟨x, hx, hval⟩).elim

open HiDiscreteAffineSpec

/-- Affine permutations preserving the domain and the values of a map. -/
private def affineSymmetries (C : Set ℂ) (F : ℂ → ℂ) : AffinePermGroup where
  carrier := {g | (∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ ∀ z, g z = (a : ℂ) * z + b) ∧
    MapsTo g C C ∧ MapsTo g.symm C C ∧ EqOn (F ∘ g) F C}
  one_mem' := by
    refine ⟨⟨1, 0, one_ne_zero, fun z => by simp⟩, ?_, ?_, ?_⟩
    · exact fun _ h => h
    · exact fun _ h => h
    · exact fun _ _ => rfl
  mul_mem' := by
    rintro g k ⟨⟨a, b, ha, hg⟩, hgC, hgI, hgF⟩ ⟨⟨s, t, hs, hk⟩, hkC, hkI, hkF⟩
    refine ⟨⟨a * s, (a : ℂ) * t + b, mul_ne_zero ha hs, ?_⟩, hkC |> hgC.comp,
      hkI.comp hgI, ?_⟩
    · intro z
      change g (k z) = _
      rw [hg, hk, Complex.ofReal_mul]
      ring
    · intro z hz
      exact (hgF (hkC hz)).trans (hkF hz)
  inv_mem' := by
    rintro g ⟨⟨a, b, ha, hg⟩, hgC, hgI, hgF⟩
    refine ⟨⟨a⁻¹, -(a : ℂ)⁻¹ * b, inv_ne_zero ha, ?_⟩, hgI, hgC, ?_⟩
    · intro z
      have hval : (a : ℂ) * g.symm z + b = z := (hg _).symm.trans (g.apply_symm_apply z)
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
      change g.symm z = _
      push_cast
      calc
        g.symm z = (a : ℂ)⁻¹ * ((a : ℂ) * g.symm z) := by rw [← mul_assoc, inv_mul_cancel₀ ha', one_mul]
        _ = (a : ℂ)⁻¹ * (z - b) := by rw [eq_sub_iff_add_eq.mpr hval]
        _ = _ := by ring
    · intro z hz
      change F (g.symm z) = F z
      simpa only [Function.comp_apply, g.apply_symm_apply] using (hgF (hgI hz)).symm

private theorem mem_affineSymmetries {C : Set ℂ} {F : ℂ → ℂ} {g : Equiv.Perm ℂ} :
    g ∈ affineSymmetries C F ↔
      (∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ ∀ z, g z = (a : ℂ) * z + b) ∧
      MapsTo g C C ∧ MapsTo g.symm C C ∧ EqOn (F ∘ g) F C := Iff.rfl

private theorem affineSymmetries_isolated {C : Set ℂ} {F : ℂ → ℂ}
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hC : Metric.ball z r ⊆ C)
    (hF : InjOn F (Metric.ball z r)) :
    IsDiscreteRealAffineGroupOn C (affineSymmetries C F) := by
  refine ⟨fun g hg => (mem_affineSymmetries.mp hg).2.1, fun g hg => (mem_affineSymmetries.mp hg).1, ?_⟩
  let ε := r / (2 * (1 + ‖z‖ + r))
  have hmajor : 0 < 1 + ‖z‖ + r := by positivity
  have hε : 0 < ε := div_pos hr (mul_pos (by norm_num) hmajor)
  have hεeq : ε * (1 + ‖z‖ + r) = r / 2 := by dsimp [ε]; field_simp
  refine ⟨ε, hε, fun g hg a b hform hsmall => ?_⟩
  have hfix (w : ℂ) (hw : w ∈ Metric.ball z (r / 2)) : g w = w := by
    have hwd : ‖w - z‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw' : w ∈ Metric.ball z r := Metric.ball_subset_ball (by linarith) hw
    have hnorm : ‖w‖ ≤ ‖z‖ + r := by
      have hn := norm_add_le (w - z) z
      rw [sub_add_cancel] at hn
      linarith
    have hbd : ‖g w - w‖ ≤ ε * (1 + ‖z‖ + r) := by
      have he : g w - w = ((a - 1 : ℝ) : ℂ) * w + b := by rw [hform]; push_cast; ring
      rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |a - 1| ≤ ε := by linarith [norm_nonneg b]
      have h2 : ‖b‖ ≤ ε := by linarith [abs_nonneg (a - 1)]
      calc
        |a - 1| * ‖w‖ + ‖b‖ ≤ ε * (‖z‖ + r) + ε :=
          add_le_add (mul_le_mul h1 hnorm (norm_nonneg w) hε.le) h2
        _ = _ := by ring
    have hgw : g w ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hh := norm_add_le (g w - w) (w - z)
      rw [sub_add_sub_cancel] at hh
      linarith
    exact hF hgw hw' ((mem_affineSymmetries.mp hg).2.2.2 (hC hw'))
  have hz := hfix z (Metric.mem_ball_self (half_pos hr))
  let w : ℂ := z + ((r / 4 : ℝ) : ℂ)
  have hw : w ∈ Metric.ball z (r / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [w, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < r / 4 by positivity)]
    linarith
  have hzw : w - z ≠ 0 := by
    dsimp [w]
    rw [add_sub_cancel_left]
    exact_mod_cast (show r / 4 ≠ 0 by positivity)
  have he : ((a : ℂ) - 1) * (w - z) = 0 := by
    have hwfix := hfix w hw
    rw [hform] at hz hwfix
    linear_combination hwfix - hz
  have ha : (a : ℂ) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hzw)
  have hb : b = 0 := by rw [hform, ha, one_mul, add_eq_left] at hz; exact hz
  ext w'
  rw [hform, ha, hb]
  simp

/-- A real affine coefficient pair representing a fiber symmetry defines
a member of the affine permutation subgroup. -/
private theorem affineFiberGroup_to_perm {C : Set ℂ} {F : ℂ → ℂ} {a : ℝ} {b : ℂ}
    (h : (a, b) ∈ HiActionSpec.affineFiberGroup_value C F) :
    ∃ g ∈ affineSymmetries C F, ∀ z, g z = (a : ℂ) * z + b := by
  obtain ⟨ha, hC, hF⟩ := h
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  let g := (Equiv.mulLeft₀ (a : ℂ) ha').trans (Equiv.addRight b)
  have hform (z : ℂ) : g z = (a : ℂ) * z + b := rfl
  refine ⟨g, mem_affineSymmetries.mpr ⟨⟨a, b, ha, hform⟩, ?_, ?_, fun z hz => (hF hz).symm⟩, hform⟩
  · intro z hz
    rw [hform, ← hC]
    exact mem_image_of_mem _ hz
  · intro z hz
    obtain ⟨w, hw, he⟩ := hC.symm ▸ hz
    have he' : g w = z := he
    rw [← he', g.symm_apply_apply]
    exact hw


/-- A coordinate translated by one automorphism is translated by the
corresponding integer multiple under every power. -/
private theorem coordinate_zpow {C : Set ℂ} {Γ : AffinePermGroup}
    (hΓ : ∀ g ∈ Γ, MapsTo g C C) {t : Equiv.Perm ℂ} (ht : t ∈ Γ)
    {height : ℂ → ℝ} {b : ℝ}
    (hstep : ∀ z ∈ C, height (t z) = height z + b) (n : ℤ) {z : ℂ} (hz : z ∈ C) :
    height ((t ^ n) z) = height z + (n : ℝ) * b := by
  have hinv (w : ℂ) (hw : w ∈ C) : height (t⁻¹ w) = height w - b := by
    have he := hstep _ (hΓ _ (Γ.inv_mem ht) hw)
    have htw : t (t⁻¹ w) = w := t.apply_symm_apply w
    rw [htw] at he
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.add_comm n 1, zpow_add, zpow_one]
    change height (t ((t ^ (n : ℤ)) z)) = height z + ((1 + n : ℤ) : ℝ) * b
    rw [hstep _ (hΓ _ (Γ.zpow_mem ht (n : ℤ)) hz), ih]
    push_cast
    ring
  | pred n ih =>
    rw [sub_eq_add_neg, show (- (n : ℤ) + -1) = -1 + -(n : ℤ) from add_comm _ _, zpow_add, zpow_neg_one]
    rw [Equiv.Perm.mul_apply, hinv _ (hΓ _ (Γ.zpow_mem ht (-(n : ℤ))) hz), ih]
    push_cast
    ring

/-- Any nonzero integer multiple of the displacement is at least one
displacement away from zero. -/
private theorem coordinate_zpow_separation {C : Set ℂ} {Γ : AffinePermGroup}
    (hΓ : ∀ g ∈ Γ, MapsTo g C C) {t : Equiv.Perm ℂ} (ht : t ∈ Γ)
    {height : ℂ → ℝ} {b : ℝ}
    (hstep : ∀ z ∈ C, height (t z) = height z + b)
    {n : ℤ} (hn : n ≠ 0) {z : ℂ} (hz : z ∈ C) :
    |b| ≤ |height ((t ^ n) z) - height z| := by
  rw [coordinate_zpow hΓ ht hstep n hz, add_sub_cancel_left, abs_mul]
  have h1 : (1 : ℤ) ≤ |n| := by
    have hpos : 0 < |n| := abs_pos.mpr hn
    omega
  have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
  simpa using mul_le_mul_of_nonneg_right h2 (abs_nonneg b)

/-- Cyclic fiber symmetries have locally disjoint patches wherever their
translation coordinate is continuous with nonzero step. -/
private theorem cyclic_symmetry_patch_extended {C : Set ℂ} {F : ℂ → ℂ}
    {t : Equiv.Perm ℂ} (ht : t ∈ affineSymmetries C F)
    (hgroup : affineSymmetries C F = Subgroup.zpowers t)
    {ψ : ℂ → ℂ} (hψ : MapsTo ψ unitDisk C) {ξ : ℂ} {height ext : ℂ → ℝ} {b : ℝ}
    (hb : b ≠ 0) (hcont : ContinuousAt ext ξ) (hext : EqOn ext (height ∘ ψ) unitDisk)
    (hstep : ∀ z ∈ C, height (t z) = height z + b) :
    ∃ V ∈ 𝓝 ξ, ∀ g ∈ affineSymmetries C F, g ≠ 1 →
      Disjoint (ψ '' (unitDisk ∩ V)) (g '' (ψ '' (unitDisk ∩ V))) := by
  let V := {z | |ext z - ext ξ| < |b| / 2}
  have hV : V ∈ 𝓝 ξ := by
    have he := hcont.tendsto.eventually
      (Metric.ball_mem_nhds (ext ξ) (half_pos (abs_pos.mpr hb)))
    change ∀ᶠ z in 𝓝 ξ, |ext z - ext ξ| < |b| / 2
    simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply] using he
  refine ⟨V, hV, fun g hg hne => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨v, hv, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, he⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hgroup ▸ hg)
  have hn₀ : n ≠ 0 := fun h => hne (by simpa [h] using hn.symm)
  have hsep := coordinate_zpow_separation
    (Γ := affineSymmetries C F) (fun k hk => (mem_affineSymmetries.mp hk).2.1) ht hstep hn₀ (hψ hw.1)
  rw [hn, he, ← show ext v = height (ψ v) from hext hv.1,
    ← show ext w = height (ψ w) from hext hw.1] at hsep
  have hbnd := abs_sub_le (ext v) (ext ξ) (ext w)
  rw [abs_sub_comm (ext ξ)] at hbnd
  have hltv := hv.2
  have hltw := hw.2
  change |ext v - ext ξ| < |b| / 2 at hltv
  change |ext w - ext ξ| < |b| / 2 at hltw
  linarith


private theorem disk_automorphism_extension {f : ℂ → ℂ}
    (hf : D12Complex.IsBiholomorphism unitDisk unitDisk f) :
    ∃ A : ℂ → ℂ, EqOn A f unitDisk ∧
      (∀ z, ‖z‖ ≤ 1 → ContinuousAt A z) ∧ InjOn A unitCircle ∧
      MapsTo A unitCircle unitCircle := by
  obtain ⟨⟨a, c⟩, ⟨ha, hc, hEq⟩, _⟩ := D12Complex.DiskAutomorphisms.classification f hf
  let D := fun z : ℂ => 1 - star a * z
  let A := fun z : ℂ => c * ((z - a) / D z)
  have ha' := disk_mem_iff.mp ha
  have hd (z : ℂ) (hz : ‖z‖ ≤ 1) : D z ≠ 0 := by
    intro he
    have he' := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one, norm_mul, norm_star] at he'
    have hn := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
    linarith
  have hc' : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; exact one_pos)
  refine ⟨A, fun z hz => (hEq hz).symm, fun z hz => ?_, ?_, ?_⟩
  · exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (hd z hz))
  · intro z hz w hw hzw
    have hz' := (circle_mem_iff.mp hz).le
    have hw' := (circle_mem_iff.mp hw).le
    have hquot : (z - a) / D z = (w - a) / D w := mul_left_cancel₀ hc' hzw
    have hcross := (div_eq_div_iff (hd z hz') (hd w hw')).mp hquot
    have hfactor : (1 - a * star a) * (z - w) = 0 := by
      dsimp [D] at hcross
      change (1 - a * (starRingEnd ℂ) a) * (z - w) = 0
      change (z - a) * (1 - (starRingEnd ℂ) a * w) = (w - a) * (1 - (starRingEnd ℂ) a * z) at hcross
      linear_combination hcross
    have hnon : 1 - a * star a ≠ 0 := by simpa [D, mul_comm] using hd a ha'.le
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hnon)
  · intro z hz
    have hz' := circle_mem_iff.mp hz
    have hmul : z * star (D z) = z - a := by
      change z * (starRingEnd ℂ) (1 - (starRingEnd ℂ) a * z) = _
      rw [map_sub, map_one, map_mul, Complex.conj_conj]
      calc
        z * (1 - a * (starRingEnd ℂ) z) = z - a * (z * (starRingEnd ℂ) z) := by ring
        _ = z - a := by rw [Complex.mul_conj', hz']; norm_num
    have hn : ‖z - a‖ = ‖D z‖ := by rw [← hmul, norm_mul, norm_star, hz', one_mul]
    apply circle_mem_iff.mpr
    change ‖c * ((z - a) / D z)‖ = 1
    rw [norm_mul, norm_div, hc, hn, one_mul, div_self (norm_ne_zero_iff.mpr (hd z hz'.le))]


open private disk_cayley from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer

/-- A half-plane coordinate in disk variables extends at every boundary
point except a finite exceptional set, with nonzero real boundary values. -/
private theorem halfplane_coordinate_extension {Q Qi : ℂ → ℂ}
    (hQ : D12Complex.BiholomorphicPair unitDisk D12Complex.upperHalfPlane Q Qi) :
    ∃ (N : ℂ → ℂ) (E : Set ℂ), E.Countable ∧ EqOn N Q unitDisk ∧
      ∀ ξ ∈ unitCircle, ξ ∉ E → ContinuousAt N ξ ∧ (N ξ).im = 0 ∧ (N ξ).re ≠ 0 := by
  have hA := D12Complex.ClassicalDomains.biholomorphicPair_comp hQ disk_cayley
  obtain ⟨A, hEq, hcont, hinj, hcircle⟩ := disk_automorphism_extension ⟨_, hA⟩
  let E₁ := {z ∈ unitCircle | A z = 1}
  let E₂ := {z ∈ unitCircle | A z = -1}
  have hE₁ : E₁.Subsingleton := fun _ hz _ hw => hinj hz.1 hw.1 (hz.2.trans hw.2.symm)
  have hE₂ : E₂.Subsingleton := fun _ hz _ hw => hinj hz.1 hw.1 (hz.2.trans hw.2.symm)
  let N := D12Complex.cayleyInverse ∘ A
  refine ⟨N, E₁ ∪ E₂, hE₁.countable.union hE₂.countable, ?_, ?_⟩
  · intro z hz
    change D12Complex.cayleyInverse (A z) = Q z
    rw [hEq hz]
    exact D12Complex.ElementaryMaps.cayley_left_inverse (hQ.2.2.1 hz)
  · intro ξ hξ hE
    have h1 : 1 - A ξ ≠ 0 := fun h => hE (Or.inl ⟨hξ, (sub_eq_zero.mp h).symm⟩)
    have hneg1 : 1 + A ξ ≠ 0 := fun h => hE (Or.inr ⟨hξ, by linear_combination h⟩)
    have hN : ContinuousAt N ξ := by
      change ContinuousAt (fun z => Complex.I * (1 + A z) / (1 - A z)) ξ
      have hAc := hcont ξ (circle_mem_iff.mp hξ).le
      exact (continuousAt_const.mul (continuousAt_const.add hAc)).div
        (continuousAt_const.sub hAc) h1
    have hIm : (N ξ).im = 0 := by
      change (D12Complex.cayleyInverse (A ξ)).im = 0
      rw [D12Complex.ElementaryMaps.cayleyInverse_im, Complex.normSq_eq_norm_sq,
        circle_mem_iff.mp (hcircle hξ)]
      norm_num
    have hnz : N ξ ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hneg1) h1
    exact ⟨hN, hIm, fun hRe => hnz (Complex.ext hRe hIm)⟩

private theorem affineSymmetries_cyclic_patches {C : Set ℂ} {F ψ φ : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk C ψ φ) {t : Equiv.Perm ℂ}
    (hgroup : affineSymmetries C F = Subgroup.zpowers t)
    (hform : ClCentralizerSpec.FixedPointFreeNormalForm C t) :
    ∃ E : Set ℂ, E.Countable ∧ ∀ ξ ∈ unitCircle, ξ ∉ E →
      ∃ V ∈ 𝓝 ξ, ∀ g ∈ affineSymmetries C F, g ≠ 1 →
        Disjoint (ψ '' (unitDisk ∩ V)) (g '' (ψ '' (unitDisk ∩ V))) := by
  obtain ⟨Q, Qi, hQ, hform⟩ := hform
  obtain ⟨N, E, hE, hN, hcont⟩ := halfplane_coordinate_extension
    (D12Complex.ClassicalDomains.biholomorphicPair_comp hψ hQ)
  have ht : t ∈ affineSymmetries C F := by
    rw [hgroup]
    exact Subgroup.mem_zpowers_iff.mpr ⟨1, zpow_one t⟩
  refine ⟨E, hE, fun ξ hξ hx => ?_⟩
  obtain ⟨hNc, _, hNr⟩ := hcont ξ hξ hx
  rcases hform with ⟨a, ha, ha₁, hmul⟩ | ⟨b, hb, hadd⟩
  · have hn : N ξ ≠ 0 := fun he => hNr (by rw [he]; rfl)
    have hlog' : ContinuousAt (fun z => Real.log ‖N z‖) ξ :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hn)).comp_of_eq hNc.norm rfl
    have hstep (z : ℂ) (hz : z ∈ C) : Real.log ‖Q (t z)‖ = Real.log ‖Q z‖ + Real.log a := by
      have he : Q (t z) = (a : ℂ) * Q z := hmul hz
      have hQz := hQ.2.2.1 hz
      have hnz : Q z ≠ 0 := fun he => by
        change 0 < (Q z).im at hQz
        simp [he] at hQz
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        Real.log_mul ha.ne' (norm_ne_zero_iff.mpr hnz), add_comm]
    -- Use the extension directly when selecting a neighborhood of the boundary.
    obtain ⟨V, hV, hsep⟩ := cyclic_symmetry_patch_extended ht hgroup hψ.2.2.1
      (b := Real.log a) (height := fun z => Real.log ‖Q z‖)
      (ext := fun z => Real.log ‖N z‖) (Real.log_ne_zero_of_pos_of_ne_one ha ha₁)
      hlog' (fun z hz => by simp only [Function.comp_apply, hN hz]) hstep
    exact ⟨V, hV, hsep⟩
  · apply cyclic_symmetry_patch_extended ht hgroup hψ.2.2.1
      (height := fun z => (Q z).re) (ext := fun z => (N z).re) hb
      (Complex.continuous_re.continuousAt.comp hNc)
    · intro z hz
      change (N z).re = (Q (ψ z)).re
      simpa only [Function.comp_apply] using congrArg Complex.re (hN hz)
    · intro z hz
      have he : Q (t z) = Q z + (b : ℂ) := hadd hz
      rw [he, Complex.add_re, Complex.ofReal_re]


private theorem dilation_zpow_positive {C : Set ℂ} {Γ : AffinePermGroup}
    (hΓ : ∀ g ∈ Γ, MapsTo g C C) {t : Equiv.Perm ℂ} (ht : t ∈ Γ)
    {Q : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hstep : ∀ z ∈ C, Q (t z) = (a : ℂ) * Q z)
    (n : ℤ) {z : ℂ} (hz : z ∈ C) : ∃ b : ℝ, 0 < b ∧ Q ((t ^ n) z) = (b : ℂ) * Q z := by
  have hinv (w : ℂ) (hw : w ∈ C) : Q (t⁻¹ w) = (a⁻¹ : ℝ) * Q w := by
    have h := hstep _ (hΓ _ (Γ.inv_mem ht) hw)
    rw [show t (t⁻¹ w) = w from t.apply_symm_apply w] at h
    rw [h, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast ha.ne'), one_mul]
  have hpow' : (t ^ n) ∈ Γ ∧ ∀ w ∈ C,
      ∃ b : ℝ, 0 < b ∧ Q ((t ^ n) w) = (b : ℂ) * Q w := by
    apply zpow_induction_left (g := t) (P := fun g => g ∈ Γ ∧
      ∀ w ∈ C, ∃ b : ℝ, 0 < b ∧ Q (g w) = (b : ℂ) * Q w) _ _ _ n
    · exact ⟨Γ.one_mem, fun w _ => ⟨1, one_pos, by simp⟩⟩
    · rintro g ⟨hg, h⟩
      refine ⟨Γ.mul_mem ht hg, fun w hw => ?_⟩
      obtain ⟨b, hb, he⟩ := h w hw
      exact ⟨a * b, mul_pos ha hb, by
        rw [Equiv.Perm.mul_apply, hstep _ (hΓ _ hg hw), he, Complex.ofReal_mul, mul_assoc]⟩
    · rintro g ⟨hg, h⟩
      refine ⟨Γ.mul_mem (Γ.inv_mem ht) hg, fun w hw => ?_⟩
      obtain ⟨b, hb, he⟩ := h w hw
      exact ⟨a⁻¹ * b, mul_pos (inv_pos.mpr ha) hb, by
        rw [Equiv.Perm.mul_apply, hinv _ (hΓ _ hg hw), he, Complex.ofReal_mul, mul_assoc]⟩
  exact hpow'.2 z hz

private theorem affineSymmetries_dihedral_patches {C : Set ℂ} {F ψ φ : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk C ψ φ)
    {t s : Equiv.Perm ℂ} (ht : t ∈ affineSymmetries C F) (hs : s ∈ affineSymmetries C F)
    (hgroup : ∀ g ∈ affineSymmetries C F, (∃ n : ℤ, g = t ^ n) ∨ ∃ n : ℤ, g = t ^ n * s)
    {Q Qi : ℂ → ℂ} (hQ : D12Complex.BiholomorphicPair C D12Complex.upperHalfPlane Q Qi)
    {a r : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1) (hr : 0 < r)
    (hmul : EqOn (fun z => Q (t z)) (fun z => (a : ℂ) * Q z) C)
    (hinv : EqOn (fun z => Q (s z)) (fun z => -(r : ℂ) / Q z) C) :
    ∃ E : Set ℂ, E.Countable ∧ ∀ ξ ∈ unitCircle, ξ ∉ E →
      ∃ V ∈ 𝓝 ξ, ∀ g ∈ affineSymmetries C F, g ≠ 1 →
        Disjoint (ψ '' (unitDisk ∩ V)) (g '' (ψ '' (unitDisk ∩ V))) := by
  obtain ⟨N, E, hE, hN, hcont⟩ := halfplane_coordinate_extension
    (D12Complex.ClassicalDomains.biholomorphicPair_comp hψ hQ)
  have hΓ : ∀ g ∈ affineSymmetries C F, MapsTo g C C :=
    fun _ hg => (mem_affineSymmetries.mp hg).2.1
  let height := fun z => Real.log ‖Q z‖
  let side := fun z => (Q z).re
  have hstep : ∀ z ∈ C, height (t z) = height z + Real.log a := by
    intro z hz
    have he : Q (t z) = (a : ℂ) * Q z := hmul hz
    have hQz := hQ.2.2.1 hz
    have hnz : Q z ≠ 0 := fun he => by
      change 0 < (Q z).im at hQz
      simp [he] at hQz
    dsimp [height]
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Real.log_mul ha.ne' (norm_ne_zero_iff.mpr hnz), add_comm]
  refine ⟨E, hE, fun ξ hξ hx => ?_⟩
  obtain ⟨hNc, _, hNr⟩ := hcont ξ hξ hx
  have hn : N ξ ≠ 0 := fun he => hNr (by rw [he]; rfl)
  let ε := |Real.log a|
  let H := fun z => Real.log ‖N z‖
  let P := fun z => (N z).re
  have hε : 0 < ε := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one ha ha₁)
  have hH : ContinuousAt H ξ :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hn)).comp_of_eq hNc.norm rfl
  have hP : ContinuousAt P ξ := Complex.continuous_re.continuousAt.comp hNc
  let V := {z | |H z - H ξ| < ε / 2 ∧ 0 < P z * P ξ}
  have hV : V ∈ 𝓝 ξ := by
    refine inter_mem ?_ ?_
    · change ∀ᶠ z in 𝓝 ξ, |H z - H ξ| < ε / 2
      simpa only [Metric.mem_ball, Real.dist_eq] using
        hH.tendsto.eventually (Metric.ball_mem_nhds (H ξ) (half_pos hε))
    · exact (hP.mul continuousAt_const).tendsto.eventually (Ioi_mem_nhds (mul_self_pos.mpr hNr))
  refine ⟨V, hV, fun g hg hne => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨v, ⟨hv, hvV⟩, rfl⟩ ⟨_, ⟨w, ⟨hw, hwV⟩, rfl⟩, he⟩
  have hh (z : ℂ) (hz : z ∈ unitDisk) : H z = height (ψ z) := by
    change Real.log ‖N z‖ = Real.log ‖Q (ψ z)‖
    simpa only [Function.comp_apply] using congrArg (fun w : ℂ => Real.log ‖w‖) (hN hz)
  have hp (z : ℂ) (hz : z ∈ unitDisk) : P z = side (ψ z) := by
    change (N z).re = (Q (ψ z)).re
    simpa only [Function.comp_apply] using congrArg Complex.re (hN hz)
  rcases hgroup g hg with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hn₀ : n ≠ 0 := fun h => hne (by simp [h])
    have hsep := coordinate_zpow_separation hΓ ht hstep hn₀ (hψ.2.2.1 hw)
    rw [he, ← hh v hv, ← hh w hw] at hsep
    have hb := abs_sub_le (H v) (H ξ) (H w)
    rw [abs_sub_comm (H ξ) (H w)] at hb
    linarith [hvV.1, hwV.1]
  · have hsW := hΓ _ hs (hψ.2.2.1 hw)
    obtain ⟨b, hb, hpow⟩ := dilation_zpow_positive hΓ ht ha (fun z hz => hmul hz) n hsW
    rw [Equiv.Perm.mul_apply] at he
    have hi : Q (s (ψ w)) = -(r : ℂ) / Q (ψ w) := hinv (hψ.2.2.1 hw)
    have hval := congrArg Complex.re ((congrArg Q he).symm.trans (hpow.trans (congrArg (fun x : ℂ => (b : ℂ) * x) hi)))
    have hreal : P v = b * (-r * P w / Complex.normSq (Q (ψ w))) := by
      rw [hp v hv, hp w hw]
      dsimp [side]
      simpa [Complex.mul_re, Complex.div_re] using hval
    have hnon : P v * P w ≤ 0 := by
      rw [hreal, mul_assoc, div_mul_eq_mul_div, mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos hb.le
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
          (mul_self_nonneg _)) (Complex.normSq_nonneg _))
    have hpos := mul_pos hvV.2 hwV.2
    have hEq : (P v * P ξ) * (P w * P ξ) = (P v * P w) * (P ξ * P ξ) := by ring
    rw [hEq] at hpos
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hnon (mul_self_nonneg _))) hpos

open private affine_biholo from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine

private theorem halfturn_symmetry_patches {C : Set ℂ} {F ψ φ : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk C ψ φ)
    (hΓ : IsDiscreteRealAffineGroupOn C (affineSymmetries C F)) {s : Equiv.Perm ℂ}
    (hgroup : affineSymmetries C F = Subgroup.zpowers s)
    (hhalf : IsInteriorHalfTurn C s) :
    ∀ ξ ∈ unitCircle, ∃ V ∈ 𝓝 ξ, ∀ g ∈ affineSymmetries C F, g ≠ 1 →
      Disjoint (ψ '' (unitDisk ∩ V)) (g '' (ψ '' (unitDisk ∩ V))) := by
  obtain ⟨p, hp, hsform⟩ := hhalf
  have hs : s ∈ affineSymmetries C F := by
    rw [hgroup]
    exact Subgroup.mem_zpowers_iff.mpr ⟨1, zpow_one s⟩
  have hss : s ^ 2 = 1 := by
    ext z
    rw [pow_two, Equiv.Perm.mul_apply, hsform, hsform]
    change 2 * p - (2 * p - z) = z
    ring
  have hsne : s ≠ 1 := by
    intro he
    have hh := hsform (p + 1)
    rw [he] at hh
    change p + 1 = 2 * p - (p + 1) at hh
    have h : (2 : ℂ) = 0 := by linear_combination hh
    norm_num at h
  let a := φ p
  have ha : a ∈ unitDisk := hψ.2.2.2.1 hp
  let J := D12Complex.DiskPhi a
  let Ji := D12Complex.DiskPhiInv a
  have hJ : D12Complex.BiholomorphicPair unitDisk unitDisk J Ji :=
    D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
  let ψ' := ψ ∘ Ji
  let φ' := J ∘ φ
  have hψ' : D12Complex.BiholomorphicPair unitDisk C ψ' φ' :=
    D12Complex.ClassicalDomains.biholomorphicPair_comp
      (D12Complex.HalfplaneAutomorphisms.pair_symm hJ) hψ
  let S := φ' ∘ (s ∘ ψ')
  have hS₁ := D12Complex.ClassicalDomains.biholomorphicPair_comp hψ'
    (affine_biholo hψ.2.1.1 hΓ hs)
  have hS := D12Complex.ClassicalDomains.biholomorphicPair_comp hS₁
    (D12Complex.ClassicalDomains.biholomorphicPair_symm hψ')
  have ha0 : Ji 0 = a := by simp [Ji, D12Complex.DiskPhiInv]
  have hJ0 : J a = 0 := by simp [J, D12Complex.DiskPhi]
  have hψ0 : ψ' 0 = p := by
    change ψ (Ji 0) = p
    rw [ha0]
    exact hψ.2.2.2.2.2 hp
  have hsp : s p = p := by rw [hsform]; ring
  have hS0 : S 0 = 0 := by
    change J (φ (s (ψ' 0))) = 0
    rw [hψ0, hsp]
    exact hJ0
  obtain ⟨c, hc, hSrot⟩ := D12Complex.DiskAutomorphisms.rotation_of_pair_fix_zero (f := S) hS hS0
  have hceq (z : ℂ) (hz : z ∈ C) : φ' (s z) = c * φ' z := by
    have h := hSrot (hψ'.2.2.2.1 hz)
    change φ' (s (ψ' (φ' z))) = c * φ' z at h
    rwa [hψ'.2.2.2.2.2 hz] at h
  have hcne : c ≠ 1 := by
    intro he
    have hn : ∀ z ∈ C, s z = z := by
      intro z hz
      apply hψ'.2.2.2.2.2.injOn (hΓ.preserves s hs hz) hz
      simpa [he] using hceq z hz
    obtain ⟨ε, hε, heC⟩ := Metric.isOpen_iff.mp hψ.2.1.1 p hp
    have hw : p + (ε / 2 : ℝ) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    have h := hn _ (heC hw)
    rw [hsform] at h
    have hzero : (ε : ℂ) = 0 := by push_cast at h; linear_combination -h
    exact hε.ne' (by exact_mod_cast hzero)
  obtain ⟨A, hA, hAc, _, hAmap⟩ := disk_automorphism_extension (f := J) ⟨Ji, hJ⟩
  intro ξ hξ
  have hn : A ξ ≠ 0 := norm_pos_iff.mp (by rw [circle_mem_iff.mp (hAmap hξ)]; exact one_pos)
  have hne : A ξ ≠ c * A ξ := by
    intro he
    apply hcne
    exact mul_right_cancel₀ hn (by simpa only [one_mul] using he.symm)
  obtain ⟨W, hW, W', hW', hdisj⟩ :=
    Filter.disjoint_iff.mp (disjoint_nhds_nhds.mpr hne)
  let V := A ⁻¹' W ∩ (fun z => c * A z) ⁻¹' W'
  have hco := hAc ξ (circle_mem_iff.mp hξ).le
  have hV : V ∈ 𝓝 ξ := inter_mem (hco hW) ((continuousAt_const.mul hco) hW')
  refine ⟨V, hV, fun g hg hne => Set.disjoint_left.mpr ?_⟩
  have hg' : g = s := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hgroup ▸ hg)
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have hsplit : 2 * (n / 2) + n % 2 = n := by omega
    have hpow : s ^ n = s ^ (n % 2) := by
      conv_lhs => rw [← hsplit]
      rw [zpow_add, zpow_mul]
      change (s ^ (2 : ℤ)) ^ (n / 2) * s ^ (n % 2) = _
      simp [show s ^ (2 : ℤ) = 1 by exact hss]
    rw [hpow] at hn
    rcases hmod with hm | hm
    · exact (hne (by simpa [hm] using hn.symm)).elim
    · simpa [hm] using hn.symm
  rintro _ ⟨v, ⟨hv, hvV⟩, rfl⟩ ⟨_, ⟨w, ⟨hw, hwV⟩, rfl⟩, he⟩
  have hAψ (z : ℂ) (hz : z ∈ unitDisk) : A z = φ' (ψ z) := by
    rw [hA hz]
    change J z = J (φ (ψ z))
    rw [hψ.2.2.2.2.1 hz]
  have he' : A v = c * A w := by
    rw [hAψ v hv, hAψ w hw, ← hceq _ (hψ.2.2.1 hw), ← hg', he]
  exact Set.disjoint_left.mp hdisj hvV.1 (he'.symm ▸ hwV.2)

private theorem disk_pair_proper {C : Set ℂ} {ψ φ : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk C ψ φ) : C ≠ univ := by
  intro hC
  have hφ : Differentiable ℂ φ := fun z => hψ.2.1.2 z (hC.symm ▸ mem_univ z)
  have hb : Bornology.IsBounded (range φ) := by
    apply (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset
    exact range_subset_iff.mpr (fun z => hψ.2.2.2.1 (hC.symm ▸ mem_univ z))
  have he := hφ.apply_eq_apply_of_bounded hb (ψ 0) (ψ (1 / 2))
  rw [hψ.2.2.2.2.1 (disk_mem_iff.mpr (by simp)),
    hψ.2.2.2.2.1 (disk_mem_iff.mpr (by norm_num [norm_div]))] at he
  norm_num at he

/-- Disk boundary neighborhoods with disjoint images under every nonidentity
symmetry. The exceptional directions come from the half-plane coordinates. -/
private theorem affineSymmetries_boundary_patches {C : Set ℂ} {F ψ φ : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk C ψ φ)
    (hΓ : IsDiscreteRealAffineGroupOn C (affineSymmetries C F)) :
    ∃ E : Set ℂ, E.Countable ∧ ∀ ξ ∈ unitCircle, ξ ∉ E →
      ∃ V ∈ 𝓝 ξ, ∀ g ∈ affineSymmetries C F, g ≠ 1 →
        Disjoint (ψ '' (unitDisk ∩ V)) (g '' (ψ '' (unitDisk ∩ V))) := by
  have hsc := simplyConnected_of_disk_pair hψ
  have hD : DiskSpec.IsDomain C := by
    exact ⟨⟨ψ 0, hψ.2.2.1 (disk_mem_iff.mpr (by simp))⟩, hψ.2.1.1,
      hsc.isPathConnected.isConnected.isPreconnected⟩
  rcases discrete_real_affine_classification C (affineSymmetries C F) hD hsc
      (disk_pair_proper hψ) hΓ with
    htriv | ⟨s, hs, hgrp⟩ | ⟨t, hgrp, _, hform⟩ |
      ⟨t, ht, s, hs, _, _, _, hgrp, _, Q, Qi, hQ, a, r, ha, ha₁, hr, hmul, hinv⟩
  · refine ⟨∅, countable_empty, fun ξ _ _ => ⟨univ, univ_mem, fun g hg hne => ?_⟩⟩
    exact (hne (Subgroup.mem_bot.mp (htriv ▸ hg))).elim
  · exact ⟨∅, countable_empty, fun ξ hξ _ => halfturn_symmetry_patches hψ hΓ hgrp hs ξ hξ⟩
  · exact affineSymmetries_cyclic_patches hψ hgrp hform
  · exact affineSymmetries_dihedral_patches hψ ht hs hgrp hQ ha ha₁ hr hmul hinv

private theorem positive_local_injectivity {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {α : ℝ} (hp : IsPositiveRescaledHistory h)
    (hα₀ : ‖h.F 0‖ < α) (hC : IsOpen (h.positiveComponent α)) :
    ∃ z : ℂ, ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ h.positiveComponent α ∧
      InjOn h.F (Metric.ball z r) := by
  let C := h.positiveComponent α
  have hCB : C ⊆ h.kernel := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hB := rescaledKernel_domain hp.1
  have h0B : (0 : ℂ) ∈ h.kernel :=
    mem_connectedComponentIn hp.1.2.2.2.1.2.1
  have h0 : (0 : ℂ) ∈ C := mem_connectedComponentIn ⟨h0B, disk_mem_iff.mpr hα₀⟩
  have hF := hp.1.2.2.2.2.2.2.1.1
  have hA := plane_holomorphic_analytic hF
  obtain ⟨p, hpB, hreg, _⟩ := hp.1.2.2.2.2.2.2.2.2
  have hnear : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv h.F z ≠ 0 := by
    apply ((hA 0 h0B).deriv.eventually_eq_zero_or_eventually_ne_zero).resolve_left
    intro hz
    exact hreg (hA.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hB.2.isPreconnected h0B hz hpB)
  have hnearC : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ C :=
    nhdsWithin_le_nhds (hC.mem_nhds h0)
  obtain ⟨z, hzC, hz⟩ := (hnearC.and hnear).exists
  have hnon := rescaledLimit_nonconstant hp.1
  obtain ⟨R, V, p, q, _, _, hzV, _, hpq, _, hpow, _⟩ :=
    YeChenII.Germs.power_normal_form (M := .plane) (N := .plane) () ()
      hF hnon (hCB hzC) trivial trivial
  have hdeg := derivative_regular_degree hF hnon (hCB hzC) hz
  have he (w : ℂ) (hw : w ∈ V) : h.F w - h.F z = p w := by
    have he := hpow w hw
    change h.F w - h.F z = p w ^ GermSpec.degree (M := .plane) (N := .plane) h.F z at he
    rwa [hdeg, pow_one] at he
  obtain ⟨r, hr, hsub⟩ :=
    Metric.isOpen_iff.mp (hC.inter hpq.1.1) z ⟨hzC, hzV⟩
  refine ⟨z, r, hr, hsub.trans inter_subset_left, fun x hx y hy hxy => ?_⟩
  apply hpq.2.2.2.2.1.injOn (hsub hx).2 (hsub hy).2
  rw [← he x (hsub hx).2, ← he y (hsub hy).2, hxy]

private theorem positive_sector_cover {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {α : ℝ} (hp : IsPositiveRescaledHistory h)
    (hα₀ : ‖h.F 0‖ < α) (hα : α < h.α₀) {ψ φ : ℂ → ℂ}
    (hψ : D12Complex.BiholomorphicPair unitDisk (h.positiveComponent α) ψ φ) :
    ∃ E : Set ℂ, E.Countable ∧ ∀ ξ ∈ unitCircle, ξ ∉ E →
      ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
        UnivalentOn (HiSectorsSpec.annularSector ξ r δ) (h.F ∘ ψ) := by
  let C := h.positiveComponent α
  obtain ⟨z, ρ, hρ, hball, hinj⟩ := positive_local_injectivity hp hα₀ hψ.2.1.1
  obtain ⟨E, hE, hsep⟩ := affineSymmetries_boundary_patches hψ
    (affineSymmetries_isolated hρ hball hinj)
  refine ⟨E, hE, fun ξ hξ hx => ?_⟩
  obtain ⟨V, hV, hdisj⟩ := hsep ξ hξ hx
  obtain ⟨r, δ, hr, hr₁, hδ, hδ₁, hSsub⟩ := annularSector_subset_nhds hV
  obtain ⟨v, g, hv⟩ := annularSector_disk_pair hξ hr hr₁ hδ hδ₁
  let S := HiSectorsSpec.annularSector ξ r δ
  have hSD : S ⊆ unitDisk := fun w hw => disk_mem_iff.mpr hw.2.1
  have hSopen : IsOpen S := hv.2.1.1
  have hψS : ψ '' S = C ∩ φ ⁻¹' S := by
    ext w
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hψ.2.2.1 (hSD hw), by simpa only [mem_preimage, hψ.2.2.2.2.1 (hSD hw)] using hw⟩
    · rintro ⟨hw, hwS⟩
      exact ⟨φ w, hwS, hψ.2.2.2.2.2 hw⟩
  have hψOpen : IsOpen (ψ '' S) := by
    rw [hψS]
    exact ContinuousOn.isOpen_inter_preimage
      (fun w hw => (hψ.2.1.2 w hw).continuousAt.continuousWithinAt) hψ.2.1.1 hSopen
  have hpatch : ψ '' S ⊆ ψ '' (unitDisk ∩ V) :=
    image_mono (subset_inter hSD hSsub)
  have hU := positive_univalent_of_disjoint_symmetries rescaledZeroLagRelation_automorphism
    hp hα₀ hα hψOpen (hψ.2.2.1.comp hSD).image_subset (fun p hp' hne => ?_)
  · refine ⟨r, δ, hr, hr₁, hδ, hδ₁, ⟨⟨hSopen, fun w hw => ?_⟩, ?_⟩⟩
    · exact (hU.1.2 _ (mem_image_of_mem _ hw)).comp w (hψ.1.2 _ (hSD hw))
    · intro x hx y hy hxy
      exact hψ.2.2.2.2.1.injOn (hSD hx) (hSD hy)
        (hU.2 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hxy)
  · obtain ⟨k, hk, hform⟩ := affineFiberGroup_to_perm hp'
    have hkn : k ≠ 1 := by
      intro he
      have hb : p.2 = 0 := by simpa [he] using (hform 0).symm
      have ha : p.1 = 1 := by
        have hh := congrArg Complex.re ((hform 1).symm)
        simpa [he, hb] using hh
      exact hne (Prod.ext ha hb)
    simpa only [hform] using (hdisj k hk hkn).mono hpatch (image_mono hpatch)

/-- The positive-scale inner-function theorem, conditional on the two
fiber boundary theorems. -/
theorem rescaledFiberInner_conditional
    (sectorBoundary : fiberSectorBoundary_type)
    (fiberBoundary : rescaledFiberBoundary_type) : rescaledFiberInner_type := by
  intro d f u h α hp hα₀ hα ψ φ hψ
  obtain ⟨T, hT, hTc, hFT, hΔ⟩ := positive_target_kernel hp hα₀ hα
  obtain ⟨E, hE, hsectors⟩ := positive_sector_cover hp hα₀ hα hψ
  let I := {p : ℂ × ℝ × ℝ // p.1 ∈ unitCircle ∧
    0 < p.2.1 ∧ p.2.1 < 1 ∧ 0 < p.2.2 ∧ p.2.2 < 1 ∧
    UnivalentOn (HiSectorsSpec.annularSector p.1 p.2.1 p.2.2) (h.F ∘ ψ) }
  apply positiveInner_of_sector_cover sectorBoundary fiberBoundary
    rescaledComponentRelationGap radialBoundaryTest hp hα₀ hα hψ hT hTc hFT hΔ hE
    (fun i : I => i.1.1) (fun i => i.1.2.1) (fun i => i.1.2.2)
  · intro ξ hξ
    by_cases he : ξ ∈ E
    · exact Or.inl he
    · obtain ⟨r, δ, hr, hr₁, hδ, hδ₁, hu⟩ := hsectors ξ hξ he
      let i : I := ⟨(ξ, r, δ), hξ, hr, hr₁, hδ, hδ₁, hu⟩
      exact Or.inr (mem_iUnion.mpr ⟨i, hξ, Metric.mem_ball_self hδ⟩)
  · intro i
    obtain ⟨hi, hr, hr₁, hδ, hδ₁, huniv⟩ := i.2
    exact ⟨hi, hr, hr₁, hδ, hδ₁, huniv, annularSector_disk_pair hi hr hr₁ hδ hδ₁⟩

end YeChenII

theorem _root_.«YeChenII».«rescaledFiberInner» : _root_.«YeChenII».«HiInnerSpec».«rescaledFiberInner_type» :=
  @_root_.«YeChenII».«rescaledFiberInner_conditional» (@_root_.«YeChenII».«fiberSectorBoundary») (@_root_.«YeChenII».«rescaledFiberBoundary»)
