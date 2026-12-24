import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Fiber
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiReflection
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadialEst
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSectors
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology MeasureTheory
open D12Complex (BiholomorphicPair DiskPhiInv)
open YeChenII.DiskSpec YeChenII.FiberSpec YeChenII.HiRadialWeightSpec YeChenII.TrRadialEstSpec
open YeChenII.HiReflectionSpec (angularNull nontangentialLimit)

open private disk_mem circle_mem sector_locally_disk angularNull_iff_hausdorff
  tendsto_of_local_extension from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiReflection
open private radial_norm radial_sub_norm radial_mem_unit dyadic_tendsto dyadic_nonneg dyadic_lt_one from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadialEst
open private inverse_pair_cover diskPhiInv_norm_deriv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius

namespace YeChenII

local notation "radialPoint" => HiRadialWeightSpec.radialPoint

private theorem sector_eq (ξ : ℂ) (r δ : ℝ) :
    HiSectorsSpec.annularSector ξ r δ =
      HiReflectionSpec.annularSector r (ball ξ δ) := by
  ext z
  simp [HiSectorsSpec.annularSector, HiReflectionSpec.annularSector,
    Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem pair_univalent {U V : Set ℂ} {p q : ℂ → ℂ}
    (h : BiholomorphicPair U V p q) : UnivalentOn U p :=
  ⟨h.1, h.2.2.2.2.1.injOn⟩

private theorem pair_image {U V : Set ℂ} {p q : ℂ → ℂ}
    (h : BiholomorphicPair U V p q) : p '' U = V :=
  Subset.antisymm (image_subset_iff.mpr h.2.2.1)
    (fun y hy => ⟨q y, h.2.2.2.1 hy, h.2.2.2.2.2 hy⟩)

private theorem univalent_comp {U V : Set ℂ} {p q : ℂ → ℂ}
    (hp : UnivalentOn V p) (hq : UnivalentOn U q) (hm : MapsTo q U V) :
    UnivalentOn U (p ∘ q) :=
  ⟨⟨hq.1.1, fun z hz => (hp.1.2 _ (hm hz)).comp z (hq.1.2 z hz)⟩, hp.2.comp hq.2 hm⟩

private theorem pair_deriv_ne {U V : Set ℂ} {p q : ℂ → ℂ}
    (h : BiholomorphicPair U V p q) {z : ℂ} (hz : z ∈ U) : deriv p z ≠ 0 := by
  have hcomp := ((h.2.1.2 _ (h.2.2.1 hz)).hasDerivAt.comp z (h.1.2 _ hz).hasDerivAt)
  have he : (q ∘ p) =ᶠ[𝓝 z] id :=
    (show ∀ᶠ w in 𝓝 z, w ∈ U from h.1.1.mem_nhds hz).mono fun w hw => h.2.2.2.2.1 hw
  have hid := (hcomp.congr_of_eventuallyEq he.symm).deriv
  intro hzero
  simp [hzero] at hid

private theorem pair_radius {C : Set ℂ} {ψ φ : ℂ → ℂ}
    (h : BiholomorphicPair unitDisk C ψ φ) {w : ℂ} (hw : w ∈ unitDisk) :
    CoverdefsSpec.planeCoveringRadius C (ψ w) = (1 - ‖w‖ ^ 2) * ‖deriv ψ w‖ := by
  have hc : LiftSpec.HolomorphicCover (E := .plane) (B := .plane) unitDisk C ψ :=
    inverse_pair_cover (M := .plane) (N := .plane)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  obtain ⟨⟨ha, hb, haD, hbD, hl, hr⟩, _, hb0⟩ := diskAutomorphism_normalized w hw
  have hbc : LiftSpec.HolomorphicCover (E := .plane) (B := .plane)
      unitDisk unitDisk (DiskPhiInv w) :=
    inverse_pair_cover (M := .plane) (N := .plane) hb ha hbD haD hr hl
  have hz := h.2.2.1 hw
  have hconn : IsPreconnected C := by
    rw [← pair_image h]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.image ψ
      (fun z hz => (h.1.2 z hz).continuousAt.continuousWithinAt)
  have hpoint : RadiusSpec.PointedDiskCover (M := .plane) C (ψ w)
      (ψ ∘ DiskPhiInv w) := by
    refine ⟨hz, ?_, congrArg ψ hb0⟩
    rw [hconn.connectedComponentIn hz]
    exact Lift.holomorphic_cover_comp hbc hc
  have hnorm := (pointedDiskCover_radius hpoint).1
  change CoverdefsSpec.planeCoveringRadius C (ψ w) =
    ‖deriv (ψ ∘ DiskPhiInv w) 0‖ at hnorm
  have hψ : DifferentiableAt ℂ ψ (DiskPhiInv w 0) := hb0.symm ▸ h.1.2 _ hw
  have hchain := (hψ.hasDerivAt.comp 0
    (hb.2 _ (disk_mem.mpr (by simp))).hasDerivAt).deriv
  rw [hnorm, hchain, hb0, norm_mul, diskPhiInv_norm_deriv hw, mul_comm]

private theorem radius_derivative_identity {C S : Set ℂ} {F ψ φ v g : ℂ → ℂ}
    (hp : BiholomorphicPair unitDisk C ψ φ) (hv : BiholomorphicPair unitDisk S v g)
    (hs : S ⊆ unitDisk) (hF : UnivalentOn S (F ∘ ψ)) {z : ℂ} (hz : z ∈ unitDisk) :
    CoverdefsSpec.planeCoveringRadius C (ψ (v z)) * ‖deriv F (ψ (v z))‖ =
      ((1 - ‖v z‖ ^ 2) / ‖deriv v z‖) * ‖deriv (F ∘ (ψ ∘ v)) z‖ := by
  have hvz := hv.2.2.1 hz
  have hd := hs hvz
  have hw := hp.2.2.1 hd
  have hdiff : DifferentiableAt ℂ F (ψ (v z)) := by
    have hmem : φ (ψ (v z)) ∈ S := (hp.2.2.2.2.1 hd).symm ▸ hvz
    apply ((hF.1.2 _ hmem).comp (ψ (v z)) (hp.2.1.2 _ hw)).congr_of_eventuallyEq
    filter_upwards [hp.2.1.1.mem_nhds hw] with w hw'
    exact congrArg F (hp.2.2.2.2.2 hw').symm
  have hchain := (hdiff.hasDerivAt.comp z
    ((hp.1.2 _ hd).hasDerivAt.comp z (hv.1.2 _ hz).hasDerivAt)).deriv
  change deriv (F ∘ (ψ ∘ v)) z = _ at hchain
  rw [pair_radius hp hd, hchain, norm_mul, norm_mul]
  field_simp [norm_ne_zero_iff.mpr (pair_deriv_ne hv hz)]

private theorem radial_one_mem (θ : ℝ) : radialPoint 1 θ ∈ unitCircle := by
  exact circle_mem.mpr (by simp [radial_norm])

private theorem radial_nt {f : ℂ → ℂ} {θ : ℝ} {y : ℂ}
    (h : nontangentialLimit f unitDisk (radialPoint 1 θ) y) :
    Tendsto (fun t : ℝ => f (radialPoint t θ)) (𝓝[<] 1) (𝓝 y) := by
  apply (h 2 (by norm_num)).comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (fun t : ℝ => radialPoint t θ) 1 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht₀
    have ht₁ : t < 1 := ht
    have hpos : 0 < t := ht₀
    exact ⟨radial_mem_unit hpos.le ht₁ θ, by
      change ‖radialPoint t θ - radialPoint 1 θ‖ < 2 * (1 - ‖radialPoint t θ‖)
      rw [radial_sub_norm, radial_norm, abs_of_nonpos (sub_nonpos.mpr ht₁.le), abs_of_pos hpos]
      linarith⟩

private theorem nt_of_radial_estimate {p : ℂ → ℂ} {θ : ℝ} {y : ℂ}
    (h : ∀ K : ℝ, 1 < K →
      Tendsto p (𝓝[approachRegion θ K] (radialPoint 1 θ)) (𝓝 y)) :
    nontangentialLimit p unitDisk (radialPoint 1 θ) y := by
  intro K hK
  exact (h K hK).mono_left (nhdsWithin_mono _ fun _ hz => ⟨hz.1, hz.2.le⟩)

private theorem nt_sector_iff {r : ℝ} {A : Set ℂ} (hr : r < 1) (hA : IsOpen A)
    {a : ℂ} (ha : a ∈ unitCircle ∩ A) (p : ℂ → ℂ) (y : ℂ) :
    nontangentialLimit p (HiReflectionSpec.annularSector r A) a y ↔
      nontangentialLimit p unitDisk a y := by
  obtain ⟨O, hO, haO, _, heq⟩ := sector_locally_disk hA hr ha
  have hev : HiReflectionSpec.annularSector r A =ᶠ[𝓝 a] unitDisk := by
    filter_upwards [hO.mem_nhds haO] with z hz
    exact propext ⟨fun h => (show z ∈ O ∩ unitDisk by rw [← heq]; exact ⟨hz, h⟩).2,
      fun h => (show z ∈ O ∩ HiReflectionSpec.annularSector r A by rw [heq]; exact ⟨hz, h⟩).2⟩
  unfold nontangentialLimit
  exact forall_congr' fun M => imp_congr_right fun _ =>
    iff_of_eq (congrArg (fun l => Tendsto p l (𝓝 y)) (nhdsWithin_eq_iff_eventuallyEqSet.mpr (hev.inter EventuallyEq.rfl)))

private theorem angular_bad_ae {E : Set ℂ} {P : ℂ → Prop} :
    angularNull {a ∈ E | ¬ P a} ↔
      ∀ᵐ θ : ℝ ∂volume, radialPoint 1 θ ∈ E → P (radialPoint 1 θ) := by
  rw [angularNull, ae_iff]
  rw [show (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ⁻¹' {a ∈ E | ¬ P a} =
    {t : ℝ | ¬ (radialPoint 1 t ∈ E → P (radialPoint 1 t))} by
      ext t
      simp [HiRadialWeightSpec.radialPoint, not_imp]]

private theorem sector_radial_factor {S E : Set ℂ} {v g b : ℂ → ℂ} {a : ℂ}
    (hv : BiholomorphicPair unitDisk S v g) (hS : S ⊆ unitDisk) (ha : a ∈ E) (haC : a ∈ unitCircle)
    (hloc : ∃ (W V : Set ℂ) (p q : ℂ → ℂ) (L K : NNReal),
      a ∈ W ∧ V ∩ unitCircle ⊆ b '' E ∧ BiholomorphicPair W V p q ∧
      EqOn p g (W ∩ S) ∧ EqOn q v (V ∩ unitDisk) ∧ EqOn p b (W ∩ E) ∧
      LipschitzOnWith L p W ∧ LipschitzOnWith K q V)
    {θ : ℝ} (hb : b a = radialPoint 1 θ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℝ in 𝓝[<] 1,
      (1 - ‖v (radialPoint t θ)‖ ^ 2) / ‖deriv v (radialPoint t θ)‖ ≤ M * (1 - t) := by
  obtain ⟨W, V, p, q, L, K, haW, _, hp, _, hq, hpb, _, hK⟩ := hloc
  have hpa : p a = radialPoint 1 θ := (hpb ⟨haW, ha⟩).trans hb
  have hbV : radialPoint 1 θ ∈ V := hpa ▸ hp.2.2.1 haW
  have hqa : q (radialPoint 1 θ) = a := hpa ▸ hp.2.2.2.2.1 haW
  have hswap : BiholomorphicPair V W q p :=
    ⟨hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2, hp.2.2.2.2.1⟩
  let c := ‖deriv q (radialPoint 1 θ)‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr (pair_deriv_ne hswap hbV))
  have hc' : c < ‖deriv q (radialPoint 1 θ)‖ :=
    half_lt_self (norm_pos_iff.mpr (pair_deriv_ne hswap hbV))
  have hdiff : DifferentiableOn ℂ q V := fun z hz => (hp.2.1.2 z hz).differentiableWithinAt
  have hcont : ContinuousAt (fun z => ‖deriv q z‖) (radialPoint 1 θ) :=
    (hdiff.analyticAt (hp.2.1.1.mem_nhds hbV)).deriv.continuousAt.norm
  have ht : Tendsto (fun t => radialPoint t θ) (𝓝[<] 1) (𝓝 (radialPoint 1 θ)) :=
    (show ContinuousAt (fun t : ℝ => (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) 1
      from (Complex.continuous_ofReal.mul continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨2 * ((K : ℝ) + 1) / c, by positivity, ?_⟩
  filter_upwards [ht.eventually (hp.2.1.1.mem_nhds hbV),
    (hcont.tendsto.comp ht).eventually (Ioi_mem_nhds hc'),
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Iio 1),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t htV htc ht₁ ht₀
  let z := radialPoint t θ
  have hz : z ∈ unitDisk := radial_mem_unit ht₀.le ht₁ θ
  have hder : deriv v z = deriv q z := by
    apply Filter.EventuallyEq.deriv_eq
    have hev : ∀ᶠ w in 𝓝 z, w ∈ V ∩ unitDisk := (hp.2.1.1.inter isOpen_ball).mem_nhds ⟨htV, hz⟩
    exact hev.mono fun w hw => (hq hw).symm
  have hz' := disk_mem.mp (hS (hv.2.2.1 hz))
  have hLip : ‖v z - a‖ ≤ (K : ℝ) * (1 - t) := by
    have hh := hK.dist_le_mul _ htV _ hbV
    rw [dist_eq_norm, dist_eq_norm, hqa, hq ⟨htV, hz⟩, radial_sub_norm,
      abs_of_nonpos (sub_nonpos.mpr (le_of_lt ht₁))] at hh
    convert hh using 1
    ring
  have hdepth : 1 - ‖v z‖ ≤ ‖v z - a‖ := by
    have hna := circle_mem.mp haC
    have htri := norm_sub_norm_le a (v z)
    rwa [hna, norm_sub_rev] at htri
  have hprod : 1 - ‖v z‖ ^ 2 ≤ 2 * ((K : ℝ) + 1) * (1 - t) := by
    calc
      _ = (1 - ‖v z‖) * (1 + ‖v z‖) := by ring
      _ ≤ ((K : ℝ) * (1 - t)) * 2 :=
        mul_le_mul (hdepth.trans hLip) (by linarith) (by positivity)
          (mul_nonneg (NNReal.coe_nonneg K) (sub_nonneg.mpr ht₁.le))
      _ ≤ _ := by nlinarith [show 0 < 1 - t by exact sub_pos.mpr ht₁]
  change (1 - ‖v z‖ ^ 2) / ‖deriv v z‖ ≤ _
  rw [hder]
  calc
    _ ≤ (1 - ‖v z‖ ^ 2) / c :=
      div_le_div_of_nonneg_left (by nlinarith [norm_nonneg (v z)]) hc (le_of_lt htc)
    _ ≤ (2 * ((K : ℝ) + 1) * (1 - t)) / c := div_le_div_of_nonneg_right hprod hc.le
    _ = _ := by ring

private theorem dyadic_derivative_tendsto {G : ℂ → ℂ} {θ B : ℝ}
    (hB : ∀ᶠ m : ℕ in atTop, dyadicDerivative G m θ ≤ B * (1 / 2 : ℝ) ^ ((m : ℝ) / 4)) :
    Tendsto (fun m => dyadicDerivative G m θ) atTop (𝓝 0) := by
  let q : ℝ := (1 / 2 : ℝ) ^ (1 / 4 : ℝ)
  have hq : Tendsto (fun m : ℕ => q ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [q]; positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  apply squeeze_zero' (Eventually.of_forall fun m => by unfold dyadicDerivative; positivity) _
    (by simpa using hq.const_mul B)
  filter_upwards [hB] with m hm
  convert hm using 2
  dsimp [q]
  rw [← Real.rpow_mul_natCast (by norm_num)]
  congr 1
  ring

theorem fiberSectorBoundary_conditional : FiberSpec.fiberSectorBoundary_type := by
  classical
  intro C F ψ φ hψ ξ r δ hξ hr hr₁ hδ hδ₁
  dsimp only
  rw [sector_eq]
  intro hF v g hv
  let S := HiReflectionSpec.annularSector r (ball ξ δ)
  let E := outerArc ξ δ
  have hS : S ⊆ unitDisk := fun _ hz => disk_mem.mpr hz.2.1
  let u := ψ ∘ v
  let G := F ∘ u
  have hG : UnivalentOn unitDisk G :=
    univalent_comp (p := F ∘ ψ) (q := v) hF (pair_univalent hv) hv.2.2.1
  have hid (z : ℂ) (hz : z ∈ unitDisk) :
      CoverdefsSpec.planeCoveringRadius C (u z) * ‖deriv F (u z)‖ =
        ((1 - ‖v z‖ ^ 2) / ‖deriv v z‖) * ‖deriv G z‖ :=
    radius_derivative_identity hψ hv hS hF hz
  refine ⟨hid, ?_⟩
  obtain ⟨b, hb, hinj, hloc, hnull, hnt, _⟩ :=
    sector_boundary_reflection r (ball ξ δ) v g hr.le hr₁ isOpen_ball hv
  have hvBoundary (a : ℂ) (ha : a ∈ E) : Tendsto v (𝓝[unitDisk] (b a)) (𝓝 a) := by
    obtain ⟨W, V, p, q, L, K, haW, _, hp, _, hq, hpb, _, _⟩ := hloc a ha
    have hpb' := hpb ⟨haW, ha⟩
    have hq' := hp.2.2.2.2.1 haW
    have hpa := hp.2.2.1 haW
    have ht := tendsto_of_local_extension hp.2.1.1 hpa
      (hp.2.1.2 _ hpa).continuousAt hq
    rwa [hq', hpb'] at ht
  obtain ⟨D, c, _, _, radial⟩ := radialEstimates
  obtain ⟨pstar, hpstar, _, _⟩ := radial ψ (pair_univalent hψ)
  obtain ⟨ystar, hystar, _, hdyadic⟩ := radial G hG
  let P (a : ℂ) := ∃ x ∈ frontier C, nontangentialLimit ψ unitDisk a x
  let Q (w : ℂ) := ∃ y : ℂ, nontangentialLimit G unitDisk w y
  have hp : ∀ᵐ θ : ℝ ∂volume, P (radialPoint 1 θ) := by
    filter_upwards [hpstar] with θ hθ
    exact ⟨pstar θ, pair_image hψ ▸ hθ.1, nt_of_radial_estimate hθ.2⟩
  have hq : ∀ᵐ θ : ℝ ∂volume, Q (radialPoint 1 θ) := by
    filter_upwards [hystar] with θ hθ
    exact ⟨ystar θ, nt_of_radial_estimate hθ.2⟩
  have hqNull : angularNull {w ∈ (univ : Set ℂ) | ¬ Q w} :=
    angular_bad_ae.mpr (hq.mono fun _ h _ => h)
  have hbq : angularNull {a ∈ E | ¬ Q (b a)} := by
    apply (hnull _ (fun _ ha => ha.1)).mp
    apply measure_mono_null _ hqNull
    exact preimage_mono (by rintro _ ⟨a, ha, rfl⟩; exact ⟨mem_univ _, ha.2⟩)
  have hgood : angularNull {a ∈ E | ¬ (P a ∧ Q (b a))} := by
    apply angular_bad_ae.mpr
    filter_upwards [hp, angular_bad_ae.mp hbq] with θ hpθ hqθ ha
    exact ⟨hpθ, hqθ ha⟩
  have hlim {a : ℂ} (ha : a ∈ E) (h : P a ∧ Q (b a)) :
      ∃ x ∈ frontier C, ∃ y : ℂ,
        nontangentialLimit ψ unitDisk a x ∧
        nontangentialLimit (F ∘ ψ) unitDisk a y ∧
        nontangentialLimit u unitDisk (b a) x ∧ nontangentialLimit G unitDisk (b a) y := by
    obtain ⟨⟨x, hx, hpx⟩, y, hqy⟩ := h
    have hpxS := (nt_sector_iff hr₁ isOpen_ball ha ψ x).mpr hpx
    have hFyS := (hnt (F ∘ ψ) a ha y).mp hqy
    exact ⟨x, hx, y, hpx, (nt_sector_iff hr₁ isOpen_ball ha (F ∘ ψ) y).mp hFyS,
      (hnt ψ a ha x).mpr hpxS, hqy⟩
  refine ⟨b, hb, hinj, hvBoundary, hnull, ?_, ?_⟩
  · apply angular_bad_ae.mpr
    filter_upwards [angular_bad_ae.mp hgood] with θ hθ ha
    obtain ⟨x, hx, y, h1, h2, _, _⟩ := hlim ha (hθ ha)
    exact ⟨x, hx, y, h1, h2⟩
  · let Bad := b '' {a ∈ E | ¬ (P a ∧ Q (b a))}
    have himage : angularNull Bad := (hnull _ (fun _ ha => ha.1)).mpr hgood
    have hae : ∀ᵐ θ : ℝ ∂volume, radialPoint 1 θ ∉ Bad := by
      have hBad : {w ∈ Bad | ¬ False} = Bad := by ext w; simp only [mem_ofPred_eq, not_false_eq_true, and_true]
      exact (angular_bad_ae (E := Bad) (P := fun _ => False)).mp (hBad.symm ▸ himage)
    filter_upwards [hae, hdyadic] with θ hθ hdec hθE
    obtain ⟨a, ha, hba⟩ := hθE
    have hPQ : P a ∧ Q (b a) := by
      by_contra hn
      exact hθ ⟨a, ⟨ha, hn⟩, hba⟩
    obtain ⟨x, hx, y, h1, h2, h3, h4⟩ := hlim ha hPQ
    rw [hba] at h3 h4
    obtain ⟨M, hM, hfactor⟩ := sector_radial_factor hv hS ha ha.1 (hloc a ha) hba
    have upper : ∀ᶠ t : ℝ in 𝓝[<] 1,
        CoverdefsSpec.planeCoveringRadius C (u (radialPoint t θ)) *
          ‖deriv F (u (radialPoint t θ))‖ ≤ M * (1 - t) * ‖deriv G (radialPoint t θ)‖ := by
      filter_upwards [hfactor, (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Iio 1),
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with t ht ht₁ ht₀
      rw [hid _ (radial_mem_unit ht₀.le ht₁ θ)]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    obtain ⟨B, _, hB⟩ := hdec.1
    have hzero := dyadic_derivative_tendsto hB
    refine ⟨a, ha, hba, x, hx, y, h1, h2, h3, radial_nt h3, h4,
      ⟨M, hM, hfactor.and upper⟩, hzero, ?_⟩
    apply squeeze_zero' _ _ (by simpa using hzero.const_mul M)
    · exact Eventually.of_forall fun m => by
        have hz := radial_mem_unit (dyadic_nonneg m) (dyadic_lt_one m) θ
        have hvz : ‖v (dyadicPoint m θ)‖ < 1 := disk_mem.mp (hS (hv.2.2.1 hz))
        change 0 ≤ CoverdefsSpec.planeCoveringRadius C (u (dyadicPoint m θ)) *
          ‖deriv F (u (dyadicPoint m θ))‖
        rw [hid (dyadicPoint m θ) hz]
        have hgap : 0 ≤ 1 - ‖v (dyadicPoint m θ)‖ ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hvz.le)
            (show 0 ≤ 1 + ‖v (dyadicPoint m θ)‖ by positivity)]
        positivity
    · filter_upwards [dyadic_tendsto.eventually upper] with m hm
      simpa [dyadicDerivative, dyadicPoint, dyadicRadius, mul_assoc, u] using hm

/-- After rotation to the direction one, the polar coordinates of a sector
form an open rectangle. -/
private theorem sector_one_simplyConnected {r δ : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hδ : 0 < δ) (hδ₁ : δ < 1) :
    IsSimplyConnected (HiSectorsSpec.annularSector 1 r δ) := by
  let c : ℝ := 1 - δ ^ 2 / 2
  have hc₀ : 0 < c := by dsimp [c]; nlinarith
  have hc₁ : c < 1 := by dsimp [c]; nlinarith
  let β := Real.arccos c
  have hβ₀ : 0 < β := Real.arccos_pos.mpr hc₁
  have hβπ : β < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcosβ : Real.cos β = c := Real.cos_arccos (by linarith) hc₁.le
  let R := Ioo r 1 ×ˢ Ioo (-β) β
  let S := HiSectorsSpec.annularSector 1 r δ
  have hangle {z : ℂ} (hz : z ≠ 0) :
      dist ((‖z‖⁻¹ : ℝ) • z) 1 < δ ↔ |z.arg| < β := by
    let n : ℂ := (‖z‖⁻¹ : ℝ) • z
    have hn : ‖n‖ = 1 := by
      simp [n, hz]
    have hnr : n.re = Real.cos z.arg := by
      rw [Complex.cos_arg hz]
      simp only [n, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, div_eq_mul_inv]
      ring
    have hsq : ‖n - 1‖ ^ 2 = 2 - 2 * Real.cos z.arg := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hn]
      simp [hnr]
      ring
    have hcos : ‖n - 1‖ < δ ↔ c < Real.cos z.arg := by
      constructor <;> intro h <;> dsimp [c] at * <;>
        nlinarith [norm_nonneg (n - 1)]
    rw [dist_eq_norm]
    change ‖n - 1‖ < δ ↔ _
    rw [hcos, ← hcosβ, ← Real.cos_abs z.arg]
    exact Real.strictAntiOn_cos.lt_iff_gt
      ⟨hβ₀.le, hβπ.le⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩
  have hmem {z : ℂ} : z ∈ S ↔ z ∈ Complex.polarCoord.source ∧ Complex.polarCoord z ∈ R := by
    simp only [Complex.polarCoord_apply, Complex.polarCoord_source]
    constructor
    · intro hz
      have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hr.trans hz.1))
      have hangle' := (hangle hz₀).mp hz.2.2
      exact ⟨Complex.mem_slitPlane_iff_arg.mpr
        ⟨ne_of_lt ((le_abs_self _).trans_lt (hangle'.trans hβπ)), hz₀⟩,
        ⟨⟨hz.1, hz.2.1⟩, abs_lt.mp hangle'⟩⟩
    · rintro ⟨hz, hrad, harg⟩
      exact ⟨hrad.1, hrad.2,
        (hangle (Complex.mem_slitPlane_iff_arg.mp hz).2).mpr (abs_lt.mpr harg)⟩
  have hsrc : S ⊆ Complex.polarCoord.source := fun _ hz => (hmem.mp hz).1
  have htarget : R ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact fun p hp => ⟨hr.trans hp.1.1, by linarith [hp.2.1], hp.2.2.trans hβπ⟩
  have heq : Complex.polarCoord '' S = R := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ hz => (hmem.mp hz).2) ?_
    intro p hp
    exact ⟨Complex.polarCoord.symm p, hmem.mpr ⟨Complex.polarCoord.map_target (htarget hp),
      (Complex.polarCoord.right_inv (htarget hp)).symm ▸ hp⟩,
      Complex.polarCoord.right_inv (htarget hp)⟩
  have hconv : Convex ℝ R := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hne : R.Nonempty := ⟨((r + 1) / 2, 0), ⟨by dsimp; linarith, by dsimp; linarith⟩,
    ⟨by dsimp; linarith, hβ₀⟩⟩
  let : ContractibleSpace R := hconv.contractibleSpace hne
  exact (Complex.polarCoord.homeomorphOfImageSubsetSource hsrc heq).toHomotopyEquiv.simplyConnectedSpace

private theorem sector_pair {ξ : ℂ} {r δ : ℝ} (hξ : ξ ∈ unitCircle)
    (hr : 0 < r) (hr₁ : r < 1) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ v g : ℂ → ℂ, BiholomorphicPair unitDisk (HiSectorsSpec.annularSector ξ r δ) v g := by
  let S := HiSectorsSpec.annularSector ξ r δ
  have hn := circle_mem.mp hξ
  have hξ₀ : ξ ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulRight₀ ξ hξ₀
  have he : e '' HiSectorsSpec.annularSector 1 r δ = S := by
    have hm (z : ℂ) :
        e z ∈ S ↔ z ∈ HiSectorsSpec.annularSector 1 r δ := by
      have hnz : ‖z * ξ‖ = ‖z‖ := by simp [hn]
      have hd : dist ((‖z‖⁻¹ : ℝ) • (z * ξ)) ξ = dist ((‖z‖⁻¹ : ℝ) • z) 1 := by
        simp only [dist_eq_norm, Complex.real_smul]
        calc
          _ = ‖(((‖z‖⁻¹ : ℝ) : ℂ) * z - 1) * ξ‖ := by congr 1; ring
          _ = _ := by rw [norm_mul, hn, mul_one]
      change (r < ‖z * ξ‖ ∧ ‖z * ξ‖ < 1 ∧ dist ((‖z * ξ‖⁻¹ : ℝ) • (z * ξ)) ξ < δ) ↔ _
      rw [hnz, hd]
      rfl
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hm z).mpr hz
    · intro hw
      exact ⟨e.symm w, (hm _).mp (by simpa only [e.apply_symm_apply] using hw), e.apply_symm_apply w⟩
  have hsc : IsSimplyConnected S :=
    he ▸ e.isSimplyConnected_image.mpr (sector_one_simplyConnected hr hr₁ hδ hδ₁)
  have hOpen : IsOpen S := by
    dsimp [S]
    rw [sector_eq]
    let N : ℂ → ℂ := fun z => z / (‖z‖ : ℂ)
    have hN : ContinuousOn N {z | r < ‖z‖} :=
      continuous_id.continuousOn.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun z hz => by
          apply Complex.ofReal_ne_zero.mpr
          exact ne_of_gt (hr.trans (show r < ‖z‖ from hz))
    have hR : IsOpen {z : ℂ | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have heq : HiReflectionSpec.annularSector r (ball ξ δ) =
        ({z | r < ‖z‖} ∩ N ⁻¹' ball ξ δ) ∩ ball (0 : ℂ) 1 := by
      ext z
      simp [HiReflectionSpec.annularSector, N, and_assoc, and_comm]
    rw [heq]
    exact (hN.isOpen_inter_preimage hR isOpen_ball).inter isOpen_ball
  have hproper : S ≠ univ := by
    intro h
    have hz : (0 : ℂ) ∈ S := h.symm ▸ mem_univ _
    exact (not_lt_of_ge hr.le) (by simpa using hz.1)
  obtain ⟨z, hz⟩ := hsc.nonempty
  obtain ⟨g, v, hp, _⟩ := normalized_riemann_pair S
    ⟨⟨z, hz⟩, hOpen, hsc.isPathConnected.isConnected.isPreconnected⟩ hsc hproper z hz
  exact ⟨v, g, hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2, hp.2.2.2.2.1⟩

theorem rescaledFiberBoundary_conditional
    (sectors : HiSectorsSpec.rescaledFiberGroup_boundarySectors_type) :
    FiberSpec.rescaledFiberBoundary_type := by
  classical
  intro d f l h α hcase hα
  dsimp only
  intro ψ φ hψ
  let C := HiActionSpec.rescaledFiberDomain_value h α
  obtain ⟨e₁, e₂, hsector⟩ := sectors α hcase hα ψ φ hψ
  let good := {a ∈ unitCircle | a ≠ e₁ ∧ a ≠ e₂}
  have hex : ∀ᵐ θ : ℝ ∂volume, radialPoint 1 θ ∈ good := by
    let A := {a ∈ unitCircle | a ∈ ({e₁, e₂} : Set ℂ)}
    have hA : A ⊆ unitCircle := inter_subset_left
    let := MeasureTheory.Measure.nullSingletonClass_hausdorff ℂ (show (0 : ℝ) < 1 by norm_num)
    have hn : angularNull A := (angularNull_iff_hausdorff hA).mpr <|
      measure_mono_null (show A ⊆ ({e₁, e₂} : Set ℂ) from inter_subset_right)
        ((Set.finite_singleton e₂).insert e₁ |>.countable.measure_zero _)
    have hv : ∀ᵐ θ : ℝ ∂volume, radialPoint 1 θ ∉ A := by
      exact (angular_bad_ae (E := A) (P := fun _ => False)).mp
        (by simpa using hn)
    filter_upwards [hv] with θ hθ
    exact ⟨radial_one_mem θ, by simpa [A, radial_one_mem θ] using hθ⟩
  have hchoose (a : good) :
      ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
        UnivalentOn (HiSectorsSpec.annularSector a r δ) (h.F ∘ ψ) := by
    obtain ⟨r, δ, hr, hr₁, hδ, hδ₁, _, hu⟩ := hsector a a.2.1 a.2.2.1 a.2.2.2
    exact ⟨r, δ, hr, hr₁, hδ, hδ₁, hu⟩
  choose r δ hr hr₁ hδ hδ₁ hu using hchoose
  have hcover : good ⊆ ⋃ a : good, ball (a : ℂ) (δ a) := by
    intro a ha
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, mem_ball_self (hδ ⟨a, ha⟩)⟩
  obtain ⟨s, hsc, hs⟩ := (HereditarilyLindelofSpace.isLindelof good).elim_countable_subcover
    (fun a : good => ball (a : ℂ) (δ a)) (fun _ => isOpen_ball) hcover
  let : Countable s := hsc.to_subtype
  have hlocal (a : s) : ∀ᵐ θ : ℝ ∂volume,
      radialPoint 1 θ ∈ outerArc (a.1 : ℂ) (δ a.1) →
        fiberBoundaryLimits C h.F ψ (radialPoint 1 θ) := by
    obtain ⟨v, g, hv⟩ := sector_pair a.1.2.1 (hr a) (hr₁ a) (hδ a) (hδ₁ a)
    obtain ⟨_, b, _, _, _, _, hn, _⟩ := fiberSectorBoundary_conditional C h.F ψ φ hψ a
      (r a) (δ a) a.1.2.1 (hr a) (hr₁ a) (hδ a) (hδ₁ a) (hu a) v g hv
    exact angular_bad_ae.mp hn
  filter_upwards [hex, ae_all_iff.mpr hlocal] with θ hθ hlocalθ
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hs hθ)
  obtain ⟨haS, haBall⟩ := mem_iUnion.mp ha
  exact hlocalθ ⟨a, haS⟩ ⟨hθ.1, haBall⟩

end YeChenII

theorem _root_.«YeChenII».«fiberSectorBoundary» : _root_.«YeChenII».«FiberSpec».«fiberSectorBoundary_type» :=
  @_root_.«YeChenII».«fiberSectorBoundary_conditional»
theorem _root_.«YeChenII».«rescaledFiberBoundary» : _root_.«YeChenII».«FiberSpec».«rescaledFiberBoundary_type» :=
  @_root_.«YeChenII».«rescaledFiberBoundary_conditional» (@_root_.«YeChenII».«rescaledFiberGroup_boundarySectors»)
