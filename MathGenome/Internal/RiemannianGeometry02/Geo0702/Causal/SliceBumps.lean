import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.SliceBumps
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.CausalCap
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeCutoff
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoMetricData
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.Causal.SliceBumps

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.MaximalFlowData
open SmoothManifolds.PartitionData (ScalarSmooth ScalarContDiffAt)
open SmoothManifolds (mem_globalSmoothAlgebra_iff scalarContDiffAt_iff scalarContDiffAt_of_chart
  scalarContDiff_add scalarContDiff_finsum sectionSupport_eq locallyFinite_eventuallyEq_finsum
  exists_compactly_supported_smooth_cutoff)
open P202.ConnectionData P202.GeodesicData P202.Geometry.ScalarCalculus
open P202.MetricData (tangentStructure)
open Specs.Geo0702.Causal.SliceBumps Specs.Geo0702.Causal.NormalData
open Specs.Geo0702.Causal.Chronology
open _root_.Geo0701.PseudoMetricData.Specs (PseudoMetric gradient differential IsLeviCivita)
open Set Filter
open scoped Topology BigOperators

universe u

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

open private chronological_iff_arc from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Chronology

private def smoothScalar (f : M → ℝ) (hf : ScalarSmooth S.smoothStructure.val f) :
    GlobalSmooth S := ⟨f, (mem_globalSmoothAlgebra_iff S f).mpr hf⟩

private theorem scalarSmooth (f : GlobalSmooth S) :
    ScalarSmooth S.smoothStructure.val f.val :=
  (mem_globalSmoothAlgebra_iff S f.val).mp f.property

private theorem scalar_derivative_chart (f : GlobalSmooth S) (p : M)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (hp : p ∈ d.source) {F : Euclidean n → ℝ} {W : Set (Euclidean n)}
    (hW : IsOpen W) (hpW : (d p).val ∈ W) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F W)
    (he : (fun z => F (d z).val) =ᶠ[𝓝 p] f.val) (v : TangentSpace S p) :
    differential f p v = fderiv ℝ F (d p).val
      ((tangentStructure S).fiberCoordinates.equiv d hd p hp v) := by
  apply SmoothManifolds.VectorFields.tangent_action_coordinates S
    (tangentStructure S).fiberCoordinates p d hd hp v (scalarGerm S f.val p) F
  exact ⟨⟨W, hW, hpW, hF⟩,
    (Filter.Germ.coe_eq.mpr he).trans
      (scalarGerm_val ((scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth f p))).symm⟩

private theorem gradient_eq_of_chart (g : PseudoMetric S) (f : GlobalSmooth S) (p : M)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (hp : p ∈ d.source) {F : Euclidean n → ℝ} {W : Set (Euclidean n)}
    (hW : IsOpen W) (hpW : (d p).val ∈ W) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F W)
    (he : (fun z => F (d z).val) =ᶠ[𝓝 p] f.val)
    (w : TangentSpace S p)
    (hD : HasFDerivAt F (((g.form p w).comp
      ((tangentStructure S).fiberCoordinates.equiv d hd p hp).symm.toLinearMap).toContinuousLinearMap) (d p).val) :
    gradient g f p = w := by
  apply sub_eq_zero.mp
  apply (g.nondegenerate p).1
  intro v
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  rw [_root_.Geo0701.PseudoMetricData.gradient_pairing,
    scalar_derivative_chart f p d hd hp hW hpW hF he, hD.fderiv]
  change g.form p w (((tangentStructure S).fiberCoordinates.equiv d hd p hp).symm
    ((tangentStructure S).fiberCoordinates.equiv d hd p hp v)) = _
  rw [LinearEquiv.symm_apply_apply]


private theorem past_smul {g : LorentzMetric S} (o : TimeOrientation g) (p : M)
    {v : TangentSpace S p} (hv : v ∈ o.past p) {a : ℝ} (ha : 0 < a) :
    a • v ∈ o.past p := by
  obtain ⟨e, _, _, hcone, _, _⟩ := ConeAlgebra.adaptedCoordinates o p
  apply (hcone _).mpr
  simpa only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos ha, mul_neg] using
    mul_lt_mul_of_pos_left ((hcone _).mp hv) ha

private theorem cutoff_chart {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)}
    {V : Set M} (N : ConvexNormalNeighborhood C F V) (X : Spacetime S)
    (hC : IsLeviCivita X.metric.toPseudoMetric C) (q : V)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val) :
    let inv : Euclidean n → M := fun x => d.symm ⟨x, mem_univ x⟩
    let W := {x : Euclidean n | (⟨x, mem_univ x⟩ : ModelSpace n .euclidean) ∈ d.target ∧
      inv x ∈ V}
    IsOpen W ∧ ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ConeCutoff.cutoff N X q (inv x)) W := by
  let i : Euclidean n → ModelSpace n .euclidean := fun x => ⟨x, mem_univ x⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  have hw : IsOpen (d.target ∩ d.symm ⁻¹' V) := by
    simpa [inter_comm] using d.symm.isOpen_inter_preimage N.isOpen
  refine ⟨hw.preimage hi, fun x hx => ?_⟩
  let y : V := ⟨d.symm (i x), hx.2⟩
  have hy := d.map_target hx.1
  have he : (d y).val = x := congrArg Subtype.val (d.right_inv hx.1)
  have hh := ((ConeCutoff.cutoff_properties N X hC q y).2.2 d hd hy).1
  rw [he] at hh
  exact hh.contDiffWithinAt

/-- A radial cutoff, multiplied by a compact cutoff which equals one near the cap. -/
private theorem localPastBump_of_time (X : Spacetime S) (hX : GloballyHyperbolic X)
    (t : M → ℝ) (ht : IsTimeFunction X t) (p : M) (O : Set M)
    (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : GlobalSmooth S, IsCompact (tsupport H.val) ∧ H.val p = 1 ∧
      IsConeBump X O {y | t y ≤ t p} X.timeOrientation.past H := by
  classical
  let : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨h, C, F, hC, _, hN⟩ := NormalNeighborhoods.exists_normal_neighborhoods X
  obtain ⟨V, N, hpV, hVO, hchart, _, _⟩ := hN p O hO hpO
  obtain ⟨d₀, _, hVd, hcomp, _⟩ := hchart
  have hVcomp : IsCompact (closure V) :=
    hcomp.of_isClosed_subset isClosed_closure (closure_mono hVd)
  obtain ⟨D, hD, hpD, hDV⟩ := hX.1 p V N.isOpen hpV
  obtain ⟨q, hqD, hq⟩ := mem_closure_iff_nhds.mp (Chronology.nearby_timelike X p).1
    (D ∩ {q : M | q ∈ V ∧
      (causalFuture X q ∩ {y | t y ≤ t p} ⊆ V ∧
        IsCompact (causalFuture X q ∩ {y | t y ≤ t p})) ∧
      (causalPast X q ∩ {y | t p ≤ t y} ⊆ V ∧
        IsCompact (causalPast X q ∩ {y | t p ≤ t y}))})
    (inter_mem (hD.1.mem_nhds hpD) (CausalCap.eventuallyCompactCaps X hX t ht p V N.isOpen hpV hVcomp))
  let cap := causalFuture X q ∩ {y | t y ≤ t p}
  have hcap : cap ⊆ V := hqD.2.2.1.1
  have hcapc : IsCompact cap := hqD.2.2.1.2
  let q' : V := ⟨q, hqD.2.1⟩
  let p' : V := ⟨p, hpV⟩
  obtain ⟨a, b, γ, hγ, ha, hb⟩ := chronological_iff_arc.mp hq.1
  have hγc := (timelike_positive_length hγ).1
  have hlog : p' ∈ N.futureTimelikeLog X.timeOrientation q' :=
    (Chronology.local_chronology N X.timeOrientation hC q' p').mp
      ⟨a, b, γ, hγ, fun s hs => hDV (hD.2 a b γ hγc (ha.symm ▸ hqD.1) (hb.symm ▸ hpD) hs),
        ha, hb⟩
  let f := ConeCutoff.cutoff N X q'
  have hfp : 0 < f p := (ConeCutoff.cutoff_properties N X hC q' p').1.mpr hlog
  have hf_nonneg (y : M) : 0 ≤ f y := by
    unfold f ConeCutoff.cutoff Specs.Geo0702.Causal.ConeCutoff.cutoff
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  obtain ⟨χ, ⟨hχ, hχ01, ⟨B, hB, hcapB, hχB⟩, hχV⟩, hχc⟩ :=
    exists_compactly_supported_smooth_cutoff S cap V hcapc N.isOpen hcap
  let α := (f p)⁻¹
  have hα : 0 < α := inv_pos.mpr hfp
  let H₀ : M → ℝ := fun y => (α * χ y) * f y
  have hsupp : tsupport H₀ ⊆ tsupport χ := by
    apply closure_mono
    intro y hy
    exact fun hz => hy (by simp [H₀, show χ y = 0 from hz])
  have hcoord (y : V) (d : ModelChart n .euclidean M)
      (hd : d ∈ S.smoothStructure.val) (hy : y.val ∈ d.source) :
      ∃ W : Set (Euclidean n), IsOpen W ∧ (d y).val ∈ W ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Euclidean n => f (d.symm ⟨x, mem_univ x⟩)) W ∧
        (fun z : M => f (d.symm ⟨(d z).val, mem_univ _⟩)) =ᶠ[𝓝 y.val] f := by
    obtain ⟨hW, hfW⟩ := cutoff_chart N X hC q' d hd
    exact ⟨_, hW, ⟨d.map_source hy, by simpa only [d.left_inv hy] using y.property⟩, hfW,
      Filter.mem_of_superset (d.open_source.mem_nhds hy) (fun z hz => congrArg f (d.left_inv hz))⟩
  have hsmooth : ScalarSmooth S.smoothStructure.val H₀ := by
    intro y
    by_cases hy : y ∈ V
    · obtain ⟨d, hd, hyd⟩ := S.smoothStructure.property.1.1 y
      have hf : ScalarContDiffAt ⊤ S.smoothStructure.val f y :=
        scalarContDiffAt_of_chart S.smoothStructure.property.1 hd hyd
          (by
            obtain ⟨W, hW, hyW, hfW, he⟩ := hcoord ⟨y, hy⟩ d hd hyd
            exact ⟨W, hW, hyW, _, hfW, he⟩)
      exact ((SmoothManifolds.ScalarContDiffAt.const _ _ α y).mul (hχ y)).mul hf
    · have hzero : H₀ =ᶠ[𝓝 y] (fun _ => 0) :=
        Filter.mem_of_superset ((isClosed_closure (s := Function.support χ)).isOpen_compl.mem_nhds
          (fun hz => hy (hχV hz))) (fun z hz => by
            change z ∉ tsupport χ at hz
            simp [H₀, image_eq_zero_of_notMem_tsupport hz])
      exact (SmoothManifolds.ScalarContDiffAt.const _ _ 0 y).congr hzero.symm
  let H := smoothScalar H₀ hsmooth
  refine ⟨H, hχc.of_isClosed_subset isClosed_closure hsupp, ?_,
    (hsupp.trans hχV).trans hVO, fun y => mul_nonneg (mul_nonneg hα.le (hχ01 y).1) (hf_nonneg y), ?_⟩
  · have hpCap : p ∈ cap := ⟨⟨a, b, γ, hγc, ha, hb⟩, show t p ≤ t p from le_rfl⟩
    change H₀ p = 1
    simp [H₀, hχB (hcapB hpCap), α, hfp.ne']
  · intro y hyt hypos
    change 0 < H₀ y at hypos
    have hyV : y ∈ V := hχV (hsupp (subset_closure hypos.ne'))
    let y' : V := ⟨y, hyV⟩
    have hyf : 0 < f y := by
      by_contra! hyf
      exact hypos.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (hχ01 y).1) hyf)
    have hprop := ConeCutoff.cutoff_properties N X hC q' y'
    have hry := hprop.1.mp hyf
    obtain ⟨l, r, δ, hδ, _, hl, hr⟩ :=
      (Chronology.local_chronology N X.timeOrientation hC q' y').mpr hry
    have hyCap : y ∈ cap := ⟨⟨l, r, δ, (timelike_positive_length hδ).1, hl, hr⟩, hyt⟩
    obtain ⟨d, hd, hyd⟩ := S.smoothStructure.property.1.1 y
    obtain ⟨W, hW, hyW, hfW, he⟩ := hcoord y' d hd hyd
    have heH : (fun z : M => α * f (d.symm ⟨(d z).val, mem_univ _⟩)) =ᶠ[𝓝 y] H.val := by
      filter_upwards [he, hB.mem_nhds (hcapB hyCap)] with z hz hzB
      change α * f (d.symm ⟨(d z).val, mem_univ _⟩) = H₀ z
      rw [hz]
      simp [H₀, hχB hzB]
    have hgrad := (hprop.2.2 d hd hyd).2.2
    let w : TangentSpace S y := ConeCutoff.gradient N X q' y'
    let E := (tangentStructure S).fiberCoordinates.equiv d hd y hyd
    let g := X.metric.toPseudoMetric
    have hmap :
        ((g.form y (α • w)).comp E.symm.toLinearMap).toContinuousLinearMap =
          α • ((g.form y w).comp E.symm.toLinearMap).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      change g.form y (α • w) (E.symm v) = α * g.form y w (E.symm v)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hEq := gradient_eq_of_chart g H y d hd hyd hW hyW
      (contDiffOn_const.mul hfW) heH (α • w) (by
        change HasFDerivAt _ ((g.form y (α • w)).comp E.symm.toLinearMap).toContinuousLinearMap _
        rw [hmap]
        exact hgrad.const_mul α)
    rw [hEq]
    exact past_smul X.timeOrientation y (hprop.2.1 hyf).1 hα

theorem localPastBump : LocalPastBump.{u} := by
  intro n M _ S X hX t ht c p hp O hO hpO
  subst c
  exact localPastBump_of_time X hX t ht.1 p O hO hpO

/-- Reversing the orientation reverses causal reachability and exchanges the cones. -/
private theorem reverse_time (X : Spacetime S) (hX : GloballyHyperbolic X)
    (t : M → ℝ) (ht : IsTimeFunction X t) :
    ∃ o : TimeOrientation X.metric, (∀ p, o.past p = X.timeOrientation.future p) ∧
      let Y : Spacetime S := ⟨X.metric, o, X.connected⟩
      GloballyHyperbolic Y ∧ IsTimeFunction Y (fun p => -t p) := by
  obtain ⟨o, ho, hrev⟩ := causal_reverse X.timeOrientation
  obtain ⟨oo, hoo, hrev'⟩ := causal_reverse o
  have hpast (p : M) : o.past p = X.timeOrientation.future p := by
    ext v
    change -v ∈ o.future p ↔ _
    rw [ho p]
    change -(-v) ∈ X.timeOrientation.future p ↔ _
    exact Iff.of_eq (congrArg (fun w : TangentSpace S p => w ∈ X.timeOrientation.future p) (neg_neg v))
  have hoo' : oo = X.timeOrientation := by
    have hfun : oo.future = X.timeOrientation.future := funext (fun p => (hoo p).trans (hpast p))
    cases oo
    generalize he : X.timeOrientation = oX at hfun ⊢
    cases oX
    congr
  rw [hoo'] at hrev'
  let Y : Spacetime S := ⟨X.metric, o, X.connected⟩
  have hXY (p q : M) : CausalReachable X p q → CausalReachable Y q p := by
    rintro ⟨a, b, γ, hγ, ha, hb⟩
    exact ⟨a, b, _, (hrev hγ).1, by simpa only [add_sub_cancel_left] using hb,
      by simpa only [add_sub_cancel_right] using ha⟩
  have hYX (p q : M) : CausalReachable Y p q → CausalReachable X q p := by
    rintro ⟨a, b, γ, hγ, ha, hb⟩
    exact ⟨a, b, _, (hrev' hγ).1, by simpa only [add_sub_cancel_left] using hb,
      by simpa only [add_sub_cancel_right] using ha⟩
  refine ⟨o, hpast, ⟨?_, ?_⟩, ht.1.neg, ?_⟩
  · intro p U hU hp
    obtain ⟨V, hV, hpV, hVU⟩ := hX.1 p U hU hp
    refine ⟨V, ⟨hV.1, ?_⟩, hpV, hVU⟩
    intro a b γ hγ ha hb s hs
    have hmaps := hV.2 a b (fun r => γ (a + b - r)) (hrev' hγ).1
      (by simpa only [add_sub_cancel_left] using hb)
      (by simpa only [add_sub_cancel_right] using ha)
    have hs' : a + b - s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa only [sub_sub_cancel] using hmaps hs'
  · intro p q
    have he : causalDiamond Y p q = causalDiamond X q p := by
      ext y
      constructor
      · rintro ⟨hy₁, hy₂⟩
        exact ⟨hYX _ _ hy₂, hYX _ _ hy₁⟩
      · rintro ⟨hy₁, hy₂⟩
        exact ⟨hXY _ _ hy₂, hXY _ _ hy₁⟩
    change IsCompact (causalDiamond Y p q)
    rw [he]
    exact hX.2 q p
  · intro p q hpq hne
    exact neg_lt_neg (ht.2 q p (hYX _ _ hpq) hne.symm)

theorem localFutureBump : LocalFutureBump.{u} := by
  intro n M _ S X hX t ht c p hp O hO hpO
  obtain ⟨o, ho, hY, ht'⟩ := reverse_time X hX t ht.1
  let Y : Spacetime S := ⟨X.metric, o, X.connected⟩
  obtain ⟨H, hcomp, hnorm, hsupp, hnonneg, hgrad⟩ :=
    localPastBump_of_time Y hY (fun y => -t y) ht' p O hO hpO
  refine ⟨H, hcomp, hnorm, hsupp, hnonneg, fun y hy hypos => ?_⟩
  rw [← ho y]
  have hle : t p ≤ t y := hp.symm ▸ hy
  exact hgrad y (show -t y ≤ -t p from neg_le_neg hle) hypos

/-- A zero of a nonnegative smooth scalar is a local minimum in every chart. -/
private theorem gradient_zero_at_zero (g : PseudoMetric S) (f : GlobalSmooth S) (p : M)
    (hn : ∀ q, 0 ≤ f.val q) (hp : f.val p = 0) :
    gradient g f p = 0 := by
  obtain ⟨d, hd, hpd⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨W, hW, hpW, F, hF, he⟩ :=
    ((scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth f p)).2 d hd hpd
  let i : Euclidean n → ModelSpace n .euclidean := fun x => ⟨x, mem_univ x⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  have hi' : i (d p).val = d p := Subtype.ext rfl
  have hpoint : i (d p).val ∈ d.target := hi'.symm ▸ d.map_source hpd
  have hcont : ContinuousAt (fun x => d.symm (i x)) (d p).val :=
    (d.symm.continuousAt hpoint).comp hi.continuousAt
  have htp : d.symm (i (d p).val) = p := by rw [hi', d.left_inv hpd]
  have hloc : IsLocalMin F (d p).val := by
    have htend := hcont.tendsto
    rw [htp] at htend
    have hrep := he.comp_tendsto htend
    have ht : d.target ∈ 𝓝 (i (d p).val) := hi'.symm ▸ d.open_target.mem_nhds (d.map_source hpd)
    have htarget : ∀ᶠ x in 𝓝 (d p).val, i x ∈ d.target := hi.continuousAt ht
    have hz : F (d p).val = 0 := he.eq_of_nhds.trans hp
    filter_upwards [hrep, htarget] with x hx hxt
    change F (d p).val ≤ F x
    have hdx : (d (d.symm (i x))).val = x := congrArg Subtype.val (d.right_inv hxt)
    change F (d (d.symm (i x))).val = f.val (d.symm (i x)) at hx
    rw [hdx] at hx
    rw [hz, hx]
    exact hn _
  have hD := (hF.contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)
    |>.hasFDerivAt
  rw [hloc.fderiv_eq_zero] at hD
  apply gradient_eq_of_chart g f p d hd hpd hW hpW hF he 0
  convert hD using 1
  ext v
  simp

private theorem gradient_eq_sum (g : PseudoMetric S) {ι : Type*} (s : Finset ι)
    (f : ι → GlobalSmooth S) (H : GlobalSmooth S) (p : M)
    (he : (fun q => ∑ i ∈ s, (f i).val q) =ᶠ[𝓝 p] H.val) :
    gradient g H p = ∑ i ∈ s, gradient g (f i) p := by
  classical
  apply sub_eq_zero.mp
  apply (g.nondegenerate p).1
  intro v
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  rw [_root_.Geo0701.PseudoMetricData.gradient_pairing, map_sum, LinearMap.sum_apply]
  simp_rw [_root_.Geo0701.PseudoMetricData.gradient_pairing]
  change scalarDerivative S H.val p v = ∑ i ∈ s, scalarDerivative S (f i).val p v
  have hs (i : ι) := (scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth (f i) p)
  rw [scalarDerivative_congr ((scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth H p)) he.symm]
  have hfun : (fun q => ∑ i : s, (f i).val q) = fun q => ∑ i ∈ s, (f i).val q :=
    funext fun q => Finset.sum_coe_sort s (fun i => (f i).val q)
  have hsum := scalarDerivative_sum (fun i : s => (f i).val) (fun i => hs i) v
  change scalarDerivative S (fun q => ∑ i : s, (f i).val q) p v =
    ∑ i : s, scalarDerivative S (f i).val p v at hsum
  rw [hfun, Finset.sum_coe_sort s (fun i => scalarDerivative S (f i).val p v)] at hsum
  exact hsum

/-- The compact-band refinement selects the positive loci. Their closures are
locally finite, which also controls the full closed support of the sum. -/
private theorem pastSliceBump_of_time (X : Spacetime S) (hX : GloballyHyperbolic X)
    (t : M → ℝ) (ht : IsTimeFunction X t) (c : ℝ) (O : Set M)
    (hO : IsOpen O) (hOc : {p | t p = c} ⊆ O) :
    ∃ H : GlobalSmooth S, (∀ p, t p = c → 1 < H.val p) ∧
      IsConeBump X O {y | t y ≤ c} X.timeOrientation.past H := by
  classical
  let : T2Space M := S.topologicalManifold.hausdorff
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let : LocallyCompactSpace M := SmoothManifolds.TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let A := {p : M | t p = c}
  let K₀ : CompactExhaustion M := CompactExhaustion.choice M
  let K := K₀.shiftr.shiftr
  let band (k : ℕ) := (K (k + 2) \ interior (K (k + 1))) ∩ A
  have hbandcp (k : ℕ) : IsCompact (band k) :=
    ((K.isCompact _).diff isOpen_interior).inter_right (isClosed_eq ht.1 continuous_const)
  have hband (y : M) (hy : y ∈ A) : y ∈ band (K₀.find y) := by
    refine ⟨?_, hy⟩
    exact ⟨K₀.mem_find y, fun h => (K₀.mem_sdiff_shiftr_find y).2 (interior_subset h)⟩
  have hlocalB (k : ℕ) (x : band k) :
      ∃ f : GlobalSmooth S, 1 < f.val x ∧
        IsConeBump X (O \ K k) {y | t y ≤ c} X.timeOrientation.past f := by
    have hxK : x.val ∉ K k := fun h => x.property.1.2 (K.subset_interior_succ _ h)
    obtain ⟨f, _, hfx, hfs, hfn, hfg⟩ :=
      localPastBump_of_time X hX t ht x (O \ K k) (hO.sdiff (K.isClosed k))
        ⟨hOc x.property.2, hxK⟩
    let ff := smoothScalar (fun y => f.val y + f.val y)
      (scalarContDiff_add (scalarSmooth f) (scalarSmooth f))
    have hff : ∀ y, ff.val y = f.val y + f.val y := fun _ => rfl
    have hsup : tsupport ff.val ⊆ tsupport f.val := by
      apply closure_mono
      intro y hy hzero
      exact hy (by rw [hff, show f.val y = 0 from hzero, add_zero])
    refine ⟨ff, ?_, hsup.trans hfs, fun y => add_nonneg (hfn y) (hfn y), ?_⟩
    · rw [hff, hfx]
      norm_num
    · intro y hyt hy
      have hfpos : 0 < f.val y := by rw [hff] at hy; linarith
      have hv := hfg y (show t y ≤ t x from (show t x = c from x.property.2).symm ▸ hyt) hfpos
      have hg : gradient X.metric.toPseudoMetric ff y =
          gradient X.metric.toPseudoMetric f y + gradient X.metric.toPseudoMetric f y := by
        let fs : Fin 2 → GlobalSmooth S := fun _ => f
        simpa [fs, two_nsmul] using gradient_eq_sum X.metric.toPseudoMetric Finset.univ
          fs ff y (Eventually.of_forall (fun z => by simp [fs, hff, two_mul]))
      rw [hg, ← two_smul ℝ]
      exact past_smul X.timeOrientation y hv (by norm_num)
  choose g hgpos hg using hlocalB
  let B (k : ℕ) (x : band k) := {y : M | 1 < (g k x).val y}
  have hB (k : ℕ) (x : M) (hx : x ∈ band k) : B k ⟨x, hx⟩ ∈ 𝓝 x := by
    have hc := ((scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth (g k ⟨x, hx⟩) x)).1
    exact continuousAt_const.eventually_lt hc (hgpos k ⟨x, hx⟩)
  choose T hT using fun k => (hbandcp k).elim_nhds_subcover' (fun x hx => B k ⟨x, hx⟩) (hB k)
  let I (k : ℕ) : Set (band k) := T k
  let ι := Σ k, I k
  let f (i : ι) := g i.1 i.2.val
  have hf (i : ι) : IsConeBump X (O \ K i.1) {y | t y ≤ c} X.timeOrientation.past (f i) :=
    hg i.1 i.2.val
  have hcover (y : M) (hy : y ∈ A) : ∃ i : ι, 1 < (f i).val y := by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hT _ (hband y hy))
    exact ⟨⟨_, ⟨x, hx⟩⟩, hxy⟩
  have hclosed : LocallyFinite (fun i : ι => tsupport (f i).val) := by
    intro y
    let m := K₀.find y + 3
    have hy : y ∈ interior (K m) := K.subset_interior_succ (K₀.find y + 2) (K₀.mem_find y)
    refine ⟨interior (K m), isOpen_interior.mem_nhds hy, ?_⟩
    have hfin : (⋃ k ≤ m, range (Sigma.mk k) : Set ι).Finite :=
      (finite_le_nat _).biUnion fun k _ => finite_range _
    apply hfin.subset
    rintro ⟨k, i⟩ ⟨z, hz, hz'⟩
    refine mem_iUnion₂.mpr ⟨k, ?_, ⟨i, rfl⟩⟩
    exact le_of_not_ge (fun h => ((hf ⟨k, i⟩).1 hz).2 (K.subset h (interior_subset hz')))
  have hl : LocallyFinite (fun i => sectionSupport (f i).val) := hclosed
  let H₀ : M → ℝ := fun y => ∑ᶠ i, (f i).val y
  let H := smoothScalar H₀ (scalarContDiff_finsum (fun i => scalarSmooth (f i)) hl)
  have hsupp : tsupport H.val ⊆ ⋃ i, tsupport (f i).val := by
    apply closure_minimal _ (hclosed.isClosed_iUnion (fun _ => isClosed_closure))
    intro y hy
    by_contra hn
    have hz (i : ι) : (f i).val y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (mem_iUnion.mpr ⟨i, h⟩))
    exact hy (by change H₀ y = 0; simp [H₀, hz])
  refine ⟨H, ?_, hsupp.trans (iUnion_subset fun i => (fun z hz => ((hf i).1 hz).1)),
    fun y => finsum_nonneg (fun i => (hf i).2.1 y), ?_⟩
  · intro y hy
    obtain ⟨i, hi⟩ := hcover y hy
    have hfin : (Function.support (fun j => (f j).val y)).Finite :=
      (hclosed.point_finite y).subset (fun j hj => subset_closure hj)
    have hle : (f i).val y ≤ H.val y := by
      change (f i).val y ≤ ∑ᶠ j, (f j).val y
      rw [finsum_eq_sum _ hfin]
      exact Finset.single_le_sum (fun j _ => (hf j).2.1 y)
        (hfin.mem_toFinset.mpr (lt_trans zero_lt_one hi).ne')
    exact hi.trans_le hle
  · intro y hyA hypos
    obtain ⟨s, he⟩ := locallyFinite_eventuallyEq_finsum
      (f := fun i => (f i).val) hl y
    have hval : H.val y = ∑ i ∈ s, (f i).val y := he.eq_of_nhds
    have hpos : ∃ i ∈ s, 0 < (f i).val y := by
      by_contra! hn
      exact hypos.not_ge (hval.trans_le (Finset.sum_nonpos hn))
    obtain ⟨j, hj, hjpos⟩ := hpos
    have hvj := (hf j).2.2 y hyA hjpos
    let : TopologicalSpace (TangentSpace S y) := Specs.Geo0702.Causal.Conventions.fiberTopology S y
    have hsum : ∀ s' : Finset ι,
        (∑ i ∈ s', gradient X.metric.toPseudoMetric (f i) y) = 0 ∨
        (∑ i ∈ s', gradient X.metric.toPseudoMetric (f i) y) ∈ X.timeOrientation.past y := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => exact Or.inl (Finset.sum_empty)
      | @insert i s' hi ih =>
        rw [Finset.sum_insert hi]
        by_cases hp : 0 < (f i).val y
        · have hvi := (hf i).2.2 y hyA hp
          rcases ih with hzero | hpast
          · exact Or.inr (by rwa [hzero, add_zero])
          · exact Or.inr ((ConeAlgebra.coneConvexity X.timeOrientation y).2.2.2
              _ hvi _ (subset_closure hpast))
        · have hzero := gradient_zero_at_zero X.metric.toPseudoMetric (f i) y
            (hf i).2.1 (le_antisymm (le_of_not_gt hp) ((hf i).2.1 y))
          rwa [hzero, zero_add]
    rw [gradient_eq_sum X.metric.toPseudoMetric s f H y he.symm]
    have hsplit : (∑ i ∈ s, gradient X.metric.toPseudoMetric (f i) y) =
        gradient X.metric.toPseudoMetric (f j) y +
          ∑ i ∈ s.erase j, gradient X.metric.toPseudoMetric (f i) y := by
      let v (i : ι) := gradient X.metric.toPseudoMetric (f i) y
      change (∑ i ∈ s, v i) = v j + ∑ i ∈ s.erase j, v i
      calc
        (∑ i ∈ s, v i) = ∑ i ∈ insert j (s.erase j), v i := congrArg (fun T : Finset ι => ∑ i ∈ T, v i) (Finset.insert_erase hj).symm
        _ = _ := Finset.sum_insert (Finset.notMem_erase j s)
    rw [hsplit]
    rcases hsum (s.erase j) with hzero | hpast
    · rwa [hzero, add_zero]
    · exact (ConeAlgebra.coneConvexity X.timeOrientation y).2.2.2
        _ hvj _ (subset_closure hpast)

theorem pastSliceBump : PastSliceBump.{u} := by
  intro n M _ S X hX t ht c O hO hOc
  exact pastSliceBump_of_time X hX t ht.1 c O hO hOc

theorem futureSliceBump : FutureSliceBump.{u} := by
  intro n M _ S X hX t ht c O hO hOc
  obtain ⟨o, ho, hY, ht'⟩ := reverse_time X hX t ht.1
  let Y : Spacetime S := ⟨X.metric, o, X.connected⟩
  obtain ⟨H, hlevel, hsupp, hnonneg, hgrad⟩ :=
    pastSliceBump_of_time Y hY (fun y => -t y) ht' (-c) O hO
      (fun p hp => hOc (neg_injective hp))
  exact ⟨H, fun p hp => hlevel p (congrArg Neg.neg hp), hsupp, hnonneg,
    fun y hy hypos => ho y ▸ hgrad y (show -t y ≤ -c from neg_le_neg (show c ≤ t y from hy)) hypos⟩

end

end Geo0702.Causal.SliceBumps
