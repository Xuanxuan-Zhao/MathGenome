import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.NormalDifferential
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.NormalSplitting
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Normal
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.Extension
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Geo0702.Focal.NormalDifferential

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.DifferentialData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open SmoothManifolds.PartitionData SmoothManifolds.BundleData
open SmoothManifolds (differential differential_spec)
open P202.Geometry P202.CurvatureData P202.JacobiVariationData P202.ConnectionData
open private phase_initial_jets_congr from MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.JacobiVariation
open P202.MetricData P202.GeodesicData P202.ExponentialData P202.ExponentialJacobiData
  P202.JacobiData P202.CurveConnectionData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Specs.Geo0702.Focal.NormalDifferential
open Set Filter
open scoped Topology

universe u
variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  (D : EmbeddedSubmanifold S T f g h)

local instance : TopologicalSpace (NormalVector D) := (normalBundle D).topology

private theorem phase_smooth :
    IsSmoothMap (normalManifold D) (phaseManifold T) (normalPhase D) := by
  let P := Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion
  letI := P.space.topology
  letI := D.geometry.splitting.orthogonal.right.topology
  intro z
  have h₁ := SmoothManifolds.manifoldContDiffAt_comp
    P.space.bundle.totalManifold.smoothStructure.property.1.1
    (D.geometry.splitting.orthogonal.right_inclusion z) (P.canonical_smooth _)
  exact SmoothManifolds.manifoldContDiffAt_comp
    (tangentBundle T).totalManifold.smoothStructure.property.1.1 h₁
    ((tangentRealization T).smooth_to_original _)

theorem exp_smooth : ExpSmoothType.{u} := by
  intro n m M N _ _ S T f g h D
  have hF := Geo0702.maximalGeodesicFamily_spec D.geometry.ambientLeviCivita
  have hopen := Geo0702.exponentialDomain_open D.geometry.ambientLeviCivita _ hF
  have hsm := Geo0701.C0106.smooth T _ _ hF
  refine ⟨hopen.preimage (continuous_iff_continuousAt.mpr (fun z => (phase_smooth D z).1)), ?_⟩
  intro z hz
  exact SmoothManifolds.manifoldContDiffAt_comp
    (phaseManifold T).smoothStructure.property.1.1 (phase_smooth D z) (hsm _ hz)


/-- Extend a smooth germ with boundaryless target by cutting off its chart
displacement inside a convex ball. This allows use of the global differential API. -/
private theorem smooth_representative {k l : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (R : SmoothManifold k .euclidean X) (Q : SmoothManifold l .euclidean Y)
    (F : X → Y) {U : Set X} (hU : IsOpen U)
    (hF : ManifoldSmoothOn R.smoothStructure.val Q.smoothStructure.val F U)
    (p : X) (hp : p ∈ U) :
    ∃ G : X → Y, IsSmoothMap R Q G ∧ G =ᶠ[𝓝 p] F := by
  obtain ⟨d, hd, hdp⟩ := Q.smoothStructure.property.1.1 (F p)
  let c : Euclidean l := (d (F p)).val
  let d' := SmoothManifolds.InteriorInverse.ambientChart d
  have hp' : F p ∈ d'.source := by simpa [d', modelSet] using hdp
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp d'.open_target c (d'.map_source hp')
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hp) ((hF p hp).1.preimage_mem_nhds
      (Filter.inter_mem (d'.open_source.mem_nhds hp')
        (d'.continuousAt hp' |>.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))))))
  obtain ⟨b, hb, hb01, hb1, hbs, _⟩ := SmoothManifolds.exists_local_bump R p V hV hpV
  let a : X → Euclidean l := fun y => c + b y • ((d (F y)).val - c)
  have ha (y : X) : a y ∈ Metric.ball c r := by
    by_cases hy : b y = 0
    · simpa [a, hy] using Metric.mem_ball_self (x := c) hr
    have hys := hVsub (hbs (subset_closure hy))
    have hdif : ‖(d (F y)).val - c‖ < r := by
      exact Metric.mem_ball.mp hys.2.2
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖c + b y • ((d (F y)).val - c) - c‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb01 y).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb01 y).2).trans_lt hdif
  have ha_sm (y : X) : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞)
      R.smoothStructure.val a y := by
    apply (SmoothManifolds.manifoldContDiffToEuclideanAt_iff_coordinates _ _ _ y).mpr
    intro j
    apply (SmoothManifolds.ScalarContDiffAt.const _ _ (c j) y).add
    apply SmoothManifolds.scalarContDiff_mul_of_support_subset hb (V := V) _ hbs
    intro z hz
    have hz' := hVsub hz
    have hdz : F z ∈ d.source := hz'.2.1.1
    have hj : ScalarContDiffAt (⊤ : ℕ∞) R.smoothStructure.val (fun y => (d (F y)).val j) z := by
      apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
      refine ⟨(continuous_apply j).continuousAt.comp ((continuous_subtype_val.continuousAt.comp (d.continuousAt hdz)).comp (hF z hz'.1).1), ?_⟩
      intro e he hze
      obtain ⟨W, hW, hzW, K, hK, hrep⟩ := (hF z hz'.1).2 e he d hd hze hdz
      exact ⟨W, hW, hzW, fun x => K x j, (contDiffOn_pi.mp hK) j,
        hrep.mono (fun x hx => congrFun hx j)⟩
    exact SmoothManifolds.ScalarContDiffAt.congr
      (SmoothManifolds.ScalarContDiffAt.add hj (SmoothManifolds.ScalarContDiffAt.const _ _ (-c j) z))
      (Eventually.of_forall fun _ => (sub_eq_add_neg _ _).symm)
  let G := d'.symm ∘ a
  have hGmem (y : X) : G y ∈ d.source := (d'.map_target (hrsub (ha y))).1
  have hcoord (y : X) : (d (G y)).val = a y := d'.right_inv (hrsub (ha y))
  have hG : IsSmoothMap R Q G := by
    intro y
    have hcont : ContinuousAt G y := (d'.symm.continuousAt (hrsub (ha y))).comp (ha_sm y).1
    refine ⟨hcont, ?_⟩
    intro e he j hj hy hGjy
    have ht := SmoothManifolds.chartContDiffAt_of_compatible
      (Q.smoothStructure.property.1.2 d hd j hj) (hGmem y) hGjy
    have hpre := SmoothManifolds.LocalCoordinateExtension.precomp ht hcont rfl
    have hlocal := (ha_sm y).2 e he hy
    change LocalCoordinateExtension _ (fun z => (d (G z)).val)
      (fun z => (j (G z)).val) y at hpre
    rw [show (fun z => (d (G z)).val) = a from funext hcoord] at hpre
    exact SmoothManifolds.LocalCoordinateExtension.comp hpre hlocal
  refine ⟨G, hG, ?_⟩
  filter_upwards [hb1, hV.mem_nhds hpV] with y hy hyV
  have hdy : F y ∈ d'.source := (hVsub hyV).2.1
  have hay : a y = d' (F y) := by simp [a, hy, d']
  exact (congrArg d'.symm hay).trans (d'.left_inv hdy)


private theorem tangent_normal_pairing (p : M) (x : TangentSpace S p)
    (ν : Specs.Geo0702.Immersion.ImmersionData.NormalFiber D.immersion
      D.geometry.ambientMetric p) :
    pairing h (f p) (D.immersion.differential p x) ν.val = 0 := by
  let P := Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion
  letI := P.space.topology
  have hn := ν.property
  change ν.val ∈ (D.geometry.ambientMetric.form p).orthogonal
    (P202.GaussWeingartenData.tangentImage D.immersion p) at hn
  have hz := hn (D.immersion.differential p x) ⟨x, rfl⟩
  rw [D.geometry.ambientForm p] at hz
  exact hz

private theorem pairing_jet (I : D13Unified.OpenTimeInterval)
    (q : ℝ → Phase T)
    (hq : IsGeodesicOn T D.geometry.ambientLeviCivita I.carrier q)
    (h0 : 0 ∈ I.carrier)
    (J : (s : ℝ) → TangentSpace T (q s).1)
    (hJ : IsJacobiField D.geometry.ambientLeviCivita (ambientCurvature D) I.carrier q J)
    (W : TangentSpace T (q 0).1)
    (hW : HasCovariantDerivativeAt D.geometry.ambientLeviCivita (fun s => (q s).1) J 0 W) :
    ∀ s ∈ I.carrier, pairing h (q s).1 (J s) (q s).2 =
      pairing h (q 0).1 (J 0) (q 0).2 + s * pairing h (q 0).1 W (q 0).2 := by
  obtain ⟨a, b, hab⟩ := JacobiIVP.pairing_velocity_affine h
    D.geometry.ambientLeviCivita D.geometry.isAmbientLeviCivita (ambientCurvature D)
    (CurvatureAlgebra.curvatureFiber_apply _) I q hq J hJ
  have ha : pairing h (q 0).1 (J 0) (q 0).2 = a := by simpa using hab 0 h0
  have hd := ParallelTransport.metric_pairing_deriv _ h D.geometry.isAmbientLeviCivita.2
    (mem_univ (0 : ℝ)) uniqueDiffWithinAt_univ hW (hq 0 h0).2
  have hd' : HasDerivAt (fun s => pairing h (q s).1 (J s) (q s).2)
      (pairing h (q 0).1 W (q 0).2) 0 := by
    simpa only [Geo0702.pairing, P202.MetricData.pairing, map_zero, add_zero, hasDerivWithinAt_univ] using hd
  have hb' : HasDerivAt (fun s : ℝ => a + b * s) b 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a)
  have hb : b = pairing h (q 0).1 W (q 0).2 := by
    apply HasDerivAt.unique _ hd'
    apply hb'.congr_of_eventuallyEq
    filter_upwards [I.isOpen.mem_nhds h0] with s hs
    exact hab s hs
  intro s hs
  rw [hab s hs, ha, ← hb, mul_comm]


private theorem tangent_neg_zero (p : N) : -(0 : TangentSpace T p) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro r
  change -(0 : ℝ) = 0
  exact neg_zero

private theorem castTangent_apply {p q : N} (e : p = q) (v : TangentSpace T p) :
    castTangent T e v = cast (congrArg (TangentSpace T) e) v := by
  subst q
  rfl

private theorem castTangent_trans {a b c : N} (hab : a = b) (hbc : b = c)
    (x : TangentSpace T a) :
    castTangent T hbc (castTangent T hab x) = castTangent T (hab.trans hbc) x := by
  subst b; subst c; rfl

private theorem differential_of_germ {k l : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (R : SmoothManifold k .euclidean X) (Q : SmoothManifold l .euclidean Y)
    {F G : X → Y} {p : X} (h : F =ᶠ[𝓝 p] G)
    {A : TangentSpace R p →ₗ[ℝ] TangentSpace Q (F p)}
    (hA : IsDifferential R Q F p A) :
    IsDifferential R Q G p ((castTangent Q h.eq_of_nhds).toLinearMap.comp A) := by
  have haux (y : Y) (e : F p = y) (v : TangentSpace R p)
      (j : SmoothManifolds.TangentData.SmoothGerm Q y) (k : SmoothManifolds.TangentData.SmoothGerm R p)
      (r : Y → ℝ) (hr : Germ.ofFun r = j.val) (hk : Germ.ofFun (r ∘ F) = k.val) :
      (castTangent Q e (A v)).val j = v.val k := by
    subst y
    exact hA v j k r hr hk
  intro v j k r hr hk
  exact haux (G p) h.eq_of_nhds v j k r hr
    ((Germ.coe_eq.mpr (h.fun_comp r)).trans hk)

/-- The geodesics issued from a smooth line in a normal-bundle chart
give a variation on a common time interval around any two marked times. -/
private theorem variation_on_chart_line (z : NormalVector D)
    (e : ModelChart (n + (m - n)) .euclidean (NormalVector D))
    (he : e ∈ (normalManifold D).smoothStructure.val) (hz : z ∈ e.source)
    (w : Euclidean (n + (m - n))) (t : ℝ)
    (ht : t ∈ ((ambientFamily D).interval (normalPhase D z)).carrier) :
    let c := GeodesicIVP.chartLine e z w
    let q := (ambientFamily D).curve (normalPhase D z)
    let I := ((ambientFamily D).interval (normalPhase D z)).carrier
    ∃ (K : D13Unified.OpenTimeInterval) (V : GeodesicVariation D.geometry.ambientLeviCivita q K.carrier),
      0 ∈ K.carrier ∧ t ∈ K.carrier ∧ K.carrier ⊆ I ∧
      (∀ s, V.phase (s, 0) = normalPhase D (c s)) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), V.phase (s, t) = (ambientFamily D).curve (normalPhase D (c s)) t := by
  dsimp only
  let C := D.geometry.ambientLeviCivita
  let F := ambientFamily D
  let q := F.curve (normalPhase D z)
  let I := F.interval (normalPhase D z)
  let c := GeodesicIVP.chartLine e z w
  let r := normalPhase D ∘ c
  have hF := Geo0702.maximalGeodesicFamily_spec C
  have hc0 : c 0 = z := GeodesicIVP.chartLine_zero e z hz w
  have hr0 : r 0 = normalPhase D z := congrArg (normalPhase D) hc0
  have h0 := (hF (normalPhase D z)).1
  obtain ⟨a, b, ha, hb, hK⟩ := JacobiIVP.exists_compact_interval I h0 ht
  let K : D13Unified.OpenTimeInterval := {
    carrier := Ioo a b
    nonempty := ⟨0, ha.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb⟩
    ordConnected := ordConnected_Ioo
    isOpen := isOpen_Ioo }
  have hKU : K.carrier ⊆ I.carrier := Ioo_subset_Icc_self.trans hK
  have h0K : 0 ∈ K.carrier := ⟨ha.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb⟩
  have htK : t ∈ K.carrier := ⟨ha.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb⟩
  obtain ⟨U, hU, h0U, hc⟩ := JacobiVariation.chartLine_local_smooth e z hz w
  have hrcont (s : ℝ) (hs : s ∈ U) : ContinuousAt r s :=
    (phase_smooth D (c s)).1.comp (hc s hs).2.1
  obtain ⟨δ, hδ, hsδ⟩ := JacobiVariation.compact_survival T C F hF
    (Icc a b) isCompact_Icc 0 r (hrcont 0 h0U) (fun τ hτ => by
      change τ - 0 ∈ (F.interval (r 0)).carrier
      simpa only [sub_zero, hr0] using hK hτ)
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  let ε := min δ η
  have hε := lt_min hδ hη
  have hrect (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : s ∈ Ioo (-δ) δ ∧ s ∈ U := by
    refine ⟨⟨(neg_le_neg (min_le_left _ _)).trans_lt hs.1,
      hs.2.trans_le (min_le_left _ _)⟩, hηU ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨(neg_le_neg (min_le_right _ _)).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
  refine ⟨K, {
    width := ε
    width_pos := hε
    phase := fun u => F.curve (r u.1) u.2
    central := fun τ => congrArg (fun v => F.curve v τ) hr0
    smooth := ?_
    geodesic := ?_ }, h0K, htK, hKU, fun s => (hF (r s)).2.1, Eventually.of_forall fun _ => rfl⟩
  · intro s hs τ hτ
    have hsU := (hrect s hs).2
    obtain ⟨d, hd, hds⟩ := (phaseManifold T).smoothStructure.property.1.1 (r s)
    obtain ⟨W, hW, hWc, H, hH, heq⟩ := (phase_smooth D (c s)).2 e he d hd (hc s hsU).1 hds
    have hdsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => (d (r v)).val) s := by
      apply ((hH.contDiffAt (hW.mem_nhds hWc)).comp s (hc s hsU).2.2).congr_of_eventuallyEq
      exact (heq.comp_tendsto (hc s hsU).2.1).symm
    have hf := JacobiVariation.positionSmoothAt_flow_comp C F hF r 0 s τ (hrcont s hsU)
      d hd hds hdsm (hsδ s (hrect s hs).1 τ (Ioo_subset_Icc_self hτ))
    simpa only [sub_zero] using hf
  · intro s hs τ hτ
    apply (hF (r s)).2.2.1 τ
    have h := hsδ s (hrect s hs).1 τ (Ioo_subset_Icc_self hτ)
    change τ - 0 ∈ (F.interval (r s)).carrier at h
    simpa only [sub_zero] using h


private theorem normal_radial (z : NormalVector D) (t : ℝ) :
    (t ∈ ((ambientFamily D).interval (normalPhase D z)).carrier ↔
      fiberScale D t z ∈ normalExponentialDomain D) ∧
    (t ∈ ((ambientFamily D).interval (normalPhase D z)).carrier →
      normalExp D (fiberScale D t z) = ((ambientFamily D).curve (normalPhase D z) t).1) := by
  exact Geo0701.C0106.radial_identity T _ _
    (Geo0702.maximalGeodesicFamily_spec D.geometry.ambientLeviCivita) (f z.proj) z.snd.val t

private theorem scaled_smooth_representative (z : NormalVector D) (t : ℝ)
    (ht : fiberScale D t z ∈ normalExponentialDomain D) :
    ∃ G : NormalVector D → N, IsSmoothMap (normalManifold D) T G ∧
      G =ᶠ[𝓝 z] (normalExp D ∘ fiberScale D t) := by
  obtain ⟨L, hL⟩ := Geo0702.Focal.NormalSplitting.splitting_exists D
  obtain ⟨hs, _⟩ := Geo0702.Focal.NormalSplitting.scaling_differential D L hL t
  have hE := exp_smooth D
  refine smooth_representative (normalManifold D) T _ (U := fiberScale D t ⁻¹'
    normalExponentialDomain D) (hE.1.preimage (continuous_iff_continuousAt.mpr
      (fun y => (hs y).1))) ?_ z ht
  intro y hy
  exact SmoothManifolds.manifoldContDiffAt_comp
    (normalManifold D).smoothStructure.property.1.1 (hs y) (hE.2 _ hy)

/-- Compare the variation field with the maximal Jacobi solution having the
initial jets from the normal connection and the Weingarten formula. -/
private theorem scaled_jacobi (L : Splitting D) (hL : IsSplitting D L)
    (z : NormalVector D) (t : ℝ)
    (ht : t ∈ ((ambientFamily D).interval (normalPhase D z)).carrier)
    (G : NormalVector D → N) (hG : IsSmoothMap (normalManifold D) T G)
    (hGerm : G =ᶠ[𝓝 z] (normalExp D ∘ fiberScale D t))
    (v : NormalTangent D z) :
    let F := ambientFamily D
    let q := F.curve (normalPhase D z)
    let I := (F.interval (normalPhase D z)).carrier
    let x := (L z v).1
    let w := (L z v).2
    ∃ (hp : f z.proj = (q 0).1) (he : G z = (q t).1)
      (J : (s : ℝ) → TangentSpace T (q s).1),
      IsJacobiField D.geometry.ambientLeviCivita (ambientCurvature D) I q J ∧
      J 0 = castTangent T hp (D.immersion.differential z.proj x) ∧
      HasCovariantDerivativeAt D.geometry.ambientLeviCivita (fun s => (q s).1) J 0
        (castTangent T hp
          (-D.immersion.differential z.proj (D.geometry.shape z.proj z.snd x) + w.val)) ∧
      J t = castTangent T he (differential (normalManifold D) T G hG z v) := by
  dsimp only
  let C := D.geometry.ambientLeviCivita
  let R := ambientCurvature D
  let F := ambientFamily D
  let q := F.curve (normalPhase D z)
  let I := F.interval (normalPhase D z)
  have hF := Geo0702.maximalGeodesicFamily_spec C
  have hR : RepresentsCurvature C R := CurvatureAlgebra.curvatureFiber_apply _
  have h0 := (hF (normalPhase D z)).1
  have hq := (hF (normalPhase D z)).2.2.1
  have hq0 : q 0 = normalPhase D z := (hF (normalPhase D z)).2.1
  let hp : f z.proj = (q 0).1 := (congrArg Sigma.fst hq0).symm
  let he : G z = (q t).1 := hGerm.eq_of_nhds.trans ((normal_radial D z t).2 ht)
  let x := D.immersion.differential z.proj (L z v).1
  let w := -D.immersion.differential z.proj (D.geometry.shape z.proj z.snd (L z v).1) +
    (L z v).2.val
  obtain ⟨J, hJ, hJ0, hDJ, _⟩ := jacobi_initialValue T h C D.geometry.isAmbientLeviCivita
    R hR I q hq 0 h0 (castTangent T hp x) (castTangent T hp w)
  refine ⟨hp, he, J, hJ, hJ0, hDJ, ?_⟩
  obtain ⟨e, heAtlas, hze⟩ := (normalManifold D).smoothStructure.property.1.1 z
  let E := (tangentStructure (normalManifold D)).fiberCoordinates.equiv e heAtlas z hze
  let c := GeodesicIVP.chartLine e z (E v)
  have hc0 : c 0 = z := GeodesicIVP.chartLine_zero e z hze (E v)
  have hc := GeodesicIVP.chartLine_continuousAt e z hze (E v)
  have hv : HasVelocityWithinAt (normalManifold D) c univ 0 (hc0.symm ▸ v) := by
    refine ⟨hc.continuousWithinAt, e, heAtlas, hc0.symm ▸ hze, ?_⟩
    have hw (y : NormalVector D) (hy : y = z) (hye : y ∈ e.source) :
        (tangentStructure (normalManifold D)).fiberCoordinates.equiv e heAtlas y hye
          (hy.symm ▸ v) = E v := by subst y; rfl
    rw [hw (c 0) hc0]
    exact (GeodesicIVP.chartLine_deriv e z hze (E v)).hasDerivWithinAt
  obtain ⟨K, V, h0K, htK, hKI, hrow, hlast⟩ :=
    variation_on_chart_line D z e heAtlas hze (E v) t ht
  obtain ⟨Jv, hJv⟩ := JacobiVariation.variation_field_exists C V
  have hJvJac := jacobi_geodesicVariation T h C D.geometry.isAmbientLeviCivita R hR
    K.carrier K.isOpen q V Jv hJv
  have hcpos (y : NormalVector D) (hy : c 0 = y) (v' : NormalTangent D y)
      (hv' : HasVelocityWithinAt (normalManifold D) c univ 0 (hy.symm ▸ v')) :
      HasVelocityWithinAt T (fun s => f (c s).proj) univ 0
        (castTangent T (congrArg (fun y : NormalVector D => f y.proj) hy).symm
          (D.immersion.differential y.proj (L y v').1)) := by
    subst y
    rw [hL.1]
    obtain ⟨A, _, huniq⟩ := SmoothManifolds.differential_exists S T f D.immersion.smooth (c 0).proj
    have hA := (huniq _ (D.immersion.isDifferential _)).trans
      (huniq _ (differential_spec S T f D.immersion.smooth _)).symm
    change HasVelocityWithinAt T (fun s => f (c s).proj) univ 0
      (D.immersion.differential _ _)
    rw [hA]
    exact GaussLemma.velocity_smooth_postcomposition f D.immersion.smooth (mem_univ 0)
      (GaussLemma.velocity_smooth_postcomposition _ (normalBundle D).bundle.projection_smooth
        (mem_univ 0) hv')
  have hcvel (y : NormalVector D) (hy : c 0 = y) (v' : NormalTangent D y)
      (hv' : HasVelocityWithinAt (normalManifold D) c univ 0 (hy.symm ▸ v')) :
      HasCovariantDerivativeAt C (fun s => f (c s).proj) (fun s => (c s).snd.val) 0
        (castTangent T (congrArg (fun y : NormalVector D => f y.proj) hy).symm
          (-D.immersion.differential y.proj (D.geometry.shape y.proj y.snd (L y v').1) +
            (L y v').2.val)) := by
    subst y
    exact Geo0702.Focal.NormalSplitting.ambient_derivative D L hL c 0 v' hv'
  let hrow0 : normalPhase D (c 0) = q 0 := (congrArg (normalPhase D) hc0).trans hq0.symm
  have hpos : HasVelocityWithinAt T (fun s => (normalPhase D (c s)).1) univ 0
      (castTangent T (congrArg Sigma.fst hrow0).symm (castTangent T hp x)) := by
    have haux {a b d : N} (e : a = b) (e' : b = d) (y : TangentSpace T b) :
        castTangent T (e.trans e').symm (castTangent T e' y) = castTangent T e.symm y := by
      subst b; subst d; rfl
    change HasVelocityWithinAt T (fun s => f (c s).proj) univ 0 _
    let ec : (normalPhase D (c 0)).1 = f z.proj :=
      congrArg (fun y : NormalVector D => f y.proj) hc0
    have hs : castTangent T (congrArg Sigma.fst hrow0).symm (castTangent T hp x) =
        castTangent T ec.symm x := haux ec hp x
    rw [hs]
    exact hcpos z hc0 v hv
  have hvel : HasCovariantDerivativeAt C (fun s => (normalPhase D (c s)).1)
      (fun s => (normalPhase D (c s)).2) 0
      (castTangent T (congrArg Sigma.fst hrow0).symm (castTangent T hp w)) := by
    have haux {a b d : N} (e : a = b) (e' : b = d) (y : TangentSpace T b) :
        castTangent T (e.trans e').symm (castTangent T e' y) = castTangent T e.symm y := by
      subst b; subst d; rfl
    change HasCovariantDerivativeAt C (fun s => f (c s).proj) (fun s => (c s).snd.val) 0 _
    let ec : (normalPhase D (c 0)).1 = f z.proj :=
      congrArg (fun y : NormalVector D => f y.proj) hc0
    have hs : castTangent T (congrArg Sigma.fst hrow0).symm (castTangent T hp w) =
        castTangent T ec.symm w := haux ec hp w
    rw [hs]
    exact hcvel z hc0 v hv
  have hrows := phase_initial_jets_congr C (fun s => normalPhase D (c s))
    (fun s => V.phase (s, 0)) (q 0) (funext hrow) hrow0 (V.central 0)
    (castTangent T hp x) (castTangent T hp w)
    (by simpa only [castTangent_apply, eq_mp_eq_cast] using hpos)
    (by simpa only [castTangent_apply, eq_mp_eq_cast] using hvel)
  have hDvar := JacobiVariation.variation_initial_derivative h C D.geometry.isAmbientLeviCivita
    K.isOpen V Jv hJv 0 h0K (castTangent T hp w) hrows.2
  have hJv0 : Jv 0 = castTangent T hp x := by
    have heq := CurveCovariantDerivative.velocity_unique (mem_univ 0) uniqueDiffWithinAt_univ
      (hJv 0 h0K) hrows.1
    simpa only [eq_mp_eq_cast, cast_inj] using heq
  have hmatch := JacobiVariation.jacobi_unique h C D.geometry.isAmbientLeviCivita R hR K q
    (fun s hs => hq s (hKI hs)) 0 h0K
    (by obtain ⟨V, hV⟩ := hJ; exact ⟨V, fun s hs => hV s (hKI hs)⟩)
    hJvJac (hJ0.trans hJv0.symm) _ hDJ hDvar t htK
  rw [hmatch]
  have hnear : (G ∘ c) =ᶠ[𝓝 (0 : ℝ)] (fun s => (V.phase (s, t)).1) := by
    have hcZ : Tendsto c (𝓝 0) (𝓝 z) := hc0 ▸ hc
    have hcont := (phase_smooth D (c 0)).1.comp hc
    have hsurv : ∀ᶠ r in 𝓝 0, t ∈ (F.interval (normalPhase D (c r))).carrier := by
      have hopen := (GeodesicIVP.domain_open_smooth T C F hF).1
      have h0surv : (t, normalPhase D (c 0)) ∈ flowDomain F := by
        change t ∈ (F.interval (normalPhase D (c 0))).carrier
        rw [hc0]
        exact ht
      exact (continuousAt_const.prodMk hcont).preimage_mem_nhds (hopen.mem_nhds h0surv)
    filter_upwards [hGerm.comp_tendsto hcZ, hlast, hsurv] with s hs hlasts hts
    exact hs.trans (((normal_radial D (c s) t).2 hts).trans (congrArg Sigma.fst hlasts).symm)
  have hGp := GaussLemma.velocity_smooth_postcomposition G hG (mem_univ 0) hv
  have hGp' := PiecewiseCurves.HasVelocityAt.congr
    (CurveCovariantDerivative.ordinary_velocity_iff.mp hGp) hnear
  have heq := CurveCovariantDerivative.velocity_unique (mem_univ 0) uniqueDiffWithinAt_univ
    (hJv t htK) (CurveCovariantDerivative.ordinary_velocity_iff.mpr hGp')
  apply eq_of_heq
  have h1 : HEq (Jv t) (Eq.mp (congrArg (fun p : Phase T => TangentSpace T p.1)
      (V.central t)).symm (Jv t)) := (cast_heq _ _).symm
  have h2 : HEq (castTangent T he (differential (normalManifold D) T G hG z v))
      (differential (normalManifold D) T G hG z v) := by
    rw [castTangent_apply]
    exact cast_heq _ _
  refine h1.trans ((heq_of_eq heq).trans (?_ : HEq _ _)) |>.trans h2.symm
  exact (cast_heq _ _).trans (by
    have htrans (y : NormalVector D) (hy : y = z) :
        HEq (differential (normalManifold D) T G hG y (hy.symm ▸ v))
          (differential (normalManifold D) T G hG z v) := by subst y; rfl
    exact htrans (c 0) hc0)

private theorem local_diffeomorphism_of_germ {k l : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (R : SmoothManifold k .euclidean X) (Q : SmoothManifold l .euclidean Y)
    {F G : X → Y} {p : X} {U : Set X} (hU : IsOpen U) (hp : p ∈ U)
    (hG : IsSmoothMap R Q G) (hFG : G =ᶠ[𝓝 p] F)
    (A : TangentSpace R p →ₗ[ℝ] TangentSpace Q (G p))
    (hA : IsDifferential R Q G p A) (hbij : Function.Bijective A) :
    ∃ e : OpenPartialHomeomorph X Y,
      p ∈ e.source ∧ e.source ⊆ U ∧ EqOn e F e.source ∧
      ManifoldSmoothOn R.smoothStructure.val Q.smoothStructure.val F e.source ∧
      ManifoldSmoothOn Q.smoothStructure.val R.smoothStructure.val e.symm e.target := by
  have hr : (1 : ℕ∞) ≤ ⊤ := le_top
  obtain ⟨B⟩ := SmoothManifolds.FiniteRegularity.fiberModel_exists ⊤ hr
    R.smoothStructure.val R.smoothStructure.property.1 p
  obtain ⟨C⟩ := SmoothManifolds.FiniteRegularity.fiberModel_exists ⊤ hr
    Q.smoothStructure.val Q.smoothStructure.property.1 (G p)
  letI := B.group
  letI := B.module
  letI := C.group
  letI := C.module
  obtain ⟨L, hL, _⟩ := SmoothManifolds.FiniteRegularity.coordinateDifferential_exists ⊤ hr
    R.smoothStructure.val Q.smoothStructure.val R.smoothStructure.property.1
    Q.smoothStructure.property.1 G hG p B C
  obtain ⟨E, hE⟩ := SmoothManifolds.FiniteRegularity.smooth_compatibility R p B
  obtain ⟨H, hH⟩ := SmoothManifolds.FiniteRegularity.smooth_compatibility Q (G p) C
  have hcomp := SmoothManifolds.FiniteRegularity.smooth_differential_compatibility
    R Q G hG p B C E H hE hH L A hL hA
  have hLbij : Function.Bijective L := by
    constructor
    · intro x y hxy
      exact E.injective (hbij.1 ((hcomp x).symm.trans ((congrArg H hxy).trans (hcomp y))))
    · intro y
      obtain ⟨v, hv⟩ := hbij.2 (H y)
      exact ⟨E.symm v, H.injective (by rw [hcomp, E.apply_symm_apply, hv])⟩
  have hInterior {d : ℕ} {Z : Type u} [TopologicalSpace Z]
      (Zs : SmoothManifold d .euclidean Z) (z : Z) :
      z ∈ SmoothManifolds.BoundaryData.manifoldInterior Zs := by
    obtain ⟨e, he, hze⟩ := Zs.smoothStructure.property.1.1 z
    exact ⟨e, he, hze, by simp [modelSet]⟩
  obtain ⟨e, hpe, _, _, heG, hsm, hinv⟩ := SmoothManifolds.InteriorInverse.interior_inverse
    ⊤ hr R Q G hG p (hInterior R p) (hInterior Q (G p)) B C L hL hLbij
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp (hFG.and (hU.mem_nhds hp))
  let e' := e.restrOpen V hV
  refine ⟨e', ⟨hpe, hpV⟩, (fun x hx => (hVsub hx.2).2), ?_, ?_, ?_⟩
  · intro x hx
    exact (heG hx.1).trans (hVsub hx.2).1
  · intro x hx
    apply SmoothManifolds.manifoldContDiffAt_congr (hsm x hx.1)
    exact mem_of_superset (hV.mem_nhds hx.2) (fun y hy => (hVsub hy).1)
  · intro y hy
    exact hinv y hy.1

private theorem zero_inverse_of_zero_differential
    (hzero : ExpZeroDifferential D) : ExpZeroLocalDiffeomorphism D := by
  intro p
  let z := zeroNormal D p
  obtain ⟨hz, hp, hdiff⟩ := hzero p
  obtain ⟨L, hL⟩ := Geo0702.Focal.NormalSplitting.splitting_exists D
  obtain ⟨A, hA, hformula⟩ := hdiff L hL
  have hbij : Function.Bijective A := by
    let P := Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion
    letI := P.space.topology
    letI := D.geometry.splitting.orthogonal.right.topology
    letI := D.geometry.splitting.sum.space.topology
    let E := (L z).trans (D.geometry.splitting.iso.equiv z.proj)
    have heq (v : NormalTangent D z) : castTangent T hp (A v) = E v :=
      (hformula v).trans (D.geometry.splitting.canonical z.proj (L z v)).symm
    constructor
    · intro x y hxy
      apply E.injective
      rw [← heq, ← heq, hxy]
    · intro y
      refine ⟨E.symm (castTangent T hp y), (castTangent T hp).injective ?_⟩
      rw [heq, E.apply_symm_apply]
  obtain ⟨G, hG, hGerm⟩ := smooth_representative (normalManifold D) T (normalExp D)
    (exp_smooth D).1 (exp_smooth D).2 z hz
  have hA' := differential_of_germ (normalManifold D) T hGerm.symm hA
  exact local_diffeomorphism_of_germ (normalManifold D) T (exp_smooth D).1 hz hG hGerm
    _ hA' ((castTangent T hGerm.symm.eq_of_nhds).bijective.comp hbij)

private theorem constant_base_derivative (p : N) (x w : TangentSpace T p) (s : ℝ) :
    HasCovariantDerivativeAt D.geometry.ambientLeviCivita (fun _ => p)
      (fun r => x + r • w) s w := by
  obtain ⟨U, hU, hp, ⟨b⟩⟩ := SmoothManifolds.ConstantRankBundles.exists_localFrame
    (tangentBundle T) p
  let E := (b.basis ⟨p, hp⟩).equivFun
  refine ⟨0, CurveCovariantDerivative.ordinary_velocity_iff.mpr (PiecewiseCurves.hasVelocityAt_const p s),
    U, hU, b, hp, E w, ?_, ?_⟩
  · have hc : (fun r => coefficientsAlong b (fun _ => p) (fun r => x + r • w) r) =
        (fun r => E x + r • E w) := by
      funext r
      rw [CurveCovariantDerivative.coefficientsAlong_of_mem _ _ _ _ hp]
      exact map_add E _ _ |>.trans (by rw [map_smul])
    change HasDerivWithinAt (fun r => coefficientsAlong b (fun _ => p) (fun r => x + r • w) r) (E w) univ s
    rw [hc]
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id s).smul_const (E w) |>.const_add (E x)).hasDerivWithinAt
  · have hz : connectionMatrix D.geometry.ambientLeviCivita b ⟨p, hp⟩ 0 = 0 := by
      ext i j
      exact map_zero (connectionForm D.geometry.ambientLeviCivita b ⟨p, hp⟩ i j)
    simp only [frameDerivative, hz, Matrix.zero_mulVec, add_zero, E, LinearEquiv.symm_apply_apply]

private theorem constant_jacobi_endpoint (q : ℝ → Phase T) (p : N)
    (hq : q = constantCurve T p) (I : D13Unified.OpenTimeInterval)
    (h0 : 0 ∈ I.carrier) (h1 : 1 ∈ I.carrier)
    (J : (s : ℝ) → TangentSpace T (q s).1)
    (hJ : IsJacobiField D.geometry.ambientLeviCivita (ambientCurvature D) I.carrier q J)
    (x w : TangentSpace T p)
    (hx : J 0 = castTangent T (congrArg (fun r : ℝ → Phase T => (r 0).1) hq).symm x)
    (hw : HasCovariantDerivativeAt D.geometry.ambientLeviCivita (fun s => (q s).1) J 0
      (castTangent T (congrArg (fun r : ℝ → Phase T => (r 0).1) hq).symm w)) :
    castTangent T (congrArg (fun r : ℝ → Phase T => (r 1).1) hq) (J 1) = x + w := by
  subst q
  let C := D.geometry.ambientLeviCivita
  let R := ambientCurvature D
  let Q := constantCurve T p
  let A : (s : ℝ) → TangentSpace T (Q s).1 := fun s => x + s • w
  have hA : IsJacobiField C R I.carrier Q A := by
    refine ⟨fun _ => w, fun s _ => ⟨constant_base_derivative D p x w s, ?_⟩⟩
    change HasCovariantDerivativeAt C (fun _ => p) (fun _ => w) s
      (-(R.val p (A s) 0 0))
    have hz : R.val p (A s) 0 0 = (0 : TangentSpace T p) := by simp
    have hneg : -(R.val p (A s) 0 0) = (0 : TangentSpace T p) :=
      (congrArg Neg.neg hz).trans (tangent_neg_zero (T := T) p)
    rw [hneg]
    simpa only [smul_zero, add_zero] using constant_base_derivative D p w 0 s
  have hA0 : A 0 = x := by simp [A]
  have hAD := constant_base_derivative D p x w 0
  have hG := GeodesicIVP.constant_is_geodesic C p
  have h := JacobiVariation.jacobi_unique h C D.geometry.isAmbientLeviCivita R
    (CurvatureAlgebra.curvatureFiber_apply _) I Q (fun s _ => hG s (mem_univ _)) 0 h0
    hJ hA (hx.trans hA0.symm) w hw hAD 1 h1
  simpa [castTangent, A] using h

set_option maxHeartbeats 4000000 in
/-- At a zero normal vector the variational Jacobi equation has a constant
base curve and gives the affine field with velocity equal to the normal jet. -/
private theorem exp_zero_differential_for : ExpZeroDifferential D := by
  intro p
  let z := zeroNormal D p
  let C := D.geometry.ambientLeviCivita
  let F := ambientFamily D
  let q := F.curve (normalPhase D z)
  let I := F.interval (normalPhase D z)
  have hF := Geo0702.maximalGeodesicFamily_spec C
  have h0 := (hF (normalPhase D z)).1
  have hconstant := (hF (normalPhase D z)).2.2.2 D13Unified.OpenTimeInterval.whole
    (constantCurve T (f p)) (mem_univ 0) rfl (GeodesicIVP.constant_is_geodesic C (f p))
  have hq : q = constantCurve T (f p) := funext (fun s => hconstant.2 (mem_univ s))
  have h1 : 1 ∈ I.carrier := hconstant.1 (mem_univ 1)
  have hs : fiberScale D 1 z = z := by
    change (⟨p, (1 : ℝ) • (0 : _ )⟩ : NormalVector D) = ⟨p, 0⟩
    simp
  have hdom : z ∈ normalExponentialDomain D := hs ▸ (normal_radial D z 1).1.mp h1
  have hps : normalExp D z = f z.proj := congrArg Sigma.fst (congrFun hq 1)
  refine ⟨hdom, hps, ?_⟩
  intro L hL
  obtain ⟨G, hG, hGerm⟩ := smooth_representative (normalManifold D) T (normalExp D)
    (exp_smooth D).1 (exp_smooth D).2 z hdom
  have hA := differential_of_germ (normalManifold D) T hGerm
    (differential_spec (normalManifold D) T G hG z)
  refine ⟨_, hA, ?_⟩
  intro v
  have hscale : (normalExp D ∘ fiberScale D 1) = normalExp D := by
    funext y
    have hy : fiberScale D 1 y = y := by
      cases y
      simp [fiberScale]
    exact congrArg (normalExp D) hy
  obtain ⟨hp, he, J, hJ, hJ0, hDJ, hJ1⟩ := scaled_jacobi D L hL z 1 h1 G hG
    (hscale.symm ▸ hGerm) v
  have hw : -D.immersion.differential z.proj (D.geometry.shape z.proj z.snd (L z v).1) +
      (L z v).2.val = (L z v).2.val := by
    change -D.immersion.differential z.proj (D.geometry.shape z.proj 0 (L z v).1) +
      (L z v).2.val = (L z v).2.val
    simp only [map_zero, LinearMap.zero_apply, tangent_neg_zero, zero_add]
  rw [hw] at hDJ
  have h := constant_jacobi_endpoint D q (f p) hq I h0 h1 J hJ
    (D.immersion.differential z.proj (L z v).1) (L z v).2.val hJ0 hDJ
  rw [hJ1] at h
  have hvcomp := castTangent_trans (T := T) he
    (congrArg (fun r : ℝ → Phase T => (r 1).1) hq)
    (differential (normalManifold D) T G hG z v)
  rw [hvcomp] at h
  change castTangent T hps (castTangent T hGerm.eq_of_nhds
    (differential (normalManifold D) T G hG z v)) = _
  exact (castTangent_trans hGerm.eq_of_nhds hps
    (differential (normalManifold D) T G hG z v)).trans h

theorem exp_zero_differential : ExpZeroDifferentialType.{u} := by
  intro n m M N _ _ S T f g h D
  exact exp_zero_differential_for D

theorem exp_zero_local_diffeomorphism : ExpZeroLocalDiffeomorphismType.{u} := by
  intro n m M N _ _ S T f g h D
  exact zero_inverse_of_zero_differential D (exp_zero_differential D)


private theorem pairing_phase_cast (y y' : Phase T) (e : y = y')
    (v : TangentSpace T y.1) :
    pairing h y'.1 (castTangent T (congrArg Sigma.fst e) v) y'.2 = pairing h y.1 v y.2 := by
  subst y'
  rfl

set_option maxHeartbeats 4000000 in
private theorem exp_jacobi_differential_for : ExpJacobiDifferential D := by
  intro L hL z hz t _ ht
  dsimp only
  let C := D.geometry.ambientLeviCivita
  let F := ambientFamily D
  let q := F.curve (normalPhase D z)
  let I := F.interval (normalPhase D z)
  have hF := Geo0702.maximalGeodesicFamily_spec C
  have h0 := (hF (normalPhase D z)).1
  have hq := (hF (normalPhase D z)).2.2.1
  have hphase : normalPhase D z = q 0 := (hF (normalPhase D z)).2.1.symm
  have htime := (normal_radial D z t).1.mpr ht
  have hend := (normal_radial D z t).2 htime
  obtain ⟨G, hG, hGerm⟩ := scaled_smooth_representative D z t ht
  have hA := differential_of_germ (normalManifold D) T hGerm
    (differential_spec (normalManifold D) T G hG z)
  refine ⟨congrArg Sigma.fst hphase, hend, _, hA, ?_⟩
  intro v
  obtain ⟨hp, he, J, hJ, hJ0, hDJ, hJt⟩ :=
    scaled_jacobi D L hL z t htime G hG hGerm v
  have hJt' : castTangent T hend
      (castTangent T hGerm.eq_of_nhds (differential (normalManifold D) T G hG z v)) = J t := by
    exact (castTangent_trans hGerm.eq_of_nhds hend
      (differential (normalManifold D) T G hG z v)).trans hJt.symm
  let x := (L z v).1
  let w := (L z v).2
  let H := -D.immersion.differential z.proj (D.geometry.shape z.proj z.snd x) + w.val
  have hpair₀ : pairing h (q 0).1 (J 0) (q 0).2 = 0 := by
    rw [hJ0]
    calc
      _ = pairing h (f z.proj) (D.immersion.differential z.proj x) z.snd.val :=
        pairing_phase_cast (h := h) (normalPhase D z) (q 0) hphase _
      _ = 0 := tangent_normal_pairing D _ _ _
  have hpair₁ : pairing h (q 0).1 (castTangent T hp H) (q 0).2 =
      pairing h (f z.proj) w.val z.snd.val := by
    calc
      _ = pairing h (f z.proj) H z.snd.val :=
        pairing_phase_cast (h := h) (normalPhase D z) (q 0) hphase H
      _ = _ := by
        dsimp only [H]
        rw [LinearMap.BilinForm.add_left, GaussWeingarten.tangent_neg_as_smul,
          LinearMap.BilinForm.smul_left, tangent_normal_pairing D, mul_zero, zero_add]
  have hformula (s : ℝ) (hs : s ∈ I.carrier) :
      pairing h (q s).1 (J s) (q s).2 = s * pairing h (f z.proj) w.val z.snd.val := by
    rw [pairing_jet D I q hq h0 J hJ (castTangent T hp H) hDJ s hs, hpair₀, hpair₁, zero_add]
  refine ⟨J, hJ, hJ0, hDJ, hJt', hformula, ?_⟩
  intro hcurve s hs
  have hu := (Geo0702.Focal.NormalSplitting.unit_constraint D L hL).2 z hz v |>.mpr hcurve
  have hz' : pairing h (f z.proj) w.val z.snd.val = 0 :=
    (h.symmetric (f z.proj) w.val z.snd.val).trans hu
  rw [hformula s hs, hz', mul_zero]

theorem exp_jacobi_differential : ExpJacobiDifferentialType.{u} := by
  intro n m M N _ _ S T f g h D
  exact exp_jacobi_differential_for D

end Geo0702.Focal.NormalDifferential
