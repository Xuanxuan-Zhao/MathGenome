import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.AreaJet
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Variation.AreaData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionGeometry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

noncomputable section
open scoped Classical Topology
open Set Filter

namespace Geo0702.Variation.AreaJet

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.ConstantRankBundles
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.VolumeVariationData
  P202.ScalarData P202.CurveConnectionData P202.CurvatureData P202.TorsionMetricData
open P202.RicciData (IsOrthonormalBasis ricci)
open P202.Geometry
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData
  Specs.Geo0702.Variation.AreaJet

universe u

theorem gram_initial : GramInitial.{u} := by
  intro n a b M N _ _ S T F i g h G V p e he j k
  unfold gramEntry
  change pairing (Geo0702.Variation.AreaData.sliceMetric V h 0) p (e j) (e k) = _
  rw [Geo0702.Variation.AreaData.sliceMetric_initial V G]
  exact he j k

variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
  {F : M → N} {i : SmoothImmersion S T F}
  {g : RiemannianMetric S} {h : RiemannianMetric T}

private theorem immersion_unique (j : SmoothImmersion S T F) : j = i := by
  have hd : j.differential = i.differential := by
    funext p
    exact (_root_.SmoothManifolds.differential_exists S T F i.smooth p).unique
      (j.isDifferential p) (i.isDifferential p)
  cases i
  cases j
  cases hd
  rfl

private theorem normal_orthogonal (G : Geometry i g h) (p : M)
    (v : TangentSpace S p) (ξ : NormalFiber i G.ambientMetric p) :
    pairing h (F p) (i.differential p v) ξ.val = 0 := by
  letI := (ambientBundle i).space.topology
  change h.form (F p) (i.differential p v) ξ.val = 0
  rw [← G.ambientForm p]
  exact GaussWeingarten.tangent_normal_orthogonal i (ambientBundle i) G.ambientMetric p v ξ

private theorem pairing_symm {d : ℕ} {k : ModelKind} {X : Type u}
    [TopologicalSpace X] {A : SmoothManifold d k X} (m : RiemannianMetric A)
    (p : X) (v w : TangentSpace A p) : pairing m p v w = pairing m p w v :=
  m.symmetric p v w

private theorem paired_covariant_derivative (G : Geometry i g h)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C) :
    letI := (ambientBundle i).space.topology
    letI := (normalSpace i G.ambientMetric G.splitting).topology
    ∀ (W : Section (ambientBundle i).space.bundle) (Y : Field S)
      (ξ : Section (normalSpace i G.ambientMetric G.splitting).bundle),
      (∀ p, W.val p = i.differential p (Y.val p) + (ξ.val p).val) →
      ∀ (p : M) (v w : TangentSpace S p),
        pairing h (F p) (pointDerivative G.ambientConnection W.val p v)
          (i.differential p w) =
        pairing g p (pointDerivative C Y.val p v - G.shape p (ξ.val p) v) w := by
  letI := (ambientBundle i).space.topology
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  intro W Y ξ hW p v w
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  obtain ⟨Z, hZ, hD⟩ :=
    Geo0702.Immersion.ImmersionGeometry.gaussWeingarten G C hC X Y ξ
  have hZW : Z = W := ConnectionForms.section_ext (fun q => (hZ q).trans (hW q).symm)
  subst Z
  rw [← hX, ConnectionForms.pointDerivative_global, ConnectionForms.pointDerivative_global, hD]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    G.isometric p _ w, pairing_symm h _ _ (i.differential p w),
    normal_orthogonal G, pairing_symm h _ _ (i.differential p w),
    normal_orthogonal G, add_zero, add_zero]

theorem gram_first : GramFirst.{u} := by
  intro n a b M N _ _ S T F i g h G V ν f hV p e j k
  obtain ⟨Q, hQ, hfixed⟩ := V
  subst F
  have hi : i = initialImmersion Q := immersion_unique (initialImmersion Q) |>.symm
  subst i
  let V : SupportedVariation S T (Q.map 0) := ⟨Q, rfl, hfixed⟩
  let i := initialImmersion Q
  let P := ambientBundle i
  letI := P.space.topology
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  let U := GaussWeingarten.mapSections
    (normalSpace i G.ambientMetric G.splitting).bundle P.space.bundle
    (GaussWeingarten.normalInclusionMorphism i P G.ambientMetric G.splitting) ν.section_
  let W := mulSection f.val U
  have hU (q : M) : U.val q = ambientNormal ν q := rfl
  have hW (q : M) : W.val q = variationVelocity Q q := by
    rw [ConnectionForms.mulSection_apply, hU]
    exact (hV q).symm
  obtain ⟨C, hC, _⟩ := LeviCivita.exists_unique g
  have hpair (v w : TangentSpace S p) :
      pairing h (Q.map 0 p) (pointDerivative G.ambientConnection W.val p v)
        (i.differential p w) =
      -(f.val.val p * pairing g p (shapeOperator ν p v) w) := by
    have horth : pairing h (Q.map 0 p) (ambientNormal ν p) (i.differential p w) = 0 :=
      (h.symmetric _ _ _).trans (normal_orthogonal G p w (ν.section_.val p))
    have hUdecomp (q : M) : U.val q =
        i.differential q ((0 : Field S).val q) + (ν.section_.val q).val := by
      change U.val q = i.differential q 0 + (ν.section_.val q).val
      rw [map_zero, zero_add]
      exact hU q
    have hd := paired_covariant_derivative G C hC U 0 ν.section_ hUdecomp p v w
    have hz : pointDerivative C (0 : Field S).val p v = 0 := by
      obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
      rw [← hX, ConnectionForms.pointDerivative_global, map_zero]
      rfl
    rw [hz] at hd
    rw [LeviCivita.tangent_sub_as_add, zero_add, map_smul, LinearMap.smul_apply] at hd
    change pairing h (Q.map 0 p) (pointDerivative G.ambientConnection U.val p v)
      (i.differential p w) = -1 * pairing g p (shapeOperator ν p v) w at hd
    rw [ConnectionForms.pointDerivative_leibniz, map_add, LinearMap.add_apply,
      map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hU, horth, hd]
    simp only [smul_eq_mul]
    ring
  have hd := VolumeFirstVariation.induced_metric_hasDerivAt Q h (sliceMetric V h)
    (Geo0702.Variation.AreaData.sliceMetrics_induced V h)
    G.ambientLeviCivita G.isAmbientLeviCivita P G.ambientConnection G.isPullback W hW p (e j) (e k)
  rw [hpair, pairing_symm h _ (i.differential p (e j)) _, hpair] at hd
  have hsym : pairing g p (shapeOperator ν p (e k)) (e j) =
      pairing g p (shapeOperator ν p (e j)) (e k) := by
    change pairing g p (G.shape p (ν.section_.val p) (e k)) (e j) = _
    rw [G.shape_pairing, G.secondFundamental_symmetric p (e k) (e j)]
    exact (G.shape_pairing p (ν.section_.val p) (e j) (e k)).symm
  rw [hsym] at hd
  change HasDerivAt (gramEntry V h p e j k) _ 0
  change HasDerivAt (gramEntry V h p e j k) _ 0 at hd
  convert hd using 1
  ring

theorem derivativeTrace_split : DerivativeTraceSplit.{u} := by
  intro n a b M N _ _ S T F i g h G C hC
  let P := ambientBundle i
  letI := P.space.topology
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  intro W
  let Y := GaussWeingarten.mapSections P.space.bundle (tangentBundle S)
    (GaussWeingarten.tangentProjectionMorphism i P G.ambientMetric G.splitting) W
  let ξ := GaussWeingarten.mapSections P.space.bundle
    (normalSpace i G.ambientMetric G.splitting).bundle
    (GaussWeingarten.normalProjectionMorphism i P G.ambientMetric G.splitting) W
  have hW (p : M) : W.val p = i.differential p (Y.val p) + (ξ.val p).val :=
    (GaussWeingarten.projection_decomposition i P G.ambientMetric G.splitting p (W.val p)).symm
  refine ⟨Y, fun _ => rfl, ?_⟩
  intro p e he
  have hdiv : divergence C Y p =
      ∑ j, pairing g p (pointDerivative C Y.val p (e j)) (e j) := by
    rw [divergence, RicciScalarBianchi.trace_basis e]
    apply Finset.sum_congr rfl
    intro j _
    rw [RicciScalarBianchi.orthonormal_repr g p e he, pairing_symm g]
  have hnormal :
      pairing h (F p) (meanCurvature g G.secondFundamental p).val (W.val p) =
        ∑ j, pairing g p (G.shape p (ξ.val p) (e j)) (e j) := by
    have he' (j k : Fin n) : pairing g p (e j) (e k) =
        @ite ℝ (k = j) (Classical.propDecidable _) 1 0 := by
      by_cases hkj : k = j
      · subst k
        simpa using he j j
      · have hjk : j ≠ k := Ne.symm hkj
        simpa [hkj, hjk] using he j k
    unfold meanCurvature
    rw [VolumeFirstVariation.vectorMetricTrace_eq_orthonormal_sum g p _ e he']
    change h.form (F p) ((NormalFiber i G.ambientMetric p).subtype
      (∑ j, G.secondFundamental p (e j) (e j))) (W.val p) = _
    rw [map_sum, map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hW, map_add]
    change pairing h (F p) (G.secondFundamental p (e j) (e j)).val
      (i.differential p (Y.val p)) +
      pairing h (F p) (G.secondFundamental p (e j) (e j)).val (ξ.val p).val = _
    rw [pairing_symm h _ _ (i.differential p (Y.val p)), normal_orthogonal G, zero_add,
      G.shape_pairing, G.normalForm]
    rfl
  unfold derivativeTrace
  have heach (j : Fin n) :
      pairing h (F p) (pointDerivative G.ambientConnection W.val p (e j))
        (i.differential p (e j)) =
      pairing g p (pointDerivative C Y.val p (e j)) (e j) -
        pairing g p (G.shape p (ξ.val p) (e j)) (e j) := by
    rw [paired_covariant_derivative G C hC W Y ξ hW]
    rw [LeviCivita.tangent_sub_as_add, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply]
    change _ + -1 * _ = _ - _
    ring
  simp_rw [heach]
  rw [Finset.sum_sub_distrib, hdiv, hnormal]

theorem gramEntry_contDiffAt (V : SupportedVariation S T F)
    (h : RiemannianMetric T) (p : M)
    (e : Module.Basis (Fin n) ℝ (TangentSpace S p)) (j k : Fin n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (gramEntry V h p e j k) 0 := by
  let Q := V.variation
  obtain ⟨c, hc, d, hd, hp, hpd, U, x, hU, hx0, hx, heq⟩ :=
    Q.joint_smooth 0 Q.zero_mem p
  obtain ⟨R, H, hR, hdR, hH, hHeq⟩ :=
    VolumeFirstVariation.metric_matrix_chart_extension h ⟨d, hd⟩ (Q.map 0 p) hpd
  have hxval : x (0, (c p).val) = (d (Q.map 0 p)).val := by
    simpa only [c.left_inv hp] using
      (heq 0 Q.zero_mem (c p) hx0 (c.map_source hp)).2
  let L := (tangentStructure S).fiberCoordinates.equiv c hc p hp
  let z : ℝ → ℝ × Euclidean n := fun s => (s, (c p).val)
  have hz : ContDiffAt ℝ (⊤ : ℕ∞) z 0 := contDiffAt_id.prodMk contDiffAt_const
  have hx' : ContDiffAt ℝ (⊤ : ℕ∞) x (z 0) := hx.contDiffAt (hU.mem_nhds hx0)
  have hHz (r l : Fin (n + 1)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun s => H (x (z s)) r l) 0 := by
    have ht : x (z 0) ∈ R := hxval ▸ hdR
    exact ((hH r l).contDiffAt (hR.mem_nhds ht)).comp 0 (hx'.comp 0 hz)
  have hdif (v : TangentSpace S p) (r : Fin (n + 1)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun s => fderiv ℝ x (z s) (0, L v) r) 0 := by
    have hv : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => fderiv ℝ x (z s) (0, L v)) 0 :=
      ((hx'.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp 0 hz).clm_apply contDiffAt_const
    exact contDiffAt_pi.mp hv r
  apply ContDiffAt.congr_of_eventuallyEq _ (VolumeFirstVariation.induced_pairing_eq_chart_gram_eventually
    Q h (sliceMetric V h) (Geo0702.Variation.AreaData.sliceMetrics_induced V h)
    c hc d hd U x hU hx heq p hp hx0 H hHeq (e j) (e k))
  apply ContDiffAt.sum
  intro r _
  apply ContDiffAt.sum
  intro l _
  exact ((hHz r l).mul (hdif (e j) r)).mul (hdif (e k) l)

private theorem timeVelocity_coordinates
    (Q : SmoothVariation S T) (c : ModelChart n a M)
    (d : ModelChart (n + 1) b N) (hd : d ∈ T.smoothStructure.val)
    (U : Set (ℝ × Euclidean n)) (x : ℝ × Euclidean n → Euclidean (n + 1))
    (hU : IsOpen U) (hx : ContDiffOn ℝ (⊤ : ℕ∞) x U)
    (heq : ∀ t ∈ Q.domain, ∀ y : ModelSpace n a,
      (t, y.val) ∈ U → y ∈ c.target →
      Q.map t (c.symm y) ∈ d.source ∧ x (t, y.val) = (d (Q.map t (c.symm y))).val)
    (p : M) (hp : p ∈ c.source) (s : ℝ) (hs : s ∈ Q.domain)
    (hsU : (s, (c p).val) ∈ U) :
    ∃ hpd : Q.map s p ∈ d.source,
      (tangentStructure T).fiberCoordinates.equiv d hd (Q.map s p) hpd
        (P202.CurveData.velocity T (fun t => Q.map t p) s) =
        fderiv ℝ x (s, (c p).val) (1, 0) ∧
      P202.CurveData.HasVelocityAt T (fun t => Q.map t p) s
        (P202.CurveData.velocity T (fun t => Q.map t p) s) := by
  have hpv (t : ℝ) (ht : t ∈ Q.domain) (htU : (t, (c p).val) ∈ U) :
      Q.map t p ∈ d.source ∧ x (t, (c p).val) = (d (Q.map t p)).val := by
    simpa only [c.left_inv hp] using heq t ht (c p) htU (c.map_source hp)
  have hpd := (hpv s hs hsU).1
  let E := (tangentStructure T).fiberCoordinates.equiv d hd (Q.map s p) hpd
  let z : ℝ → ℝ × Euclidean n := fun t => (t, (c p).val)
  have hz : HasDerivAt z (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
  have he : (fun t => (d (Q.map t p)).val) =ᶠ[𝓝 s] (fun t => x (z t)) := by
    filter_upwards [Q.open_domain.mem_nhds hs, hz.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hsU)] with t ht htU
    exact (hpv t ht htU).2.symm
  have hxd := (hx.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)
  have hder := hxd.hasFDerivAt.comp_hasDerivAt s hz
  let v := E.symm (fderiv ℝ x (z s) (1, 0))
  have hv : P202.CurveData.HasVelocityAt T (fun t => Q.map t p) s v := by
    refine ⟨?_, d, hd, hpd, ?_⟩
    · exact (Q.continuous.continuousAt ((Q.open_domain.prod isOpen_univ).mem_nhds
        ⟨hs, mem_univ p⟩)).comp (continuousAt_id.prodMk continuousAt_const)
    · change HasDerivAt _ (E (E.symm _)) s
      rw [E.apply_symm_apply]
      exact hder.congr_of_eventuallyEq he
  refine ⟨hpd, ?_, ?_⟩
  · change E (P202.CurveData.velocity T (fun t => Q.map t p) s) = _
    rw [PiecewiseCurves.velocity_eq hv, E.apply_symm_apply]
  · rwa [PiecewiseCurves.velocity_eq hv]

private theorem acceleration_coordinates
    (K : Connection (tangentBundle T)) (Q : SmoothVariation S T)
    (c : ModelChart n a M) (d : ModelChart (n + 1) b N) (hd : d ∈ T.smoothStructure.val)
    (U : Set (ℝ × Euclidean n)) (x : ℝ × Euclidean n → Euclidean (n + 1))
    (hU : IsOpen U) (hx : ContDiffOn ℝ (⊤ : ℕ∞) x U)
    (heq : ∀ t ∈ Q.domain, ∀ y : ModelSpace n a,
      (t, y.val) ∈ U → y ∈ c.target →
      Q.map t (c.symm y) ∈ d.source ∧ x (t, y.val) = (d (Q.map t (c.symm y))).val)
    (p : M) (hp : p ∈ c.source) (h0 : (0, (c p).val) ∈ U) :
    ∃ hpd : Q.map 0 p ∈ d.source,
      let idx : TangentIndex T := ⟨d, hd⟩
      let hb : Q.map 0 p ∈ (tangentBundle T).baseSet idx :=
        (tangentRealization T).baseSet idx ▸ hpd
      let v := fun s : ℝ => fderiv ℝ x (s, (c p).val) (1, 0)
      (tangentStructure T).fiberCoordinates.equiv d hd (Q.map 0 p) hpd
        (covariantDerivative K (fun s => Q.map s p)
          (fun s => P202.CurveData.velocity T (fun t => Q.map t p) s) 0) =
        deriv v 0 + (connectionMatrix K
          (trivializationFrame (tangentBundle T) idx) ⟨Q.map 0 p, hb⟩
          (variationVelocity Q p)).mulVec (v 0) := by
  let idx : TangentIndex T := ⟨d, hd⟩
  let B := tangentBundle T
  let e := trivializationFrame B idx
  let γ := fun s => Q.map s p
  let W := fun s => P202.CurveData.velocity T γ s
  let v := fun s : ℝ => fderiv ℝ x (s, (c p).val) (1, 0)
  obtain ⟨hpd, hcoord, hvel⟩ :=
    timeVelocity_coordinates Q c d hd U x hU hx heq p hp 0 Q.zero_mem h0
  have hb : γ 0 ∈ B.baseSet idx := (tangentRealization T).baseSet idx ▸ hpd
  have hv : DifferentiableAt ℝ v 0 := by
    have hz : ContDiffAt ℝ 1 (fun s : ℝ => (s, (c p).val)) 0 :=
      contDiffAt_id.prodMk contDiffAt_const
    have hd := (hx.contDiffAt (hU.mem_nhds h0)).fderiv_right (m := 1) (by simp)
    exact ((hd.comp 0 hz).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hz : ContinuousAt (fun s : ℝ => (s, (c p).val)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hcoeff : coefficientsAlong e γ W =ᶠ[𝓝 (0 : ℝ)] v := by
    filter_upwards [Q.open_domain.mem_nhds Q.zero_mem, hz.preimage_mem_nhds
      (hU.mem_nhds h0)] with s hs hsU
    obtain ⟨hsd, hscoord, _⟩ :=
      timeVelocity_coordinates Q c d hd U x hU hx heq p hp s hs hsU
    have hsb : γ s ∈ B.baseSet idx := (tangentRealization T).baseSet idx ▸ hsd
    rw [CurveCovariantDerivative.coefficientsAlong_of_mem e γ W s hsb,
      LeviCivita.trivializationFrame_coordinates,
      VolumeFirstVariation.tangent_coordinates_eq idx (γ s) hsb hsd]
    exact hscoord
  have hD := (hv.hasDerivAt.congr_of_eventuallyEq hcoeff).hasDerivWithinAt
    (s := (univ : Set ℝ))
  have hRel : HasCovariantDerivativeAt K γ W 0
      (frameDerivative K e γ W 0 hb (variationVelocity Q p) (deriv v 0)) :=
    ⟨variationVelocity Q p, CurveCovariantDerivative.ordinary_velocity_iff.mpr hvel,
      B.baseSet idx, _, e, hb, deriv v 0, hD, rfl⟩
  refine ⟨hpd, ?_⟩
  change (tangentStructure T).fiberCoordinates.equiv d hd (γ 0) hpd
    (covariantDerivativeWithin K γ W univ 0) =
      deriv v 0 + (connectionMatrix K e ⟨γ 0, hb⟩ (variationVelocity Q p)).mulVec (v 0)
  rw [CurveCovariantDerivative.covariantDerivativeWithin_eq K (mem_univ 0)
    uniqueDiffWithinAt_univ hRel, frameDerivative, hcoeff.self_of_nhds,
    ← VolumeFirstVariation.tangent_coordinates_eq idx (γ 0) hb hpd]
  exact (LeviCivita.trivializationFrame_coordinates idx ⟨γ 0, hb⟩
    ((e.basis ⟨γ 0, hb⟩).equivFun.symm _)).symm.trans
    (LinearEquiv.apply_symm_apply _ _)


private theorem frameConnection_smooth (K : Connection (tangentBundle T))
    (idx : TangentIndex T) (r j l : Fin (n + 1))
    (p : (tangentBundle T).baseSet idx) :
    let B := tangentBundle T
    let e := trivializationFrame B idx
    VectorSmoothAt T.smoothStructure.val
      (totalize (fun q => connectionForm K e q r j (e.basis q l))) p.val := by
  let B := tangentBundle T
  let e := trivializationFrame B idx
  have hU : IsOpen (B.baseSet idx) :=
    B.trivialization_baseSet idx ▸ (B.trivialization idx).open_baseSet
  let X : LocalSection B (B.baseSet idx) hU := ⟨e.section_ l, e.smooth l⟩
  let Y : LocalSection B (B.baseSet idx) hU := ⟨e.section_ j, e.smooth j⟩
  have hcov := ConnectionForms.covOn_smooth B K _ hU X Y
  have hc := (_root_.SmoothManifolds.Frames.smooth_section_iff_coefficients B _ hU e
    (covOn K _ hU X Y)).mp hcov r p
  apply (VectorSmoothAt.totalize hU hc).congr
  filter_upwards [hU.mem_nhds p.property] with q hq
  simp only [totalize_of_mem _ q hq, coefficients]
  rw [← ConnectionForms.connectionForm_characterization B K e X ⟨q,hq⟩ r j]
  change connectionForm K e ⟨q,hq⟩ r j (e.section_ l ⟨q,hq⟩) = _
  rw [e.basis_eq]

private theorem initialAcceleration_ambient_smooth
    (K : Connection (tangentBundle T)) (Q : SmoothVariation S T) :
    IsSmoothMap S (tangentBundle T).totalManifold
      (fun p => (⟨Q.map 0 p, covariantDerivative K (fun s => Q.map s p)
        (fun s => P202.CurveData.velocity T (fun t => Q.map t p) s) 0⟩ :
          Bundle.TotalSpace (Euclidean (n + 1)) (TangentSpace T))) := by
  intro p
  obtain ⟨c, hc, d, hd, hp, hpd, U, x, hU, hx0, hx, heq⟩ :=
    Q.joint_smooth 0 Q.zero_mem p
  let idx : TangentIndex T := ⟨d, hd⟩
  let B := tangentBundle T
  let e := trivializationFrame B idx
  have hbase : Q.map 0 p ∈ B.baseSet idx := (tangentRealization T).baseSet idx ▸ hpd
  let w : ℝ × Euclidean n → Euclidean (n + 1) := fun z => fderiv ℝ x z (1, 0)
  let a : M → Euclidean (n + 1) := fun q => fderiv ℝ w (0, (c q).val) (1, 0)
  let v : M → Euclidean (n + 1) := fun q => w (0, (c q).val)
  let χ : Set (Euclidean n) := (fun y => ((0 : ℝ), y)) ⁻¹' U
  have hχ : IsOpen χ := hU.preimage (continuous_const.prodMk continuous_id)
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) w U :=
    (hx.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hsm (w' : ℝ × Euclidean n → Euclidean (n + 1))
      (hw' : ContDiffOn ℝ (⊤ : ℕ∞) w' U) :
      VectorSmoothAt S.smoothStructure.val (fun q => w' (0, (c q).val)) p := by
    apply _root_.SmoothManifolds.TangentBundle.euclidean_smoothAt_of_chart S _ p c hc hp
    exact ⟨χ, hχ, hx0, fun y => w' (0,y),
      hw'.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => hy), EventuallyEq.rfl⟩
  have ha : VectorSmoothAt S.smoothStructure.val a p :=
    hsm _ ((hw.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  have hv : VectorSmoothAt S.smoothStructure.val v p := hsm _ hw
  let Γ (r j l : Fin (n + 1)) (q : M) : ℝ :=
    totalize (fun z => connectionForm K e z r j (e.basis z l)) (Q.map 0 q)
  have hΓ (r j l : Fin (n + 1)) : VectorSmoothAt S.smoothStructure.val (Γ r j l) p :=
    (frameConnection_smooth K idx r j l ⟨_, hbase⟩).comp
      T.smoothStructure.property.1.1 ((initialImmersion Q).smooth p)
  let A : M → Euclidean (n + 1) := fun q r =>
    a q r + ∑ j, (∑ l, v q l * Γ r j l q) * v q j
  have hA : VectorSmoothAt S.smoothStructure.val A p := by
    have hvj (j : Fin (n + 1)) : VectorSmoothAt S.smoothStructure.val (fun q => v q j) p :=
      hv.postcomp (ContinuousLinearMap.proj j).contDiff
    apply VectorSmoothAt.pi
    intro r
    have hsum : VectorSmoothAt S.smoothStructure.val
        (fun q => ∑ j, (∑ l, v q l * Γ r j l q) * v q j) p := by
      apply VectorSmoothAt.sum
      intro j
      have hj : VectorSmoothAt S.smoothStructure.val (fun q => ∑ l, v q l * Γ r j l q) p := by
        apply VectorSmoothAt.sum
        intro l
        exact ((hvj l).prod (hΓ r j l)).postcomp (contDiff_fst.mul contDiff_snd)
      exact (hj.prod (hvj j)).postcomp (contDiff_fst.mul contDiff_snd)
    exact ((ha.postcomp (ContinuousLinearMap.proj r).contDiff).prod hsum).postcomp
      (contDiff_fst.add contDiff_snd)
  let Z := fun q => covariantDerivative K (fun s => Q.map s q)
    (fun s => P202.CurveData.velocity T (fun t => Q.map t q) s) 0
  have hnear : ∀ᶠ q in 𝓝 p, ∃ hq : Q.map 0 q ∈ d.source,
      A q = (tangentStructure T).fiberCoordinates.equiv d hd (Q.map 0 q) hq (Z q) := by
    have hcont : ContinuousAt (fun q : M => (c q).val) p :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt hp)
    filter_upwards [c.open_source.mem_nhds hp, hcont.preimage_mem_nhds
      (hχ.mem_nhds hx0)] with q hqc hqU
    obtain ⟨hqd, hacc⟩ := acceleration_coordinates K Q c d hd U x hU hx heq q hqc hqU
    obtain ⟨_, hvel, _⟩ :=
      timeVelocity_coordinates Q c d hd U x hU hx heq q hqc 0 Q.zero_mem hqU
    refine ⟨hqd, ?_⟩
    have hb : Q.map 0 q ∈ B.baseSet idx := (tangentRealization T).baseSet idx ▸ hqd
    let W := variationVelocity Q q
    have hcoef : (e.basis ⟨Q.map 0 q, hb⟩).equivFun W = v q := by
      rw [LeviCivita.trivializationFrame_coordinates,
        VolumeFirstVariation.tangent_coordinates_eq idx (Q.map 0 q) hb hqd]
      exact hvel
    have hW : ∑ l, v q l • e.basis ⟨Q.map 0 q, hb⟩ l = W := by
      rw [← hcoef]
      exact (e.basis ⟨Q.map 0 q, hb⟩).sum_repr W
    have hvder : deriv (fun s : ℝ => w (s, (c q).val)) 0 = a q := by
      have hz : HasDerivAt (fun s : ℝ => (s, (c q).val)) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 _)
      have hwd := (hw.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)
      exact (hwd.hasFDerivAt.comp_hasDerivAt 0 hz).deriv
    rw [hacc]
    change A q = deriv (fun s : ℝ => w (s, (c q).val)) 0 +
      (connectionMatrix K e ⟨Q.map 0 q, hb⟩ W).mulVec (v q)
    rw [hvder]
    funext r
    change a q r + ∑ j, (∑ l, v q l * Γ r j l q) * v q j =
      a q r + (connectionMatrix K e ⟨Q.map 0 q, hb⟩ W).mulVec (v q) r
    congr 1
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    change _ = connectionForm K e ⟨Q.map 0 q, hb⟩ r j W
    rw [← hW, map_sum]
    simp only [map_smul, smul_eq_mul, Γ, totalize_of_mem _ _ hb]
  letI := (tangentStructure T).topology
  have hlift := _root_.SmoothManifolds.TangentBundle.lift_smoothAt_of_coeff
    T (tangentStructure T) S (fun q => (⟨Q.map 0 q, Z q⟩ : TotalSpace T))
    p d hd hpd A ((initialImmersion Q).smooth p) hA hnear
  exact _root_.SmoothManifolds.manifoldContDiffAt_comp
    (tangentStructure T).manifold.smoothStructure.property.1.1 hlift
    ((tangentRealization T).smooth_from_original _)

theorem acceleration_smooth : AccelerationSmooth.{u} := by
  intro n a b M N _ _ S T F i g h G V
  obtain ⟨Q, hQ, hfixed⟩ := V
  subst F
  let P := ambientBundle i
  letI := P.space.topology
  exact _root_.SmoothManifolds.BundleOperations.pullback_smooth_lift (tangentBundle T) P S
    id _ (_root_.SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1)
    (initialAcceleration_ambient_smooth G.ambientLeviCivita Q)

private theorem unitNormal_parallel {G : Geometry i g h} (ν : UnitNormal G) :
    letI := (normalSpace i G.ambientMetric G.splitting).topology
    ∀ (X : Field S) (p : M), (G.normalConnection.cov X ν.section_).val p = 0 := by
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  intro X p
  let z := ν.section_.val p
  have hz : z ≠ 0 := by
    intro hzero
    have hu : G.normalMetric.form p z z = 1 := ν.unit p
    rw [hzero, map_zero] at hu
    exact zero_ne_one hu
  have hdim : Module.finrank ℝ (NormalFiber i G.ambientMetric p) = 1 := by
    calc
      _ = n + 1 - n := finrank_fiber (normalSpace i G.ambientMetric G.splitting).bundle p
      _ = 1 := Nat.add_sub_cancel_left n 1
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) z hz).mp hdim
    ((G.normalConnection.cov X ν.section_).val p)
  have hm := G.normalMetricCompatible X ν.section_ ν.section_ p
  have hu : (fun q => G.normalMetric.form q (ν.section_.val q) (ν.section_.val q)) =
      fun _ => (1 : ℝ) := funext ν.unit
  have hconst : scalarDerivative S (fun _ => (1 : ℝ)) p (X.val p) = 0 := by
    let f : GlobalSmooth S := algebraMap ℝ (GlobalSmooth S) 1
    exact (ConnectionForms.scalarDerivative_representative (fun _ => 1) f p
      (Eventually.of_forall (fun _ => rfl)) (X.val p)).trans
      (_root_.SmoothManifolds.derivation_kills_constants (germEvaluation S p) (X.val p) 1)
  rw [hu, hconst, ← hr] at hm
  have hzz : G.normalMetric.form p z z = 1 := ν.unit p
  change 0 = G.normalMetric.form p (r • z) z + G.normalMetric.form p z (r • z) at hm
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hzz, mul_one] at hm
  have hr0 : r = 0 := by linarith
  rw [← hr, hr0, zero_smul]

private theorem normalVelocity_covariant_derivative {G : Geometry i g h} (ν : UnitNormal G)
    (f : NormalTest S) :
    letI := (ambientBundle i).space.topology
    ∀ (p : M) (v : TangentSpace S p),
      pointDerivative G.ambientConnection (fun q => f.val.val q • ambientNormal ν q) p v =
        scalarDerivative S f.val.val p v • ambientNormal ν p +
          (-f.val.val p) • i.differential p (shapeOperator ν p v) := by
  let P := ambientBundle i
  letI := P.space.topology
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  intro p v
  let U := GaussWeingarten.mapSections
    (normalSpace i G.ambientMetric G.splitting).bundle P.space.bundle
    (GaussWeingarten.normalInclusionMorphism i P G.ambientMetric G.splitting) ν.section_
  obtain ⟨C, hC, _⟩ := LeviCivita.exists_unique g
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  obtain ⟨W, hW, hD⟩ :=
    Geo0702.Immersion.ImmersionGeometry.gaussWeingarten G C hC X 0 ν.section_
  have he : W = U := ConnectionForms.section_ext fun q => by
    rw [hW q]
    change i.differential q 0 + (ν.section_.val q).val = (ν.section_.val q).val
    rw [map_zero, zero_add]
  have hD' := hD p
  rw [he, map_zero, unitNormal_parallel ν X p] at hD'
  rw [← hX]
  change pointDerivative G.ambientConnection (mulSection f.val U).val p (X.val p) = _
  rw [ConnectionForms.pointDerivative_leibniz, ConnectionForms.pointDerivative_global, hD']
  change _ = scalarDerivative S f.val.val p (X.val p) • (U.val p) +
    (-f.val.val p) • i.differential p (G.shape p (ν.section_.val p) (X.val p))
  congr 1
  rw [ConnectionForms.section_zero_apply, LeviCivita.tangent_sub_as_add, zero_add, map_smul]
  have hb : G.secondFundamental p (X.val p) 0 = 0 := map_zero _
  rw [hb]
  change f.val.val p • ((-1 : ℝ) • i.differential p
    (G.shape p (ν.section_.val p) (X.val p)) + 0 + 0) = _
  rw [add_zero, add_zero, smul_smul, mul_neg_one]

theorem normalVelocityDerivative_normSum {G : Geometry i g h} (ν : UnitNormal G)
    (f : NormalTest S) (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p))
    (he : IsOrthonormalBasis g p e) :
    letI := (ambientBundle i).space.topology
    let D := pointDerivative G.ambientConnection (fun q => f.val.val q • ambientNormal ν q) p
    (∑ j, pairing h (F p) (D (e j)) (D (e j))) =
      pairing g p ((gradient g f.val).val p) ((gradient g f.val).val p) +
        (f.val.val p)^2 * shapeNormSq ν p := by
  letI := (ambientBundle i).space.topology
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  dsimp only
  have hη : pairing h (F p) (ambientNormal ν p) (ambientNormal ν p) = 1 :=
    (G.normalForm p (ν.section_.val p) (ν.section_.val p)).symm.trans (ν.unit p)
  let Y := (gradient g f.val).val p
  have hy : ∑ j, (scalarDerivative S f.val.val p (e j))^2 = pairing g p Y Y := by
    have hY := congrArg (pairing g p Y) (e.sum_repr Y)
    rw [map_sum] at hY
    rw [← hY]
    apply Finset.sum_congr rfl
    intro j _
    rw [RicciScalarBianchi.orthonormal_repr g p e he, map_smul,
      smul_eq_mul, pairing_symm g p (e j) Y]
    change _ = pairing g p ((gradient g f.val).val p) (e j) * _
    rw [ScalarCalculus.gradient_pairing]
    ring
  have hs : shapeNormSq ν p =
      ∑ j, pairing g p (shapeOperator ν p (e j)) (shapeOperator ν p (e j)) := by
    unfold shapeNormSq
    change P202.RicciData.metricTrace g p _ = _
    rw [RicciScalarBianchi.metricTrace_orthonormal g p e he]
    rfl
  have hj (j : Fin n) :
      let D := pointDerivative G.ambientConnection
        (fun q => f.val.val q • ambientNormal ν q) p
      pairing h (F p) (D (e j)) (D (e j)) =
        (scalarDerivative S f.val.val p (e j))^2 +
          (f.val.val p)^2 * pairing g p (shapeOperator ν p (e j)) (shapeOperator ν p (e j)) := by
    dsimp only
    rw [normalVelocity_covariant_derivative ν f]
    let v := shapeOperator ν p (e j)
    let z := i.differential p v
    let η := ambientNormal ν p
    let r := scalarDerivative S f.val.val p (e j)
    let s := f.val.val p
    change pairing h (F p) (r • η + (-s) • z) (r • η + (-s) • z) =
      r^2 + s^2 * pairing g p v v
    have hzero : pairing h (F p) z η = 0 := normal_orthogonal G p v (ν.section_.val p)
    have hzero' : pairing h (F p) η z = 0 := (pairing_symm h _ _ _).trans hzero
    have hzz : pairing h (F p) z z = pairing g p v v := G.isometric p v v
    have hη' : pairing h (F p) η η = 1 := hη
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hzero, hzero', hη', hzz]
    ring
  simp_rw [hj]
  rw [Finset.sum_add_distrib, hy, ← Finset.mul_sum, hs]

private theorem exists_basis_of_orthonormal {k : ℕ} {E : Type u}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (B : LinearMap.BilinForm ℝ E) (f : Fin (k + 1) → E)
    (hf : ∀ r s, B (f r) (f s) = if r = s then 1 else 0)
    (hdim : Module.finrank ℝ E = k + 1) :
    ∃ e : Module.Basis (Fin (k + 1)) ℝ E, ⇑e = f := by
  have hli : LinearIndependent ℝ f := by
    refine (Fintype.linearIndependent_iff (v := f)).mpr ?_
    intro w hsum j
    have h := congrArg (B (f j)) hsum
    simp only [map_sum, map_smul, hf, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_zero] at h
    exact h
  have hc : Fintype.card (Fin (k + 1)) = Module.finrank ℝ E := by
    rw [Fintype.card_fin, hdim]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli hc,
    coe_basisOfLinearIndependentOfCardEqFinrank hli hc⟩

private theorem exists_adapted_orthonormal_basis {G : Geometry i g h} (ν : UnitNormal G)
    (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p))
    (he : IsOrthonormalBasis g p e) :
    ∃ eb : Module.Basis (Fin (n + 1)) ℝ (TangentSpace T (F p)),
      IsOrthonormalBasis h (F p) eb ∧
      ⇑eb = Fin.snoc (fun j => i.differential p (e j)) (ambientNormal ν p) := by
  let q := F p
  let η := ambientNormal ν p
  let E : Fin (n + 1) → TangentSpace T q :=
    Fin.snoc (fun j => i.differential p (e j)) η
  have hη : pairing h q η η = 1 := by
    letI := (normalSpace i G.ambientMetric G.splitting).topology
    exact (G.normalForm p (ν.section_.val p) (ν.section_.val p)).symm.trans (ν.unit p)
  have hcross (j : Fin n) : pairing h q (i.differential p (e j)) η = 0 :=
    normal_orthogonal G p _ (ν.section_.val p)
  have hE (r s : Fin (n + 1)) :
      pairing h q (E r) (E s) = if r = s then 1 else 0 := by
    refine Fin.lastCases ?_ (fun j => ?_) r <;> refine Fin.lastCases ?_ (fun k => ?_) s
    · simpa [E] using hη
    · rw [show E (Fin.last n) = η from Fin.snoc_last _ _,
        show E k.castSucc = i.differential p (e k) from Fin.snoc_castSucc _ _ _,
        pairing_symm h, hcross]
      simp [Ne.symm (Fin.castSucc_ne_last k)]
    · simpa [E] using hcross j
    · simp only [E, Fin.snoc_castSucc, Fin.castSucc_inj]
      exact (G.isometric p _ _).trans (he j k)
  have hdim : Module.finrank ℝ (TangentSpace T q) = n + 1 :=
    _root_.SmoothManifolds.ConstantRankBundles.finrank_fiber (tangentBundle T) q
  letI : Module.Free ℝ (TangentSpace T q) := Module.Free.of_basis (fiberBasis T q)
  letI : FiniteDimensional ℝ (TangentSpace T q) := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨eb, heb⟩ := exists_basis_of_orthonormal (pairing h q) E hE hdim
  exact ⟨eb, fun r s => by rw [heb]; exact hE r s, heb⟩

theorem normalRicci_eq_curvatureSum {G : Geometry i g h} (ν : UnitNormal G)
    (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p))
    (he : IsOrthonormalBasis g p e) :
    (∑ j, curvatureForm h (ambientCurvature G) (F p)
        (ambientNormal ν p) (i.differential p (e j)) (ambientNormal ν p)
        (i.differential p (e j))) = -normalRicci ν p := by
  let q := F p
  let η := ambientNormal ν p
  obtain ⟨eb, hON, heb⟩ := exists_adapted_orthonormal_basis ν p e he
  have hneg (v : TangentSpace T q) :
      curvatureForm h (ambientCurvature G) q η v η v =
        -curvatureForm h (ambientCurvature G) q v η η v :=
    CurvatureAlgebra.form_skew_first G.ambientLeviCivita h (ambientCurvature G)
      (Geo0702.Variation.AreaData.ambientCurvature_represents G) q η v η v
  have hzero : curvatureForm h (ambientCurvature G) q η η η η = 0 := by
    exact CharZero.eq_neg_self_iff.mp (hneg η)
  have hr : ricci (ambientCurvature G) q η η =
      ∑ j, curvatureForm h (ambientCurvature G) q (eb j) η η (eb j) := by
    rw [RicciScalarBianchi.ricci_basis (ambientCurvature G) q eb η η]
    apply Finset.sum_congr rfl
    intro j _
    rw [RicciScalarBianchi.orthonormal_repr h q eb hON]
    exact pairing_symm h q _ _
  rw [heb, Fin.sum_univ_castSucc] at hr
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hr
  change ricci (ambientCurvature G) q η η = _ + curvatureForm h (ambientCurvature G) q η η η η at hr
  rw [hzero, add_zero] at hr
  change _ = -ricci (ambientCurvature G) q η η
  rw [hr, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hneg (i.differential p (e j))

/-- The covariant second time derivative of a pushed-forward commuting
parameter direction. Both derivatives use the connection pulled back by the
same smooth parameter map. -/
theorem commuting_second_covariant_derivative
    {d m : ℕ} {a b : ModelKind} {L N : Type u}
    [TopologicalSpace L] [TopologicalSpace N]
    {A : SmoothManifold d a L} {T : SmoothManifold m b N}
    (H : L → N) (hH : IsSmoothMap A T H)
    (P : PullbackBundle (tangentBundle T) A H)
    (K : Connection (tangentBundle T)) (hK : IsTorsionFree K)
    (R : CurvatureTensor T) (hR : RepresentsCurvature K R) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      P202.PullbackData.IsPullback (tangentBundle T) K H hH P D →
      ∀ (X Y : Field A), bracket X Y = 0 →
      let V := TorsionAndMetric.differentialAlong H hH P X
      let U := TorsionAndMetric.differentialAlong H hH P Y
      ∀ q, (D.cov X (D.cov X U)).val q =
        (D.cov Y (D.cov X V)).val q + R.val (H q) (V.val q) (U.val q) (V.val q) := by
  letI := P.space.topology
  intro D hD X Y hXY V U q
  have hcomm : D.cov X U = D.cov Y V := by
    apply ConnectionForms.section_ext
    intro z
    have ht := TorsionAndMetric.differential_naturality_fiber H hH P K D hD X Y V U
      (fun _ => rfl) (fun _ => rfl) z
    rw [hXY, ConnectionForms.section_zero_apply, map_zero] at ht
    have h0 (v : TangentSpace T (H z)) : v - 0 = v := sub_zero v
    have hz : TorsionAndMetric.torsionFiber K (H z) (V.val z) (U.val z) = 0 := by
      let v := TorsionAndMetric.liftField (H z) (V.val z)
      let u := TorsionAndMetric.liftField (H z) (U.val z)
      exact congrArg (fun s : Field T => s.val (H z)) (hK v u)
    rw [h0, hz] at ht
    exact sub_eq_zero.mp ht
  have hc := GaussCodazziRicci.curvature_pullback H hH P K D hD hK R hR X Y V q
  rw [GaussCodazziRicci.bundleCurvature_apply, hXY, D.cov.map_zero, LinearMap.zero_apply,
    ConnectionForms.section_zero_apply] at hc
  have h0 (v : TangentSpace T (H q)) : v - 0 = v := sub_zero v
  rw [h0] at hc
  change (D.cov X (D.cov Y V)).val q - (D.cov Y (D.cov X V)).val q =
    R.val (H q) (V.val q) (U.val q) (V.val q) at hc
  rw [hcomm]
  rw [LeviCivita.tangent_sub_as_add] at hc
  let a := (D.cov X (D.cov Y V)).val q
  let b := (D.cov Y (D.cov X V)).val q
  let k := R.val (H q) (V.val q) (U.val q) (V.val q)
  change a + (-1 : ℝ) • b = k at hc
  change a = b + k
  calc
    a = (a + (-1 : ℝ) • b) + b := by
      rw [← GaussWeingarten.tangent_neg_as_smul]
      abel
    _ = k + b := congrArg (fun z => z + b) hc
    _ = b + k := add_comm _ _

/-- Contract the pointwise second derivative of the diagonal Gram entries. -/
theorem gram_second_trace_of_diagonal
    {G : Geometry i g h} (V : SupportedVariation S T F) (ν : UnitNormal G)
    (f : NormalTest S) (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p))
    (he : IsOrthonormalBasis g p e) :
    letI := (ambientBundle i).space.topology
    let D := pointDerivative G.ambientConnection (fun q => f.val.val q • ambientNormal ν q) p
    (∀ j, HasDerivAt (deriv (gramEntry V h p e j j))
      (2 * (pairing h (F p) (D (e j)) (D (e j)) +
        (f.val.val p)^2 * curvatureForm h (ambientCurvature G) (F p)
          (ambientNormal ν p) (i.differential p (e j)) (ambientNormal ν p)
          (i.differential p (e j)) +
        pairing h (F p) (pointDerivative G.ambientConnection (acceleration G V) p (e j))
          (i.differential p (e j)))) 0) →
    HasDerivAt (deriv (fun s => (∑ j, gramEntry V h p e j j s) / 2))
      (pairing g p ((gradient g f.val).val p) ((gradient g f.val).val p) +
        (f.val.val p)^2 * shapeNormSq ν p - (f.val.val p)^2 * normalRicci ν p +
        derivativeTrace G (acceleration G V) p e) 0 := by
  letI := (ambientBundle i).space.topology
  intro D hdiag
  have hdiff : ∀ᶠ s in 𝓝 (0 : ℝ),
      ∀ j, DifferentiableAt ℝ (gramEntry V h p e j j) s :=
    Filter.eventually_all.mpr fun j =>
      ((gramEntry_contDiffAt V h p e j j).of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
        |>.eventually (by norm_num)).mono (fun _ hj => hj.differentiableAt (by simp))
  have heq : deriv (fun s => (∑ j, gramEntry V h p e j j s) / 2) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => (∑ j, deriv (gramEntry V h p e j j) s) / 2) := by
    filter_upwards [hdiff] with s hs
    rw [deriv_div_const, deriv_fun_sum (fun j _ => hs j)]
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hdiag j)).div_const 2
  apply (hsum.congr_of_eventuallyEq heq).congr_deriv
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, normalRicci_eq_curvatureSum ν p e he,
    ← derivativeTrace]
  rw [normalVelocityDerivative_normSum ν f p e he]
  ring

/-- Differentiate half the squared norm along a parameter line twice, using
the metric rule for the pullback connection. -/
theorem pullback_squaredNorm_second
    {d m : ℕ} {a b : ModelKind} {L N : Type u}
    [TopologicalSpace L] [TopologicalSpace N]
    {A : SmoothManifold d a L} {T : SmoothManifold m b N}
    (H : L → N) (hH : IsSmoothMap A T H) (h : RiemannianMetric T)
    (P : PullbackBundle (tangentBundle T) A H)
    (K : Connection (tangentBundle T)) (hK : IsMetricCompatible h K) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      P202.PullbackData.IsPullback (tangentBundle T) K H hH P D →
      ∀ (X : Field A) (U : Section P.space.bundle) (c : ℝ → L) (t : ℝ),
        (∀ᶠ s in 𝓝 t, HasVelocityWithinAt A c univ s (X.val (c s))) →
        HasDerivAt (deriv (fun s => pairing h (H (c s)) (U.val (c s)) (U.val (c s)) / 2))
          (pairing h (H (c t)) ((D.cov X U).val (c t)) ((D.cov X U).val (c t)) +
            pairing h (H (c t)) ((D.cov X (D.cov X U)).val (c t)) (U.val (c t))) t := by
  letI := P.space.topology
  intro D hD X U c t hc
  have hpair (Z W : Section P.space.bundle) (s : ℝ)
      (hs : HasVelocityWithinAt A c univ s (X.val (c s))) :
      HasDerivAt (fun r => pairing h (H (c r)) (Z.val (c r)) (W.val (c r)))
        (pairing h (H (c s)) ((D.cov X Z).val (c s)) (W.val (c s)) +
          pairing h (H (c s)) (Z.val (c s)) ((D.cov X W).val (c s))) s := by
    have hg := GaussLemma.metric_pullback_pairing_smooth (tangentBundle T) h H hH P Z W (c s)
    have hp := CurveCovariantDerivative.scalar_chain hs
      (fun z => pairing h (H z) (Z.val z) (W.val z)) hg
    rw [hasDerivWithinAt_univ] at hp
    have hmetric := TorsionAndMetric.metric_map_product (tangentBundle T) h K hK H hH P D hD
      X Z W (c s)
    change HasDerivAt _ (scalarDerivative A (fun z => h.form (H z) (Z.val z) (W.val z))
      (c s) (X.val (c s))) s at hp
    exact hp.congr_deriv hmetric
  have hfirst :
      deriv (fun s => pairing h (H (c s)) (U.val (c s)) (U.val (c s)) / 2) =ᶠ[𝓝 t]
        (fun s => pairing h (H (c s)) ((D.cov X U).val (c s)) (U.val (c s))) := by
    filter_upwards [hc] with s hs
    rw [((hpair U U s hs).div_const 2).deriv,
      pairing_symm h _ (U.val (c s)) ((D.cov X U).val (c s))]
    ring
  have hsecond := (hpair (D.cov X U) U t hc.self_of_nhds).congr_of_eventuallyEq hfirst
  rw [add_comm]
  exact hsecond

theorem acceleration_trace_split (G : Geometry i g h) (V : SupportedVariation S T F)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C) :
    ∃ Y : Field S,
      (∀ p, Y.val p = tangentProjection i G.ambientMetric G.splitting p (acceleration G V p)) ∧
      ∀ (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)),
        IsOrthonormalBasis g p e →
        derivativeTrace G (acceleration G V) p e = divergence C Y p -
          pairing h (F p) (meanCurvature (E := fun q => NormalFiber i G.ambientMetric q)
            g G.secondFundamental p).val (acceleration G V p) := by
  letI := (ambientBundle i).space.topology
  let W : Section (ambientBundle i).space.bundle := ⟨acceleration G V, acceleration_smooth G V⟩
  exact derivativeTrace_split G C hC W

theorem gram_second_trace_zero_dim
    {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold 0 a M} {T : SmoothManifold 1 b N}
    {F : M → N} {i : SmoothImmersion S T F} {g : RiemannianMetric S}
    {h : RiemannianMetric T} {G : Geometry i g h}
    (V : SupportedVariation S T F) (ν : UnitNormal G) (f : NormalTest S)
    (p : M) (e : Module.Basis (Fin 0) ℝ (TangentSpace S p))
    (he : IsOrthonormalBasis g p e) :
    HasDerivAt (deriv (fun s => (∑ j, gramEntry V h p e j j s) / 2))
      (pairing g p ((gradient g f.val).val p) ((gradient g f.val).val p) +
        (f.val.val p)^2 * shapeNormSq ν p - (f.val.val p)^2 * normalRicci ν p +
        derivativeTrace G (acceleration G V) p e) 0 :=
  gram_second_trace_of_diagonal V ν f p e he (fun j => Fin.elim0 j)

section SecondTrace

variable {d : ℕ} {a : ModelKind} {L : Type u} [TopologicalSpace L]
  {A : SmoothManifold d a L}

/-- The inverse-chart line through a chart point, with a total representative. -/
private def inverseChartLine (c : ModelChart d a L) (q : L) (w : Euclidean d) (s : ℝ) : L :=
  if hs : (c q).val + s • w ∈ modelSet d a
  then c.symm ⟨_, hs⟩ else q

private theorem inverseChartLine_at_zero (c : ModelChart d a L) (q : L)
    (hq : q ∈ c.source) (w : Euclidean d) : inverseChartLine c q w 0 = q := by
  unfold inverseChartLine
  split_ifs with h
  · have hz : (⟨(c q).val + (0 : ℝ) • w, h⟩ : ModelSpace d a) = c q := by
      apply Subtype.ext
      simp
    rw [hz, c.left_inv hq]
  · exact False.elim (h (by simp))

private theorem line_in_chart (c : ModelChart d a L) (q : L) (hq : q ∈ c.source)
    (hi : (c q).val ∈ interior (modelSet d a)) (w : Euclidean d) :
    ∃ J : Set ℝ, IsOpen J ∧ (0 : ℝ) ∈ J ∧
      ∀ s ∈ J, ∃ h : (c q).val + s • w ∈ modelSet d a,
        (⟨_, h⟩ : ModelSpace d a) ∈ c.target := by
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp c.open_target
  let J := (fun s : ℝ => (c q).val + s • w) ⁻¹' (O ∩ interior (modelSet d a))
  have hcont : Continuous (fun s : ℝ => (c q).val + s • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine ⟨J, (hO.inter isOpen_interior).preimage hcont, ?_, ?_⟩
  · have ht := c.map_source hq
    rw [← he] at ht
    exact ⟨by simpa using ht, by simpa using hi⟩
  · intro s hs
    have h : (c q).val + s • w ∈ modelSet d a := interior_subset hs.2
    exact ⟨h, he ▸ hs.1⟩

private theorem inverseChartLine_velocity
    (c : ModelChart d a L) (hc : c ∈ A.smoothStructure.val) (q : L)
    (w : Euclidean d) (J : Set ℝ) (hJ : IsOpen J)
    (hline : ∀ s ∈ J, ∃ h : (c q).val + s • w ∈ modelSet d a,
      (⟨_, h⟩ : ModelSpace d a) ∈ c.target)
    (t : ℝ) (ht : t ∈ J) :
    ∃ hp : inverseChartLine c q w t ∈ c.source,
      HasVelocityWithinAt A (inverseChartLine c q w) univ t
        ((tangentStructure A).fiberCoordinates.equiv c hc (inverseChartLine c q w t) hp |>.symm w) := by
  let γ := inverseChartLine c q w
  let η : J → ModelSpace d a := fun s => ⟨(c q).val + s.val • w, (hline _ s.property).choose⟩
  have hη (s : J) : η s ∈ c.target := (hline _ s.property).choose_spec
  have hγ (s : J) : γ s = c.symm (η s) := by
    unfold γ inverseChartLine
    exact dite_eq_left (hline _ s.property).choose
  have hηc : Continuous η := by
    exact Continuous.subtype_mk
      (continuous_const.add (continuous_subtype_val.smul continuous_const)) _
  have hγc : ContinuousAt γ t := by
    have hcw : ContinuousWithinAt γ J t := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict γ ht]
      change ContinuousAt (fun s : J => γ s) ⟨t,ht⟩
      exact ((c.continuousAt_symm (hη ⟨t, ht⟩)).comp hηc.continuousAt).congr
        (Eventually.of_forall fun s => (hγ s).symm)
    exact hcw.continuousAt (hJ.mem_nhds ht)
  have hp : γ t ∈ c.source := hγ ⟨t, ht⟩ ▸ c.map_target (hη ⟨t, ht⟩)
  refine ⟨hp, ?_⟩
  apply CurveCovariantDerivative.ordinary_velocity_iff.mpr
  refine ⟨hγc, c, hc, hp, ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  have hder : HasDerivAt (fun s : ℝ => (c q).val + s • w) w t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add (c q).val
  apply hder.congr_of_eventuallyEq
  filter_upwards [hJ.mem_nhds ht] with s hs
  change (c (γ (⟨s, hs⟩ : J))).val = _
  rw [hγ ⟨s, hs⟩, c.right_inv (hη ⟨s, hs⟩)]

private def planeSet (U : Set (Euclidean 2)) : Set (ULift.{u} (Euclidean 2)) :=
  ULift.down ⁻¹' U

private theorem planeSet_open {U : Set (Euclidean 2)} (hU : IsOpen U) :
    IsOpen (planeSet.{u} U) :=
  hU.preimage Homeomorph.ulift.continuous

private def planeChart (U : Set (Euclidean 2)) (hU : IsOpen U)
    (p : planeSet.{u} U) : ModelChart 2 .euclidean (planeSet.{u} U) :=
  let c : ModelChart 2 .euclidean (ULift.{u} (Euclidean 2)) :=
    (Homeomorph.ulift.trans (Homeomorph.Set.univ _).symm).toOpenPartialHomeomorph
  c.subtypeRestr (s := ⟨planeSet U, planeSet_open hU⟩) ⟨p⟩

private theorem planeChart_source (U : Set (Euclidean 2)) (hU : IsOpen U)
    (p : planeSet.{u} U) : (planeChart U hU p).source = univ := by
  unfold planeChart
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  rfl

private theorem planeChart_apply (U : Set (Euclidean 2)) (hU : IsOpen U)
    (p q : planeSet.{u} U) : ((planeChart U hU p) q).val = q.val.down := by
  rfl

private def planeManifold (U : Set (Euclidean 2)) (hU : IsOpen U)
    (p : planeSet.{u} U) : SmoothManifold 2 .euclidean (planeSet.{u} U) :=
  SmoothManifolds.RegularLevels.singleChartManifold (planeChart U hU p) (planeChart_source U hU p)

private theorem planeChart_mem (U : Set (Euclidean 2)) (hU : IsOpen U)
    (p : planeSet.{u} U) : planeChart U hU p ∈ (planeManifold U hU p).smoothStructure.val :=
  SmoothManifolds.RegularLevels.singleChartManifold_chart_mem _ _

private theorem planeChart_target (U : Set (Euclidean 2)) (hU : IsOpen U)
    (p : planeSet.{u} U) (x : ModelSpace 2 .euclidean) :
    x ∈ (planeChart U hU p).target ↔ x.val ∈ U := by
  constructor
  · intro hx
    have hh := congrArg Subtype.val ((planeChart U hU p).right_inv hx)
    rw [planeChart_apply] at hh
    exact hh ▸ ((planeChart U hU p).symm x).property
  · intro hx
    let z : planeSet.{u} U := ⟨⟨x.val⟩, hx⟩
    have hz : planeChart U hU p z = x := Subtype.ext (planeChart_apply U hU p z)
    rw [← hz]
    exact (planeChart U hU p).map_source (by rw [planeChart_source]; trivial)

private theorem plane_constant_velocity (U : Set (Euclidean 2)) (hU : IsOpen U)
    (p q : planeSet.{u} U) (w : Euclidean 2) :
    (tangentStructure (planeManifold U hU p)).fiberCoordinates.equiv
        (planeChart U hU p) (planeChart_mem U hU p) q (by rw [planeChart_source]; trivial)
        ((fullChartConstantField (planeChart U hU p) (planeChart_mem U hU p)
          (planeChart_source U hU p) w).val q) = w := by
  simpa [SmoothManifolds.LieBracketData.coefficients, planeChart_source] using
    P202.TorsionMetricData.fullChartConstantField_coefficients (planeChart U hU p)
      (planeChart_mem U hU p) (planeChart_source U hU p) w q

private theorem coefficientsAlong_agree {U : Set L} {hU : IsOpen U}
    (e : SmoothManifolds.LocalFrame (tangentBundle A) U hU)
    {c d' : ℝ → L} {W : (s : ℝ) → TangentSpace A (c s)}
    {Z : (s : ℝ) → TangentSpace A (d' s)} {s : ℝ}
    (hcd : c s = d' s) (hW : HEq (W s) (Z s)) :
    coefficientsAlong e c W s = coefficientsAlong e d' Z s := by
  let value (p : L) (v : TangentSpace A p) : Euclidean d :=
    if h : p ∈ U then (e.basis ⟨p,h⟩).equivFun v else 0
  have agree (p q : L) (v : TangentSpace A p) (w : TangentSpace A q)
      (hpq : p = q) (hvw : HEq v w) : value p v = value q w := by
    subst q
    rw [eq_of_heq hvw]
  exact agree _ _ _ _ hcd hW

private theorem covariantDerivative_transfer
    (K : Connection (tangentBundle A)) {c c' : ℝ → L}
    {W : (s : ℝ) → TangentSpace A (c s)} {Z : (s : ℝ) → TangentSpace A (c' s)}
    {t : ℝ} {D : TangentSpace A (c t)} (hD : HasCovariantDerivativeAt K c W t D)
    (hcd : c =ᶠ[𝓝 t] c') (hW : ∀ᶠ s in 𝓝 t, HEq (W s) (Z s)) :
    HEq D (covariantDerivative K c' Z t) := by
  obtain ⟨v, hv, U, hU, e, hp, v', hv', hD⟩ := hD
  have hvel := PiecewiseCurves.HasVelocityAt.congr (CurveCovariantDerivative.ordinary_velocity_iff.mp hv) hcd
  let w : TangentSpace A (c' t) := cast (congrArg (TangentSpace A) hcd.eq_of_nhds) v
  have hw : HasVelocityWithinAt A c' univ t w :=
    CurveCovariantDerivative.ordinary_velocity_iff.mpr hvel
  have hq : c' t ∈ U := hcd.eq_of_nhds ▸ hp
  have hcoef : coefficientsAlong e c W =ᶠ[𝓝 t] coefficientsAlong e c' Z := by
    filter_upwards [hcd, hW] with s hs hs'
    exact coefficientsAlong_agree e hs hs'
  have hz' : HasDerivWithinAt (coefficientsAlong e c' Z) v' univ t := by
    rw [hasDerivWithinAt_univ] at hv' ⊢
    exact hv'.congr_of_eventuallyEq hcoef.symm
  have hder : HasCovariantDerivativeAt K c' Z t (frameDerivative K e c' Z t hq w v') :=
    ⟨w, hw, U, hU, e, hq, v', hz', rfl⟩
  rw [covariantDerivative, CurveCovariantDerivative.covariantDerivativeWithin_eq K
    (mem_univ t) uniqueDiffWithinAt_univ hder, hD]
  have hhere : coefficientsAlong e c W t = coefficientsAlong e c' Z t := hcoef.eq_of_nhds
  have hvw : HEq v w := (cast_heq _ _).symm
  have hbase : c t = c' t := hcd.eq_of_nhds
  unfold frameDerivative
  rw [hhere]
  let value (p : L) (hp : p ∈ U) (v : TangentSpace A p) :=
    (e.basis ⟨p,hp⟩).equivFun.symm
      (v' + (connectionMatrix K e ⟨p,hp⟩ v).mulVec (coefficientsAlong e c' Z t))
  have agree (p q : L) (hp : p ∈ U) (hq : q ∈ U)
      (v : TangentSpace A p) (w : TangentSpace A q)
      (hpq : p = q) (hvw : HEq v w) : HEq (value p hp v) (value q hq w) := by
    subst q
    rw [eq_of_heq hvw]
  exact agree _ _ _ _ _ _ hbase hvw

private theorem velocity_zero_of_stationary
    {c : ℝ → L} {t : ℝ} (hc : c =ᶠ[𝓝 t] fun _ => c t) :
    P202.CurveData.velocity A c t = 0 := by
  have hvel := PiecewiseCurves.HasVelocityAt.congr
    (PiecewiseCurves.hasVelocityAt_const (S := A) (c t) t) hc.symm
  have hz (x y : L) (hxy : x = y) :
      cast (congrArg (TangentSpace A) hxy) (0 : TangentSpace A x) = 0 := by
    subst y
    rfl
  exact (PiecewiseCurves.velocity_eq hvel).trans (hz _ _ hc.symm.eq_of_nhds)

private theorem acceleration_zero_of_stationary
    (K : Connection (tangentBundle A)) {c : ℝ → L} {t : ℝ}
    (hc : c =ᶠ[𝓝 t] fun _ => c t) :
    covariantDerivative K c (P202.CurveData.velocity A c) t = 0 := by
  have hnear : ∀ᶠ s in 𝓝 t, HEq ((0 : Field A).val (c t)) (P202.CurveData.velocity A c s) := by
    filter_upwards [hc, eventually_eventually_nhds.mpr hc] with s hs hs'
    have hsc : c =ᶠ[𝓝 s] fun _ => c t := hs'
    have hc' : c =ᶠ[𝓝 s] fun _ => c s := hsc.trans (Eventually.of_forall (fun _ => hs.symm))
    have hz := velocity_zero_of_stationary (A := A) hc'
    rw [ConnectionForms.section_zero_apply, hz]
    have he (x y : L) (hxy : x = y) :
        HEq (0 : TangentSpace A x) (0 : TangentSpace A y) := by subst y; rfl
    exact he _ _ hs.symm
  have hvel : HasVelocityWithinAt A (fun _ => c t) univ t ((0 : Field A).val (c t)) := by
    rw [ConnectionForms.section_zero_apply, CurveCovariantDerivative.ordinary_velocity_iff]
    exact PiecewiseCurves.hasVelocityAt_const (c t) t
  have hd := CurveCovariantDerivative.derivative_section K (0 : Field A) (mem_univ t) hvel
  rw [ConnectionForms.section_zero_apply, map_zero] at hd
  exact (eq_of_heq (covariantDerivative_transfer (A := A) K (c := fun _ => c t) (c' := c) (Z := P202.CurveData.velocity A c) hd hc.symm hnear)).symm


private theorem plane_smooth_of_coordinates
    (U : Set (Euclidean 2)) (hU : IsOpen U) (p : planeSet.{u} U)
    (e : ModelChart d a L) (he : e ∈ A.smoothStructure.val)
    (H : planeSet.{u} U → L) (x : Euclidean 2 → Euclidean d)
    (hx : ContDiffOn ℝ (⊤ : ℕ∞) x U)
    (hcoord : ∀ z, H z ∈ e.source ∧ (e (H z)).val = x z.val.down) :
    IsSmoothMap (planeManifold U hU p) A H := by
  let B := planeManifold U hU p
  let c := planeChart U hU p
  intro z
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _ B.smoothStructure.property.1
    A.smoothStructure.property.1 H z).mpr
  have hmodel : ∀ w : planeSet.{u} U, x w.val.down ∈ modelSet d a := by
    intro w
    rw [← (hcoord w).2]
    exact (e (H w)).property
  let y (w : planeSet.{u} U) : ModelSpace d a := ⟨x w.val.down, hmodel w⟩
  have hy (w : planeSet.{u} U) : y w = e (H w) := Subtype.ext (hcoord w).2.symm
  have hcy : Continuous y := by
    apply Continuous.subtype_mk
    have hbase : Continuous (fun w : planeSet.{u} U => (⟨w.val.down,w.property⟩ : U)) :=
      (Homeomorph.ulift.continuous.comp continuous_subtype_val).subtype_mk _
    exact (continuousOn_iff_continuous_domRestrict.mp hx.continuousOn).comp hbase
  have heq (w : planeSet.{u} U) : e.symm (y w) = H w := by rw [hy, e.left_inv (hcoord w).1]
  have hH : ContinuousAt H z := by
    have hyz : y z ∈ e.target := by rw [hy]; exact e.map_source (hcoord z).1
    have hcomp : ContinuousAt (fun w => e.symm (y w)) z :=
      (e.continuousAt_symm hyz).comp hcy.continuousAt
    exact hcomp.congr (Eventually.of_forall heq)
  refine ⟨hH, c, planeChart_mem U hU p, e, he, ?_, (hcoord z).1, ?_⟩
  · rw [planeChart_source]; trivial
  · refine ⟨U, hU, ?_, x, hx, Eventually.of_forall (fun w => ?_)⟩
    · change ((planeChart U hU p) z).val ∈ U
      rw [planeChart_apply]; exact z.property
    · change x ((planeChart U hU p) w).val = (e (H w)).val
      rw [planeChart_apply, (hcoord w).2]

private theorem planeLine_germ (U : Set (Euclidean 2)) (hU : IsOpen U)
    (p q : planeSet.{u} U) (w : Euclidean 2) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      (inverseChartLine (planeChart U hU p) q w s).val.down = q.val.down + s • w ∧
      HasVelocityWithinAt (planeManifold U hU p) (inverseChartLine (planeChart U hU p) q w)
        univ s
        ((fullChartConstantField (planeChart U hU p) (planeChart_mem U hU p)
          (planeChart_source U hU p) w).val (inverseChartLine (planeChart U hU p) q w s)) := by
  let c := planeChart U hU p
  let A := planeManifold U hU p
  let X := fullChartConstantField c (planeChart_mem U hU p) (planeChart_source U hU p) w
  have hp : q ∈ c.source := by rw [planeChart_source]; trivial
  have hi : (c q).val ∈ interior (modelSet 2 .euclidean) := by simp [modelSet]
  obtain ⟨J, hJ, h0, hline⟩ := line_in_chart c q hp hi w
  filter_upwards [hJ.mem_nhds h0] with s hs
  obtain ⟨hsmodel, hstarget⟩ := hline s hs
  constructor
  · rw [← planeChart_apply U hU p, inverseChartLine, dite_eq_left hsmodel,
      c.right_inv hstarget, planeChart_apply]
  · obtain ⟨hsource, hv⟩ := inverseChartLine_velocity c (planeChart_mem U hU p) q w J hJ hline s hs
    have hcoord := plane_constant_velocity U hU p (inverseChartLine c q w s) w
    have hv' : (tangentStructure A).fiberCoordinates.equiv c (planeChart_mem U hU p)
        (inverseChartLine c q w s) hsource (X.val (inverseChartLine c q w s)) = w := hcoord
    have he := congrArg ((tangentStructure A).fiberCoordinates.equiv c (planeChart_mem U hU p)
      (inverseChartLine c q w s) hsource).symm hv'
    rw [LinearEquiv.symm_apply_apply] at he
    exact he.symm ▸ hv


private def timeDirection : Euclidean 2 := ![1, 0]
private def spaceDirection : Euclidean 2 := ![0, 1]

private theorem velocity_heq_of_germ {c γ : ℝ → L} {t : ℝ} {v : TangentSpace A (c t)}
    (hv : HasVelocityWithinAt A c univ t v) (heq : c =ᶠ[𝓝 t] γ) :
    HEq v (P202.CurveData.velocity A γ t) := by
  have hvel := PiecewiseCurves.HasVelocityAt.congr (CurveCovariantDerivative.ordinary_velocity_iff.mp hv) heq
  rw [PiecewiseCurves.velocity_eq hvel]
  exact (cast_heq _ _).symm

section PlaneVariation
variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}

private theorem plane_time_jet
    (Q : SmoothVariation S T) (γ : ℝ → M)
    (U : Set (Euclidean 2)) (hU : IsOpen U) (p : planeSet.{u} U)
    (H : planeSet.{u} U → N) (hH : IsSmoothMap (planeManifold U hU p) T H)
    (hparam : ∀ z, H z = Q.map (z.val.down 0) (γ (z.val.down 1)))
    (P : PullbackBundle (tangentBundle T) (planeManifold U hU p) H)
    (K : Connection (tangentBundle T)) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      P202.PullbackData.IsPullback (tangentBundle T) K H hH P D →
      let X := fullChartConstantField (planeChart U hU p) (planeChart_mem U hU p)
        (planeChart_source U hU p) timeDirection
      let V := TorsionAndMetric.differentialAlong H hH P X
      ∀ q : planeSet.{u} U, q.val.down 0 = 0 →
        HEq (V.val q) (variationVelocity Q (γ (q.val.down 1))) ∧
        HEq (D.cov X V |>.val q)
          (covariantDerivative K (fun s => Q.map s (γ (q.val.down 1)))
            (fun s => P202.CurveData.velocity T (fun r => Q.map r (γ (q.val.down 1))) s) 0) := by
  letI := P.space.topology
  intro D hD X V q hq
  let c := planeChart U hU p
  let τ := inverseChartLine c q timeDirection
  have hτ0 : τ 0 = q := inverseChartLine_at_zero c q (by rw [planeChart_source]; trivial) _
  have hline := planeLine_germ U hU p q timeDirection
  have hcurve : H ∘ τ =ᶠ[𝓝 (0 : ℝ)] (fun s => Q.map s (γ (q.val.down 1))) := by
    filter_upwards [hline] with s hs
    change H (τ s) = _
    rw [hparam, show (τ s).val.down = q.val.down + s • timeDirection from hs.1]
    simp [hq, timeDirection]
  have hvels : ∀ᶠ s in 𝓝 (0 : ℝ),
      HEq (V.val (τ s)) (P202.CurveData.velocity T (fun r => Q.map r (γ (q.val.down 1))) s) := by
    filter_upwards [hline, eventually_eventually_nhds.mpr hcurve] with s hs hcs
    exact velocity_heq_of_germ
      (GaussLemma.velocity_smooth_postcomposition H hH (mem_univ s) hs.2) hcs
  have h0 : HEq (V.val (τ 0)) (variationVelocity Q (γ (q.val.down 1))) := hvels.self_of_nhds
  rw [hτ0] at h0
  refine ⟨h0, ?_⟩
  have hv : HasVelocityWithinAt (planeManifold U hU p) τ univ 0 (X.val (τ 0)) :=
    hline.self_of_nhds.2
  have hder := GaussLemma.pullback_section_curve_derivative (tangentBundle T) K H hH P D hD
    V τ univ 0 (mem_univ _) uniqueDiffWithinAt_univ _ hv
  rw [ConnectionForms.pointDerivative_global] at hder
  have htr := covariantDerivative_transfer K hder hcurve hvels
  change HEq ((D.cov X V).val (τ 0)) _ at htr
  rw [hτ0] at htr
  exact htr

private theorem plane_space_velocity
    (Q : SmoothVariation S T) (γ : ℝ → M) {p₀ : M} (hγ : γ 0 = p₀)
    (v : TangentSpace S p₀)
    (hv : HasVelocityWithinAt S γ univ 0 (cast (congrArg (TangentSpace S) hγ.symm) v))
    (U : Set (Euclidean 2)) (hU : IsOpen U) (p : planeSet.{u} U)
    (H : planeSet.{u} U → N) (hH : IsSmoothMap (planeManifold U hU p) T H)
    (hparam : ∀ z, H z = Q.map (z.val.down 0) (γ (z.val.down 1)))
    (P : PullbackBundle (tangentBundle T) (planeManifold U hU p) H) :
    letI := P.space.topology
    let Y := fullChartConstantField (planeChart U hU p) (planeChart_mem U hU p)
      (planeChart_source U hU p) spaceDirection
    let W := TorsionAndMetric.differentialAlong H hH P Y
    ∀ (s : ℝ) (hs : s ∈ Q.domain) (q : planeSet.{u} U),
      q.val.down 0 = s → q.val.down 1 = 0 →
      HEq (W.val q) ((Q.immersion s hs).differential p₀ v) := by
  letI := P.space.topology
  intro Y W s hs q hq0 hq1
  subst p₀
  let c := planeChart U hU p
  let σ := inverseChartLine c q spaceDirection
  have hσ0 : σ 0 = q := inverseChartLine_at_zero c q (by rw [planeChart_source]; trivial) _
  have hline := planeLine_germ U hU p q spaceDirection
  have hcurve : H ∘ σ =ᶠ[𝓝 (0 : ℝ)] (Q.map s ∘ γ) := by
    filter_upwards [hline] with r hr
    change H (σ r) = _
    rw [hparam, show (σ r).val.down = q.val.down + r • spaceDirection from hr.1]
    simp [hq0, hq1, spaceDirection]
  have hvel₁ := GaussLemma.velocity_smooth_postcomposition H hH (mem_univ (0 : ℝ)) hline.self_of_nhds.2
  have hvel₂ := GaussLemma.velocity_smooth_postcomposition (Q.map s) (Q.immersion s hs).smooth
    (mem_univ (0 : ℝ)) hv
  have heq (t : M) :
      SmoothManifolds.differential S T (Q.map s) (Q.immersion s hs).smooth t =
        (Q.immersion s hs).differential t :=
    (SmoothManifolds.differential_exists S T (Q.map s) (Q.immersion s hs).smooth t).unique
      (SmoothManifolds.differential_spec S T (Q.map s) (Q.immersion s hs).smooth t)
      ((Q.immersion s hs).isDifferential t)
  rw [heq] at hvel₂
  change HasVelocityWithinAt T (Q.map s ∘ γ) univ 0 ((Q.immersion s hs).differential (γ 0) v) at hvel₂
  have hV := (velocity_heq_of_germ hvel₁ hcurve).trans
    (heq_of_eq (PiecewiseCurves.velocity_eq (CurveCovariantDerivative.ordinary_velocity_iff.mp hvel₂)))
  change HEq (W.val (σ 0)) _ at hV
  rw [hσ0] at hV
  exact hV

end PlaneVariation

section Diagonal
open SmoothManifolds (intrinsicBoundary)
open P202.CurvatureData P202.LeviCivitaData
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData
  Specs.Geo0702.Variation.AreaJet

variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
  {g : RiemannianMetric S} {h : RiemannianMetric T}

private theorem derivative_zero_of_germ
    (Q : SmoothVariation S T) (G : Geometry (initialImmersion Q) g h) :
    letI := (ambientBundle (initialImmersion Q)).space.topology
    ∀ (Y : (q : M) → TangentSpace T (Q.map 0 q)) (p : M),
      (∀ᶠ q in 𝓝 p, Y q = 0) → ∀ v : TangentSpace S p,
      pointDerivative G.ambientConnection Y p v = 0 := by
  let P := ambientBundle (initialImmersion Q)
  letI := P.space.topology
  intro Y p hY v
  let Z : Section P.space.bundle := 0
  have hzero (q : M) : Z.val q = 0 := ConnectionForms.section_zero_apply q
  have hZY : ∀ᶠ q in 𝓝 p, Z.val q = Y q :=
    hY.mono (fun q hq => (hzero q).trans hq.symm)
  have hcongr : pointDerivative G.ambientConnection Z.val p =
      pointDerivative G.ambientConnection Y p :=
    ConnectionForms.pointDerivative_congr P.space.bundle G.ambientConnection
      Z.val Y p ⟨Z, Eventually.of_forall (fun _ => rfl)⟩ hZY
  obtain ⟨W, hW⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  rw [← hcongr, ← hW, ConnectionForms.pointDerivative_global]
  change ((G.ambientConnection.cov W) 0).val p = 0
  rw [map_zero, ConnectionForms.section_zero_apply]

private theorem stationary_slice_second
    (Q : SmoothVariation S T) (G : Geometry (initialImmersion Q) g h)
    (V : SupportedVariation S T (Q.map 0)) (hV : V.variation = Q)
    (ν : UnitNormal G) (f : NormalTest S) (hvel : HasNormalVelocity V ν f)
    (L : Set M) (hL : IsClosed L) (hfixed : ∀ s ∈ Q.domain, ∀ q ∉ L, Q.map s q = Q.map 0 q)
    (p : M) (hp : p ∉ L) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)) (j : Fin n) :
    letI := (ambientBundle (initialImmersion Q)).space.topology
    let D := pointDerivative G.ambientConnection (fun q => f.val.val q • ambientNormal ν q) p
    HasDerivAt (deriv (gramEntry V h p e j j))
      (2 * (pairing h (Q.map 0 p) (D (e j)) (D (e j)) +
        (f.val.val p)^2 * curvatureForm h (ambientCurvature G) (Q.map 0 p)
          (ambientNormal ν p) ((initialImmersion Q).differential p (e j)) (ambientNormal ν p)
          ((initialImmersion Q).differential p (e j)) +
        pairing h (Q.map 0 p) (pointDerivative G.ambientConnection (acceleration G V) p (e j))
          ((initialImmersion Q).differential p (e j)))) 0 := by
  letI := (ambientBundle (initialImmersion Q)).space.topology
  intro D
  cases V with
  | mk Q' hi hs =>
    dsimp only at hV
    subst Q'
    let V : SupportedVariation S T (Q.map 0) := ⟨Q, rfl, hs⟩
    have hnear : ∀ᶠ q in 𝓝 p, q ∉ L := hL.isOpen_compl.mem_nhds hp
    have hstat (q : M) (hq : q ∉ L) :
        (fun s => Q.map s q) =ᶠ[𝓝 (0 : ℝ)] (fun _ => Q.map 0 q) := by
      filter_upwards [Q.open_domain.mem_nhds Q.zero_mem] with s hs
      exact hfixed s hs q hq
    have hzero (q : M) (hq : q ∉ L) : f.val.val q • ambientNormal ν q = 0 :=
      (hvel q).symm.trans (velocity_zero_of_stationary (hstat q hq))
    have hf0 : f.val.val p = 0 := by
      letI := (normalSpace (initialImmersion Q) G.ambientMetric G.splitting).topology
      have hν : pairing h (Q.map 0 p) (ambientNormal ν p) (ambientNormal ν p) = 1 :=
        (G.normalForm p (ν.section_.val p) (ν.section_.val p)).symm.trans (ν.unit p)
      have he := congrArg (fun x => pairing h (Q.map 0 p) x (ambientNormal ν p)) (hzero p hp)
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, hν, mul_one, map_zero,
        LinearMap.zero_apply] using he
    have hd : D (e j) = 0 :=
      derivative_zero_of_germ Q G _ p (hnear.mono hzero) _
    have ha : pointDerivative G.ambientConnection (acceleration G V) p (e j) = 0 := by
      apply derivative_zero_of_germ Q G _ p _ _
      filter_upwards [hnear] with q hq
      exact acceleration_zero_of_stationary G.ambientLeviCivita (hstat q hq)
    have hg : gramEntry V h p e j j =ᶠ[𝓝 (0 : ℝ)] fun _ => gramEntry V h p e j j 0 := by
      filter_upwards [Q.open_domain.mem_nhds Q.zero_mem] with s hs
      simp only [gramEntry]
      rw [Geo0702.Variation.AreaData.sliceMetrics_induced V h s hs,
        Geo0702.Variation.AreaData.sliceMetrics_induced V h 0 Q.zero_mem]
      exact VolumeFirstVariation.pullback_pairing_congr (initialImmersion Q).smooth h _ _
        ((Q.immersion s hs).isDifferential p) ((initialImmersion Q).isDifferential p)
        (hnear.mono (fun q hq => hfixed s hs q hq)) _ _
    have hd0 : HasDerivAt (deriv (gramEntry V h p e j j)) 0 0 := by
      have hconst : deriv (fun _ : ℝ => gramEntry V h p e j j 0) = fun _ => 0 := by
        funext s; exact deriv_const _ _
      have hg' := hg.deriv
      rw [hconst] at hg'
      exact (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hg'
    have hVe : (⟨Q, hi, hs⟩ : SupportedVariation S T (Q.map 0)) = V := rfl
    rw [hVe]
    simpa only [hd, hf0, ha, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, map_zero,
      LinearMap.zero_apply, add_zero, mul_zero] using hd0

end Diagonal

section PlaneDiagonal
open P202.CurvatureData P202.LeviCivitaData
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData
  Specs.Geo0702.Variation.AreaJet

variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
  {g : RiemannianMetric S} {h : RiemannianMetric T}

private theorem metric_pairing_congr_base {x y : N} (hxy : x = y)
    {v w : TangentSpace T x} {v' w' : TangentSpace T y}
    (hv : HEq v v') (hw : HEq w w') :
    pairing h x v w = pairing h y v' w' := by
  subst y
  rw [eq_of_heq hv, eq_of_heq hw]

private theorem curvature_pairing_congr_base {x y : N} (hxy : x = y)
    (R : CurvatureTensor T) {v w : TangentSpace T x} {v' w' : TangentSpace T y}
    (hv : HEq v v') (hw : HEq w w') :
    pairing h x (R.val x v w v) w = pairing h y (R.val y v' w' v') w' := by
  subst y
  rw [eq_of_heq hv, eq_of_heq hw]

private theorem gramDiagonal_from_plane
    (Q : SmoothVariation S T) (G : Geometry (initialImmersion Q) g h)
    (V : SupportedVariation S T (Q.map 0)) (hV : V.variation = Q)
    (ν : UnitNormal G) (f : NormalTest S) (hvel : HasNormalVelocity V ν f)
    (p₀ : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p₀)) (j : Fin n)
    (γ : ℝ → M) (hγ : γ 0 = p₀)
    (hv : HasVelocityWithinAt S γ univ 0 (cast (congrArg (TangentSpace S) hγ.symm) (e j)))
    (U : Set (Euclidean 2)) (hU : IsOpen U) (o : planeSet.{u} U)
    (ho : o.val.down = 0)
    (H : planeSet.{u} U → N) (hH : IsSmoothMap (planeManifold U hU o) T H)
    (hparam : ∀ z, H z = Q.map (z.val.down 0) (γ (z.val.down 1))) :
    letI := (ambientBundle (initialImmersion Q)).space.topology
    let D := pointDerivative G.ambientConnection (fun q => f.val.val q • ambientNormal ν q) p₀
    HasDerivAt (deriv (gramEntry V h p₀ e j j))
      (2 * (pairing h (Q.map 0 p₀) (D (e j)) (D (e j)) +
        (f.val.val p₀)^2 * curvatureForm h (ambientCurvature G) (Q.map 0 p₀)
          (ambientNormal ν p₀) ((initialImmersion Q).differential p₀ (e j)) (ambientNormal ν p₀)
          ((initialImmersion Q).differential p₀ (e j)) +
        pairing h (Q.map 0 p₀) (pointDerivative G.ambientConnection (acceleration G V) p₀ (e j))
          ((initialImmersion Q).differential p₀ (e j)))) 0 := by
  let P₀ := ambientBundle (initialImmersion Q)
  letI := P₀.space.topology
  intro D₀
  subst p₀
  cases V with
  | mk Q' hi hf =>
    dsimp only at hV
    subst Q'
    let V : SupportedVariation S T (Q.map 0) := ⟨Q, rfl, hf⟩
    let p := γ 0
    let v := e j
    let A := planeManifold U hU o
    let c := planeChart U hU o
    have hc := planeChart_mem U hU o
    have hfull := planeChart_source U hU o
    let X := fullChartConstantField c hc hfull timeDirection
    let Y := fullChartConstantField c hc hfull spaceDirection
    let P := P202.PullbackData.bundle (tangentBundle T) A H hH
    letI := P.space.topology
    let K := G.ambientLeviCivita
    let D := PullbackConnections.pullback (tangentBundle T) H hH P K
    have hD := PullbackConnections.pullback_isPullback (tangentBundle T) H hH P K
    let B := TorsionAndMetric.differentialAlong H hH P X
    let E := TorsionAndMetric.differentialAlong H hH P Y
    let τ := inverseChartLine c o timeDirection
    let σ := inverseChartLine c o spaceDirection
    have hτ0 : τ 0 = o := inverseChartLine_at_zero c o (by rw [hfull]; trivial) _
    have hσ0 : σ 0 = o := inverseChartLine_at_zero c o (by rw [hfull]; trivial) _
    have htime : ∀ᶠ s in 𝓝 (0 : ℝ), (τ s).val.down 0 = s ∧ (τ s).val.down 1 = 0 := by
      filter_upwards [planeLine_germ U hU o o timeDirection] with s hs
      have hp' : (τ s).val.down = o.val.down + s • timeDirection := hs.1
      simp [hp', ho, timeDirection]
    have hspace : ∀ᶠ r in 𝓝 (0 : ℝ), (σ r).val.down 0 = 0 ∧ (σ r).val.down 1 = r := by
      filter_upwards [planeLine_germ U hU o o spaceDirection] with r hr
      have hp' : (σ r).val.down = o.val.down + r • spaceDirection := hr.1
      simp [hp', ho, spaceDirection]
    have hbase : H o = Q.map 0 p := by simp [hparam, ho, p]
    have hline : H ∘ σ =ᶠ[𝓝 (0 : ℝ)] (Q.map 0 ∘ γ) := by
      filter_upwards [hspace] with r hr
      change H (σ r) = _
      rw [hparam, hr.1, hr.2]
      rfl
    have hB (z : planeSet.{u} U) (hz : z.val.down 0 = 0) :
        HEq (B.val z) (variationVelocity Q (γ (z.val.down 1))) ∧
        HEq ((D.cov X B).val z)
          (covariantDerivative K (fun s => Q.map s (γ (z.val.down 1)))
            (fun s => P202.CurveData.velocity T (fun t => Q.map t (γ (z.val.down 1))) s) 0) :=
      plane_time_jet Q γ U hU o H hH hparam P K D hD z hz
    have hE (s : ℝ) (hs : s ∈ Q.domain) (z : planeSet.{u} U)
        (hz0 : z.val.down 0 = s) (hz1 : z.val.down 1 = 0) :
        HEq (E.val z) ((Q.immersion s hs).differential p v) :=
      plane_space_velocity Q γ rfl v hv U hU o H hH hparam P s hs z hz0 hz1
    have hBn : HEq (B.val o) (f.val.val p • ambientNormal ν p) := by
      have h0 : o.val.down 0 = 0 := by simp [ho]
      have h1 : o.val.down 1 = 0 := by simp [ho]
      have hb := (hB o h0).1
      rw [h1] at hb
      exact hb.trans (heq_of_eq (hvel p))
    have hEn : HEq (E.val o) ((initialImmersion Q).differential p v) :=
      hE 0 Q.zero_mem o (by simp [ho]) (by simp [ho])
    have hcov (Z : Section P.space.bundle) (W : Section P₀.space.bundle)
        (hZ : ∀ᶠ r in 𝓝 (0 : ℝ), HEq (Z.val (σ r)) (W.val (γ r))) :
        HEq ((D.cov Y Z).val o) (pointDerivative G.ambientConnection W.val p v) := by
      have hσ : HasVelocityWithinAt A σ univ 0 (Y.val (σ 0)) :=
        (planeLine_germ U hU o o spaceDirection).self_of_nhds.2
      have h1 := GaussLemma.pullback_section_curve_derivative (tangentBundle T) K H hH P
        D hD Z σ univ 0 (mem_univ _) uniqueDiffWithinAt_univ _ hσ
      rw [ConnectionForms.pointDerivative_global] at h1
      have h2 := GaussLemma.pullback_section_curve_derivative (tangentBundle T) K (Q.map 0)
        (initialImmersion Q).smooth P₀ G.ambientConnection G.isPullback W γ univ 0
        (mem_univ _) uniqueDiffWithinAt_univ v hv
      have htr := covariantDerivative_transfer K h1 hline hZ
      rw [covariantDerivative, CurveCovariantDerivative.covariantDerivativeWithin_eq K
        (mem_univ 0) uniqueDiffWithinAt_univ h2] at htr
      exact hσ0 ▸ htr
    let W : Section P₀.space.bundle := ⟨variationVelocity Q,
      VolumeFirstVariation.variationVelocity_smooth Q P₀⟩
    have hDV : HEq ((D.cov Y B).val o) (D₀ v) := by
      have hgerm : ∀ᶠ r in 𝓝 (0 : ℝ), HEq (B.val (σ r)) (W.val (γ r)) := by
        filter_upwards [hspace] with r hr
        have hb := (hB (σ r) hr.1).1
        rw [hr.2] at hb
        exact hb
      have hW : W.val = fun q => f.val.val q • ambientNormal ν q := funext (fun q => hvel q)
      have hv' := hcov B W hgerm
      rw [hW] at hv'
      exact hv'
    let Z : Section P₀.space.bundle := ⟨acceleration G V, acceleration_smooth G V⟩
    have hDA : HEq ((D.cov Y (D.cov X B)).val o)
        (pointDerivative G.ambientConnection (acceleration G V) p v) := by
      apply hcov (D.cov X B) Z
      filter_upwards [hspace] with r hr
      have hb := (hB (σ r) hr.1).2
      rw [hr.2] at hb
      exact hb
    have hXY : bracket X Y = 0 := TorsionAndMetric.bracket_fullChartConstantField c hc hfull _ _
    have htors := G.isAmbientLeviCivita.1
    have hmet := G.isAmbientLeviCivita.2
    have hC := commuting_second_covariant_derivative H hH P K htors (ambientCurvature G)
      (Geo0702.Variation.AreaData.ambientCurvature_represents G) D hD X Y hXY o
    have ht := pullback_squaredNorm_second H hH h P K hmet D hD X E τ 0
      ((planeLine_germ U hU o o timeDirection).mono (fun _ hs => hs.2))
    rw [hτ0, hC] at ht
    have hcomm : (D.cov X E).val o = (D.cov Y B).val o := by
      have htorsion := TorsionAndMetric.differential_naturality_fiber H hH P K D hD X Y B E
        (fun _ => rfl) (fun _ => rfl) o
      rw [hXY, ConnectionForms.section_zero_apply, map_zero] at htorsion
      have h0 (w : TangentSpace T (H o)) : w - 0 = w := sub_zero w
      have hz : TorsionAndMetric.torsionFiber K (H o) (B.val o) (E.val o) = 0 :=
        congrArg (fun w : Field T => w.val (H o))
          (htors (TorsionAndMetric.liftField _ _) (TorsionAndMetric.liftField _ _))
      rw [h0, hz] at htorsion
      exact sub_eq_zero.mp htorsion
    rw [hcomm, map_add, LinearMap.add_apply,
      metric_pairing_congr_base hbase hDV hDV,
      metric_pairing_congr_base hbase hDA hEn,
      curvature_pairing_congr_base hbase (ambientCurvature G) hBn hEn] at ht
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at ht
    have hgerm :
        (fun s => gramEntry V h p e j j s / 2) =ᶠ[𝓝 (0 : ℝ)]
          (fun s => pairing h (H (τ s)) (E.val (τ s)) (E.val (τ s)) / 2) := by
      filter_upwards [htime, Q.open_domain.mem_nhds Q.zero_mem] with s hs hsd
      change pairing (sliceMetric V h s) p v v / 2 = _
      rw [Geo0702.Variation.AreaData.sliceMetrics_induced V h s hsd]
      have heq := hE s hsd (τ s) hs.1 hs.2
      have hbase' : H (τ s) = Q.map s p := by rw [hparam, hs.1, hs.2]
      rw [metric_pairing_congr_base hbase' heq heq]
    have hm := (ht.congr_of_eventuallyEq hgerm.deriv).const_mul 2
    have hmul : (fun s => 2 * deriv (fun r => gramEntry V h p e j j r / 2) s) =
        deriv (gramEntry V h p e j j) := by
      funext s
      rw [deriv_div_const]
      ring
    rw [hmul] at hm
    change HasDerivAt (deriv (gramEntry V h p e j j))
      (2 * (pairing h (Q.map 0 p) (D₀ v) (D₀ v) +
        (f.val.val p)^2 * pairing h (Q.map 0 p)
          ((ambientCurvature G).val (Q.map 0 p) (ambientNormal ν p)
            ((initialImmersion Q).differential p v) (ambientNormal ν p))
          ((initialImmersion Q).differential p v) +
        pairing h (Q.map 0 p) (pointDerivative G.ambientConnection (acceleration G V) p v)
          ((initialImmersion Q).differential p v))) 0
    convert hm using 1
    ring

end PlaneDiagonal

section Realization
open SmoothManifolds (intrinsicBoundary)
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData
  Specs.Geo0702.Variation.AreaJet
open P202.RicciData (IsOrthonormalBasis)

variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
  {g : RiemannianMetric S} {h : RiemannianMetric T}

private theorem exists_plane_for_slice_direction
    (Q : SmoothVariation S T) (p : M) (hp : p ∉ intrinsicBoundary S)
    (v : TangentSpace S p) :
    ∃ (γ : ℝ → M) (hγ : γ 0 = p),
      HasVelocityWithinAt S γ univ 0 (cast (congrArg (TangentSpace S) hγ.symm) v) ∧
      ∃ (U : Set (Euclidean 2)) (hU : IsOpen U) (o : planeSet.{u} U),
        o.val.down = 0 ∧
        ∃ H : planeSet.{u} U → N,
          IsSmoothMap (planeManifold U hU o) T H ∧
            ∀ z, H z = Q.map (z.val.down 0) (γ (z.val.down 1)) := by
  obtain ⟨c, hc, d, hd, hpc, hpd, R, x, hR, h0, hx, heq⟩ :=
    Q.joint_smooth 0 Q.zero_mem p
  have hpi : (c p).val ∈ interior (modelSet n a) := by
    by_contra hn
    exact hp ((SmoothManifolds.intrinsicBoundary_iff_chart S c hc p hpc).mpr
      ((SmoothManifolds.mem_modelFace_iff_not_mem_interior (c p)).mpr hn))
  let w := (tangentStructure S).fiberCoordinates.equiv c hc p hpc v
  let γ := inverseChartLine c p w
  have hγ0 : γ 0 = p := inverseChartLine_at_zero c p hpc w
  obtain ⟨J, hJ, hJ0, hline⟩ := line_in_chart c p hpc hpi w
  obtain ⟨hγc, hγv⟩ := inverseChartLine_velocity c hc p w J hJ hline 0 hJ0
  have hv' : HasVelocityWithinAt S γ univ 0
      (cast (congrArg (TangentSpace S) hγ0.symm) v) := by
    let C := (tangentStructure S).fiberCoordinates.equiv c hc (γ 0) hγc
    have heq' : C (cast (congrArg (TangentSpace S) hγ0.symm) v) = w :=
      PiecewiseCurves.fiberCoordinates_cast c hc p (γ 0) hpc hγc hγ0.symm v
    have heq'' := congrArg C.symm heq'
    rw [LinearEquiv.symm_apply_apply] at heq''
    exact heq''.symm ▸ hγv
  let l : Euclidean 2 → ℝ × Euclidean n := fun z => (z 0, (c p).val + z 1 • w)
  have hl : ContDiff ℝ (⊤ : ℕ∞) l :=
    ((ContinuousLinearMap.proj (0 : Fin 2) : Euclidean 2 →L[ℝ] ℝ).contDiff).prodMk
      (contDiff_const.add
        (((ContinuousLinearMap.proj (1 : Fin 2) : Euclidean 2 →L[ℝ] ℝ).contDiff).smul contDiff_const))
  let U : Set (Euclidean 2) :=
    ((fun z : Euclidean 2 => z 0) ⁻¹' Q.domain ∩ (fun z : Euclidean 2 => z 1) ⁻¹' J) ∩ l ⁻¹' R
  have hU : IsOpen U :=
    ((Q.open_domain.preimage (continuous_apply 0)).inter (hJ.preimage (continuous_apply 1))).inter
      (hR.preimage hl.continuous)
  have hU0 : (0 : Euclidean 2) ∈ U := ⟨⟨Q.zero_mem, hJ0⟩, by simpa [l] using h0⟩
  let o : planeSet.{u} U := ⟨⟨0⟩, hU0⟩
  let H : planeSet.{u} U → N := fun z => Q.map (z.val.down 0) (γ (z.val.down 1))
  have hcoord (z : planeSet.{u} U) : H z ∈ d.source ∧ (d (H z)).val = x (l z.val.down) := by
    obtain ⟨hm, ht⟩ := hline _ z.property.1.2
    have hγ : γ (z.val.down 1) = c.symm ⟨_, hm⟩ := dite_eq_left hm
    obtain ⟨hz, hz'⟩ := heq _ z.property.1.1 ⟨_, hm⟩ z.property.2 ht
    change Q.map (z.val.down 0) (γ (z.val.down 1)) ∈ d.source ∧
      (d (Q.map (z.val.down 0) (γ (z.val.down 1)))).val = x (l z.val.down)
    rw [hγ]
    exact ⟨hz, hz'.symm⟩
  have hx' : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => x (l z)) U :=
    hx.comp hl.contDiffOn (fun z hz => hz.2)
  exact ⟨γ, hγ0, hv', U, hU, o, rfl, H,
    plane_smooth_of_coordinates U hU o d hd H _ hx' hcoord, fun _ => rfl⟩

theorem gram_second_trace : GramSecondTrace.{u} := by
  intro n a b M N _ _ S T F i g h G V ν f hvel p e he
  obtain ⟨Q, hQ, hfixed⟩ := V
  subst F
  have hi : i = initialImmersion Q := (immersion_unique (initialImmersion Q)).symm
  subst i
  let V : SupportedVariation S T (Q.map 0) := ⟨Q, rfl, hfixed⟩
  apply gram_second_trace_of_diagonal V ν f p e he
  intro j
  by_cases hp : p ∈ intrinsicBoundary S
  · obtain ⟨K, hK, hKi, hKfixed⟩ := hfixed
    letI := S.topologicalManifold.hausdorff
    exact stationary_slice_second Q G V rfl ν f hvel K hK.isClosed hKfixed p
      (fun hpK => hKi hpK hp) e j
  · obtain ⟨γ, hγ, hv, U, hU, o, ho, H, hH, hparam⟩ :=
      exists_plane_for_slice_direction Q p hp (e j)
    exact gramDiagonal_from_plane Q G V rfl ν f hvel p e j γ hγ hv U hU o ho H hH hparam

end Realization
end SecondTrace

end Geo0702.Variation.AreaJet
