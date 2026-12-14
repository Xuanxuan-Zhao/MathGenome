import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.AntipodalExample
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0205
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.TerminalConjugacyExample

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0701.AntipodalExample

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData SmoothManifolds.BundleOperationsData
  P202.SpaceFormData P202.MetricData P202.GeodesicData P202.ConnectionData
  P202.CurveConnectionData P202.CurvatureData P202.JacobiVariationData
  P202.ConstantCurvaturePolarData P202.JacobiData P202.ExponentialJacobiData
open P202.Geometry EuclideanSphericalModels Set
open scoped Topology

private def rotatedPhase {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (z : Phase B.manifold)
    (w : TangentSpace B.manifold z.1) (s : ℝ) : Phase B.manifold :=
  ⟨z.1, Real.cos s • z.2 + Real.sin s • w⟩

private theorem rotatedPhase_zero {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (z : Phase B.manifold)
    (w : TangentSpace B.manifold z.1) : rotatedPhase B z w 0 = z := by
  cases z
  simp [rotatedPhase]

private theorem rotatedPhase_regular {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (z : Phase B.manifold)
    (w : TangentSpace B.manifold z.1) :
    (∀ s, ContinuousAt (rotatedPhase B z w) s ∧
      ∃ e ∈ (phaseManifold B.manifold).smoothStructure.val,
        rotatedPhase B z w s ∈ e.source ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (e (rotatedPhase B z w r)).val) s) ∧
    HasCovariantDerivativeAt B.connection
      (fun s => (rotatedPhase B z w s).1) (fun s => (rotatedPhase B z w s).2) 0 w := by
  let S := B.manifold
  let v := rotatedPhase B z w
  obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 z.1
  let c : TangentIndex S := ⟨d, hd⟩
  let e := (tangentStructure S).chart d hd
  let K := (tangentStructure S).fiberCoordinates.equiv d hd z.1 hp
  let L := (tangentStructure S).productCoordinates.linearEquiv
  have hsrc (s : ℝ) : v s ∈ e.source := by
    rw [(tangentStructure S).chart_source]
    exact hp
  have hcoord (s : ℝ) :
      (e (v s)).val = L ((d z.1).val, Real.cos s • K z.2 + Real.sin s • K w) := by
    rw [(tangentStructure S).chart_apply d hd (v s) hp]
    change L ((d z.1).val, K (Real.cos s • z.2 + Real.sin s • w)) = _
    simp only [map_add, map_smul]
  have hsm (s : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (e (v r)).val) s := by
    simp_rw [hcoord]
    exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp s
      (contDiffAt_const.prodMk
        ((Real.contDiff_cos.contDiffAt.smul contDiffAt_const).add
          (Real.contDiff_sin.contDiffAt.smul contDiffAt_const)))
  have hc (s : ℝ) : ContinuousAt v s := by
    have hsub : ContinuousAt (fun r => e (v r)) s :=
      (hsm s).continuousAt.codRestrict (fun r => (e (v r)).property)
    have hinv : ContinuousAt (fun r => e.symm (e (v r))) s :=
      (e.symm.continuousAt (e.map_source (hsrc s))).comp (f := fun r => e (v r)) hsub
    simpa only [Function.comp_def, e.left_inv (hsrc _)] using hinv
  refine ⟨fun s => ⟨hc s, e, SmoothManifolds.TangentBundle.chart_mem S
    (tangentStructure S) d hd, hsrc s, hsm s⟩, ?_⟩
  refine (JacobiVariation.phase_jet_of_chart_derivative B.connection c v 0 hp
    (hc 0) 0 w ?_).2
  have hm :
      ∀ (p : (tangentBundle B.manifold).baseSet c),
        connectionMatrix B.connection
          (SmoothManifolds.ConstantRankBundles.trivializationFrame (tangentBundle B.manifold) c)
          p 0 = 0 := by
    intro p
    ext i j
    exact (connectionForm B.connection _ _ i j).map_zero
  simp only [map_zero, hm, Matrix.zero_mulVec, sub_zero]
  change HasDerivAt (fun s => (e (v s)).val) (L (0, K w)) 0
  simp_rw [hcoord]
  apply L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  have hcos := (Real.hasDerivAt_cos (0 : ℝ)).smul_const (K z.2)
  have hsin := (Real.hasDerivAt_sin (0 : ℝ)).smul_const (K w)
  simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add, Pi.add_apply, Pi.smul_apply]
    using! (hasDerivAt_const 0 (d z.1).val).prodMk (hcos.add hsin)

private theorem rotatedPhase_unit {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (z : Phase B.manifold)
    (w : TangentSpace B.manifold z.1) (hv : tangentNorm B.metric z.1 z.2 = 1)
    (hw : tangentNorm B.metric z.1 w = 1) (horth : pairing B.metric z.1 w z.2 = 0)
    (s : ℝ) :
    tangentNorm B.metric (rotatedPhase B z w s).1 (rotatedPhase B z w s).2 = 1 := by
  have hvv := (SmoothMetrics.tangentNorm_sq B.metric z.1 z.2).symm
  have hww := (SmoothMetrics.tangentNorm_sq B.metric z.1 w).symm
  rw [hv, one_pow] at hvv
  rw [hw, one_pow] at hww
  have horth' : pairing B.metric z.1 z.2 w = 0 :=
    (B.metric.symmetric z.1 z.2 w).trans horth
  rw [tangentNorm]
  change Real.sqrt (pairing B.metric z.1 (Real.cos s • z.2 + Real.sin s • w)
    (Real.cos s • z.2 + Real.sin s • w)) = 1
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hvv, hww, horth, horth',
    mul_zero, mul_one, zero_add, add_zero]
  rw [← pow_two, ← pow_two, add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]

private theorem unit_normal {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (hn : 2 ≤ n) (z : Phase B.manifold) :
    ∃ w : TangentSpace B.manifold z.1,
      tangentNorm B.metric z.1 w = 1 ∧ pairing B.metric z.1 w z.2 = 0 := by
  obtain ⟨w, hw, ho⟩ := TerminalConjugacyExample.exists_nonzero_normal
    B.manifold B.metric hn z.1 z.2
  let L := ambientLinear B z.1
  have hL : L w ≠ 0 := by
    intro hz
    exact hw (ambientLinear_injective B z.1 (hz.trans (map_zero L).symm))
  refine ⟨‖L w‖⁻¹ • w, ?_, ?_⟩
  · rw [spherical_model_norm]
    change ‖L (‖L w‖⁻¹ • w)‖ = 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hL)]
  · rw [LinearMap.BilinForm.smul_left, ho, mul_zero]

private theorem rotation_variation {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (hB : B.Conclusion) (q : ℝ → Phase B.manifold)
    (hq : IsGeodesicOn B.manifold B.connection univ q)
    (hv : tangentNorm B.metric (q 0).1 (q 0).2 = 1)
    (w : TangentSpace B.manifold (q 0).1)
    (hw : tangentNorm B.metric (q 0).1 w = 1)
    (horth : pairing B.metric (q 0).1 w (q 0).2 = 0) :
    ∃ V : GeodesicVariation B.connection q univ,
      (∀ s, V.phase (s, 0) = rotatedPhase B (q 0) w s) ∧
      HasInitialVelocityJet V 0 w ∧
      ∀ s t, (V.phase (s,t)).1.val = greatCircle a (q 0).1.val
        (Real.cos s • B.ambientVector (q 0).1 (q 0).2 +
         Real.sin s • B.ambientVector (q 0).1 w) t := by
  let I := D13Unified.OpenTimeInterval.whole
  let v := rotatedPhase B (q 0) w
  obtain ⟨hreg, hjet⟩ := rotatedPhase_regular B (q 0) w
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists B.manifold B.connection
  have hfull (s : ℝ) : univ ⊆ (F.interval (v s)).carrier := by
    obtain ⟨r, hr, _⟩ := hB.2.2.2.2.1 (v s).1 (v s).2
    exact ((hF (v s)).2.2.2 I r hr.1 hr.2.1 hr.2.2.1).1
  let Q : ℝ × ℝ → Phase B.manifold := fun z => F.curve (v z.1) z.2
  have hzero (s : ℝ) : Q (s, 0) = v s := (hF (v s)).2.1
  have hcenter (t : ℝ) : Q (0,t) = q t := by
    change F.curve (rotatedPhase B (q 0) w 0) t = q t
    rw [rotatedPhase_zero B (q 0) w]
    exact ((hF (q 0)).2.2.2 I q (mem_univ 0) rfl hq).2 (mem_univ t)
  let V : GeodesicVariation B.connection q univ :=
    { width := 1
      width_pos := zero_lt_one
      phase := Q
      central := hcenter
      smooth := by
        intro s _ t _
        obtain ⟨hc, e, he, hve, hvs⟩ := hreg s
        have ht : (t - 0, v s) ∈ flowDomain F := by
          simpa only [flowDomain, sub_zero, mem_ofPred_eq] using hfull s (mem_univ t)
        simpa only [sub_zero] using
          JacobiVariation.positionSmoothAt_flow_comp B.connection F hF v 0 s t hc e he hve hvs ht
      geodesic := fun s _ t ht => (hF (v s)).2.2.1 t (hfull s ht) }
  refine ⟨V, hzero, ?_, ?_⟩
  · have hrow : (fun s => V.phase (s,0)) = v := funext hzero
    have htransport (r : ℝ → Phase B.manifold) (h : r = v) :
        HasCovariantDerivativeAt B.connection (fun s => (r s).1) (fun s => (r s).2) 0
          (Eq.mp (congrArg (fun z : Phase B.manifold =>
            TangentSpace B.manifold z.1) (congrFun h 0)).symm w) := by
      subst r
      exact hjet
    exact htransport _ hrow
  · intro s t
    have hunit := rotatedPhase_unit B (q 0) w hv hw horth s
    obtain ⟨r, hr, hformula⟩ := hB.2.2.2.2.2 (v s).1 (v s).2 hunit
    change (F.curve (v s) t).1.val = _
    rw [((hF (v s)).2.2.2 I r hr.1 hr.2.1 hr.2.2.1).2 (mem_univ t), (hformula t).1]
    change greatCircle a (q 0).1.val
      (ambientLinear B (q 0).1 (Real.cos s • (q 0).2 + Real.sin s • w)) t = _
    simp only [map_add, map_smul]
    rfl


private theorem plane_rotation {m : ℕ} (u v : E m)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (s : ℝ) :
    ∃ T : E m ≃ₗᵢ[ℝ] E m,
      T u = Real.cos s • u + Real.sin s • v ∧
      T v = -Real.sin s • u + Real.cos s • v ∧
      ∀ x, inner ℝ u x = 0 → inner ℝ v x = 0 → T x = x := by
  let X := (innerSL ℝ u).toLinearMap
  let Y := (innerSL ℝ v).toLinearMap
  let C := (Real.cos s - 1) • X - Real.sin s • Y
  let D := Real.sin s • X + (Real.cos s - 1) • Y
  let L : E m →ₗ[ℝ] E m := LinearMap.id + C.smulRight u + D.smulRight v
  have hL (x : E m) :
      L x = x + ((Real.cos s - 1) * inner ℝ u x - Real.sin s * inner ℝ v x) • u +
        (Real.sin s * inner ℝ u x + (Real.cos s - 1) * inner ℝ v x) • v := rfl
  have hvu : inner ℝ v u = 0 := (real_inner_comm u v).trans huv
  have hnorm (x : E m) : ‖L x‖ = ‖x‖ := by
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hL]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hu, hv, huv, hvu]
      simp only [show inner ℝ x u = inner ℝ u x from real_inner_comm u x,
        show inner ℝ x v = inner ℝ v x from real_inner_comm v x]
      linear_combination (inner ℝ u x ^ 2 + inner ℝ v x ^ 2) * Real.sin_sq_add_cos_sq s
    nlinarith [norm_nonneg (L x), norm_nonneg x]
  let M : E m →ₗᵢ[ℝ] E m := ⟨L, hnorm⟩
  let T := LinearIsometryEquiv.ofSurjective M (LinearMap.surjective_of_injective (f := L) M.injective)
  refine ⟨T, ?_, ?_, ?_⟩
  · change L u = _
    rw [hL, hu, hvu]
    simp only [mul_one, mul_zero, sub_zero, add_zero]
    calc
      _ = (1 + (Real.cos s - 1)) • u + Real.sin s • v := by rw [add_smul, one_smul]
      _ = _ := by rw [show 1 + (Real.cos s - 1) = Real.cos s by ring]
  · change L v = _
    rw [hL, huv, hv]
    simp only [mul_one, mul_zero, zero_sub, zero_add]
    calc
      _ = -Real.sin s • u + ((Real.cos s - 1) + 1) • v := by
        rw [add_smul, one_smul]
        abel
      _ = _ := by rw [show (Real.cos s - 1) + 1 = Real.cos s by ring]
  · intro x hxu hxv
    change L x = x
    simp [hL, hxu, hxv]

/-- A unit normal produces the rotating geodesic variation and its Jacobi field
along every specified great semicircle of the induced round sphere. -/
theorem antipodal : Specs.Geo0701.AntipodalExample.antipodalType := by
  intro n hn a ha A B hB p v hv q hq
  have hsemi := TerminalConjugacyExample.terminal_conjugacy n hn a ha A B hB p v hv q hq
  refine ⟨hsemi, ?_⟩
  let I := D13Unified.OpenTimeInterval.whole
  have hgeo := hq.2.2.1
  have hunit (t : ℝ) : tangentNorm B.metric (q t).1 (q t).2 = 1 := (hsemi.1 t).2
  obtain ⟨w, hw, how⟩ := unit_normal B hn (q 0)
  obtain ⟨V, hVzero, hVjet, hVformula⟩ := rotation_variation B hB q hgeo (hunit 0) w hw how
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ => (V.phase (s, t)).1.val)
      ((a * Real.sin (t / a)) • B.ambientVector (q 0).1 w) 0 := by
    simp_rw [hVformula, greatCircle]
    have hc := (Real.hasDerivAt_cos (0 : ℝ)).smul_const (B.ambientVector (q 0).1 (q 0).2)
    have hs := (Real.hasDerivAt_sin (0 : ℝ)).smul_const (B.ambientVector (q 0).1 w)
    simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add, Pi.add_apply, Pi.smul_apply]
      using! (hasDerivAt_const 0 (Real.cos (t / a) • (q 0).1.val)).add
        ((hc.add hs).const_smul (a * Real.sin (t / a)))
  obtain ⟨R, hR, hcurv⟩ := hB.2.2.2.1
  have hpair (t : ℝ) (ht : t ∈ I.carrier) :
      pairing B.metric (q t).1 (q t).2 (q t).2 = 1 := by
    rw [← SmoothMetrics.tangentNorm_sq, hunit, one_pow]
  let P := parallel B.connection I q w
  let J := fun t => (a * Real.sin (t / a)) • P t
  obtain ⟨hP0, hP⟩ := ConstantCurvaturePolar.parallel_properties
    B.connection I q hgeo (mem_univ 0) w
  change P 0 = w at hP0
  have hPorth (t : ℝ) : pairing B.metric (q t).1 (P t) (q t).2 = 0 := by
    rw [ConstantCurvaturePolar.pairing_constant B.metric B.connection B.leviCivita I q
      P (fun s => (q s).2) hP (fun s hs => (hgeo s hs).2) (mem_univ 0) t (mem_univ t), hP0]
    exact how
  have hJ := ConstantCurvaturePolar.normal_jacobi B.manifold B.metric B.connection
    B.leviCivita R hR ((a ^ 2)⁻¹) hcurv I q hgeo (mem_univ 0) hpair w how
  simp only [TerminalConjugacyExample.spherical_scalar a ha] at hJ
  change IsJacobiField B.connection R univ q J ∧ J 0 = 0 ∧
    HasCovariantDerivativeAt B.connection (fun t => (q t).1) J 0 w ∧ _ at hJ
  obtain ⟨K, hK⟩ := JacobiVariation.variation_field_exists B.connection V
  have hK0 : K 0 = 0 := by
    have hd : HasDerivAt (fun s : ℝ => (V.phase (s, 0)).1.val)
        (B.ambientVector (V.phase (0, 0)).1 0) 0 := by
      simpa [show B.ambientVector (V.phase (0, 0)).1 0 = 0 from
        (ambientLinear B (V.phase (0, 0)).1).map_zero] using hderiv 0
    have hz := spherical_velocity_lift B hd
    have heq := CurveCovariantDerivative.velocity_unique (mem_univ (0 : ℝ))
      uniqueDiffWithinAt_univ (hK 0 (mem_univ 0)) hz
    have hcancel (x y : Phase B.manifold) (h : x = y)
        (u : TangentSpace B.manifold y.1)
        (hu : Eq.mp (congrArg (fun z : Phase B.manifold =>
          TangentSpace B.manifold z.1) h).symm u = 0) : u = 0 := by
      subst y
      exact hu
    exact hcancel _ _ (V.central 0) _ heq
  have hDK := JacobiVariation.variation_initial_derivative B.metric B.connection
    B.leviCivita isOpen_univ V K hK 0 (mem_univ 0) w hVjet
  have hKJ := Geo0701.C0205.variation_jacobi B.manifold B.metric B.connection B.leviCivita
    R hR univ isOpen_univ q V K hK
  obtain ⟨L, _, _, _, huniq⟩ := Geo0701.C0205.exists_unique B.manifold B.metric B.connection
    B.leviCivita R hR I q hgeo 0 (mem_univ 0) 0 w
  have heq : K = J := funext fun t =>
    (huniq K hKJ hK0 hDK t (mem_univ t)).trans
      (huniq J hJ.1 hJ.2.1 hJ.2.2.1 t (mem_univ t)).symm
  have hend : J (Real.pi * a) = 0 := by
    simp [J, mul_div_cancel_right₀ _ ha.ne']
  have hmid : J (Real.pi * a / 2) ≠ 0 := by
    have ht : (Real.pi * a / 2) / a = Real.pi / 2 := by field_simp
    have hPne : P (Real.pi * a / 2) ≠ 0 := by
      intro hz
      have hh := ConstantCurvaturePolar.pairing_constant B.metric B.connection B.leviCivita I q
        P P hP hP (mem_univ 0) (Real.pi * a / 2) (mem_univ _)
      rw [hz, hP0, ← SmoothMetrics.tangentNorm_sq B.metric (q 0).1 w, hw, one_pow] at hh
      simp [pairing] at hh
    simpa [J, ht] using smul_ne_zero ha.ne' hPne
  have hVJ : IsVariationField V J := heq ▸ hK
  have hambient (t : ℝ) : B.ambientVector (q t).1 (J t) =
      (a * Real.sin (t / a)) • B.ambientVector (q 0).1 w := by
    have hvel := GaussLemma.velocity_smooth_postcomposition Subtype.val B.inclusion.smooth
      (mem_univ (0 : ℝ)) (hVJ t (mem_univ t))
    rw [← GaussWeingarten.immersion_differential_eq B.inclusion] at hvel
    have hd := (A.velocity _ 0 _).mp hvel
    have heq := hd.unique (hderiv t)
    refine (?_ : _ = _).trans heq
    have hcast (x y : Phase B.manifold) (h : x = y)
        (j : TangentSpace B.manifold y.1) :
        B.ambientVector y.1 j = B.ambientVector x.1
          (Eq.mp (congrArg (fun z : Phase B.manifold =>
            TangentSpace B.manifold z.1) h).symm j) := by
      subst y
      rfl
    exact hcast _ _ (V.central t) (J t)
  have hconj : ConjugateAlong B.manifold B.connection R I q
      ⟨0, mem_univ _⟩ ⟨Real.pi * a, mem_univ _⟩ := by
    refine ⟨fun t => J t.val, ⟨⟨J, hJ.1, fun _ => rfl⟩, hJ.2.1, hend⟩, ?_⟩
    intro hz
    exact hmid (congrFun hz ⟨Real.pi * a / 2, mem_univ _⟩)
  refine ⟨R, hR, w, hw, how, hP0, fun t => hP t (mem_univ t), hPorth, hJ.1, hJ.2.1,
    hend, hmid, hJ.2.2.1, fun t => hJ.2.2.2.1 t (mem_univ t), hconj, V,
    hVJ, hVzero, hVformula, ?_, hderiv, hambient, ?_⟩
  · intro s
    refine ⟨?_, ?_⟩
    · rw [hVzero s]
      rfl
    · rw [hVformula, greatCircle, mul_div_cancel_right₀ _ ha.ne', Real.cos_pi, Real.sin_pi]
      simp
  · let U := B.ambientVector (q 0).1 (q 0).2
    let W := B.ambientVector (q 0).1 w
    have hUU : inner ℝ U U = 1 := by
      rw [← spherical_model_pairing, ← SmoothMetrics.tangentNorm_sq, hunit, one_pow]
    have hWW : inner ℝ W W = 1 := by
      rw [← spherical_model_pairing, ← SmoothMetrics.tangentNorm_sq, hw, one_pow]
    have hUW : inner ℝ U W = 0 := by
      rw [real_inner_comm, ← spherical_model_pairing]
      exact how
    choose rot hrot hrotW hfix using plane_rotation U W hUU hWW hUW
    refine ⟨rot, hrotW, ?_, hfix⟩
    have hpU : inner ℝ U (q 0).1.val = 0 :=
      (real_inner_comm _ _).trans (spherical_model_tangent B (q 0).1 (q 0).2)
    have hpW : inner ℝ W (q 0).1.val = 0 :=
      (real_inner_comm _ _).trans (spherical_model_tangent B (q 0).1 w)
    have hqformula (t : ℝ) : (q t).1.val = greatCircle a (q 0).1.val U t := by
      rw [← V.central t, hVformula]
      simp [U]
    intro s t
    rw [hqformula, hVformula]
    simp only [greatCircle, map_add, map_smul, hrot s, hfix s _ hpU hpW, U, W]

theorem round_sphere : Specs.Geo0701.AntipodalExample.roundSphereType := by
  intro n hn a ha
  obtain ⟨_, A, B, _, _, hB⟩ := EuclideanSphericalModels.models n hn a ha
  refine ⟨A, B, hB, ?_⟩
  intro p v hv
  obtain ⟨q, hq, _⟩ := hB.2.2.2.2.2 p v hv
  exact ⟨q, hq, antipodal n hn a ha A B hB p v hv q hq⟩

end Geo0701.AntipodalExample
