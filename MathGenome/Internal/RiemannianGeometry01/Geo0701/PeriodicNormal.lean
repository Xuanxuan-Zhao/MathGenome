import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PeriodicNormal
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ParallelLoopSign
import MathGenome.Internal.RiemannianGeometry01.Geo0701.OrthogonalFixed
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MyersDiameterCompact
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.PeriodicNormal

open Set Filter SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.ParallelData
open P202.CriticalityData P202.CurveConnectionData P202.CurveData
open P202.Geometry
open scoped RealInnerProductSpace Topology

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem fixed_normal (g : RiemannianMetric S) (p : M)
    (P : TangentSpace S p ≃ₗ[ℝ] TangentSpace S p) (T : TangentSpace S p)
    (hT : tangentNorm g p T = 1) (hPT : P T = T)
    (hP : ∀ v w, pairing g p (P v) (P w) = pairing g p v w)
    (hd : @LinearMap.det (TangentSpace S p) _ ℝ _ _ P.toLinearMap = (-1 : ℝ) ^ n) :
    ∃ v : TangentSpace S p, tangentNorm g p v = 1 ∧ pairing g p v T = 0 ∧ P v = v := by
  classical
  let : InnerProductSpace.Core ℝ (TangentSpace S p) := {
    inner := fun v w => pairing g p v w
    conj_inner_symm := by intro v w; exact g.symmetric p w v
    re_inner_nonneg := by
      intro v
      by_cases hv : v = 0
      · subst v; simp [pairing]
      · exact (g.positive p v hv).le
    add_left := by intro v w z; exact (pairing g p).map_add₂ v w z
    smul_left := by intro v w r; simp [pairing]
    definite := by
      intro v hv
      by_contra h
      exact (ne_of_gt (g.positive p v h)) hv }
  let : NormedAddCommGroup (TangentSpace S p) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (TangentSpace S p) :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (TangentSpace S p))
  obtain ⟨i, hi⟩ := (tangentRealization S).space.bundle.covers p
  let E := (tangentRealization S).space.bundle.fiberCoordinates i p hi
  let : FiniteDimensional ℝ (TangentSpace S p) :=
    FiniteDimensional.of_injective E.toLinearMap E.injective
  have hdim : Module.finrank ℝ (TangentSpace S p) = n := by
    rw [E.finrank_eq]
    simp
  have hnorm (v : TangentSpace S p) : ‖v‖ = tangentNorm g p v := rfl
  let Q : TangentSpace S p ≃ₗᵢ[ℝ] TangentSpace S p :=
    ⟨P, fun v => by rw [hnorm, hnorm]; exact congrArg Real.sqrt (hP v v)⟩
  have hTne : T ≠ 0 := by
    intro h
    simp [← hnorm, h] at hT
  let K : Submodule ℝ (TangentSpace S p) := ℝ ∙ T
  -- Change the sign on the tangent line, so a fixed vector must be normal.
  let R := Kᗮ.reflection
  have hRdet : R.toLinearMap.det = -1 := by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hTne,
      pow_one]
  have hRT : R T = -T :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg T
  let A := Q.trans R
  have hAdet : A.toLinearMap.det = -((-1 : ℝ) ^ Module.finrank ℝ (TangentSpace S p)) := by
    change (R.toLinearMap.comp P.toLinearMap).det = _
    rw [LinearMap.det_comp, hRdet, hd, hdim, neg_one_mul]
  obtain ⟨v, hv, hAv⟩ := Geo0701.exists_unit_fixed_of_det A hAdet
  have hAT : A T = -T := by
    change R (P T) = -T
    rw [hPT, hRT]
  have ho := A.inner_map_map v T
  rw [hAv, hAT, inner_neg_right] at ho
  have hperp : ⟪v, T⟫ = 0 := by linarith
  have hRv : R v = v := Submodule.reflection_mem_subspace_eq_self (K := Kᗮ)
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hperp)
  exact ⟨v, (hnorm v).symm.trans hv, hperp, R.injective (hAv.trans hRv.symm)⟩

private def wholeTime : D13Unified.OpenTimeInterval :=
  ⟨⟨univ, ⟨0, mem_univ _⟩, ordConnected_univ⟩, isOpen_univ⟩

private noncomputable abbrev onePiece {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : SmoothCurveOn S γ (Icc a b)) : PiecewiseC1Curve S a b where
  ordered := hab.le
  toFun := γ
  continuousOn := hγ.1
  pieces := 1
  node := fun i => if i = 0 then a else b
  monotone_node := by
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := by apply Fin.ext; simpa [hj] using hij
      simp [hi, hj]
    · by_cases hi : i = 0 <;> simp [hi, hj, hab.le]
  first_node := by simp
  last_node := by simp
  regular := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    intro t ht
    obtain ⟨e, he, hp, x, hx, hxe, hxeq⟩ := hγ.2 t (by simpa using ht)
    exact ⟨e, he, hp, x, hx.of_le (by simp), hxe, by simpa using hxeq⟩

private theorem parallel_onePiece_iff {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : SmoothCurveOn S γ (Icc a b)) (C : Connection (tangentBundle S))
    (V : (t : ℝ) → TangentSpace S (γ t)) :
    ParallelField C (onePiece hab hγ) V ↔
      ∀ t ∈ Icc a b, HasCovariantDerivativeWithinAt C γ V (Icc a b) t 0 := by
  constructor
  · intro h
    simpa [onePiece] using h.2.2 0 (by simpa [onePiece] using hab)
  · intro h
    have hs := MyersRegularity.parallel_field_smooth C hab hγ h
    have hc := GeodesicCriticalityCorners.smooth_field_c1 hs
    refine ⟨fun t ht => ((tangentRealization S).smooth_from_original _).1.comp_continuousWithinAt (hs.1 t ht), ?_, ?_⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [onePiece] using hc
    · intro i _
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [onePiece] using h


private theorem exists_global_parallel (C : Connection (tangentBundle S)) {γ : ℝ → M}
    (hγ : ∀ a b : ℝ, SmoothCurveOn S γ (Icc a b)) (v : TangentSpace S (γ 0)) :
    ∃ V : (t : ℝ) → TangentSpace S (γ t),
      V 0 = v ∧ SmoothFieldAlongOn S γ V univ ∧
      (∀ t, HasCovariantDerivativeAt C γ V t 0) ∧
      ∀ W : (t : ℝ) → TangentSpace S (γ t),
        W 0 = v → (∀ t, HasCovariantDerivativeAt C γ W t 0) → W = V := by
  let c (r : ℝ) (hr : 0 < r) : PiecewiseC1Curve S (-r) r :=
    onePiece (by linarith) (hγ (-r) r)
  let s (r : ℝ) (hr : 0 < r) : Icc (-r) r := ⟨0, by constructor <;> linarith⟩
  let F (r : ℝ) (hr : 0 < r) : (t : ℝ) → TangentSpace S (γ t) :=
    selectedField C (c r hr) (s r hr) v
  have hF (r : ℝ) (hr : 0 < r) := Geo0701.C0104.selectedField_parallel C (c r hr) (s r hr) v
  have hD (r : ℝ) (hr : 0 < r) :
      ∀ t ∈ Icc (-r) r, HasCovariantDerivativeWithinAt C γ (F r hr) (Icc (-r) r) t 0 :=
    (parallel_onePiece_iff (by linarith) (hγ (-r) r) C (F r hr)).mp (hF r hr).1
  have hEq (r : ℝ) (hr : 0 < r) (R : ℝ) (hR : 0 < R) (hle : r ≤ R)
      {t : ℝ} (ht : t ∈ Icc (-r) r) : F r hr t = F R hR t := by
    have hw : ParallelField C (c r hr) (F R hR) := by
      apply (parallel_onePiece_iff (by linarith) (hγ (-r) r) C (F R hR)).mpr
      have hsub : Icc (-r) r ⊆ Icc (-R) R := Icc_subset_Icc (neg_le_neg hle) hle
      exact fun x hx => SecondVariation.hasCovariantDerivativeWithinAt_mono C
        (hD R hR x (hsub hx)) hsub
    exact ParallelTransport.parallel_ext_of_parallel_ivp Geo0701.C0104.parallel_exists_unique
      C (c r hr) (hF r hr).1 hw (s r hr) ((hF r hr).2.trans (hF R hR).2.symm) t ht
  -- A compact interval around zero with the evaluation time in its interior.
  let rad (t : ℝ) := |t| + 1
  have hrad (t : ℝ) : 0 < rad t := by dsimp [rad]; linarith [abs_nonneg t]
  have hmem (t : ℝ) : t ∈ Ioo (-(rad t)) (rad t) := by
    constructor <;> dsimp [rad] <;> linarith [neg_abs_le t, le_abs_self t]
  let V (t : ℝ) := F (rad t) (hrad t) t
  have hVeq (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (-r) r) :
      V t = F r hr t :=
    (hEq (rad t) (hrad t) (max (rad t) r) (lt_of_lt_of_le hr (le_max_right _ _))
      (le_max_left _ _) ⟨(hmem t).1.le, (hmem t).2.le⟩).trans
      (hEq r hr _ (lt_of_lt_of_le hr (le_max_right _ _)) (le_max_right _ _) ht).symm
  have hv₀ : V 0 = v := (hF (rad 0) (hrad 0)).2
  have hlocal (t : ℝ) : Icc (-(rad t)) (rad t) ∈ 𝓝 t :=
    Icc_mem_nhds (hmem t).1 (hmem t).2
  refine ⟨V, hv₀, ?_, ?_, ?_⟩
  · have hs (t : ℝ) := MyersRegularity.parallel_field_smooth C
        (show -(rad t) < rad t by linarith [hrad t]) (hγ (-(rad t)) (rad t))
        (hD (rad t) (hrad t))
    have hloc (t : ℝ) : ∀ᶠ x in 𝓝 t, V x = F (rad t) (hrad t) x :=
      Filter.Eventually.mono (hlocal t) (fun _ hx => hVeq (rad t) (hrad t) hx)
    constructor
    · intro t ht
      have hc := ((hs t).1 t ⟨(hmem t).1.le, (hmem t).2.le⟩).continuousAt (hlocal t)
      exact (hc.congr_of_eventuallyEq ((hloc t).mono fun _ he => by rw [he])).continuousWithinAt
    · intro t ht
      obtain ⟨e, he, hp, x, hx, hval, hcoords⟩ :=
        (hs t).2 t ⟨(hmem t).1.le, (hmem t).2.le⟩
      rw [nhdsWithin_eq_nhds.mpr (hlocal t)] at hcoords
      refine ⟨e, he, hp, x, hx, ?_, ?_⟩
      · rw [hVeq (rad t) (hrad t) ⟨(hmem t).1.le, (hmem t).2.le⟩]
        exact hval
      · rw [nhdsWithin_univ]
        refine Filter.EventuallyEq.trans ?_ hcoords
        filter_upwards [hloc t] with r hr
        simp only [hr]
  · intro t
    have ht : t ∈ Icc (-(rad t)) (rad t) := ⟨(hmem t).1.le, (hmem t).2.le⟩
    exact SecondVariation.hasCovariantDerivativeWithinAt_of_mem_nhds C
      (SecondVariation.hasCovariantDerivativeWithinAt_congr_field C ht
        (hD (rad t) (hrad t) t ht) (fun _ hx => hVeq (rad t) (hrad t) hx)) (hlocal t)
  · intro W hW hWD
    funext t
    have hw : ParallelField C (c (rad t) (hrad t)) W :=
      (parallel_onePiece_iff (by linarith [hrad t]) (hγ _ _) C W).mpr
        (fun x _ => SecondVariation.hasCovariantDerivativeWithinAt_mono C (hWD x) (subset_univ _))
    exact ParallelTransport.parallel_ext_of_parallel_ivp Geo0701.C0104.parallel_exists_unique
      C (c (rad t) (hrad t)) hw (hF (rad t) (hrad t)).1 (s (rad t) (hrad t))
      (hW.trans (hF (rad t) (hrad t)).2.symm)
      t ⟨(hmem t).1.le, (hmem t).2.le⟩


private theorem rebase_parallel (C : Connection (tangentBundle S)) {γ η : ℝ → M}
    (h : γ = η) (V : (t : ℝ) → TangentSpace S (γ t))
    (hV : ∀ t, HasCovariantDerivativeAt C γ V t 0) :
    ∃ W : (t : ℝ) → TangentSpace S (η t),
      (∀ t, (⟨η t, W t⟩ : Phase S) = ⟨γ t, V t⟩) ∧
      ∀ t, HasCovariantDerivativeAt C η W t 0 := by
  subst η
  exact ⟨V, fun _ => rfl, hV⟩

private theorem phase_identify {p q : M} (h : p = q) (v : TangentSpace S p) :
    (⟨q, Geo0701.ParallelLoopSign.Specs.identifyTangent h v⟩ : Phase S) = ⟨p, v⟩ := by
  subst q
  rfl

theorem exists_periodic_normal : Specs.existsPeriodicNormalType.{u} := by
  classical
  intro n M _ S g C hCg L q hq hParity
  let γ : ℝ → M := fun t => (q t).1
  let T : (t : ℝ) → TangentSpace S (γ t) := fun t => (q t).2
  have hL : 0 < L := hq.1.1
  have hgeo : IsGeodesicOn S C univ q := hq.1.2.1
  have hqper : Function.Periodic q L := hq.1.2.2.1
  have hγ : ∀ a b : ℝ, SmoothCurveOn S γ (Icc a b) := fun a b =>
    GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C wholeTime q hgeo
      (subset_univ _)
  have hTD (t : ℝ) : HasCovariantDerivativeAt C γ T t 0 := (hgeo t (mem_univ t)).2
  let c := onePiece hL (hγ 0 L)
  have hqL : q L = q 0 := by simpa only [zero_add] using hqper 0
  have hc : c 0 = c L := congrArg Sigma.fst hqL.symm
  let s : Icc (0 : ℝ) L := ⟨0, le_rfl, hL.le⟩
  let e : Icc (0 : ℝ) L := ⟨L, hL.le, le_rfl⟩
  obtain ⟨P, hP, hpair, hRev, hPres⟩ :=
    Geo0701.ParallelLoopSign.transport_sign g C hCg hL c hc
  have hTP : ParallelField C c T :=
    (parallel_onePiece_iff hL (hγ 0 L) C T).mpr fun t _ =>
      SecondVariation.hasCovariantDerivativeWithinAt_mono C (hTD t) (subset_univ _)
  have htransport (U : (t : ℝ) → TangentSpace S (γ t)) (hU : ParallelField C c U) :
      transport C c s e (U 0) = U L :=
    ParallelTransport.parallel_ext_of_parallel_ivp Geo0701.C0104.parallel_exists_unique
      C c (Geo0701.C0104.selectedField_parallel C c s (U 0)).1 hU s
      (Geo0701.C0104.selectedField_parallel C c s (U 0)).2 L e.property
  have hPT : P (T 0) = T 0 := by
    have heq := (phase_identify hc.symm (T L)).trans hqL
    have hv := eq_of_heq (Sigma.mk.inj heq).2
    exact (hP (T 0)).trans ((congrArg _ (htransport T hTP)).trans hv)
  have hd : @LinearMap.det (TangentSpace S (γ 0)) _ ℝ _ _ P.toLinearMap = (-1 : ℝ) ^ n := by
    rcases hParity with ⟨hn, ho⟩ | ⟨hn, ho⟩
    · rw [hn.neg_one_pow]
      exact hPres.mpr ho
    · rw [hn.neg_one_pow]
      exact hRev.mpr ho
  obtain ⟨v, hv, hvT, hPv⟩ := fixed_normal g (γ 0) P (T 0) (hq.2 0) hPT hpair hd
  obtain ⟨V, hV0, hVs, hVD, hU⟩ := exists_global_parallel C hγ v
  have hVP : ParallelField C c V :=
    (parallel_onePiece_iff hL (hγ 0 L) C V).mpr fun t _ =>
      SecondVariation.hasCovariantDerivativeWithinAt_mono C (hVD t) (subset_univ _)
  have hVL : (⟨γ L, V L⟩ : Phase S) = ⟨γ 0, V 0⟩ := by
    have heq := phase_identify hc.symm (V L)
    have h := (hP (V 0)).trans (congrArg _ (htransport V hVP))
    have hp : P (V 0) = V 0 := by rw [hV0, hPv]
    rw [← h, hp] at heq
    exact heq.symm
  have hshift : (fun t => γ (t + L)) = γ := funext fun t => congrArg Sigma.fst (hqper t)
  have hshiftD (t : ℝ) :
      HasCovariantDerivativeAt C (fun x => γ (x + L)) (fun x => V (x + L)) t 0 := by
    simpa only [Function.comp_def, smul_zero] using
      CurveCovariantDerivative.ordinary_reparam C (φ := fun x => x + L) (s := t)
        (hVD (t + L)) ((hasDerivAt_id t).add_const L)
  obtain ⟨W, hWphase, hWD⟩ := rebase_parallel C hshift _ hshiftD
  have hW0 : W 0 = v := by
    have hz : (fun x => (⟨γ x, V x⟩ : Phase S)) (0 + L) = ⟨γ 0, V 0⟩ := by
      rw [zero_add]
      exact hVL
    have h := (hWphase 0).trans hz
    exact (eq_of_heq (Sigma.mk.inj h).2).trans hV0
  have hper : Function.Periodic (fun t => (⟨γ t, V t⟩ : Phase S)) L := by
    have he := hU W hW0 hWD
    subst W
    exact fun t => (hWphase t).symm
  refine ⟨V, hVs, hper, ?_⟩
  intro t
  let r := |t| + 1
  have hr : 0 < r := by dsimp [r]; linarith [abs_nonneg t]
  have hI : -r < r := by linarith
  let d := onePiece hI (hγ (-r) r)
  let i : Icc (-r) r := ⟨0, by constructor <;> linarith⟩
  let j : Icc (-r) r := ⟨t, by constructor <;> dsimp [r] <;> linarith [neg_abs_le t, le_abs_self t]⟩
  have hpar (U : (x : ℝ) → TangentSpace S (γ x))
      (hD : ∀ x, HasCovariantDerivativeAt C γ U x 0) : ParallelField C d U :=
    (parallel_onePiece_iff hI (hγ (-r) r) C U).mpr fun x _ =>
      SecondVariation.hasCovariantDerivativeWithinAt_mono C (hD x) (subset_univ _)
  refine ⟨hVD t, ?_, ?_⟩
  · have h := ParallelTransport.parallel_pairing_constant C g hCg d (hpar V hVD) (hpar V hVD) i j
    change pairing g (γ t) (V t) (V t) = pairing g (γ 0) (V 0) (V 0) at h
    change Real.sqrt (pairing g (γ t) (V t) (V t)) = 1
    rw [h, hV0]
    exact hv
  · have h := ParallelTransport.parallel_pairing_constant C g hCg d (hpar V hVD) (hpar T hTD) i j
    change pairing g (γ t) (V t) (T t) = pairing g (γ 0) (V 0) (T 0) at h
    rw [h, hV0, hvT]

end Geo0701.PeriodicNormal
