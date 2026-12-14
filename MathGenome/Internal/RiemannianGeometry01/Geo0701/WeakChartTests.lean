import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakChartTests
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakLaplacian
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.VectorFieldDerivations
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalShortCurves

open Set Filter TopologicalSpace
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.PartitionData
open SmoothManifolds.TangentData SmoothManifolds.BundleOperationsData
open Geo0701.WeakLaplacian
open P202.MetricData P202.CurveData
open scoped Topology ContDiff BigOperators NNReal

namespace Geo0701.WeakChartTests

noncomputable section

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private def zeroPull {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (f : Y → ℝ) : X → ℝ :=
  fun p => by classical exact if p ∈ e.source then f (e p) else 0

private theorem zeroPull_on {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (f : Y → ℝ) :
    EqOn (zeroPull e f) (f ∘ e) e.source := by
  classical
  intro p hp
  simp [zeroPull, hp]

private theorem zeroPull_off {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (f : Y → ℝ) :
    EqOn (zeroPull e f) 0 e.sourceᶜ := by
  classical
  intro p hp
  change p ∉ e.source at hp
  simp [zeroPull, hp]

private theorem zeroPull_support {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) {f : Y → ℝ}
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ e.target) :
    HasCompactSupport (zeroPull e f) ∧ tsupport (zeroPull e f) ⊆ e.symm '' tsupport f := by
  have hK : IsCompact (e.symm '' tsupport f) :=
    hc.image_of_continuousOn (e.symm.continuousOn.mono hs)
  have hsub : tsupport (zeroPull e f) ⊆ e.symm '' tsupport f := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_cases hpS : p ∈ e.source
    · refine ⟨e p, subset_tsupport _ ?_, e.left_inv hpS⟩
      rwa [Function.mem_support, zeroPull_on e f hpS] at hp
    · exact False.elim (hp (zeroPull_off e f hpS))
  exact ⟨hK.of_isClosed_subset isClosed_closure hsub, hsub⟩

theorem partition_tests : Geo0701.Specs.WeakChartTests.partition_tests.{u} := by
  intro n M _ S
  classical
  intro U φ hφ
  have hφ' : HasCompactSupport φ.val ∧ tsupport φ.val ⊆ (U : Set M) := hφ
  obtain ⟨w, ⟨hw, hpos, hfin, hsum⟩, hsub⟩ :=
    SmoothManifolds.exists_smooth_partition S (fun c : TangentIndex S => (chart c).source)
      (fun c => (chart c).open_source) (by
        intro p
        obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
        exact ⟨⟨e, he⟩, hp⟩)
  let I := {c : TangentIndex S | (sectionSupport (w c) ∩ tsupport φ.val).Nonempty}
  let : Fintype I := (hfin.finite_nonempty_inter_compact hφ'.1).fintype
  let k := Fintype.card I
  let e : Fin k ≃ I := (Fintype.equivFin I).symm
  let c : Fin k → TangentIndex S := fun j => (e j).val
  let ρ : Fin k → GlobalSmooth S := fun j =>
    ⟨w (c j), (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr (hw (c j))⟩
  let ψ : Fin k → GlobalSmooth S := fun j => ρ j * φ
  have hsum' (p : M) (hp : p ∈ tsupport φ.val) : ∑ j, (ρ j).val p = 1 := by
    have hzero (i : TangentIndex S) (hi : i ∉ I) : w i p = 0 := by
      by_contra hn
      exact hi ⟨p, subset_closure hn, hp⟩
    calc
      ∑ j, (ρ j).val p = ∑ i : I, w i.val p := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ᶠ i : I, w i.val p := (finsum_eq_sum_of_fintype _).symm
      _ = ∑ᶠ i, w i p := by
        rw [finsum_set_coe_eq_finsum_mem (f := fun i => w i p) I, finsum_mem_def]
        apply finsum_congr
        intro i
        by_cases hi : i ∈ I <;> simp [hi, hzero]
      _ = 1 := hsum p
  refine ⟨k, c, ρ, ψ, fun j => hsub (c j), fun j => hpos (c j), hsum', ?_, ?_⟩
  · intro j
    have hsmall : tsupport (ψ j).val ⊆ tsupport φ.val := tsupport_mul_subset_right
    have hchart : tsupport (ψ j).val ⊆ tsupport (ρ j).val := tsupport_mul_subset_left
    exact ⟨⟨hφ'.1.of_isClosed_subset isClosed_closure hsmall, hsmall.trans hφ'.2⟩,
      hchart.trans (hsub (c j)), fun _ => rfl⟩
  · intro p
    change φ.val p = ∑ j, (ρ j).val p * φ.val p
    rw [← Finset.sum_mul]
    by_cases hp : p ∈ tsupport φ.val
    · rw [hsum' p hp, one_mul]
    · have hz : φ.val p = 0 := notMem_tsupport_iff_eventuallyEq.mp hp |>.eq_of_nhds
      rw [hz, mul_zero]

private def lpCoordinates (n : ℕ) : Euclidean n ≃L[ℝ] P201Specs.Space n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

private theorem coordinateDerivative_of_coordinates (c : TangentIndex S)
    (φ : GlobalSmooth S) {ψ : P201Specs.Space n → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hφ : EqOn φ.val (ψ ∘ chart c) (chart c).source)
    (x : P201Specs.Space n) (hx : x ∈ (chart c).target) (i : Fin n) :
    P202.ScalarData.coordinateDerivative c i φ.val ((chart c).symm x) =
      fderiv ℝ ψ x (P102.U4.coordinateVector n i) := by
  let p := (chart c).symm x
  have hp : p ∈ c.val.source := (chart c).map_target hx
  have hs := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp φ.property p
  let F : Euclidean n → ℝ := ψ ∘ lpCoordinates n
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hψ.comp (lpCoordinates n).contDiff
  have heq : (fun q => F (c.val q).val) =ᶠ[𝓝 p] φ.val := by
    filter_upwards [c.val.open_source.mem_nhds hp] with q hq
    exact (hφ hq).symm
  have hg : P202.ConnectionData.scalarGerm S φ.val p = SmoothManifolds.globalToGerm S p φ := by
    simp only [P202.ConnectionData.scalarGerm, dite_eq_left hs]
    rfl
  unfold P202.ScalarData.coordinateDerivative P202.ConnectionData.scalarDerivative
  rw [hg]
  change (P202.LeviCivitaData.coordinateVector c i p).val (SmoothManifolds.globalToGerm S p φ) = _
  rw [SmoothManifolds.VectorFields.tangent_action_coordinates S (tangentStructure S).fiberCoordinates
    p c.val c.property hp _ _ F
    ⟨⟨univ, isOpen_univ, mem_univ _, hF.contDiffOn⟩, Germ.coe_eq.mpr heq⟩]
  have hv : (tangentStructure S).fiberCoordinates.equiv c.val c.property p hp
      (P202.LeviCivitaData.coordinateVector c i p) = Pi.single i 1 := by
    rw [← (tangentRealization S).coordinates c p hp]
    unfold P202.LeviCivitaData.coordinateVector
    let B := P202.ConnectionData.tangentBundle S
    have hpB : p ∈ (B.trivialization c).baseSet := by
      rw [B.trivialization_baseSet]
      change p ∈ (tangentRealization S).space.bundle.baseSet c
      rw [(tangentRealization S).baseSet]
      exact hp
    exact congrArg Prod.snd ((B.trivialization c).apply_mk_symm hpB (Pi.single i 1))
  have hx' : lpCoordinates n (c.val p).val = x := (chart c).right_inv hx
  rw [hv]
  have hd := ((hψ.differentiable (by simp)) (lpCoordinates n (c.val p).val)).hasFDerivAt
  rw [(hd.comp _ (lpCoordinates n).hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.comp_apply, hx']
  congr 1
  simp [P102.U4.coordinateVector, lpCoordinates]

theorem extend_chart_test : Geo0701.Specs.WeakChartTests.extend_chart_test.{u} := by
  intro n M _ S
  classical
  intro U c V hV ψ
  let e := chart c
  let f := zeroPull e (⇑ψ)
  have hV' : (V : Set (P201Specs.Space n)) ⊆ e.target ∩ e.symm ⁻¹' (U : Set M) := hV
  have hst := ψ.tsupport_subset.trans hV'
  let : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨hc, hs⟩ := zeroPull_support e ψ.hasCompactSupport (hst.trans inter_subset_left)
  have hs' : tsupport f ⊆ e.source ∩ (U : Set M) :=
    hs.trans (by rintro p ⟨x, hx, rfl⟩; exact ⟨e.map_target (hst hx).1, (hst hx).2⟩)
  have hf : ScalarSmooth S.smoothStructure.val f := by
    intro p
    by_cases hp : p ∈ e.source
    · apply SmoothManifolds.scalarContDiffAt_of_chart S.smoothStructure.property.1 c.property hp
      refine ⟨univ, isOpen_univ, mem_univ _, ⇑ψ ∘ lpCoordinates n, ψ.contDiff.comp (lpCoordinates n).contDiff
        |>.contDiffOn, ?_⟩
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      exact (zeroPull_on e (⇑ψ) hq).symm
    · apply (SmoothManifolds.ScalarContDiffAt.const _ _ 0 p).congr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show p ∉ tsupport f from fun h => hp (hs' h).1)] with q hq
      exact (notMem_tsupport_iff_eventuallyEq.mp hq).eq_of_nhds.symm
  let φ : GlobalSmooth S := ⟨f, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr hf⟩
  refine ⟨φ, ⟨hc, hs'.trans inter_subset_right⟩, hs'.trans inter_subset_left,
    zeroPull_on e _, zeroPull_off e _, ?_, ?_⟩
  · intro h p
    by_cases hp : p ∈ e.source
    · rw [show φ.val p = ψ (e p) from zeroPull_on e _ hp]
      exact h _
    · rw [show φ.val p = 0 from zeroPull_off e _ hp]
  · exact coordinateDerivative_of_coordinates c φ ψ.contDiff (zeroPull_on e _)

theorem restrict_chart_test : Geo0701.Specs.WeakChartTests.restrict_chart_test.{u} := by
  intro n M _ S
  classical
  intro U c V hV φ hφ hS
  let e := chart c
  let f := zeroPull e.symm φ.val
  have hφ' : HasCompactSupport φ.val ∧ tsupport φ.val ⊆ (U : Set M) := hφ
  obtain ⟨hc, hs⟩ := zeroPull_support e.symm hφ'.1 (hS.trans inter_subset_left)
  have hs' : tsupport f ⊆ (V : Set (P201Specs.Space n)) ∩ e.target :=
    hs.trans (by rintro x ⟨p, hp, rfl⟩; exact ⟨(hS hp).2, e.map_source (hS hp).1⟩)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ e.target
    · let p := e.symm x
      have hp : p ∈ c.val.source := e.map_target hx
      obtain ⟨W, hW, hpW, F, hF, hφF⟩ :=
        ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
          ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp φ.property p)).2
          c.val c.property hp
      have hxW : (lpCoordinates n).symm x ∈ W := by
        have heq : lpCoordinates n (c.val p).val = x := e.right_inv hx
        rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
        exact hpW
      have hFD : ContDiffAt ℝ (⊤ : ℕ∞) (F ∘ (lpCoordinates n).symm) x :=
        (hF.contDiffAt (hW.mem_nhds hxW)).comp x (lpCoordinates n).symm.contDiff.contDiffAt
      apply hFD.congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hx, (e.continuousAt_symm hx).eventually hφF] with y hy hFy
      change zeroPull e.symm φ.val y = _
      rw [zeroPull_on e.symm φ.val hy]
      have heq : lpCoordinates n (c.val (e.symm y)).val = y := e.right_inv hy
      change φ.val (e.symm y) = F ((lpCoordinates n).symm y)
      rw [← hFy]
      exact congrArg F ((lpCoordinates n).symm_apply_eq.mpr heq.symm).symm
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs' h).2)
  let ψ : P201Specs.Test ℝ V := ⟨f, hf, hc, hs'.trans inter_subset_left⟩
  refine ⟨ψ, zeroPull_on e.symm _, zeroPull_off e.symm _, ?_, ?_⟩
  · intro h x
    by_cases hx : x ∈ (V : Set (P201Specs.Space n))
    · have hx' := hV hx
      rw [show ψ x = φ.val (e.symm x) from zeroPull_on e.symm _ hx'.1]
      exact h _ hx'.2
    · have hz : ψ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport f from fun h => hx (hs' h).1)).eq_of_nhds
      rw [hz]
  · apply coordinateDerivative_of_coordinates c φ hf
    intro p hp
    have he : e p ∈ e.target := e.map_source hp
    exact ((zeroPull_on e.symm φ.val he).trans (congrArg φ.val (e.left_inv hp))).symm

open P202.Geometry.LocalShortCurves P202.Geometry
open SmoothManifolds.TangentBundleData P202.CompleteExponentialData

private theorem coordinateNorm_smul_nonneg (g : RiemannianMetric S) (c : TangentIndex S)
    {p : M} (hp : p ∈ c.val.source) (v : Euclidean n) {a : ℝ} (ha : 0 ≤ a) :
    coordinateNorm g c.val c.property p (a • v) =
      a * coordinateNorm g c.val c.property p v := by
  let E := (tangentStructure S).fiberCoordinates.equiv c.val c.property p hp
  obtain ⟨w, rfl⟩ := E.surjective v
  rw [← map_smul]
  rw [coordinateNorm_eq, coordinateNorm_eq, SmoothMetrics.tangentNorm_smul, abs_of_nonneg ha]

private theorem distance_upper_of_convex (g : RiemannianMetric S) (c : TangentIndex S)
    {B : Set (P201Specs.Space n)} (hB : Convex ℝ B) (hBt : B ⊆ (chart c).target)
    (C : ℝ≥0) (hC : ∀ z ∈ B, ∀ v : Euclidean n,
      coordinateNorm g c.val c.property ((chart c).symm z) v ≤ (C : ℝ) * ‖v‖)
    {x y : P201Specs.Space n} (hx : x ∈ B) (hy : y ∈ B) :
    lengthDistance g ((chart c).symm x) ((chart c).symm y) ≤ (C : ℝ) * dist x y := by
  let e := chart c
  let L : ℝ → P201Specs.Space n := AffineMap.lineMap x y
  let A := (lpCoordinates n).symm
  let L₀ : ℝ → Euclidean n := AffineMap.lineMap (A x) (A y)
  let f : ℝ → M := e.symm ∘ L
  have hL (t : ℝ) (ht : t ∈ Icc 0 1) : L t ∈ B := hB.lineMap_mem hx hy ht
  have hs (t : ℝ) (ht : t ∈ Icc 0 1) : f t ∈ c.val.source := e.map_target (hBt (hL t ht))
  have hcoord (t : ℝ) (ht : t ∈ Icc 0 1) : (c.val (f t)).val = L₀ t := by
    have h := e.right_inv (hBt (hL t ht))
    change lpCoordinates n (c.val (f t)).val = L t at h
    have hLA : A (L t) = L₀ t := by
      simp [L, L₀, AffineMap.lineMap_apply_module]
    exact ((lpCoordinates n).symm_apply_eq.mpr h.symm).symm.trans hLA
  have hdiff : ContDiff ℝ 1 L₀ := AffineMap.contDiff_lineMap _ _
  have hf : ContinuousOn f (Icc 0 1) :=
    e.symm.continuousOn.comp (AffineMap.contDiff_lineMap (n := 1) x y).continuous.continuousOn
      (fun t ht => hBt (hL t ht))
  have heq (t : ℝ) : (fun s => (c.val (f s)).val) =ᶠ[𝓝[Icc (0 : ℝ) 1] t] L₀ :=
    by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hcoord s hs
  have hreg : CoordinateC1On S f (Icc 0 1) := by
    intro t ht
    exact ⟨c.val, c.property, hs t ht, L₀, hdiff.contDiffAt, (hcoord t ht).symm, heq t⟩
  let γ : PiecewiseC1Curve S 0 1 := {
    ordered := by norm_num
    toFun := f
    continuousOn := hf
    pieces := 1
    node := ![0, 1]
    monotone_node := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num at *
    first_node := rfl
    last_node := rfl
    regular := by intro i; fin_cases i; exact hreg }
  have hγ0 : γ 0 = e.symm x := by
    change e.symm (AffineMap.lineMap x y (0 : ℝ)) = _
    rw [AffineMap.lineMap_apply_zero]
  have hγ1 : γ 1 = e.symm y := by
    change e.symm (AffineMap.lineMap x y (1 : ℝ)) = _
    rw [AffineMap.lineMap_apply_one]
  have hv : ‖A y - A x‖ ≤ dist x y := by
    rw [dist_comm x y, dist_eq_norm, ← map_sub]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (y - x))).mpr
    exact fun i => PiLp.norm_apply_le (y - x) i
  have hspeed (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      speed g γ t ≤ (C : ℝ) * dist x y := by
    have ht' := Ioo_subset_Icc_self ht
    have hJ := Icc_mem_nhds ht.1 ht.2
    have hvel := PiecewiseCurves.velocity_eq_coordinateExtension
      (hf.continuousAt hJ) hJ c.val c.property (hs t ht') hdiff.contDiffAt (heq t)
    rw [AffineMap.hasDerivAt_lineMap.deriv] at hvel
    have hv' : (tangentStructure S).fiberCoordinates.equiv c.val c.property (f t)
        (hs t ht') (velocity S f t) = A y - A x := by
      rw [hvel, LinearEquiv.apply_symm_apply]
    have hb := hC (L t) (hL t ht') (A y - A x)
    change coordinateNorm g c.val c.property (f t) (A y - A x) ≤ _ at hb
    have hnorm : coordinateNorm g c.val c.property (f t) (A y - A x) =
        tangentNorm g (f t) (velocity S f t) :=
      hv' ▸ coordinateNorm_eq g c.val c.property _ (hs t ht') _
    rw [hnorm] at hb
    have hCdist := mul_le_mul_of_nonneg_left hv C.coe_nonneg
    exact hb.trans hCdist
  have hlen : length g γ ≤ (C : ℝ) * dist x y := by
    have hIntegral := Geo0701.C0101.length_formula.1 g γ
    have H := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
      hIntegral intervalIntegrable_const hspeed
    simpa only [length, intervalIntegral.integral_const, sub_zero, one_smul] using H
  rw [← hγ0, ← hγ1]
  exact (CompleteExponentialMinimizers.lengthDistance_le_length g γ).trans hlen

theorem locallyLipschitz_in_chart :
    Geo0701.Specs.WeakChartTests.locallyLipschitz_in_chart.{u} := by
  intro n M _ S _ g U u c hu x hx
  let e := chart c
  have hx' : x ∈ e.target ∩ e.symm ⁻¹' (U : Set M) := hx
  let p := e.symm x
  have hp : p ∈ c.val.source := e.map_target hx'.1
  obtain ⟨V, hpV, hVU, C, hC⟩ := hu p hx'.2
  obtain ⟨W, hW, hpW, δ, hδ, hsmall⟩ := coordinateNorm_small g c.val c.property p hp 1 zero_lt_one
  let T := e.target ∩ e.symm ⁻¹' ((V : Set M) ∩ W)
  have hT : IsOpen T := e.isOpen_inter_preimage_symm (V.isOpen.inter hW)
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp hT x ⟨hx'.1, hpV, hpW⟩
  have hδ' : 0 < δ / 2 := half_pos hδ
  let D : ℝ≥0 := ⟨(δ / 2)⁻¹, (inv_pos.mpr hδ').le⟩
  have hbound (z : P201Specs.Space n) (hz : z ∈ Metric.ball x r) (v : Euclidean n) :
      coordinateNorm g c.val c.property (e.symm z) v ≤ (D : ℝ) * ‖v‖ := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    let a := (δ / 2) / ‖v‖
    have hn := norm_pos_iff.mpr hv
    have ha : 0 < a := div_pos hδ' hn
    have hav : ‖a • v‖ = δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, div_mul_cancel₀ _ hn.ne']
    have h := hsmall (e.symm z) (hrT hz).2.2 (a • v) (by rw [hav]; exact half_lt_self hδ)
    rw [coordinateNorm_smul_nonneg g c (e.map_target (hrT hz).1) v ha.le] at h
    have hh := (lt_div_iff₀ ha).mpr (by rwa [mul_comm])
    apply hh.le.trans_eq
    change 1 / ((δ / 2) / ‖v‖) = (δ / 2)⁻¹ * ‖v‖
    rw [one_div, inv_div, div_eq_mul_inv, mul_comm]
  refine ⟨r, hr, fun z hz => ⟨(hrT hz).1, hVU (hrT hz).2.1⟩, C * D, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  calc
    dist ((u ∘ e.symm) y) ((u ∘ e.symm) z)
        ≤ (C : ℝ) * lengthDistance g (e.symm y) (e.symm z) := by
      rw [Real.dist_eq]
      exact hC _ (hrT hy).2.1 _ (hrT hz).2.1
    _ ≤ (C : ℝ) * ((D : ℝ) * dist y z) := mul_le_mul_of_nonneg_left
          (distance_upper_of_convex g c (convex_ball x r) (fun _ ht => (hrT ht).1)
            D hbound hy hz) C.coe_nonneg
    _ = ((C * D : ℝ≥0) : ℝ) * dist y z := by rw [NNReal.coe_mul, mul_assoc]

end
end Geo0701.WeakChartTests
