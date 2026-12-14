import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.EndpointDerivative
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

set_option autoImplicit false

namespace Geo0701.EndpointDerivative

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.MaximalFlowData SmoothManifolds.ProductData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.ExponentialData
  P202.ConvexNormalData P202.ExponentialJacobiData
open Set Filter
open scoped Topology

universe u

theorem smooth_on : Specs.Geo0701.EndpointDerivative.smoothOn.{u} := by
  intro n M _ S C F hF w hw
  have hπ := SmoothManifolds.TangentBundle.projection_smooth S (tangentStructure S) w
  have hExp := C0106.smooth S C F hF w hw
  refine ⟨hπ.1.prodMk hExp.1, ?_⟩
  intro b hb c hc hwb hwc
  obtain ⟨e, he, d, hd, rfl⟩ := hc
  rw [SmoothManifolds.productChart_source] at hwc
  obtain ⟨U, hU, hwU, P, hP, hπEq⟩ := hπ.2 b hb e he hwb hwc.1
  obtain ⟨V, hV, hwV, R, hR, hExpEq⟩ := hExp.2 b hb d hd hwb hwc.2
  let A := (tangentStructure S).productCoordinates.linearEquiv
  refine ⟨U ∩ V, hU.inter hV, ⟨hwU, hwV⟩, fun z => A (P z, R z), ?_, ?_⟩
  · exact A.contDiff.contDiffOn.comp
      ((hP.mono inter_subset_left).prodMk (hR.mono inter_subset_right)) (fun _ _ => mem_univ _)
  · filter_upwards [hπEq, hExpEq] with x hxπ hxExp
    change A (P (b x).val, R (b x).val) =
      A ((e (projection S x)).val, (d (exponential F x)).val)
    rw [hxπ, hxExp]

private theorem block_bijective_iff {V : Type*} [AddCommGroup V] {H D : V → V} :
    Function.Bijective (fun x : V × V => (x.1, H x.1 + D x.2)) ↔
      Function.Bijective D := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro b b' hb
      have h := hinj (a₁ := (0, b)) (a₂ := (0, b')) (by
        change (0, H 0 + D b) = (0, H 0 + D b')
        rw [hb])
      exact congrArg Prod.snd h
    · intro y
      obtain ⟨⟨a, b⟩, hab⟩ := hsurj (0, H 0 + y)
      have ha : a = 0 := congrArg Prod.fst hab
      subst a
      exact ⟨b, add_left_cancel (congrArg Prod.snd hab)⟩
  · rintro ⟨hinj, hsurj⟩
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have ha : a = a' := congrArg Prod.fst h
      subst a'
      exact congrArg (Prod.mk a) (hinj (add_left_cancel (congrArg Prod.snd h)))
    · rintro ⟨a, y⟩
      obtain ⟨b, hb⟩ := hsurj (y - H a)
      exact ⟨(a, b), Prod.ext rfl (by
        change H a + D b = y
        rw [hb, add_comm, sub_add_cancel])⟩

theorem coordinate_derivative : Specs.Geo0701.EndpointDerivative.coordinateDerivative.{u} := by
  intro n M _ S C F hF p v hv e d he hd hp hq
  dsimp only
  let w : Phase S := ⟨p, v⟩
  let B := tangentStructure S
  let A := B.productCoordinates.linearEquiv
  let b := B.chart e he
  let E := B.fiberCoordinates.equiv e he p hp
  let Q := B.fiberCoordinates.equiv d hd (fiberExponential F p v) hq
  let z := ((e p).val, E v)
  have hw : w ∈ b.source := by
    simpa only [b, B.chart_source, mem_preimage, projection, w] using hp
  have hb := SmoothManifolds.TangentBundle.chart_mem S B e he
  have hbz : (b w).val = A z := B.chart_apply e he w hp
  obtain ⟨U, hU, hwU, R, hR, hEq⟩ :=
    (C0106.smooth S C F hF w hv).2 b hb d hd hw hq
  let f : Euclidean n × Euclidean n → Euclidean n := fun x => R (A x)
  let K : Euclidean n × Euclidean n → Euclidean n × Euclidean n := fun x => (x.1, f x)
  have hzU : A z ∈ U := hbz ▸ hwU
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f (A ⁻¹' U) :=
    hR.comp A.contDiff.contDiffOn (fun _ hx => hx)
  have hf' : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hf.contDiffAt ((hU.preimage A.continuous).mem_nhds hzU)).differentiableAt
      (by simp)).hasFDerivAt
  let J := fderiv ℝ f z
  let H := J.comp (ContinuousLinearMap.inl ℝ (Euclidean n) (Euclidean n))
  let D := J.comp (ContinuousLinearMap.inr ℝ (Euclidean n) (Euclidean n))
  have hD (y : Euclidean n) : D y = Q (fiberDifferential S F p v (E.symm y)) := by
    let I : Euclidean n → Euclidean n × Euclidean n := fun t => ((e p).val, t)
    have hI : HasFDerivAt I (ContinuousLinearMap.inr ℝ (Euclidean n) (Euclidean n)) (E v) := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (e p).val (E v)).prodMk (hasFDerivAt_id (E v))
    have hrestrict : HasFDerivAt (fun y => f (I y)) D (E v) :=
      hf'.comp (E v) hI
    have hcont : Tendsto (fun y : Euclidean n => (⟨p, E.symm y⟩ : Phase S))
        (𝓝 (E v)) (𝓝 w) := by
      simpa only [E, B, w, LinearEquiv.symm_apply_apply] using
        (P202.Geometry.ExponentialNormalCoordinates.fiberInclusion_continuousAt p e he hp
          (E v)).tendsto
    have hfiberEq : (fun y => f (I y)) =ᶠ[𝓝 (E v)]
        (fun y => (d (fiberExponential F p (E.symm y))).val) := by
      simpa only [Function.comp_def, f, I, A, b, E, B,
        P202.Geometry.ExponentialNormalCoordinates.fiberInclusion_chart p e he hp,
        fiberExponential] using hEq.comp_tendsto hcont
    have hcoord := C0106.differential_coordinates S C F hF p v hv e d he hd hp hq (E.symm y)
    change Q (fiberDifferential S F p v (E.symm y)) =
      fderiv ℝ (fun t => (d (fiberExponential F p (E.symm t))).val) (E v) (E (E.symm y)) at hcoord
    rw [LinearEquiv.apply_symm_apply, (hrestrict.congr_of_eventuallyEq hfiberEq.symm).fderiv] at hcoord
    exact hcoord.symm
  refine ⟨K, H, D, ⟨A ⁻¹' U, hU.preimage A.continuous, hzU, contDiffOn_fst.prodMk hf⟩, ?_,
    hD, ?_, ?_⟩
  · filter_upwards [hEq, b.open_source.mem_nhds hw] with x hx hxb
    have hxe : x.1 ∈ e.source := by
      simpa only [b, B.chart_source, mem_preimage, projection] using hxb
    have hxcoords : (b x).val = A ((e x.1).val, B.fiberCoordinates.equiv e he x.1 hxe x.2) :=
      B.chart_apply e he x hxe
    change A ((A.symm (b x).val).1, R (A (A.symm (b x).val))) =
      A ((e x.1).val, (d (exponential F x)).val)
    rw [A.apply_symm_apply, hx, hxcoords, A.symm_apply_apply]
  · have hsplit : (H.comp (ContinuousLinearMap.fst ℝ _ _) +
        D.comp (ContinuousLinearMap.snd ℝ _ _)) = J := by
      apply ContinuousLinearMap.ext
      intro x
      change J (x.1, 0) + J (0, x.2) = J x
      rw [← map_add]
      congr 1
      exact Prod.ext (add_zero _) (zero_add _)
    rw [hsplit]
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk hf'
  · change Function.Bijective (fun x : Euclidean n × Euclidean n =>
        (x.1, H x.1 + D x.2)) ↔ Function.Bijective (fiberDifferential S F p v)
    rw [block_bijective_iff]
    have hcomp : (D : Euclidean n → Euclidean n) =
        Q ∘ fiberDifferential S F p v ∘ E.symm := funext hD
    rw [hcomp]
    exact (Equiv.comp_bijective _ Q.toEquiv).trans (Equiv.bijective_comp E.symm.toEquiv _)

end Geo0701.EndpointDerivative
