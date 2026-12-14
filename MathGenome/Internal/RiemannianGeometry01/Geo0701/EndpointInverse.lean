import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.EndpointInverse
import MathGenome.Internal.RiemannianGeometry01.Geo0701.EndpointDerivative
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods

set_option autoImplicit false

namespace Geo0701.EndpointInverse

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.MaximalFlowData SmoothManifolds.ProductData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.ExponentialData P202.ConvexNormalData P202.ExponentialJacobiData
open P202.Geometry.ConvexNormalNeighborhoods
open Specs.Geo0701.EndpointInverse
open Set Filter
open scoped Topology

universe u

/-- Two representatives of the same coordinate germ have the same Euclidean
germ, since the chart contains an open neighborhood of its coordinate point. -/
private theorem chart_germ {X E V : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace V]
    (b : OpenPartialHomeomorph X E) {x : X} (hx : x ∈ b.source)
    (A : Homeomorph V E) {K K' : V → V}
    (h : (fun y => A (K (A.symm (b y)))) =ᶠ[𝓝 x]
      (fun y => A (K' (A.symm (b y))))) :
    K =ᶠ[𝓝 (A.symm (b x))] K' := by
  have htarget := b.map_source hx
  have hcont : ContinuousAt (fun t => b.symm (A t)) (A.symm (b x)) := by
    apply ContinuousAt.comp _ (A.continuous.continuousAt)
    rw [A.apply_symm_apply]
    exact b.symm.continuousAt htarget
  have htend : Tendsto (fun t => b.symm (A t)) (𝓝 (A.symm (b x))) (𝓝 x) := by
    simpa only [A.apply_symm_apply, b.left_inv hx] using hcont.tendsto
  have hmem : ∀ᶠ t in 𝓝 (A.symm (b x)), A t ∈ b.target :=
    A.continuous.continuousAt.preimage_mem_nhds
      (b.open_target.mem_nhds (by rwa [A.apply_symm_apply]))
  filter_upwards [h.comp_tendsto htend, hmem] with t ht ht'
  simpa only [b.right_inv ht', A.symm_apply_apply] using A.injective ht

theorem local_inverse : Specs.Geo0701.EndpointInverse.localInverse.{u} := by
  intro n M _ S g C F _ hF w hw hbij
  obtain ⟨p, v⟩ := w
  let w : Phase S := ⟨p, v⟩
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hq⟩ := S.smoothStructure.property.1.1 (fiberExponential F p v)
  let B := tangentStructure S
  let A := B.productCoordinates.linearEquiv
  let b := B.chart e he
  let c := productChart B.productCoordinates e d
  let E := B.fiberCoordinates.equiv e he p hp
  let z := ((e p).val, E v)
  let f := endpointMap S F
  have hb : b ∈ (phaseManifold S).smoothStructure.val :=
    SmoothManifolds.TangentBundle.chart_mem S B e he
  have hc : c ∈ endpointAtlas S := ⟨e, he, d, hd, rfl⟩
  have hwb : w ∈ b.source := by
    simpa only [b, B.chart_source, mem_preimage, projection, w] using hp
  have hfc : f w ∈ c.source := by
    rw [show c.source = e.source ×ˢ d.source from SmoothManifolds.productChart_source _ _ _]
    exact ⟨hp, hq⟩
  have hcoord : (b w).val = A z := B.chart_apply e he w hp
  obtain ⟨K, H, D, ⟨W, hW, hzW, hK⟩, hgerm, _, hKD, hblock⟩ :=
    EndpointDerivative.coordinate_derivative S C F hF p v hw e d he hd hp hq
  let L₀ := (LinearEquiv.ofBijective _ (hblock.mpr hbij)).toContinuousLinearEquiv
  have hK₀ : HasFDerivAt K L₀.toContinuousLinearMap z := hKD
  let G : Euclidean (n + n) → Euclidean (n + n) := fun t => A (K (A.symm t))
  let L := (A.symm.trans L₀).trans A
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G (A.symm ⁻¹' W) :=
    A.contDiff.contDiffOn.comp
      (hK.comp A.symm.contDiff.contDiffOn (fun _ ht => ht)) (fun _ _ => mem_univ _)
  have hL : HasFDerivAt G L.toContinuousLinearMap (b w).val := by
    rw [hcoord]
    have hK' : HasFDerivAt K L₀.toContinuousLinearMap (A.symm (A z)) := by
      simpa only [A.symm_apply_apply] using hK₀
    exact A.hasFDerivAt.comp (A z) (hK'.comp (A z) A.symm.hasFDerivAt)
  have htarget : IsContDiffAtlas (⊤ : ℕ∞) (endpointAtlas S) :=
    SmoothManifolds.productAtlas_isContDiffAtlas _ _ _ _
      S.smoothStructure.property.1 S.smoothStructure.property.1
  let J := W ∩ (fderiv ℝ K) ⁻¹'
    range ((↑) : ((Euclidean n × Euclidean n) ≃L[ℝ] (Euclidean n × Euclidean n)) →
      (Euclidean n × Euclidean n) →L[ℝ] (Euclidean n × Euclidean n))
  have hJ : IsOpen J :=
    (hK.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage
      hW ContinuousLinearEquiv.isOpen
  have hzJ : z ∈ J := ⟨hzW, L₀, hK₀.fderiv.symm⟩
  let β := SmoothManifolds.InteriorInverse.ambientChart b
  have hβ : β.source = b.source := by
    rw [SmoothManifolds.InteriorInverse.ambientChart_source]
    simp [modelSet]
  have hwβ : w ∈ β.source := hβ ▸ hwb
  have hcont := (EndpointDerivative.smooth_on S C F hF w hw).1
  obtain ⟨O, hOsub, hO, hwO⟩ := mem_nhds_iff.mp
    (inter_mem ((C0106.domain_open S C F hF).mem_nhds hw)
      (inter_mem (β.open_source.mem_nhds hwβ)
        (inter_mem (hcont.preimage_mem_nhds (c.open_source.mem_nhds hfc))
          (inter_mem ((A.symm.continuous.continuousAt.comp (β.continuousAt hwβ)).preimage_mem_nhds
            (hJ.mem_nhds (show A.symm (β w) ∈ J by
              rw [SmoothManifolds.InteriorInverse.ambientChart_apply, hcoord, A.symm_apply_apply]
              exact hzJ))) hgerm))))
  obtain ⟨h, hwh, hdom, heq, hs, hi⟩ := local_inverse_from_coordinates
    (phaseManifold S).smoothStructure.property.1 htarget
    f w O hO hwO b hb hwb c hc hfc hcont G (A.symm ⁻¹' W)
    (hW.preimage A.symm.continuous)
    (by rw [hcoord, mem_preimage, A.symm_apply_apply]; exact hzW) hG L hL hgerm
  refine ⟨h, hwh, (fun x hx => (hOsub (hdom hx)).1), heq, hs, hi, ?_, ?_⟩
  · intro x hx
    have hxO := hdom hx
    obtain ⟨hxExp, hxβ, hfxc, hxJ, _⟩ := hOsub hxO
    have hxb : x ∈ b.source := hβ ▸ hxβ
    have hxe : x.1 ∈ e.source := by
      simpa only [b, B.chart_source, mem_preimage, projection] using hxb
    have hxd : fiberExponential F x.1 x.2 ∈ d.source := by
      have hd' : f x ∈ c.source := hfxc
      rw [show c.source = e.source ×ˢ d.source from SmoothManifolds.productChart_source _ _ _] at hd'
      exact hd'.2
    obtain ⟨K', _, _, _, hgerm', _, hKD', hblock'⟩ :=
      EndpointDerivative.coordinate_derivative S C F hF x.1 x.2 hxExp e d he hd hxe hxd
    have hevent := (hO.mem_nhds hxO : O ∈ 𝓝 x)
    have hsame : (fun y : Phase S => A (K (A.symm (β y)))) =ᶠ[𝓝 x]
        (fun y => A (K' (A.symm (β y)))) := by
      filter_upwards [hevent, hgerm'] with y hy hy'
      exact (hOsub hy).2.2.2.2.trans hy'.symm
    have hKK' := chart_germ β hxβ A.toHomeomorph hsame
    have hbx := B.chart_apply e he x hxe
    let zx := ((e x.1).val, B.fiberCoordinates.equiv e he x.1 hxe x.2)
    have hz_eq : A.symm (β x) = zx := by
      rw [SmoothManifolds.InteriorInverse.ambientChart_apply, hbx, A.symm_apply_apply]
    change K =ᶠ[𝓝 (A.symm (β x))] K' at hKK'
    rw [hz_eq] at hKK'
    obtain ⟨_, T, hT⟩ := (show A.symm (β x) ∈ J from hxJ)
    rw [hz_eq, (hKD'.congr_of_eventuallyEq hKK').fderiv] at hT
    exact hblock'.mp (hT ▸ T.bijective)
  · intro xy hxy
    have hinv := h.right_inv hxy
    rw [heq (h.map_target hxy)] at hinv
    exact ⟨congrArg Prod.fst hinv, congrArg Prod.snd hinv⟩

theorem local_inverse_at_zero : Specs.Geo0701.EndpointInverse.localInverseAtZero.{u} := by
  intro n M _ S g C F hC hF p
  have hzero := C0106.zero_section S C F hF p
  have hbase : fiberExponential F p 0 = p := hzero.2
  let T := castTangent S hbase
  have hT : T ∘ fiberDifferential S F p 0 = id :=
    funext (C0106.fiber_differential_zero S C F hF p hbase)
  have hbij : Function.Bijective (fiberDifferential S F p 0) :=
    (Equiv.comp_bijective _ T.toEquiv).mp (hT.symm ▸ Function.bijective_id)
  obtain ⟨h, hp, hh⟩ := local_inverse S g C F hC hF ⟨p, 0⟩ hzero.1 hbij
  have hp' : h (⟨p, 0⟩ : Phase S) = (p, p) :=
    (hh.2.1 hp).trans (endpointMap_zero C F hF p)
  exact ⟨h, hp, hh, hp' ▸ h.map_source hp, hp' ▸ h.left_inv hp⟩

end Geo0701.EndpointInverse
