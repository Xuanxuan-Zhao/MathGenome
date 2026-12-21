import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.FrobeniusLeaves
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.TangentFactorization
import Batteries.Tactic.OpenPrivate

open Set Filter
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
open SmoothManifolds.BundleOperationsData SmoothManifolds.DistributionData
open SmoothManifolds.FrobeniusData SmoothManifolds.GlobalLeaves
open GeoEleven.FrobeniusLeaves Specs.GeoEleven.TangentFactorization

set_option linter.style.haveILetI false

namespace GeoEleven.TangentFactorization

open private eval_of_coordinates from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent

universe u v w z

theorem locallyInPlaque : locallyInPlaqueType.{u,v,w,z} := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ n k a S hS C D K hK f hf ht e he had x hx
  obtain ⟨c, hc, rfl⟩ := (show S.smoothStructure.val = _ from hS) ▸ he
  let J (p : M) (hp : p ∈ c.source) :=
    C.tangent.fiberCoordinates.equiv (GenomeAtlas.chart a c) he p hp
  have hJ (p : M) (hp : p ∈ c.source) (v : TangentSpace 𝓘(ℝ, E) p) :
      J p hp (K p v) = a (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p v) := by
    have hcoords := C.tangent.fiberCoordinates.isCoordinates (GenomeAtlas.chart a c) he p hp
    obtain ⟨xs, hxs, heval⟩ := hcoords
    have h := eval_of_coordinates a S hS c hc p hp (J p hp) ⟨xs, hxs, heval⟩ v
    rw [← (J p hp).apply_symm_apply (a (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p v))]
    funext i
    change J p hp (K p v) i = J p hp ((J p hp).symm _) i
    rw [heval, heval]
    exact (hK p v (xs i) _ (hxs i).symm).trans (h (xs i) _ (hxs i).symm).symm
  let T := (transverseLinear (n := n) k).comp a.toContinuousLinearMap
  let h : N → Euclidean (n-k) := T ∘ (c ∘ f)
  have hderiv (y : N) (hy : f y ∈ c.source) :
      HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, Euclidean (n-k)) h y 0 := by
    have hd := (contMDiffAt_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)
    have hdf := hf.mdifferentiable (by simp) y
    have hh := T.hasFDerivAt.hasMFDerivAt.comp y (hd.hasMFDerivAt.comp y hdf.hasMFDerivAt)
    convert hh using 1
    ext v
    funext i
    change 0 = transverseCoordinates k (a (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (f y)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f y v))) i
    rw [← hJ (f y) hy]
    have hv := (had (f y) hy _).mp (ht y (LinearMap.mem_range_self _ v))
    exact (hv ⟨k+i.val, by omega⟩ (Nat.le_add_right k i.val)).symm
  let d := chartAt F x
  let V := d.source ∩ f ⁻¹' c.source
  have hV : IsOpen V := d.open_source.inter (c.open_source.preimage hf.continuous)
  have hxV : x ∈ V := ⟨mem_chart_source F x, hx⟩
  let W := d '' V
  have hW : IsOpen W := d.isOpen_image_of_subset_source hV inter_subset_left
  let H := h ∘ d.symm
  have hD (q : F) (hq : q ∈ W) : HasFDerivAt H (0 : F →L[ℝ] Euclidean (n-k)) q := by
    obtain ⟨y, hy, rfl⟩ := hq
    have hds := mdifferentiableAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, F)) (n := 1) x) (d.map_source hy.1)
    have hdy : f (d.symm (d y)) ∈ c.source := by
      rw [d.left_inv hy.1]
      exact hy.2
    have hdq := ((hderiv (d.symm (d y)) hdy).comp (d y) hds.hasMFDerivAt).hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at hdq
    exact hdq
  let W₀ := W ∩ H ⁻¹' {h x}
  have hW₀ : IsOpen W₀ := hW.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun q hq => (hD q hq).differentiableAt.differentiableWithinAt)
    (fun q hq => (hD q hq).fderiv) _
  have hxW₀ : d x ∈ W₀ := ⟨⟨x, hxV, rfl⟩, by
    change h (d.symm (d x)) = h x
    rw [d.left_inv hxV.1]⟩
  refine ⟨d.symm '' W₀, d.symm.isOpen_image_of_subset_source hW₀ ?_,
    ⟨d x, hxW₀, d.left_inv hxV.1⟩, ?_⟩
  · rintro q ⟨⟨y, hy, rfl⟩, _⟩
    exact d.map_source hy.1
  · rintro _ ⟨q, ⟨⟨y, hy, rfl⟩, hq⟩, rfl⟩
    refine ⟨by rw [d.left_inv hy.1]; exact hy.2, ?_⟩
    exact hq

theorem tangentFactorization : tangentFactorizationType.{u,v,w,z} := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ n k a S hS C D K hK A hA p L f hf ht x₀ hx₀
  letI := leafTopology A k p
  letI := L.charts
  letI := L.smooth
  have hloc (x : N) : ∀ᶠ y in 𝓝 x, SamePlaque A k (f x) (f y) := by
    obtain ⟨e, he, hx⟩ := hA.2.1 (f x)
    obtain ⟨heS, had, _⟩ := hA.2.2 e he
    obtain ⟨U, hU, hxU, hpl⟩ := locallyInPlaque hS D K hK f hf ht e heS had x hx
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact ⟨e, he, _, ⟨hx, rfl⟩, hpl hy⟩
  let Q := f ⁻¹' leafSet A k p
  have hlocal (x : N) : ∀ᶠ y in 𝓝 x, y ∈ Q ↔ x ∈ Q := by
    filter_upwards [hloc x] with y hy
    have hxy := Relation.EqvGen.rel (f x) (f y) hy
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hxy),
      fun h => Relation.EqvGen.trans _ _ _ h hxy⟩
  have ho : IsOpen Q := isOpen_iff_mem_nhds.mpr fun x hx =>
    (hlocal x).mono fun _ hy => hy.mpr hx
  have hc : IsOpen Qᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (hlocal x).mono fun _ hy hy' => hx (hy.mp hy')
  have hQ : Q = univ := IsClopen.eq_univ
    ⟨by simpa only [compl_compl] using hc.isClosed_compl, ho⟩ ⟨x₀, hx₀⟩
  have himage (x : N) : f x ∈ leafSet A k p := by
    change x ∈ Q
    rw [hQ]
    exact mem_univ x
  let g : N → leafSet A k p := fun x => ⟨f x, himage x⟩
  refine ⟨g, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro x
    obtain ⟨e, he, hx⟩ := hA.2.1 (f x)
    obtain ⟨heS, had, _⟩ := hA.2.2 e he
    obtain ⟨U, hU, hxU, hpl⟩ := locallyInPlaque hS D K hK f hf ht e heS had x hx
    let b := transverseCoordinates k (e (f x)).val
    obtain ⟨hk, c, hc, hs, hcoords⟩ := plaqueChart L e he b
      (plaque_subset_leaf A p e he b (f x) (himage x) ⟨hx, rfl⟩)
    have hgc (y : N) (hy : y ∈ U) : g y ∈ c.source := by
      rw [hs]
      exact hpl hy
    obtain ⟨d, hd, rfl⟩ := (show S.smoothStructure.val = _ from hS) ▸ heS
    let J := (longitudinalLinear hk).comp a.toContinuousLinearMap
    let l : N → Euclidean k := J ∘ (d ∘ f)
    have hcoord (y : N) (hy : y ∈ U) : l y = c (g y) :=
      (hcoords (g y) (hgc y hy)).symm
    have hl : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, Euclidean k) ∞ l x :=
      J.contMDiffAt.comp x ((contMDiffAt_of_mem_maximalAtlas hd hx).comp x (hf x))
    have hi : l x ∈ c.target := hcoord x hxU ▸ c.map_source (hgc x hxU)
    apply ((contMDiffAt_symm_of_mem_maximalAtlas hc hi).comp x hl).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hxU] with y hy
    change g y = c.symm (l y)
    rw [hcoord y hy, c.left_inv (hgc y hy)]
  · intro g' hg'
    exact funext fun x => Subtype.ext (hg'.1 x)

end GeoEleven.TangentFactorization
