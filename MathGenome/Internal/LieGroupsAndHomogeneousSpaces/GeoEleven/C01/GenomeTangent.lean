import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeTangent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeAtlas
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Bundle
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

open Set Filter
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.DifferentialData SmoothManifolds.ProductData SmoothManifolds.PartitionData

namespace GeoEleven.GenomeTangent

open GeoEleven.GenomeAtlas Specs.GeoEleven.GenomeTangent
open Geo06.TangentDerivations (coordinate_tangent_model exists_germChartExtension)

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}

local notation "IE" => 𝓘(ℝ, E)
local notation "TS" => SmoothManifolds.TangentData.TangentSpace

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem deriv_chartRep (a : E ≃L[ℝ] Euclidean n)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas IE ∞ M)
    {p : M} (hp : p ∈ c.source) {F : Euclidean n → ℝ}
    (hF : DifferentiableAt ℝ F (a (c p))) (v : _root_.TangentSpace IE p) :
    mfderiv IE 𝓘(ℝ, ℝ) (fun y => F (a (c y))) p v =
      fderiv ℝ F (a (c p)) (a (mfderiv IE IE c p v)) := by
  have hc' := (contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)
  have ha := a.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    (x := c p)
  have hF' := hF.hasFDerivAt.hasMFDerivAt

  have H := (hF'.comp p (ha.comp p hc'.hasMFDerivAt)).mfderiv
  exact congrArg (fun D => D v) H

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem chart_mem_of_matches {a : E ≃L[ℝ] Euclidean n}
    {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M} (hS : Matches a S)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas IE ∞ M) :
    chart a c ∈ S.smoothStructure.val := by
  rw [show S.smoothStructure.val = _ from hS]
  exact mem_image_of_mem _ hc

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem eval_of_coordinates (a : E ≃L[ℝ] Euclidean n)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M) (hS : Matches a S)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas IE ∞ M)
    (p : M) (hp : p ∈ c.source) (K : TS S p ≃ₗ[ℝ] Euclidean n)
    (hK : IsChartCoordinates S p (chart a c) K)
    (v : _root_.TangentSpace IE p) (g : SmoothGerm S p) (r : M → ℝ)
    (hr : Germ.ofFun r = g.val) :
    (K.symm (a (mfderiv IE IE c p v))).val g = mfderiv IE 𝓘(ℝ, ℝ) r p v := by
  have he := chart_mem_of_matches hS hc
  obtain ⟨xs, _, K', hxs, hK', _, hrep⟩ :=
    coordinate_tangent_model S p (chart a c) he hp
  have hKK' := SmoothManifolds.TangentBundle.chartCoordinates_unique hK ⟨xs, hxs, hK'⟩
  obtain ⟨F, hF⟩ := exists_germChartExtension S p (chart a c) he hp g
  have heq : r =ᶠ[𝓝 p] (fun y => F (a (c y))) :=
    Germ.coe_eq.mp (hr.trans hF.2.symm)
  obtain ⟨U, hU, hpU, hFU⟩ := hF.1
  have hd := (hFU.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hform : (K.symm (a (mfderiv IE IE c p v))).val g =
      fderiv ℝ F (a (c p)) (a (mfderiv IE IE c p v)) := by
    rw [hKK', hrep _ g F hF]
    rfl
  have hde : (mfderiv IE 𝓘(ℝ, ℝ) r p v : ℝ) =
      mfderiv IE 𝓘(ℝ, ℝ) (fun y => F (a (c y))) p v := by
    have hh := heq.mfderiv_eq (I := IE) (I' := 𝓘(ℝ, ℝ))
    exact congrArg (fun D : _root_.TangentSpace IE p →L[ℝ] ℝ => D v) hh
  exact hform.trans ((deriv_chartRep a hc hp hd v).symm.trans hde.symm)

private theorem fiberComparisonAt (a : E ≃L[ℝ] Euclidean n)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M) :
    fiberComparisonAt a S := by
  intro hS
  let c := chartAt E (M := M)
  have hc (p : M) : c p ∈ IsManifold.maximalAtlas IE ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp (p : M) : p ∈ (c p).source := mem_chart_source E p
  obtain ⟨B⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists S
  let K (p : M) := B.equiv (chart a (c p)) (chart_mem_of_matches hS (hc p)) p (hp p)
  let L (p : M) : _root_.TangentSpace IE p ≃ₗ[ℝ] TS S p :=
    a.toLinearEquiv.trans (K p).symm
  have hL (p : M) : Evaluates p (L p) := by
    intro v g r hr
    have hid : mfderiv IE IE (c p) p = ContinuousLinearMap.id ℝ E :=
      mfderiv_extChartAt_self (I := IE) (x := p)
    have h := eval_of_coordinates a S hS (c p) (hc p) p (hp p) (K p)
      (B.isCoordinates _ _ _ _) v g r hr
    rw [hid] at h
    exact h
  refine ⟨L, hL, ?_⟩
  intro d hd p hpd J hJ v
  rw [← J.apply_symm_apply (a (mfderiv IE IE d p v))]
  obtain ⟨xs, hxs, hcoord⟩ := hJ
  funext i
  rw [hcoord, hcoord]
  exact (hL p v (xs i) _ (hxs i).symm).trans
    (eval_of_coordinates a S hS d hd p hpd J ⟨xs, hxs, hcoord⟩
      v (xs i) _ (hxs i).symm).symm

private theorem mdifferentiableAt_rep {a : E ≃L[ℝ] Euclidean n}
    {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M} (hS : Matches a S)
    {p : M} (g : SmoothGerm S p) (r : M → ℝ) (hr : Germ.ofFun r = g.val) :
    MDifferentiableAt IE 𝓘(ℝ, ℝ) r p := by
  have hc : chartAt E p ∈ IsManifold.maximalAtlas IE ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp := mem_chart_source E p
  obtain ⟨F, ⟨U, hU, hpU, hF⟩, heq⟩ :=
    exists_germChartExtension S p (chart a (chartAt E p)) (chart_mem_of_matches hS hc) hp g
  have h := (hF.contDiffAt (hU.mem_nhds hpU)).contMDiffAt
  have ha : ContMDiffAt IE 𝓘(ℝ, Euclidean n) ∞ a (chartAt E p p) :=
    a.toContinuousLinearMap.contMDiff.contMDiffAt
  have hd := ((h.comp p (ha.comp p (contMDiffAt_of_mem_maximalAtlas hc hp)))).mdifferentiableAt
    (by simp)
  exact hd.congr_of_eventuallyEq (Germ.coe_eq.mp (hr.trans heq.symm))

theorem naturalityOnGerms : naturalityOnGermsType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ n m a b S T hS hT L K hL hK f hf p g r hr
  have hfG := (GeoEleven.GenomeAtlas.smoothMaps hS hT f).1.mp hf p
  obtain ⟨s, hs, hgs⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff T (f p) g.val).mp g.property
  have hpull : ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val (s ∘ f) p := by
    refine ⟨hs.1.comp hfG.1, ?_⟩
    intro e he hp
    obtain ⟨d, hd, hdp⟩ := T.smoothStructure.property.1.1 (f p)
    exact SmoothManifolds.LocalCoordinateExtension.comp
      (SmoothManifolds.LocalCoordinateExtension.precomp (hs.2 d hd hdp) hfG.1 rfl)
      (hfG.2 e he d hd hp hdp)
  have heq : r =ᶠ[𝓝 (f p)] s := Germ.coe_eq.mp (hr.trans hgs)
  have hk : Germ.ofFun (r ∘ f) ∈ smoothGermAlgebra S p :=
    (SmoothManifolds.mem_smoothGermAlgebra_iff S p _).mpr
      ⟨s ∘ f, hpull, Germ.coe_eq.mpr (heq.comp_tendsto hfG.1)⟩
  let k : SmoothGerm S p := ⟨_, hk⟩
  refine ⟨k, rfl, fun v => ?_⟩
  rw [hL p v k (r ∘ f) rfl, hK _ _ g r hr]
  exact mfderiv_comp_apply p (mdifferentiableAt_rep hT g r hr)
    (hf.mdifferentiable (by simp) p) v

private theorem naturalityAt {F : Type*} {M N : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
    [IsManifold 𝓘(ℝ, F) ∞ N] {m : ℕ}
    (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M) (T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N) :
    naturalityAt a b S T := by
  intro hS hT L K hL hK f hf p D hD v
  apply Subtype.ext
  ext g
  obtain ⟨r, _, hr⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff
    T (f p) g.val).mp g.property
  have hrg : Germ.ofFun r = g.val := hr.symm
  obtain ⟨k, hk, h⟩ := naturalityOnGerms a b S T hS hT L K hL hK f hf p g r hrg
  exact (hD (L p v) g k r hrg hk).trans (h v)

private theorem smoothAt_of_chart_eq {k : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : SmoothManifolds.AtlasData.SmoothManifold k .euclidean X)
    (B : SmoothManifolds.AtlasData.SmoothManifold k .euclidean Y)
    (e : ModelChart k .euclidean X) (d : ModelChart k .euclidean Y)
    (he : e ∈ A.smoothStructure.val) (hd : d ∈ B.smoothStructure.val)
    (f : X → Y) (x : X) (hx : x ∈ e.source)
    (hsource : MapsTo f e.source d.source)
    (hcoord : EqOn (d ∘ f) e e.source) :
    ManifoldSmoothAt A.smoothStructure.val B.smoothStructure.val f x := by
  have hlocal : f =ᶠ[𝓝 x] (fun z => d.symm (e z)) := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    rw [← hcoord hz]
    exact (d.left_inv (hsource hz)).symm
  have hct : ContinuousAt f x :=
    ((d.continuousAt_symm (hcoord hx ▸ d.map_source (hsource hx))).comp
      (e.continuousAt hx)).congr hlocal.symm
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    A.smoothStructure.property.1 B.smoothStructure.property.1 f x).mpr
  refine ⟨hct, e, he, d, hd, hx, hsource hx, univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  exact (congrArg Subtype.val (hcoord hz)).symm

private theorem bundleComparisonAt [T2Space M] [SecondCountableTopology M]
    (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M) :
    bundleComparisonAt a S := by
  intro hS
  obtain ⟨B⟩ := SmoothManifolds.TangentBundle.exists_bundle S
  obtain ⟨L, hL, hcoords⟩ := fiberComparisonAt a S hS
  let X := TangentBundle IE M
  let z0 (p : M) : X := ⟨p, 0⟩
  let t (z : X) := chartAt (ModelProd E E) z
  have hs (q z : X) : q ∈ (t z).source ↔ q.proj ∈ (chartAt E z.proj).source :=
    TangentBundle.mem_chart_source_iff q z
  obtain ⟨s, hsc, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (chart_source_mem_nhds E (M := M))
  have : SecondCountableTopology E := a.toHomeomorph.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (ModelProd E E) :=
    inferInstanceAs (SecondCountableTopology (E × E))
  have : SecondCountableTopology X := by
    apply ChartedSpace.secondCountable_of_countable_cover (ModelProd E E) ?_ (hsc.image z0)
    apply eq_univ_of_forall
    intro q
    have hq : q.proj ∈ ⋃ p ∈ s, (chartAt E p).source := hcov.symm ▸ mem_univ _
    obtain ⟨p, hp⟩ := mem_iUnion.mp hq
    obtain ⟨hpS, hpq⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨z0 p, mem_iUnion.mpr ⟨mem_image_of_mem z0 hpS, (hs q _).mpr hpq⟩⟩
  have : T2Space (ModelProd E E) := inferInstanceAs (T2Space (E × E))
  have : T2Space X := by
    constructor
    intro x y hxy
    by_cases h : x.proj = y.proj
    · have hx : x ∈ (t x).source := mem_chart_source (ModelProd E E) x
      have hy : y ∈ (t x).source := (hs y x).mpr (h ▸ mem_chart_source E x.proj)
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation
        (show t x x ≠ t x y from fun h' => hxy ((t x).injOn hx hy h'))
      refine ⟨_, _, (t x).isOpen_inter_preimage hU, (t x).isOpen_inter_preimage hV,
        ⟨hx, hxU⟩, ⟨hy, hyV⟩, Set.disjoint_left.mpr ?_⟩
      exact fun _ hz hz' => Set.disjoint_left.mp hUV hz.2 hz'.2
    · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation h
      have hp : Continuous (fun z : X => z.proj) :=
        FiberBundle.continuous_proj E (_root_.TangentSpace IE : M → Type _)
      exact ⟨_, _, hU.preimage hp, hV.preimage hp, hxU, hyV, hUV.preimage _⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.of_injective a.toLinearMap a.injective
  let : ChartedSpace (E × E) X := inferInstanceAs (ChartedSpace (ModelProd E E) X)
  have : IsManifold 𝓘(ℝ, E × E) ∞ X := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ, E).tangent) ∞ X)
  let b := (a.prodCongr a).trans B.productCoordinates.linearEquiv
  obtain ⟨U, hU⟩ := GeoEleven.GenomeAtlas.toGenome (M := X) b
  refine ⟨B, U, L, hL, hU, ?_⟩
  let := B.topology
  let Q := totalEquiv L
  let c (z : X) := chartAt E z.proj
  have hc (z : X) : c z ∈ IsManifold.maximalAtlas IE ∞ M :=
    IsManifold.chart_mem_maximalAtlas z.proj
  let e (z : X) := chart a (c z)
  have he (z : X) : e z ∈ S.smoothStructure.val := chart_mem_of_matches hS (hc z)
  let d (z : X) := B.chart (e z) (he z)
  have hd (z : X) : d z ∈ B.manifold.smoothStructure.val :=
    SmoothManifolds.TangentBundle.chart_mem S B (e z) (he z)
  let j (z : X) := chart b (t z)
  have hj (z : X) : j z ∈ U.smoothStructure.val :=
    chart_mem_of_matches hU (IsManifold.chart_mem_maximalAtlas z)
  have hsrc (q z : X) : Q q ∈ (d z).source ↔ q ∈ (j z).source := by
    change Q q ∈ (B.chart (e z) (he z)).source ↔ _
    rw [B.chart_source]
    exact (hs q z).symm
  have hcoord (z : X) : EqOn (d z ∘ Q) (j z) (j z).source := by
    intro q hq
    have hqc := (hs q z).mp hq
    apply Subtype.ext
    change ((B.chart (e z) (he z)) (Q q)).val = b (t z q)
    rw [B.chart_apply _ _ _ hqc]
    change B.productCoordinates.linearEquiv
      (a (c z q.proj), B.fiberCoordinates.equiv (e z) (he z) q.proj hqc (L q.proj q.2)) = _
    have hh := hcoords (c z) (hc z) q.proj hqc _ (B.fiberCoordinates.isCoordinates
      (e z) (he z) q.proj hqc) q.2
    have h := congrArg (Bundle.TotalSpace.toProd E E)
      (tangentMap_chart (I := IE) (p := z) (q := q) hqc)
    have h' : (c z q.proj, mfderiv IE IE (c z) q.proj q.2) = t z q := h
    exact (congrArg (fun v => B.productCoordinates.linearEquiv (a (c z q.proj), v))
      hh).trans (congrArg b h')
  constructor
  · intro z
    exact smoothAt_of_chart_eq U B.manifold (j z) (d z) (hj z) (hd z) Q z
      (mem_chart_source (ModelProd E E) z) (fun q hq => (hsrc q z).mpr hq) (hcoord z)
  · intro w
    let z := Q.symm w
    have hinv (w' : TotalSpace S) (hw' : w' ∈ (d z).source) :
        Q.symm w' ∈ (j z).source := by
      apply (hsrc _ z).mp
      simpa only [Equiv.apply_symm_apply] using hw'
    have hz : Q z = w := Q.apply_symm_apply w
    apply smoothAt_of_chart_eq B.manifold U (d z) (j z) (hd z) (hj z) Q.symm w
      (hz ▸ (hsrc z z).mpr (mem_chart_source (ModelProd E E) z))
      (fun w' hw' => hinv w' hw')
    intro w' hw'
    exact (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (hcoord z (hinv w' hw')).symm)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem mfderiv_open_val (V : TopologicalSpace.Opens M) (p : V) :
    (mfderiv IE IE (Subtype.val : V → M) p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  let e := chartAt E p.val
  have h : (id : E → E) =ᶠ[𝓝 (e p.val)] writtenInExtChartAt IE IE p (Subtype.val : V → M) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source E p.val)),
      V.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := p)] with z hz hval
    change z = e ((chartAt E p).symm z).val
    rw [← show e.symm z = ((chartAt E p).symm z).val from hval]
    exact (e.right_inv hz).symm
  have hd : HasMFDerivAt IE IE (Subtype.val : V → M) p (ContinuousLinearMap.id ℝ E) := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    change HasFDerivWithinAt (writtenInExtChartAt IE IE p (Subtype.val : V → M))
      (ContinuousLinearMap.id ℝ E) (range IE) (e p.val)
    exact ((hasFDerivAt_id (e p.val)).congr_of_eventuallyEq h.symm).hasFDerivWithinAt
  exact hd.mfderiv

private theorem restrictionComparisonAt (a : E ≃L[ℝ] Euclidean n)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M) :
    restrictionComparisonAt a S := by
  intro hS V
  obtain ⟨R, hR, hmax, hRm⟩ := GeoEleven.GenomeAtlas.restriction hS V
  obtain ⟨L, hL, _⟩ := fiberComparisonAt a S hS
  obtain ⟨K, hK, _⟩ := fiberComparisonAt a R hRm
  refine ⟨R, L, K, hR, hmax, hRm, hL, hK, ?_⟩
  intro p
  have hf : ContMDiff IE IE ∞ (Subtype.val : V → M) := contMDiff_subtype_val
  have hg := (GeoEleven.GenomeAtlas.smoothMaps hRm hS _).1.mp hf
  let D := SmoothManifolds.differential R S Subtype.val hg p
  have hD := SmoothManifolds.differential_spec R S Subtype.val hg p
  refine ⟨D, hD, fun v => ?_⟩
  have h := naturalityAt a a R S hRm hS K L hK hL _ hf p D hD v
  change D (K p v) = L p.val ((mfderiv IE IE (Subtype.val : V → M) p : E →L[ℝ] E) v) at h
  rw [mfderiv_open_val V p] at h
  exact h

private theorem productComparisonAt {F : Type*} {M N : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold IE ∞ M]
    [IsManifold 𝓘(ℝ, F) ∞ N] {m : ℕ}
    (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M)
    (T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N) :
    productComparisonAt a b S T := by
  intro hS hT C
  let : ChartedSpace (E × F) (M × N) := prodChartedSpace E M F N
  have : IsManifold 𝓘(ℝ, E × F) ∞ (M × N) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod M N
  obtain ⟨P, hP, hmax, hPm⟩ := GeoEleven.GenomeAtlas.product hS hT C
  let c := (a.prodCongr b).trans C.linearEquiv
  obtain ⟨L, hL, _⟩ := fiberComparisonAt a S hS
  obtain ⟨K, hK, _⟩ := fiberComparisonAt b T hT
  obtain ⟨J, hJ, _⟩ := fiberComparisonAt c P hPm
  refine ⟨P, L, K, J, hP, hmax, hPm, hL, hK, hJ, ?_⟩
  have hpmax : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas C S.smoothStructure.val T.smoothStructure.val) :=
    hmax.trans (congrArg (maximalExtension ⊤) hP)
  obtain ⟨_, _, hD⟩ := SmoothManifolds.differential_product S T C P hpmax
  intro p
  obtain ⟨D, hD₁, hD₂⟩ := hD p
  have hf : ContMDiff 𝓘(ℝ, E × F) IE ∞ (@Prod.fst M N) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hg : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, F) ∞ (@Prod.snd M N) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hfst : (mfderiv 𝓘(ℝ, E × F) IE Prod.fst p : (E × F) →L[ℝ] E) =
      ContinuousLinearMap.fst ℝ E F := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  have hsnd : (mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, F) Prod.snd p : (E × F) →L[ℝ] F) =
      ContinuousLinearMap.snd ℝ E F := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  refine ⟨D, hD₁, hD₂, fun v => Prod.ext ?_ ?_⟩
  · have h := naturalityAt c a P S hPm hS J L hJ hL Prod.fst hf p _ hD₁ v
    change (D (J p v)).1 = L p.1 ((mfderiv 𝓘(ℝ, E × F) IE Prod.fst p : (E × F) →L[ℝ] E) v) at h
    rw [hfst] at h
    exact h
  · have h := naturalityAt c b P T hPm hT J K hJ hK Prod.snd hg p _ hD₂ v
    change (D (J p v)).2 =
      K p.2 ((mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, F) Prod.snd p : (E × F) →L[ℝ] F) v) at h
    rw [hsnd] at h
    exact h

theorem fiberComparison : fiberComparisonType := by
  intro E M _ _ _ _ _ n a S
  exact fiberComparisonAt a S

theorem bundleComparison : bundleComparisonType := by
  intro E M _ _ _ _ _ _ _ n a S
  exact bundleComparisonAt a S

theorem restrictionComparison : restrictionComparisonType := by
  intro E M _ _ _ _ _ n a S
  exact restrictionComparisonAt a S

theorem naturality : naturalityType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ n m a b S T
  exact naturalityAt a b S T

theorem productComparison : productComparisonType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ n m a b S T
  exact productComparisonAt a b S T

end
end GeoEleven.GenomeTangent
