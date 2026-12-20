import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularSimplexCoordinates
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.StandardCoverings
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleGluing
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Comparison.SimplexPullbackIntegral
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GreenDivergenceCore

/-! Coordinate bridges for pulling back the angular form to an actual smooth simplex. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace Geo0702.Euler.AngularSimplexCoordinates

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
open SmoothManifolds.IntegrationCochainData
open SmoothManifolds.SmoothSingularData SmoothManifolds.SimplexPullbackIntegral
open SmoothManifolds.CornerData (simplexSet)
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.AngularSimplexCoordinates
open Set Filter
open scoped Topology

universe u v

/-- The two definitions of the transgression coefficient use the same
interval integral and normalization. -/
theorem angularCoefficient_eq (m : ℕ) :
    Specs.Geo0702.Euler.AngularForm.angularCoefficient m =
      Specs.Geo0702.Euler.SphereNormalization.angularCoefficient m := rfl


section SimplexGeometry

open SmoothManifolds.EmbeddedData (euclideanChart)
open Specs.Geo0702.Euler.Pfaffian (frameDomainValue)

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}

/-- A smooth map on the standard Euclidean model composed with a
smooth ambient parametrization of a simplex gives a smooth simplex. -/
theorem smooth_parametrized_simplex {d q : ℕ}
    (A : SmoothManifold d .euclidean (Euclidean d))
    (hA : euclideanChart d ∈ A.smoothStructure.val)
    (f : Euclidean d → M) (hf : IsSmoothMap A S f)
    (F : Euclidean q → Euclidean d) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    SimplexSmooth S (fun x : Simplex q => f (F x.val)) := by
  have hcont := continuous_iff_continuousAt.mpr fun y => (hf y).1
  have hsrc : Continuous (fun x : Simplex q => F x.val) :=
    hF.continuous.comp continuous_subtype_val
  refine ⟨hcont.comp hsrc, ?_⟩
  intro x c hc hx
  have h1 := (hf (F x.val)).2 (euclideanChart d) hA c hc (mem_univ _) hx
  have h2 := SmoothManifolds.LocalCoordinateExtension.precomp h1 hsrc.continuousAt rfl
  have h3 : LocalCoordinateExtension ⊤ Subtype.val (fun y : Simplex q => F y.val) x :=
    ⟨univ, isOpen_univ, mem_univ _, F, hF.contDiffOn,
      Filter.Eventually.of_forall (fun _ => rfl)⟩
  exact SmoothManifolds.LocalCoordinateExtension.comp h2 h3

/-- Lift a simplex whose image lies in an open set to its induced
smooth manifold. -/
theorem simplexSmooth_open_codRestrict {q : ℕ} {U : Set M} (hU : IsOpen U)
    (σ : Simplex q → M) (hσ : SimplexSmooth S σ) (hu : ∀ x, σ x ∈ U) :
    SimplexSmooth (frameDomainValue S U hU).manifold
      (fun x => (⟨σ x, hu x⟩ : U)) := by
  let R := (frameDomainValue S U hU).manifold
  let f : Simplex q → U := fun x => ⟨σ x, hu x⟩
  have hf : Continuous f := hσ.1.subtype_mk hu
  refine ⟨hf, ?_⟩
  intro x d hd hxd
  obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 (σ x)
  let c' := c.subtypeRestr (s := ⟨U, hU⟩) ⟨f x⟩
  have hc' : c' ∈ R.smoothStructure.val := by
    rw [(frameDomainValue S U hU).induced]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ S.smoothStructure.property.1 U hU)
      ⟨⟨f x⟩, c, hc, rfl⟩
  have hxc' : f x ∈ c'.source := by simpa [c', f] using hxc
  have h1 := SmoothManifolds.chartContDiffAt_of_compatible
    (R.smoothStructure.property.1.2 c' hc' d hd) hxc' hxd
  have h2 := SmoothManifolds.LocalCoordinateExtension.precomp h1 hf.continuousAt rfl
  exact SmoothManifolds.LocalCoordinateExtension.comp h2 (hσ.2 x c hc hxc)

/-- A smooth ambient map whose image lies in an open set is smooth
as a map into the induced open manifold. -/
theorem smooth_open_codRestrict {l : ℕ} {b : ModelKind} {N : Type v}
    [TopologicalSpace N] {R : SmoothManifold l b N} {U : Set M} (hU : IsOpen U)
    (f : N → M) (hf : IsSmoothMap R S f) (hu : ∀ x, f x ∈ U) :
    IsSmoothMap R (frameDomainValue S U hU).manifold (fun x => (⟨f x, hu x⟩ : U)) := by
  let T := (frameDomainValue S U hU).manifold
  let g : N → U := fun x => ⟨f x, hu x⟩
  intro x
  obtain ⟨c, hc, hxc⟩ := R.smoothStructure.property.1.1 x
  obtain ⟨d, hd, hxd⟩ := S.smoothStructure.property.1.1 (f x)
  let d' := d.subtypeRestr (s := ⟨U,hU⟩) ⟨g x⟩
  have hd' : d' ∈ T.smoothStructure.val := by
    rw [(frameDomainValue S U hU).induced]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ S.smoothStructure.property.1 U hU)
      ⟨⟨g x⟩, d, hd, rfl⟩
  have hxd' : g x ∈ d'.source := by simpa [d', g] using hxd
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    R.smoothStructure.property.1 T.smoothStructure.property.1 g x).mpr
  exact ⟨(hf x).1.codRestrict hu, c, hc, d', hd', hxc, hxd', (hf x).2 c hc d hd hxc hxd⟩

end SimplexGeometry

/-- Restrict a smooth scalar chart germ along a simplex. The closed simplex
has unique within derivatives at every point, including its vertices. -/
theorem scalarDerivative_simplex : scalarDerivativeSimplexType.{u} := by
  intro n q a M _ S σ g hg G hG h x v
  let c := targetChart S (σ.val x)
  have hc := targetChart_mem S (σ.val x)
  have hx := mem_targetChart_source S (σ.val x)
  obtain ⟨U, hU, hxU, H, hH, heH⟩ := (hg (σ.val x) (mem_univ _)).2 c hc hx
  obtain ⟨W, hW, hxW, K, hK, heK, hDK⟩ := chart_jacobian S σ c hc x hx
  have hK' := (hK.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)
  have hH' := (hH.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hbase : K x.val = (c (σ.val x)).val := heK.eq_of_nhds
  have hH'' : DifferentiableAt ℝ H (K x.val) := hbase.symm ▸ hH'
  have he : (fun y : Simplex q => (H ∘ K) y.val) =ᶠ[𝓝 x] (fun y => G y.val) := by
    have hp := heH.comp_tendsto (σ.property.1.continuousAt : ContinuousAt σ.val x)
    filter_upwards [heK, hp] with y hy hpy
    exact (congrArg H hy).trans (hpy.trans (h y))
  have hD := (eventuallyEq_within he).fderivWithin_eq_of_mem (𝕜 := ℝ) x.property
  have huniq := simplex_uniqueDiff q x.val x.property
  rw [(hH''.comp x.val hK').fderivWithin huniq,
    (hG.differentiable (by simp) x.val).fderivWithin huniq,
    fderiv_comp x.val hH'' hK', hbase] at hD
  rw [P202.Geometry.GreenDivergenceCore.scalarDerivative_ambient c hc (σ.val x) hx
    (hg (σ.val x) (mem_univ _)) H U hU hxU hH heH]
  have hc' := SmoothManifolds.TangentBundle.chartCoordinates_unique
    ((P202.MetricData.tangentStructure S).fiberCoordinates.isCoordinates c hc (σ.val x) hx)
    ((cotangentValue S).tangent.fiberCoordinates.isCoordinates c hc (σ.val x) hx)
  rw [hc', simplexDifferential_chart σ x c hc hx v, hDK]
  exact congrArg (fun L : Euclidean q →L[ℝ] ℝ => L v) hD

section Fibre

open Bundle Module
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Euler.AngularPeriod (IsPositiveOrthonormalBasis fibreVector angularDomain)
open Specs.Geo0702.Euler.AngularForm (nonzeroSet Punctured)
open scoped Matrix

variable {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}

/-- The linear identification given by the ordered fibre basis. -/
def fibreLinearEquiv (hm : 0 < m) (p : M) (e : Basis (Fin (2*m)) ℝ (E p)) :
    Euclidean ((2*m-1)+1) ≃ₗ[ℝ] E p :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (by omega))).trans e.equivFun.symm

/-- Orthogonal fibre coordinates identify squared fibre length with
the Euclidean squared radius. -/
theorem fibreVector_square (hm : 0 < m) (g : SmoothFiberMetric B)
    (o : BundleOrientation B) (p : M) (e : Basis (Fin (2*m)) ℝ (E p))
    (he : IsPositiveOrthonormalBasis g o p e) (x : Euclidean ((2*m-1)+1)) :
    g.form p (fibreVector e x hm) (fibreVector e x hm) = x ⬝ᵥ x := by
  classical
  let f : Fin (2*m) ≃ Fin ((2*m-1)+1) := finCongr (by omega)
  have hvec : fibreVector e x hm = ∑ i : Fin (2*m), x (f i) • e i :=
    e.equivFun_symm_apply _
  rw [hvec]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, he.1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change (∑ i, (x (f i)) * (x (f i))) = ∑ i, x i * x i
  exact f.sum_comp (fun i => x i * x i)

/-- In a bundle chart the linear parametrization of a fixed fibre has
constant base coordinates and linear fibre coordinates. -/
theorem fibre_linear_smooth {d : ℕ}
    (A : SmoothManifold d .euclidean (Euclidean d))
    (hA : SmoothManifolds.EmbeddedData.euclideanChart d ∈ A.smoothStructure.val)
    (p : M) (l : Euclidean d →ₗ[ℝ] E p) :
    IsSmoothMap A B.totalManifold
      (fun y => (⟨p, l y⟩ : TotalSpace (Euclidean (2*m)) E)) := by
  obtain ⟨i, hi⟩ := B.covers p
  obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
  let t := B.trivialization i
  have hp : p ∈ t.baseSet := by simpa [t, B.trivialization_baseSet] using hi
  let L := ((B.fiberCoordinates i p hi).toLinearMap.comp l).toContinuousLinearMap
  have hct : Continuous (fun x : Euclidean d => (p, L x)) :=
    continuous_const.prodMk L.continuous
  have hmaps (x : Euclidean d) : (p, L x) ∈ t.target := by
    rw [t.target_eq]
    exact ⟨hp, mem_univ _⟩
  have hct' := t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous hct hmaps
  have he (x : Euclidean d) : t.toOpenPartialHomeomorph.symm (p, L x) = (⟨p, l x⟩ : TotalSpace (Euclidean (2*m)) E) := by
    rw [← t.mk_symm hp]
    change (⟨p, (B.fiberCoordinates i p hi).symm ((B.fiberCoordinates i p hi) (l x))⟩ :
      TotalSpace (Euclidean (2*m)) E) = _
    rw [LinearEquiv.symm_apply_apply]
  have hf : Continuous (fun y : Euclidean d => (⟨p, l y⟩ : TotalSpace (Euclidean (2*m)) E)) :=
    by
      change Continuous (fun x => t.toOpenPartialHomeomorph.symm (p, L x)) at hct'
      simpa only [he] using hct'
  intro x
  refine (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    A.smoothStructure.property.1 B.totalManifold.smoothStructure.property.1 _ x).mpr ?_
  refine ⟨hf.continuousAt, _, hA, bundleChart B.coordinates t c,
    B.chart_mem i c hc, mem_univ _, (mem_bundleChart_source _ _ _ _).mpr ⟨hp, hpc⟩,
    univ, isOpen_univ, mem_univ _, fun z => B.coordinates.linearEquiv ((c p).val, L z),
    (B.coordinates.linearEquiv.contDiff.comp (contDiff_const.prodMk L.contDiff)).contDiffOn, ?_⟩
  exact Filter.Eventually.of_forall fun z => (bundleChart_val B.coordinates t c ⟨p, l z⟩ hp).symm


end Fibre

open Bundle Module
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open SmoothManifolds.EmbeddedData (euclideanChart)
open Specs.Geo0702.Euler.AngularPeriod (fibreVector)
open Specs.Geo0702.Euler.AngularForm (fibreInclusion UnitFibre fibreTopology sphericalArea
  unitCoordinate angularCoefficient)
open SmoothManifolds.ClassicalData (volume)
open P202.ConnectionData (scalarDerivative)

/-- Factor the ambient simplex through the given unit-fibre immersion using
a smooth local retraction in each chart. -/
theorem normalized_simplex : normalizedSimplexType.{u,v} := by
  intro n m a M _ S ι E _ _ _ B q hm g o p e he hU
  let _ : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
  intro Q hQ F hF hunit
  let f (x : Simplex q) : UnitFibre g p := ⟨fibreVector e (F x.val) hm, by
    rw [fibreVector_square hm g o p e he]
    exact hunit x⟩
  obtain ⟨T, hT⟩ := SmoothManifolds.StandardCoverings.euclideanManifold ((2*m-1)+1)
  have hchart : euclideanChart ((2*m-1)+1) ∈ T.smoothStructure.val := by
    rw [hT]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.StandardCoverings.euclideanAtlas_isContDiffAtlas _) rfl
  have htotal : SimplexSmooth B.totalManifold (fun x => (fibreInclusion g p (f x)).val) :=
    smooth_parametrized_simplex T hchart _ (fibre_linear_smooth T hchart p
      (fibreLinearEquiv hm p e).toLinearMap) F hF
  have hpunct := simplexSmooth_open_codRestrict hU _ htotal
    (fun x => (fibreInclusion g p (f x)).property)
  have hf : Continuous f := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun x => (fibreInclusion g p (f x)).val)
    exact htotal.1
  refine ⟨⟨f, hf, ?_⟩, fun _ => rfl⟩
  intro x c hc hx
  obtain ⟨d, hd, hxd⟩ := (Specs.Geo0702.Euler.AngularPeriod.angularDomain B hU).smoothStructure.property.1.1
    (fibreInclusion g p (f x))
  have hret := SmoothManifolds.TransversePreimage.immersion_coordinate_retraction
    Q _ (fibreInclusion g p) hQ.1 (f x) (hQ.2.2.1 (f x)) c d hc hd hx hxd
  exact SmoothManifolds.LocalCoordinateExtension.comp
    (SmoothManifolds.LocalCoordinateExtension.precomp (h := f) hret hf.continuousAt rfl)
    (hpunct.2 x d hd hxd)

/-- Use scalar coordinate differentiation on the simplex and transpose
the outward-first determinant to the row convention of Euclidean volume. -/
theorem normalized_simplex_coefficient : normalizedSimplexCoefficientType.{u,v} := by
  intro n m a M _ S ι E _ _ _ B q hm g p e hU
  let _ : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
  intro Q hi Ψ hcoord harea σ F hF hσ x V
  let ε : Fin (2*m) ≃ Fin ((2*m-1)+1) := finCongr (by omega)
  let W (i : Fin (2*m-1)) := simplexDifferential Q (cotangentValue Q) σ x (V i)
  let K (i : Fin (2*m-1)) := fderiv ℝ F x.val (V i)
  change evaluate (TangentSpace Q (σ.val x)) (2*m-1)
    ((pullbackValue (fibreInclusion g p) hi (2*m-1) Ψ).val (σ.val x)) W =
    angularCoefficient m * volume ((2*m-1)+1) (Fin.cons (F x.val) K)
  rw [harea]
  congr 1
  have hc (i : Fin (2*m)) (y : Simplex q) :
      unitCoordinate e i (σ.val y) = F y.val (ε i) := by
    unfold unitCoordinate
    rw [hσ y]
    change e.equivFun (e.equivFun.symm (fun j => F y.val (ε j))) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hd (i : Fin (2*m)) (k : Fin (2*m-1)) :
      scalarDerivative Q (unitCoordinate e i) (σ.val x) (W k) = K k (ε i) := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z => F z (ε i)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((2*m-1)+1) => ℝ)
        (ε i)).contDiff.comp hF
    rw [scalarDerivative_simplex σ (unitCoordinate e i) (hcoord i) _ hs (hc i) x (V k),
      fderiv_apply (hF.differentiable (by simp) x.val)]
    rfl
  have hmat : (Matrix.of fun i j : Fin (2*m) =>
      Fin.cases (unitCoordinate e i (σ.val x))
        (fun k => scalarDerivative Q (unitCoordinate e i) (σ.val x) (W k)) (ε j)) =
      Matrix.reindex ε.symm ε.symm ((Matrix.of (Fin.cons (F x.val) K)).transpose) := by
    ext i j
    change Fin.cases (motive := fun _ => ℝ) (unitCoordinate e i (σ.val x))
      (fun k => scalarDerivative Q (unitCoordinate e i) (σ.val x) (W k)) (ε j) =
      Fin.cons (α := fun _ => Euclidean ((2*m-1)+1)) (F x.val) K (ε j) (ε i)
    rw [hc]
    generalize ε j = t
    exact Fin.cases rfl (fun k => hd i k) t
  change (Matrix.of fun i j : Fin (2*m) =>
    Fin.cases (unitCoordinate e i (σ.val x))
      (fun k => scalarDerivative Q (unitCoordinate e i) (σ.val x) (W k)) (ε j)).det =
    (Matrix.of (Fin.cons (F x.val) K)).det
  rw [hmat, Matrix.det_reindex_self, Matrix.det_transpose]

end Geo0702.Euler.AngularSimplexCoordinates
