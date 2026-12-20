import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles

set_option autoImplicit false

namespace Geo0702

open Specs.Geo0702.Core.Bundles

abbrev RealBundle.{u, v, w} : RealBundleType.{u, v, w} :=
  @BundleData.RealBundle

abbrev BundleConnection.{u, v, w} : BundleConnectionType.{u, v, w} :=
  @BundleData.BundleConnection

noncomputable def pullbackBundle.{u, v, w} : pullbackBundleType.{u, v, w} :=
  @BundleData.pullbackBundle

abbrev EuclideanMetric.{u, v, w} : EuclideanMetricType.{u, v, w} :=
  @BundleData.EuclideanMetric

def HasIndex.{u} : HasIndexType.{u} :=
  @BundleData.HasIndex

abbrev IndefiniteMetric.{u, v, w} : IndefiniteMetricType.{u, v, w} :=
  @BundleData.IndefiniteMetric

abbrev FixedSignaturePseudoMetric.{u} : FixedSignaturePseudoMetricType.{u} :=
  @BundleData.FixedSignaturePseudoMetric

def IndefiniteMetric.toPseudoMetric.{u} : IndefiniteMetric_toPseudoMetricType.{u} :=
  @BundleData.IndefiniteMetric.toPseudoMetric

def IndefiniteMetric.ofPseudoMetric.{u} : IndefiniteMetric_ofPseudoMetricType.{u} :=
  @BundleData.IndefiniteMetric.ofPseudoMetric

def modelI : modelIType :=
  @BundleData.modelI

abbrev ComplexStructure.{u, v, w} : ComplexStructureType.{u, v, w} :=
  @BundleData.ComplexStructure

def ComplexStructure.mulISection.{u, v, w} : ComplexStructure_mulISectionType.{u, v, w} :=
  @BundleData.ComplexStructure.mulISection

abbrev HermitianMetric.{u, v, w} : HermitianMetricType.{u, v, w} :=
  @BundleData.HermitianMetric

def IsComplexConnection.{u, v, w} : IsComplexConnectionType.{u, v, w} :=
  @BundleData.IsComplexConnection

def IsHermitianConnection.{u, v, w} : IsHermitianConnectionType.{u, v, w} :=
  @BundleData.IsHermitianConnection

def IsMetricCompatible.{u, v, w} : IsMetricCompatibleType.{u, v, w} :=
  @BundleData.IsMetricCompatible

noncomputable def bundleCurvature.{u, v, w} : bundleCurvatureType.{u, v, w} :=
  @BundleData.bundleCurvature

noncomputable def restrictConnection.{u, v, w} : restrictConnectionType.{u, v, w} :=
  @BundleData.restrictConnection

def IsParallelSection.{u, v, w} : IsParallelSectionType.{u, v, w} :=
  @BundleData.IsParallelSection

abbrev IsSmoothSubbundle.{u, v, w} : IsSmoothSubbundleType.{u, v, w} :=
  @BundleData.IsSmoothSubbundle

abbrev SmoothSubbundle.{u, v, w} : SmoothSubbundleType.{u, v, w} :=
  @BundleData.SmoothSubbundle

def IsParallelSubbundle.{u, v, w} : IsParallelSubbundleType.{u, v, w} :=
  @BundleData.IsParallelSubbundle

abbrev SmoothBundleMap.{u, v, w, v₂, w₂} : SmoothBundleMapType.{u, v, w, v₂, w₂} :=
  @BundleData.SmoothBundleMap

def IsFiberwiseIsometric.{u, v, w, v₂, w₂} : IsFiberwiseIsometricType.{u, v, w, v₂, w₂} :=
  @BundleData.IsFiberwiseIsometric

def mapBundleSection.{u, v, w, v₂, w₂} : mapBundleSectionType.{u, v, w, v₂, w₂} :=
  @BundleData.mapBundleSection

def IntertwinesConnection.{u, v, w, v₂, w₂} : IntertwinesConnectionType.{u, v, w, v₂, w₂} :=
  @BundleData.IntertwinesConnection

def IsHermitianIsometric.{u, v, w, v₂, w₂} : IsHermitianIsometricType.{u, v, w, v₂, w₂} :=
  @BundleData.IsHermitianIsometric

def ComplexLinearTransitions.{u, v, w} : ComplexLinearTransitionsType.{u, v, w} :=
  @BundleData.ComplexLinearTransitions

theorem complexTransitions.{u, v, w} : ComplexTransitionsType.{u, v, w} := by
  intro n kind M _ S ι E _ _ k _ B J i j p hi hj z
  let ei := B.trivialization i
  let ej := B.trivialization j
  have hp : p ∈ ej.baseSet := (B.trivialization_baseSet j).symm ▸ hj
  let x := ei.symm p z
  let y := (ej ⟨p, x⟩).2
  change (ej ⟨p, ei.symm p (BundleData.modelI k z)⟩).2 = BundleData.modelI k y
  have hiI : J.mulI p x = ei.symm p (BundleData.modelI k z) := J.in_chart i p hi z
  have hjI := J.in_chart j p hj y
  have hy : ej.symm p y = x := ej.symm_apply_apply_mk hp x
  rw [hy] at hjI
  rw [← hiI, hjI, ej.apply_mk_symm hp]

open SmoothManifolds.ModelData

private def modelILinear (k : ℕ) : Euclidean (k + k) →ₗ[ℝ] Euclidean (k + k) where
  toFun := modelI k
  map_add' x y := by
    funext j
    induction j using Fin.addCases <;> simp only [modelI, BundleData.modelI, Fin.addCases_left, Fin.addCases_right,
      Pi.add_apply, neg_add_rev, add_comm]
  map_smul' a x := by
    funext j
    induction j using Fin.addCases <;> simp only [modelI, BundleData.modelI, Fin.addCases_left, Fin.addCases_right,
      Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_neg]

private theorem modelI_square (k : ℕ) (x : Euclidean (k + k)) :
    modelI k (modelI k x) = -x := by
  funext j
  induction j using Fin.addCases <;> simp only [modelI, BundleData.modelI, Fin.addCases_left, Fin.addCases_right,
      Pi.neg_apply]

/-- The common chartwise multiplication by i descends to each fiber. -/
theorem complexStructureOfTransitions.{u, v, w} : ComplexStructureOfTransitionsType.{u, v, w} := by
  classical
  intro n kind M _ S ι E _ _ k _ B h
  let chart (p : M) : ι := Classical.choose (B.covers p)
  have mem_chart (p : M) : p ∈ B.baseSet (chart p) := Classical.choose_spec (B.covers p)
  let coord (p : M) : E p ≃ₗ[ℝ] Euclidean (k + k) :=
    letI := B.linear (chart p)
    (B.trivialization (chart p)).linearEquivAt ℝ p
      ((B.trivialization_baseSet (chart p)).symm ▸ mem_chart p)
  let mulI (p : M) : E p →ₗ[ℝ] E p :=
    (coord p).symm.toLinearMap.comp ((modelILinear k).comp (coord p).toLinearMap)
  refine ⟨⟨mulI, ?_, ?_⟩⟩
  · intro p x
    change (coord p).symm (modelI k (coord p ((coord p).symm (modelI k (coord p x))))) = -x
    rw [LinearEquiv.apply_symm_apply, modelI_square, map_neg, LinearEquiv.symm_apply_apply]
  · intro j p hj z
    apply (coord p).injective
    change coord p ((coord p).symm (modelI k (coord p ((B.trivialization j).symm p z)))) =
      coord p ((B.trivialization j).symm p (modelI k z))
    rw [LinearEquiv.apply_symm_apply]
    change modelI k (((B.trivialization (chart p)) ⟨p, (B.trivialization j).symm p z⟩).2) =
      ((B.trivialization (chart p)) ⟨p, (B.trivialization j).symm p (modelI k z)⟩).2
    exact (h j (chart p) p hj (mem_chart p) z).symm

end Geo0702
