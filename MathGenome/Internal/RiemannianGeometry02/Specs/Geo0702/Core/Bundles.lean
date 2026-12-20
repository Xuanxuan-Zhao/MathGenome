import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PullbackConnections
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GaussCodazziRicci
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.ConstantRankBundles
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Geo0702.BundleData

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open P202.ConnectionData
open scoped Topology

universe u v w v' w'

variable {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]

/-- The original real bundle, on its actual total-space topology. -/
abbrev RealBundle := @SmoothVectorBundle

/-- A real connection with the C∞-linearity and Leibniz laws of P202. -/
abbrev BundleConnection := @P202.ConnectionData.Connection

/-- Pullback with its prescribed fibers, topology and smooth bundle map. -/
noncomputable abbrev pullbackBundle := @P202.PullbackData.bundle

abbrev EuclideanMetric := @SmoothFiberMetric

/-- A nondegenerate form of rank `r` has the specified index when it has
a diagonal basis with that many negative entries and all others positive. -/
def HasIndex {V : Type w} [AddCommMonoid V] [Module ℝ V] (r neg : ℕ)
    (g : LinearMap.BilinForm ℝ V) : Prop :=
  neg ≤ r ∧ ∃ b : Module.Basis (Fin r) ℝ V,
    ∀ i j, g (b i) (b j) =
      if i = j then (if i.val < neg then -1 else 1) else 0

/-- Smooth nondegenerate symmetric pairings of fixed index in the given
bundle atlas. The ranks of both signs are the same on all components. -/
structure IndefiniteMetric (B : SmoothVectorBundle S r ι E) (neg : ℕ) where
  form : (p : M) → LinearMap.BilinForm ℝ (E p)
  symmetric : ∀ p x y, form p x y = form p y x
  nondegenerate : ∀ p, (form p).Nondegenerate
  index_le_rank : neg ≤ r
  index : ∀ p, HasIndex r neg (form p)
  smooth : ∀ (i : ι) (j k : Fin r), SmoothOnBase S
    (fun p => form p ((B.trivialization i).symm p (Pi.single j 1))
      ((B.trivialization i).symm p (Pi.single k 1))) (B.baseSet i)

/-- The boundaryless tangent specialization retains the exact Geo0701 metric. -/
def FixedSignaturePseudoMetric {S₀ : SmoothManifold n .euclidean M} (neg : ℕ) :=
  {g : Geo0701.PseudoMetricData.Specs.PseudoMetric S₀ //
    neg ≤ n ∧ ∀ p, HasIndex n neg (g.form p)}

def IndefiniteMetric.toPseudoMetric {S₀ : SmoothManifold n .euclidean M} {neg : ℕ}
    (g : IndefiniteMetric (tangentBundle S₀) neg) :
    FixedSignaturePseudoMetric (S₀ := S₀) neg :=
  ⟨⟨g.form, g.symmetric, g.nondegenerate, g.smooth⟩, g.index_le_rank, g.index⟩

def IndefiniteMetric.ofPseudoMetric {S₀ : SmoothManifold n .euclidean M} {neg : ℕ}
    (g : FixedSignaturePseudoMetric (S₀ := S₀) neg) :
    IndefiniteMetric (tangentBundle S₀) neg :=
  ⟨g.1.form, g.1.symmetric, g.1.nondegenerate, g.2.1, g.2.2, g.1.smooth⟩

/-- Multiplication by i on real coordinates ordered as (real part, imaginary part). -/
def modelI (k : ℕ) (x : Euclidean (k + k)) : Euclidean (k + k) :=
  Fin.addCases (fun j => -x (Fin.natAdd k j)) (fun j => x (Fin.castAdd k j))

section Complex

variable {k : ℕ} [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E}

/-- A complex bundle presented by complex-adapted real trivialisations.
In every chart the fiber multiplication by i is the standard model.
Consequently, the real-linear transition maps commute with modelI. -/
structure ComplexStructure (B : SmoothVectorBundle S (k + k) ι E) where
  mulI : (p : M) → E p →ₗ[ℝ] E p
  square : ∀ p x, mulI p (mulI p x) = -x
  in_chart : ∀ i p, p ∈ B.baseSet i → ∀ z : Euclidean (k + k),
    mulI p ((B.trivialization i).symm p z) = (B.trivialization i).symm p (modelI k z)

/-- Hermitian product linear in the first variable, tested in the complex atlas.
Real bilinearity and the two i-laws express complex linearity and antilinearity
in the two variables on the realification. -/
structure HermitianMetric (J : ComplexStructure B) where
  form : (p : M) → E p →ₗ[ℝ] E p →ₗ[ℝ] ℂ
  conjugate_symm : ∀ p x y, form p x y = star (form p y x)
  positive : ∀ p (x : E p), x ≠ 0 → 0 < (form p x x).re
  linear_i : ∀ p x y, form p (J.mulI p x) y = Complex.I * form p x y
  antilinear_i : ∀ p x y, form p x (J.mulI p y) = -Complex.I * form p x y
  smooth : ∀ (i : ι) (j l : Fin (k + k)), SmoothOnBase S
    (fun p => form p ((B.trivialization i).symm p (Pi.single j 1))
      ((B.trivialization i).symm p (Pi.single l 1))) (B.baseSet i)

/-- The chart model of multiplication by i is smooth. -/
private theorem modelI_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (modelI k) := by
  apply contDiff_pi.mpr
  intro j
  induction j using Fin.addCases with
  | left j =>
    simp only [modelI, Fin.addCases_left]
    exact (ContinuousLinearMap.proj (Fin.natAdd k j) :
      Euclidean (k + k) →L[ℝ] ℝ).contDiff.neg
  | right j =>
    simp only [modelI, Fin.addCases_right]
    exact (ContinuousLinearMap.proj (Fin.castAdd k j) :
      Euclidean (k + k) →L[ℝ] ℝ).contDiff

/-- Multiplication by i on smooth sections, with smoothness from the chart model. -/
def ComplexStructure.mulISection (J : ComplexStructure B) (s : Section B) : Section B := by
  refine ⟨fun p => J.mulI p (s.val p), fun p => ?_⟩
  obtain ⟨i, hi⟩ := B.covers p
  let e := B.trivialization i
  have hp : p ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates B i hi
  have hs := SmoothManifolds.SectionExtension.coordinates_smoothAt B i hi (s.property p)
  apply (hs.postcomp (modelI_contDiff k)).congr
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  have hq' : q ∈ B.baseSet i := (B.trivialization_baseSet i) ▸ hq
  change modelI k (e ⟨q, s.val q⟩).2 = (e ⟨q, J.mulI q (s.val q)⟩).2
  have hI := J.in_chart i q hq' (e ⟨q, s.val q⟩).2
  rw [e.symm_apply_apply_mk hq] at hI
  rw [hI, e.mk_symm hq, e.apply_symm_apply' hq]

/-- A real connection on a complex bundle is complex when it commutes with i. -/
def IsComplexConnection (J : ComplexStructure B) (C : Connection B) : Prop :=
  ∀ (X : Field S) (s : Section B), C.cov X (J.mulISection s) = J.mulISection (C.cov X s)

/-- Differentiate the real and imaginary parts of the Hermitian pairing. -/
def IsHermitianConnection (J : ComplexStructure B) (g : HermitianMetric J)
    (C : Connection B) : Prop :=
  IsComplexConnection J C ∧
    ∀ (X : Field S) (s t : Section B) (p : M),
      let f := fun q => g.form q (s.val q) (t.val q)
      let rhs := g.form p ((C.cov X s).val p) (t.val p) +
        g.form p (s.val p) ((C.cov X t).val p)
      scalarDerivative S (fun q => (f q).re) p (X.val p) = rhs.re ∧
        scalarDerivative S (fun q => (f q).im) p (X.val p) = rhs.im

end Complex

variable {B : SmoothVectorBundle S r ι E}

/-- The metric-compatibility identity for either real pairing. -/
def IsMetricCompatible (C : Connection B) (g : (p : M) → LinearMap.BilinForm ℝ (E p)) :
    Prop :=
  ∀ (X : Field S) (s t : Section B) (p : M),
    scalarDerivative S (fun q => g q (s.val q) (t.val q)) p (X.val p) =
      g p ((C.cov X s).val p) (t.val p) + g p (s.val p) ((C.cov X t).val p)

/-- Curvature on smooth sections, with the convention of the source. -/
noncomputable abbrev bundleCurvature := @P202.CurvatureEquationsData.bundleCurvature

/-- Restrict a connection to an open set, acting on local fields and sections. -/
noncomputable def restrictConnection (C : Connection B) (U : Set M) (hU : IsOpen U)
    (X : LocalSection (tangentBundle S) U hU) (s : LocalSection B U hU) :
    LocalSection B U hU :=
  ⟨covOn C U hU X s, P202.Geometry.ConnectionForms.covOn_smooth B C U hU X s⟩

def IsParallelSection (C : Connection B) (s : Section B) : Prop :=
  ∀ X : Field S, C.cov X s = 0

/-- A subbundle uses adapted smooth local frames in the ambient bundle. -/
abbrev IsSmoothSubbundle := @SmoothManifolds.ConstantRankData.IsSmoothSubbundle

structure SmoothSubbundle (B : SmoothVectorBundle S r ι E) (d : ℕ) where
  fiber : (p : M) → Submodule ℝ (E p)
  smooth : IsSmoothSubbundle B d fiber

/-- Parallel subbundles are closed under covariant differentiation of
all smooth local sections by all smooth local vector fields. -/
def IsParallelSubbundle {d : ℕ} (C : Connection B) (D : SmoothSubbundle B d) : Prop :=
  ∀ (U : Set M) (hU : IsOpen U) (X : LocalSection (tangentBundle S) U hU)
    (s : LocalSection B U hU), (∀ p, s.val p ∈ D.fiber p.val) →
      ∀ p, (restrictConnection C U hU X s).val p ∈ D.fiber p.val

variable {r' : ℕ} {ι' : Type v'} {F : M → Type w'}
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r') F)]
  {B' : SmoothVectorBundle S r' ι' F}

/-- A smooth fiberwise linear map over the identity, on the actual total spaces. -/
abbrev SmoothBundleMap := @SmoothManifolds.ConstantRankData.SmoothBundleMorphism

/-- A smooth bundle map preserving the given real pairings on each fiber. -/
def IsFiberwiseIsometric (L : SmoothBundleMap B B')
    (g : (p : M) → LinearMap.BilinForm ℝ (E p))
    (g' : (p : M) → LinearMap.BilinForm ℝ (F p)) : Prop :=
  ∀ p x y, g' p (L.linearMap p x) (L.linearMap p y) = g p x y

/-- A bundle map sends smooth sections to smooth sections. -/
def mapBundleSection (L : SmoothBundleMap B B') (s : Section B) : Section B' :=
  ⟨fun p => L.linearMap p (s.val p), fun p =>
    SmoothManifolds.manifoldContDiffAt_comp
      B.totalManifold.smoothStructure.property.1.1 (s.property p) (L.smooth ⟨p, s.val p⟩)⟩

/-- A connection intertwiner commutes with covariant differentiation. -/
def IntertwinesConnection (L : SmoothBundleMap B B') (C : Connection B) (C' : Connection B') :
    Prop :=
  ∀ (X : Field S) (s : Section B), C'.cov X (mapBundleSection L s) = mapBundleSection L (C.cov X s)

/-- A Hermitian isometry is complex-linear and preserves the Hermitian pairing. -/
def IsHermitianIsometric {k l : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (l + l)) F)]
    {BE : SmoothVectorBundle S (k + k) ι E} {BF : SmoothVectorBundle S (l + l) ι' F}
    {JE : ComplexStructure BE} {JF : ComplexStructure BF}
    (L : SmoothBundleMap BE BF) (g : HermitianMetric JE) (g' : HermitianMetric JF) : Prop :=
  (∀ p x, L.linearMap p (JE.mulI p x) = JF.mulI p (L.linearMap p x)) ∧
    ∀ p x y, g'.form p (L.linearMap p x) (L.linearMap p y) = g.form p x y

/-- The real transition maps of a complex atlas commute with multiplication by i. -/
def ComplexLinearTransitions {k : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    (B : SmoothVectorBundle S (k + k) ι E) : Prop :=
  ∀ (i j : ι) (p : M), p ∈ B.baseSet i → p ∈ B.baseSet j →
    ∀ z : Euclidean (k + k),
      ((B.trivialization j) ⟨p, (B.trivialization i).symm p (modelI k z)⟩).2 =
        modelI k (((B.trivialization j) ⟨p, (B.trivialization i).symm p z⟩).2)
end Geo0702.BundleData

namespace Specs.Geo0702.Core.Bundles

set_option linter.checkUnivs false

open _root_.Geo0702.BundleData

abbrev RealBundleType := type_of% (@RealBundle)
noncomputable def RealBundleValue : RealBundleType := @RealBundle

abbrev BundleConnectionType := type_of% (@BundleConnection)
noncomputable def BundleConnectionValue : BundleConnectionType := @BundleConnection

abbrev pullbackBundleType := type_of% (@pullbackBundle)
noncomputable def pullbackBundleValue : pullbackBundleType := @pullbackBundle

abbrev EuclideanMetricType := type_of% (@EuclideanMetric)
noncomputable def EuclideanMetricValue : EuclideanMetricType := @EuclideanMetric

abbrev HasIndexType := type_of% (@HasIndex)
noncomputable def HasIndexValue : HasIndexType := @HasIndex

abbrev IndefiniteMetricType := type_of% (@IndefiniteMetric)
noncomputable def IndefiniteMetricValue : IndefiniteMetricType := @IndefiniteMetric

abbrev FixedSignaturePseudoMetricType := type_of% (@FixedSignaturePseudoMetric)
noncomputable def FixedSignaturePseudoMetricValue : FixedSignaturePseudoMetricType := @FixedSignaturePseudoMetric

abbrev IndefiniteMetric_toPseudoMetricType := type_of% (@IndefiniteMetric.toPseudoMetric)
noncomputable def IndefiniteMetric_toPseudoMetricValue : IndefiniteMetric_toPseudoMetricType := @IndefiniteMetric.toPseudoMetric

abbrev IndefiniteMetric_ofPseudoMetricType := type_of% (@IndefiniteMetric.ofPseudoMetric)
noncomputable def IndefiniteMetric_ofPseudoMetricValue : IndefiniteMetric_ofPseudoMetricType := @IndefiniteMetric.ofPseudoMetric

abbrev modelIType := type_of% (@modelI)
noncomputable def modelIValue : modelIType := @modelI

abbrev ComplexStructureType := type_of% (@ComplexStructure)
noncomputable def ComplexStructureValue : ComplexStructureType := @ComplexStructure

abbrev ComplexStructure_mulISectionType := type_of% (@ComplexStructure.mulISection)
noncomputable def ComplexStructure_mulISectionValue : ComplexStructure_mulISectionType := @ComplexStructure.mulISection

abbrev HermitianMetricType := type_of% (@HermitianMetric)
noncomputable def HermitianMetricValue : HermitianMetricType := @HermitianMetric

abbrev IsComplexConnectionType := type_of% (@IsComplexConnection)
noncomputable def IsComplexConnectionValue : IsComplexConnectionType := @IsComplexConnection

abbrev IsHermitianConnectionType := type_of% (@IsHermitianConnection)
noncomputable def IsHermitianConnectionValue : IsHermitianConnectionType := @IsHermitianConnection

abbrev IsMetricCompatibleType := type_of% (@IsMetricCompatible)
noncomputable def IsMetricCompatibleValue : IsMetricCompatibleType := @IsMetricCompatible

abbrev bundleCurvatureType := type_of% (@bundleCurvature)
noncomputable def bundleCurvatureValue : bundleCurvatureType := @bundleCurvature

abbrev restrictConnectionType := type_of% (@restrictConnection)
noncomputable def restrictConnectionValue : restrictConnectionType := @restrictConnection

abbrev IsParallelSectionType := type_of% (@IsParallelSection)
noncomputable def IsParallelSectionValue : IsParallelSectionType := @IsParallelSection

abbrev IsSmoothSubbundleType := type_of% (@IsSmoothSubbundle)
noncomputable def IsSmoothSubbundleValue : IsSmoothSubbundleType := @IsSmoothSubbundle

abbrev SmoothSubbundleType := type_of% (@SmoothSubbundle)
noncomputable def SmoothSubbundleValue : SmoothSubbundleType := @SmoothSubbundle

abbrev IsParallelSubbundleType := type_of% (@IsParallelSubbundle)
noncomputable def IsParallelSubbundleValue : IsParallelSubbundleType := @IsParallelSubbundle

abbrev SmoothBundleMapType := type_of% (@SmoothBundleMap)
noncomputable def SmoothBundleMapValue : SmoothBundleMapType := @SmoothBundleMap

abbrev IsFiberwiseIsometricType := type_of% (@IsFiberwiseIsometric)
noncomputable def IsFiberwiseIsometricValue : IsFiberwiseIsometricType := @IsFiberwiseIsometric

abbrev mapBundleSectionType := type_of% (@mapBundleSection)
noncomputable def mapBundleSectionValue : mapBundleSectionType := @mapBundleSection

abbrev IntertwinesConnectionType := type_of% (@IntertwinesConnection)
noncomputable def IntertwinesConnectionValue : IntertwinesConnectionType := @IntertwinesConnection

abbrev IsHermitianIsometricType := type_of% (@IsHermitianIsometric)
noncomputable def IsHermitianIsometricValue : IsHermitianIsometricType := @IsHermitianIsometric

universe u v w

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.ModelData

abbrev ComplexLinearTransitionsType := type_of% (@ComplexLinearTransitions)
def ComplexLinearTransitionsValue : ComplexLinearTransitionsType := @ComplexLinearTransitions

def ComplexTransitionsType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    {k : ℕ} [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} (_J : ComplexStructure B),
    ComplexLinearTransitions B

/-- The chart condition suffices to glue fiberwise multiplication by i. -/
def ComplexStructureOfTransitionsType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    {k : ℕ} [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E},
    ComplexLinearTransitions B → Nonempty (ComplexStructure B)

end Specs.Geo0702.Core.Bundles
