import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OperatorData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open TopologicalSpace MeasureTheory
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19

/-- Hausdorff smooth manifold without boundary, presented by a covering atlas.
Indices may repeat charts to accommodate local trivializations. -/
structure SmoothAtlas (n : ℕ) where
  Base : Type
  [top : TopologicalSpace Base]
  [hausdorff : T2Space Base]
  [paracompact : ParacompactSpace Base]
  Index : Type
  chart : Index → OpenPartialHomeomorph Base (E n)
  cover : ∀ x : Base, ∃ i, x ∈ (chart i).source
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun t => chart i ((chart j).symm t))
    ((chart j).target ∩ (chart j).symm ⁻¹' (chart i).source)

attribute [instance] SmoothAtlas.top SmoothAtlas.hausdorff SmoothAtlas.paracompact

abbrev patch : {n : ℕ} → (A : SmoothAtlas n) → A.Index → Opens (E n) :=
  fun A i => ⟨(A.chart i).target, (A.chart i).open_target⟩

def overlap : {n : ℕ} → (A : SmoothAtlas n) → A.Index → A.Index → Set (E n) :=
  fun A i j => (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source

/-- From j-coordinates to i-coordinates, used on overlap A i j. -/
def transition : {n : ℕ} → (A : SmoothAtlas n) → A.Index → A.Index → E n → E n :=
  fun A i j t => A.chart i ((A.chart j).symm t)

def absJacobian : {n : ℕ} → (E n → E n) → E n → ℝ :=
  fun F t => |LinearMap.det (fderiv ℝ F t).toLinearMap|

/-- D(F⁻¹)(F(t))ᵀ on the overlap. -/
def cotangentTransition : {n : ℕ} → (A : SmoothAtlas n) → A.Index → A.Index → E n → E n → E n :=
  fun A i j t ζ => ContinuousLinearMap.adjoint
    (fderiv ℝ (transition A j i) (transition A i j t)) ζ

/-- S i j t sends j-components to i-components at t in chart j.
The identity and cocycle imply the reverse change is inverse. -/
structure FrameBundle {n : ℕ} (A : SmoothAtlas n) (r : ℕ) where
  S : A.Index → A.Index → E n → Matrix (Fin r) (Fin r) ℂ
  smooth : ∀ i j a b, ContDiffOn ℝ ∞ (fun t => S i j t a b) (overlap A i j)
  unit : ∀ i t, t ∈ patch A i → S i i t = 1
  cocycle : ∀ i j k t, t ∈ overlap A j k → t ∈ overlap A i k →
    S i j (transition A j k t) * S j k t = S i k t

/-- Components on patch subtypes, so values outside the charts are immaterial. -/
structure BundleSection {n r : ℕ} {A : SmoothAtlas n} (B : FrameBundle A r) where
  val : (i : A.Index) → ↥(patch A i) → Fin r → ℂ
  glue : ∀ i j (t : ↥(patch A j)) (x : ↥(patch A i)),
    (A.chart i).symm x = (A.chart j).symm t →
    val i x = (B.S i j t).mulVec (val j t)

def SmoothSection : {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → BundleSection B → Prop :=
  fun {n _} {A} {_} u => ∀ i a, ∃ f : E n → ℂ, ContDiffOn ℝ ∞ f (patch A i : Set _) ∧
    ∀ x : ↥(patch A i), f x = u.val i x a

/-- Pull an i-test density back to j-coordinates, including the frame
coefficient. Require a genuine compact test with the prescribed zero extension. -/
structure DistributionSection {n r : ℕ} {A : SmoothAtlas n} (B : FrameBundle A r) where
  val : (i : A.Index) → Fin r → DistributionSpace (patch A i)
  glue : ∀ i j a (φ : TestSpace (patch A i)), tsupport φ ⊆ overlap A j i →
    ∃ ψ : Fin r → TestSpace (patch A j),
      (∀ b, ⇑(ψ b) = (overlap A i j).indicator (fun t =>
        B.S i j t a b * φ (transition A i j t) * (absJacobian (transition A i j) t : ℂ))) ∧
      val i a φ = ∑ b, val j b (ψ b)

def RepresentsSection : {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → BundleSection B → DistributionSection B → Prop :=
  fun {n _} {A} {_} u v => ∀ i a (φ : TestSpace (patch A i)),
    ∃ f : E n → ℂ, (∀ x : ↥(patch A i), f x = u.val i x a) ∧
      Integrable (fun x => f x * φ x) (euclideanVolume n) ∧
      v.val i a φ = testPairing f φ

structure PositiveDensity {n : ℕ} (A : SmoothAtlas n) where
  weight : A.Index → E n → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (weight i) (patch A i : Set _)
  positive : ∀ i t, t ∈ patch A i → 0 < weight i t
  glue : ∀ i j t, t ∈ overlap A i j →
    weight j t = weight i (transition A i j t) * absJacobian (transition A i j) t

/-- The new coefficient is the old one times the square root Jacobian.
Tensoring with this line works also for distribution sections and kernels. -/
def IsHalfDensityTwist : {n r : ℕ} → {A : SmoothAtlas n} → FrameBundle A r → FrameBundle A r → Prop :=
  fun {_ _} {A} B H => ∀ i j t, t ∈ overlap A i j →
    H.S j i (transition A i j t) =
      (Real.sqrt (absJacobian (transition A i j) t) : ℂ) • B.S j i (transition A i j t)

def IsScalarBundle : {n : ℕ} → {A : SmoothAtlas n} → FrameBundle A 1 → Prop :=
  fun {_} {A} B => ∀ i j t, t ∈ overlap A i j → B.S i j t = 1

/-- Local Hermitian form, linear in the first argument. -/
def fiberPair : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) → (Fin r → ℂ) → ℂ :=
  fun G u v => ∑ a, conj (v a) * (G.mulVec u) a

structure HermitianMetric {n r : ℕ} {A : SmoothAtlas n} (B : FrameBundle A r) where
  gram : A.Index → E n → Matrix (Fin r) (Fin r) ℂ
  smooth : ∀ i a b, ContDiffOn ℝ ∞ (fun t => gram i t a b) (patch A i : Set _)
  hermitian : ∀ i t, t ∈ patch A i → ∀ a b, gram i t a b = conj (gram i t b a)
  positive : ∀ i t, t ∈ patch A i → ∀ v, v ≠ 0 → 0 < (fiberPair (gram i t) v v).re
  glue : ∀ i j t, t ∈ overlap A i j → ∀ v w,
    fiberPair (gram j t) v w = fiberPair (gram i (transition A i j t))
      ((B.S i j t).mulVec v) ((B.S i j t).mulVec w)

/-- A finite atlas with subordinate nonnegative smooth partition. -/
structure FiniteLocalization {n : ℕ} (A : SmoothAtlas n) where
  count : ℕ
  idx : Fin count → A.Index
  cut : (k : Fin count) → TestSpace (patch A (idx k))
  nonneg : ∀ k t, (cut k t).im = 0 ∧ 0 ≤ (cut k t).re
  unity : ∀ x : A.Base, (∑ k, ((A.chart (idx k)).source.indicator
    (fun y => cut k (A.chart (idx k) y))) x) = 1

def memManifoldLocalSobolev : {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → ℝ → DistributionSection B → Prop :=
  fun s u => ∀ i a, memLocalSobolev s (u.val i a)

abbrev ManifoldLocalSobolev : {n r : ℕ} → {A : SmoothAtlas n} → FrameBundle A r → ℝ → Type :=
  fun B s => {u : DistributionSection B // memManifoldLocalSobolev s u}

abbrev ClosedSobolev : {n r : ℕ} → {A : SmoothAtlas n} → [CompactSpace A.Base] → FrameBundle A r → ℝ → Type :=
  fun B s => ManifoldLocalSobolev B s

def closedSobolevNorm : {n r : ℕ} → {A : SmoothAtlas n} → [CompactSpace A.Base] → {B : FrameBundle A r} → {s : ℝ} → FiniteLocalization A → ClosedSobolev B s → ℝ :=
  fun {_ _} {_} [_] {_} {s} L u => Real.sqrt (∑ k, ∑ a,
    (localSobolevSeminorm s (L.cut k) (u.val.val (L.idx k) a)) ^ 2)

/-- Zero extension for integration with a chart cutoff. -/
def chartValue : {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → BundleSection B → A.Index → E n → Fin r → ℂ :=
  fun {_ _} {A} {_} u i t => by
    classical
    exact if h : t ∈ patch A i then u.val i ⟨t,h⟩ else 0

/-- Pairing on integrable products, in particular smooth sections on closed M. -/
def hermitianPairing : {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → FiniteLocalization A → HermitianMetric B → PositiveDensity A → BundleSection B → BundleSection B → ℂ :=
  fun {n _} {_} {_} L G μ u v => ∑ k, ∫ t,
    L.cut k t * fiberPair (G.gram (L.idx k) t) (chartValue u (L.idx k) t)
      (chartValue v (L.idx k) t) * (μ.weight (L.idx k) t : ℂ) ∂euclideanVolume n

abbrev rectangle : {n m : ℕ} → Opens (E n) → Opens (E m) → Opens (E n × E m) :=
  fun U V => ⟨(U : Set _) ×ˢ (V : Set _), U.isOpen.prod V.isOpen⟩

abbrev RectangleTest : {n m : ℕ} → Opens (E n) → Opens (E m) → Type :=
  fun U V => TestFunction (rectangle U V) ℂ ⊤

def productTest : {n m : ℕ} → {U : Opens (E n)} → {V : Opens (E m)} → TestSpace U → TestSpace V → RectangleTest U V :=
  fun {n m} {U V} v u => by
    let f := fun z : E n × E m => v z.1 * u z.2
    have hs : tsupport f ⊆ tsupport v ×ˢ tsupport u := by
      apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
      intro z hz
      change v z.1 * u z.2 ≠ 0 at hz
      exact ⟨subset_tsupport v (left_ne_zero_of_mul hz),
        subset_tsupport u (right_ne_zero_of_mul hz)⟩
    exact ⟨f, (v.contDiff.comp contDiff_fst).mul (u.contDiff.comp contDiff_snd),
      (IsCompact.prod v.hasCompactSupport u.hasCompactSupport).of_isClosed_subset
        (isClosed_tsupport f) hs,
      hs.trans (Set.prod_mono v.tsupport_subset u.tsupport_subset)⟩

/-- K in Hom(input,output) with density in the input variable.
When transporting the test from (i,j) to (k,l), the input density
absorbs the input change of volume. Only the output Jacobian remains.
Half-density operators use twisted frames in both arguments. -/
structure BundleKernel {n m p q : ℕ} {X : SmoothAtlas n} {Y : SmoothAtlas m}
    (D : FrameBundle Y q) (R : FrameBundle X p) where
  val : (i : X.Index) → (j : Y.Index) → Fin p → Fin q →
    RectangleTest (patch X i) (patch Y j) →L[ℂ] ℂ
  glue : ∀ i j k l a b (φ : RectangleTest (patch X i) (patch Y j)),
    tsupport φ ⊆ overlap X k i ×ˢ overlap Y l j →
    ∃ ψ : Fin p → Fin q → RectangleTest (patch X k) (patch Y l),
      (∀ c d, ⇑(ψ c d) = (overlap X i k ×ˢ overlap Y j l).indicator (fun z =>
        R.S i k z.1 a c * D.S l j (transition Y j l z.2) d b *
        φ (transition X i k z.1, transition Y j l z.2) *
        (absJacobian (transition X i k) z.1 : ℂ))) ∧
      val i j a b φ = ∑ c, ∑ d, val k l c d (ψ c d)

def bundleKernelAction : {n m p q : ℕ} → {X : SmoothAtlas n} → {Y : SmoothAtlas m} → {D : FrameBundle Y q} → {R : FrameBundle X p} → BundleKernel D R → (i : X.Index) → (j : Y.Index) → (Fin q → TestSpace (patch Y j)) → (Fin p → TestSpace (patch X i)) → ℂ :=
  fun K i j u v => ∑ a, ∑ b, K.val i j a b (productTest (v a) (u b))

def BundleSmoothOffDiagonal : {n p q : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A q} → {R : FrameBundle A p} → BundleKernel D R → Prop :=
  fun {n _ _} {A} {_ _} K => ∀ i j a b,
    let W := {z : E n × E n | z ∈ rectangle (patch A i) (patch A j) ∧
      (A.chart i).symm z.1 ≠ (A.chart j).symm z.2}
    ∃ f : E n × E n → ℂ, ContDiffOn ℝ ∞ f W ∧
      ∀ φ : RectangleTest (patch A i) (patch A j), tsupport φ ⊆ W →
        K.val i j a b φ = ∫ z, f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n)

def diagonalKernel : {n p q : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A q} → {R : FrameBundle A p} → BundleKernel D R → (i : A.Index) → MatrixKernel (patch A i) p q :=
  fun K i a b => K.val i i a b

def IsBundlePsi : {n p q : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A q} → {R : FrameBundle A p} → ℝ → BundleKernel D R → Prop :=
  fun m K => BundleSmoothOffDiagonal K ∧ ∀ i, EntrywiseKernel (IsPsi m) (diagonalKernel K i)

def IsClassicalBundlePsi : {n p q : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A q} → {R : FrameBundle A p} → ℝ → BundleKernel D R → Prop :=
  fun m K => BundleSmoothOffDiagonal K ∧ ∀ i, EntrywiseKernel (IsClassicalPsi m) (diagonalKernel K i)

/-- An integrable pairing on a possibly noncompact manifold, computed with
a locally finite partition into compactly supported chart cutoffs. -/
def HasHermitianPairing : {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → HermitianMetric B → PositiveDensity A → BundleSection B → BundleSection B → ℂ → Prop :=
  fun {n _} {A} {_} G μ u v c =>
    ∃ (I : Type) (idx : I → A.Index) (χ : (k : I) → TestSpace (patch A (idx k))),
      let w := fun k => (A.chart (idx k)).source.indicator (fun y => χ k (A.chart (idx k) y))
      let f := fun k t => χ k t * fiberPair (G.gram (idx k) t)
        (chartValue u (idx k) t) (chartValue v (idx k) t) * (μ.weight (idx k) t : ℂ)
      LocallyFinite (fun k => tsupport (w k)) ∧
      (∀ k t, (χ k t).im = 0 ∧ 0 ≤ (χ k t).re) ∧
      (∀ x, HasSum (fun k => w k x) 1) ∧
      (∀ k, Integrable (f k) (euclideanVolume n)) ∧
      Summable (fun k => ∫ t, ‖f k t‖ ∂euclideanVolume n) ∧
      HasSum (fun k => ∫ t, f k t ∂euclideanVolume n) c

/-- A covector at x in all charts containing x. -/
structure AtlasCovector {n : ℕ} (A : SmoothAtlas n) (x : A.Base) where
  coord : (i : A.Index) → x ∈ (A.chart i).source → E n
  glue : ∀ i j hi hj, coord i hi = cotangentTransition A i j (A.chart j x) (coord j hj)

/-- Support on the base product, using vanishing of all entries in a
neighborhood in local coordinates. -/
def bundleKernelSupport : {n m p q : ℕ} → {X : SmoothAtlas n} → {Y : SmoothAtlas m} → {D : FrameBundle Y q} → {R : FrameBundle X p} → BundleKernel D R → Set (X.Base × Y.Base) :=
  fun {n m _ _} {X Y} {_ _} K => {z | ¬ ∃ i j, ∃ (W : Set (E n × E m)),
    z.1 ∈ (X.chart i).source ∧ z.2 ∈ (Y.chart j).source ∧ IsOpen W ∧
    (X.chart i z.1, Y.chart j z.2) ∈ W ∧ W ⊆ rectangle (patch X i) (patch Y j) ∧
    ∀ a b (φ : RectangleTest (patch X i) (patch Y j)), tsupport φ ⊆ W → K.val i j a b φ = 0}

def BundleProperlySupported : {n m p q : ℕ} → {X : SmoothAtlas n} → {Y : SmoothAtlas m} → {D : FrameBundle Y q} → {R : FrameBundle X p} → BundleKernel D R → Prop :=
  fun {_ _ _ _} {X Y} {_ _} K =>
    (∀ C : Set X.Base, IsCompact C → IsCompact (bundleKernelSupport K ∩ Prod.fst ⁻¹' C)) ∧
    (∀ C : Set Y.Base, IsCompact C → IsCompact (bundleKernelSupport K ∩ Prod.snd ⁻¹' C))

abbrev Expected.SmoothAtlasValue : ℕ → Type 1 := @SmoothAtlas

abbrev Expected.FrameBundleValue : {n : ℕ} → SmoothAtlas n → ℕ → Type := @FrameBundle

abbrev Expected.BundleSectionValue : {n r : ℕ} → {A : SmoothAtlas n} → FrameBundle A r → Type := @BundleSection

abbrev Expected.DistributionSectionValue : {n r : ℕ} → {A : SmoothAtlas n} → FrameBundle A r → Type := @DistributionSection

abbrev Expected.PositiveDensityValue : {n : ℕ} → SmoothAtlas n → Type := @PositiveDensity

abbrev Expected.HermitianMetricValue : {n r : ℕ} → {A : SmoothAtlas n} → FrameBundle A r → Type := @HermitianMetric

abbrev Expected.FiniteLocalizationValue : {n : ℕ} → SmoothAtlas n → Type := @FiniteLocalization

abbrev Expected.BundleKernelValue : {n m p q : ℕ} → {X : SmoothAtlas n} → {Y : SmoothAtlas m} → FrameBundle Y q → FrameBundle X p → Type := @BundleKernel

abbrev Expected.AtlasCovectorValue : {n : ℕ} → (A : SmoothAtlas n) → A.Base → Type := @AtlasCovector

def Expected.patchType := {n : ℕ} → (A : SmoothAtlas n) → A.Index → Opens (E n)

def Expected.overlapType := {n : ℕ} → (A : SmoothAtlas n) → A.Index → A.Index → Set (E n)

def Expected.transitionType := {n : ℕ} → (A : SmoothAtlas n) → A.Index → A.Index → E n → E n

def Expected.absJacobianType := {n : ℕ} → (E n → E n) → E n → ℝ

def Expected.cotangentTransitionType := {n : ℕ} → (A : SmoothAtlas n) → A.Index → A.Index → E n → E n → E n

def Expected.SmoothSectionType := {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → BundleSection B → Prop

def Expected.RepresentsSectionType := {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → BundleSection B → DistributionSection B → Prop

def Expected.IsHalfDensityTwistType := {n r : ℕ} → {A : SmoothAtlas n} → FrameBundle A r → FrameBundle A r → Prop

def Expected.IsScalarBundleType := {n : ℕ} → {A : SmoothAtlas n} → FrameBundle A 1 → Prop

def Expected.fiberPairType := {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) → (Fin r → ℂ) → ℂ

def Expected.memManifoldLocalSobolevType := {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → ℝ → DistributionSection B → Prop

def Expected.ManifoldLocalSobolevType := {n r : ℕ} → {A : SmoothAtlas n} → FrameBundle A r → ℝ → Type

def Expected.ClosedSobolevType := {n r : ℕ} → {A : SmoothAtlas n} → [CompactSpace A.Base] → FrameBundle A r → ℝ → Type

def Expected.closedSobolevNormType := {n r : ℕ} → {A : SmoothAtlas n} → [CompactSpace A.Base] → {B : FrameBundle A r} → {s : ℝ} → FiniteLocalization A → ClosedSobolev B s → ℝ

def Expected.chartValueType := {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → BundleSection B → A.Index → E n → Fin r → ℂ

def Expected.hermitianPairingType := {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → FiniteLocalization A → HermitianMetric B → PositiveDensity A → BundleSection B → BundleSection B → ℂ

def Expected.rectangleType := {n m : ℕ} → Opens (E n) → Opens (E m) → Opens (E n × E m)

def Expected.RectangleTestType := {n m : ℕ} → Opens (E n) → Opens (E m) → Type

def Expected.productTestType := {n m : ℕ} → {U : Opens (E n)} → {V : Opens (E m)} → TestSpace U → TestSpace V → RectangleTest U V

def Expected.bundleKernelActionType := {n m p q : ℕ} → {X : SmoothAtlas n} → {Y : SmoothAtlas m} → {D : FrameBundle Y q} → {R : FrameBundle X p} → BundleKernel D R → (i : X.Index) → (j : Y.Index) → (Fin q → TestSpace (patch Y j)) → (Fin p → TestSpace (patch X i)) → ℂ

def Expected.BundleSmoothOffDiagonalType := {n p q : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A q} → {R : FrameBundle A p} → BundleKernel D R → Prop

def Expected.diagonalKernelType := {n p q : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A q} → {R : FrameBundle A p} → BundleKernel D R → (i : A.Index) → MatrixKernel (patch A i) p q

def Expected.IsBundlePsiType := {n p q : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A q} → {R : FrameBundle A p} → ℝ → BundleKernel D R → Prop

def Expected.IsClassicalBundlePsiType := {n p q : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A q} → {R : FrameBundle A p} → ℝ → BundleKernel D R → Prop

def Expected.HasHermitianPairingType := {n r : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A r} → HermitianMetric B → PositiveDensity A → BundleSection B → BundleSection B → ℂ → Prop

def Expected.bundleKernelSupportType := {n m p q : ℕ} → {X : SmoothAtlas n} → {Y : SmoothAtlas m} → {D : FrameBundle Y q} → {R : FrameBundle X p} → BundleKernel D R → Set (X.Base × Y.Base)

def Expected.BundleProperlySupportedType := {n m p q : ℕ} → {X : SmoothAtlas n} → {Y : SmoothAtlas m} → {D : FrameBundle Y q} → {R : FrameBundle X p} → BundleKernel D R → Prop

def Expected.SmoothAtlasType := ℕ → Type 1

def Expected.FrameBundleType := {n : ℕ} → SmoothAtlas n → ℕ → Type

def Expected.BundleSectionType := {n r : ℕ} → {A : SmoothAtlas n} → FrameBundle A r → Type

def Expected.DistributionSectionType := {n r : ℕ} → {A : SmoothAtlas n} → FrameBundle A r → Type

def Expected.PositiveDensityType := {n : ℕ} → SmoothAtlas n → Type

def Expected.HermitianMetricType := {n r : ℕ} → {A : SmoothAtlas n} → FrameBundle A r → Type

def Expected.FiniteLocalizationType := {n : ℕ} → SmoothAtlas n → Type

def Expected.BundleKernelType := {n m p q : ℕ} → {X : SmoothAtlas n} → {Y : SmoothAtlas m} → FrameBundle Y q → FrameBundle X p → Type

def Expected.AtlasCovectorType := {n : ℕ} → (A : SmoothAtlas n) → A.Base → Type

end JointExpansions.AN19
