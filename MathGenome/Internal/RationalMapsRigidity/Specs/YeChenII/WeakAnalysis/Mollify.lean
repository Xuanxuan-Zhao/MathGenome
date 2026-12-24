import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.MollifySpec

open DiskSpec QcSpec

abbrev radius := {r : ℝ // 0 < r}

def rawKernel (r : radius) (z : ℂ) : ℝ :=
  Real.smoothTransition ((r.1 ^ 2 - Complex.normSq z) / (r.1 ^ 2 / 2))

def kernel (r : radius) (z : ℂ) : ℝ :=
  rawKernel r z / (∫ w, rawKernel r w ∂planeArea)

def smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : radius) (u : ℂ → E) (z : ℂ) : E :=
  ∫ w, kernel r (z - w) • u w ∂planeArea

def cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : ℂ → ℝ) (u : ℂ → E) : ℂ → E := fun x => χ x • u x

def SmallRadii : Filter radius := Filter.comap Subtype.val (𝓝 (0 : ℝ))

/-- Points where the closed kernel support fits with room to spare in the domain. -/
def interior (U : Set ℂ) (r : radius) : Set ℂ :=
  {z | ∃ s : ℝ, r.1 < s ∧ Metric.closedBall z s ⊆ U}

/-- The formula uses zero extension. Local smoothness holds wherever the kernel fits. -/
def localized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set ℂ) (r : radius) (u : ℂ → E) : ℂ → E := smooth r (U.indicator u)

def kernel_properties : Prop :=
  ∀ r, ContDiff ℝ ∞ (kernel r) ∧ (∀ z, 0 ≤ kernel r z) ∧
    (∀ z w, ‖z‖ = ‖w‖ → kernel r z = kernel r w) ∧
    tsupport (kernel r) ⊆ Metric.closedBall 0 r.1 ∧
    (∫ z, kernel r z ∂planeArea) = 1

def exists_cutoff : Prop :=
  ∀ {K U : Set ℂ}, IsCompact K → IsOpen U → K ⊆ U →
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ EqOn χ 1 V)

def translation_tendsto : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞}, 1 ≤ p → p < (⊤ : ℝ≥0∞) →
    ∀ {u : ℂ → 𝕜}, MemLp u p planeArea →
      Tendsto (fun h : ℂ => eLpNorm (fun z => u (z-h) - u z) p planeArea) (𝓝 0) (𝓝 0)

def smooth_locally_integrable : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u : ℂ → 𝕜}, IsOpen U →
    LocallyIntegrableOn u U planeArea → ∀ r, ContDiffOn ℝ ∞ (localized U r u) (interior U r)

/-- On a compact subset of an open domain, the local convolution agrees with a globally
smooth compactly supported convolution of a smoothly cut off input. -/
def smooth_after_cutoff : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U K : Set ℂ} {u : ℂ → 𝕜}, IsOpen U →
    LocallyIntegrableOn u U planeArea → IsCompact K → K ⊆ U →
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ EqOn χ 1 V) ∧
      (∀ r, ContDiff ℝ ∞ (smooth r (cutoff χ u)) ∧ HasCompactSupport (smooth r (cutoff χ u))) ∧
      ∀ᶠ r in SmallRadii, EqOn (smooth r (cutoff χ u)) (localized U r u) K

def commute_weak_partial : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u v : ℂ → 𝕜} {e : ℂ},
    HasWeakPartial U e u v → ∀ r z, z ∈ interior U r →
      planePartial e (localized U r u) z = localized U r v z

def iterPartial {𝕜 : Type} [RCLike 𝕜] : List ℂ → (ℂ → 𝕜) → ℂ → 𝕜
  | [], u => u
  | e :: es, u => planePartial e (iterPartial es u)

/-- Integrate a test against the Jordan positive and negative parts on the given set. -/
def signedIntegralOn (U : Set ℂ) (ν : SignedMeasure ℂ) (f : ℂ → ℝ) : ℝ :=
  (∫ w in U, f w ∂ν.toJordanDecomposition.posPart) -
    (∫ w in U, f w ∂ν.toJordanDecomposition.negPart)

def smooth_measure (U : Set ℂ) (r : radius) (ν : SignedMeasure ℂ) (z : ℂ) : ℝ :=
  signedIntegralOn U ν (fun w => kernel r (z-w))

def commute_measure_derivative : Prop :=
  ∀ {U : Set ℂ} {u : ℂ → ℝ} {ν : SignedMeasure ℂ} {es : List ℂ},
    IsOpen U → LocallyIntegrableOn u U planeArea →
    (∀ φ : PlaneTest (⊤ : Opens ℂ) ℝ, tsupport (φ : ℂ → ℝ) ⊆ U →
      signedIntegralOn U ν φ = (-1 : ℝ)^es.length * planeTestPairing U u (iterPartial es φ)) →
    ∀ r z, z ∈ interior U r →
      iterPartial es (localized U r u) z = smooth_measure U r ν z

def commute_measure_laplacian : Prop :=
  ∀ {U : Set ℂ} {u : ℂ → ℝ} {ν : SignedMeasure ℂ},
    IsOpen U → LocallyIntegrableOn u U planeArea →
    (∀ φ : PlaneTest (⊤ : Opens ℂ) ℝ, tsupport (φ : ℂ → ℝ) ⊆ U →
      signedIntegralOn U ν φ = planeTestPairing U u
        (iterPartial [1, 1] φ + iterPartial [Complex.I, Complex.I] φ)) →
    ∀ r z, z ∈ interior U r →
      iterPartial [1, 1] (localized U r u) z +
        iterPartial [Complex.I, Complex.I] (localized U r u) z =
          smooth_measure U r ν z

def smooth_measure_contDiff : Prop :=
  ∀ U r (ν : SignedMeasure ℂ), ContDiff ℝ ∞ (smooth_measure U r ν)

def smooth_measure_bound : Prop :=
  ∀ U r (ν : SignedMeasure ℂ), Integrable (smooth_measure U r ν) planeArea ∧
    (∫ z, ‖smooth_measure U r ν z‖ ∂planeArea) ≤ (ν.totalVariation U).toReal

def tendsto_local_lp : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞}, 1 ≤ p → p < (⊤ : ℝ≥0∞) →
    ∀ {U : Set ℂ} {u : ℂ → 𝕜}, IsOpen U →
      (∀ K, IsCompact K → K ⊆ U → MemLp u p (planeArea.restrict K)) →
      ∀ K, IsCompact K → K ⊆ U →
        Tendsto (fun r => eLpNorm (localized U r u - u) p (planeArea.restrict K))
          SmallRadii (𝓝 0)

def tendsto_local_w12 : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u dx dy : ℂ → 𝕜},
    HasW12Derivatives U u dx dy → ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun r =>
        eLpNorm (localized U r u - u) 2 (planeArea.restrict K) +
        eLpNorm (planePartial 1 (localized U r u) - dx) 2 (planeArea.restrict K) +
        eLpNorm (planePartial Complex.I (localized U r u) - dy) 2 (planeArea.restrict K))
        SmallRadii (𝓝 0)

def tendsto_uniformly_on_compacts : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u : ℂ → 𝕜}, IsOpen U →
    ContinuousOn u U → ∀ K, IsCompact K → K ⊆ U →
      TendstoUniformlyOn (fun r => localized U r u) u SmallRadii K

def approximates_bounded_coefficient : Prop :=
  ∀ {β : ℂ → ℂ} {k : ℝ}, AEStronglyMeasurable β planeArea → 0 ≤ k →
    (∀ᵐ z ∂planeArea, ‖β z‖ ≤ k) →
    ∃ βs : ℕ → ℂ → ℂ,
      (∀ j, ContDiff ℝ ∞ (βs j) ∧ HasCompactSupport (βs j) ∧ ∀ z, ‖βs j z‖ ≤ k) ∧
      (∀ᵐ z ∂planeArea, Tendsto (fun j => βs j z) atTop (𝓝 (β z)))

def dense_plane_tests : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] (U : Opens ℂ) {u : ℂ → 𝕜},
    MemLp u 2 (planeArea.restrict U) → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ φ : PlaneTest U 𝕜, eLpNorm (u - (φ : ℂ → 𝕜)) 2 (planeArea.restrict U) < ε

def ae_eq_of_tests : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u v : ℂ → 𝕜}, IsOpen U →
    LocallyIntegrableOn u U planeArea → LocallyIntegrableOn v U planeArea →
    (∀ φ : PlaneTest (⊤ : Opens ℂ) 𝕜, tsupport (φ : ℂ → 𝕜) ⊆ U →
      planeTestPairing U u φ = planeTestPairing U v φ) →
    u =ᵐ[planeArea.restrict U] v

def sphere_partition : Prop :=
  ∀ {n : ℕ} (V : Fin n → Set S) (c : Fin n → SphereCoordinate),
    (∀ i, IsOpen (V i)) → (⋃ i, V i) = univ →
    (∀ i, V i ⊆ (sphereCoordinate (c i)).source) →
    ∃ χ : Fin n → S → ℝ,
      (∀ i, tsupport (χ i) ⊆ V i ∧ ∀ x, 0 ≤ χ i x) ∧
      (∀ x, ∑ i, χ i x = 1) ∧
      ∀ i d, ContDiffOn ℝ ∞ (χ i ∘ (sphereCoordinate d).symm) (sphereCoordinate d).target

end YeChenII.MollifySpec
