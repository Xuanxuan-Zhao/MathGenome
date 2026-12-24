import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Specs.YeChenExp.Mollify
open Base (planeArea)

abbrev Radius := {r : ℝ // 0 < r}

def bump (r : Radius) : ContDiffBump (0 : ℂ) :=
  ⟨r.val / 2, r.val, half_pos r.property, half_lt_self r.property⟩

def kernel (r : Radius) : ℂ → ℝ := (bump r).normed planeArea

def smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Radius) (u : ℂ → E) (z : ℂ) : E :=
  ∫ w, kernel r (z - w) • u w ∂planeArea

def smallRadii : Filter Radius := Filter.comap Subtype.val (𝓝 (0 : ℝ))

/-- The closed kernel support fits in the domain with room to spare. -/
def innerDomain (U : Set ℂ) (r : Radius) : Set ℂ :=
  {z | ∃ s : ℝ, r.val < s ∧ Metric.closedBall z s ⊆ U}

def localSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set ℂ) (r : Radius) (u : ℂ → E) : ℂ → E :=
  smooth r (U.indicator u)

def isOpen_innerDomain_type : Prop :=
  ∀ U r, IsOpen (innerDomain U r)

def eventually_subset_innerDomain_type : Prop :=
  ∀ {U K : Set ℂ}, IsOpen U → IsCompact K → K ⊆ U →
    ∀ᶠ r in smallRadii, K ⊆ innerDomain U r

def kernel_properties_type : Prop :=
  ∀ r, ContDiff ℝ ∞ (kernel r) ∧ (∀ z, 0 ≤ kernel r z) ∧
    tsupport (kernel r) = Metric.closedBall 0 r.val ∧ (∫ z, kernel r z ∂planeArea) = 1

def smooth_locally_integrable_type : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u : ℂ → 𝕜}, IsOpen U →
    LocallyIntegrableOn u U planeArea → ∀ r, ContDiffOn ℝ ∞ (localSmooth U r u) (innerDomain U r)

def smooth_after_cutoff_type : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U K : Set ℂ} {u : ℂ → 𝕜}, IsOpen U →
    LocallyIntegrableOn u U planeArea → IsCompact K → K ⊆ U →
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ EqOn χ 1 V) ∧
      (∀ r, ContDiff ℝ ∞ (smooth r (fun x => χ x • u x)) ∧
        HasCompactSupport (smooth r (fun x => χ x • u x))) ∧
      ∀ᶠ r in smallRadii, EqOn (smooth r (fun x => χ x • u x)) (localSmooth U r u) K

def tendsto_local_lp_type : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
    ∀ {U : Set ℂ} {u : ℂ → 𝕜}, IsOpen U →
      (∀ K, IsCompact K → K ⊆ U → MemLp u p (planeArea.restrict K)) →
      ∀ K, IsCompact K → K ⊆ U →
        Tendsto (fun r => eLpNorm (localSmooth U r u - u) p (planeArea.restrict K))
          smallRadii (𝓝 0)

def tendsto_uniformly_on_compacts_type : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u : ℂ → 𝕜}, IsOpen U →
    ContinuousOn u U → ∀ K, IsCompact K → K ⊆ U →
      TendstoUniformlyOn (fun r => localSmooth U r u) u smallRadii K

def ae_eq_of_tests_type : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u v : ℂ → 𝕜}, IsOpen U →
    LocallyIntegrableOn u U planeArea → LocallyIntegrableOn v U planeArea →
    (∀ φ : ℂ → 𝕜, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ w in U, u w * φ w ∂planeArea) = ∫ w in U, v w * φ w ∂planeArea) →
    u =ᵐ[planeArea.restrict U] v

def commute_weak_partial_type : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u v : ℂ → 𝕜} {e : ℂ},
    WeakData.HasWeakPartialOn U e u v → ∀ r z, z ∈ innerDomain U r →
      fderiv ℝ (localSmooth U r u) z e = localSmooth U r v z

def commute_weak_dz_type : Prop :=
  ∀ {U : Set ℂ} {u v : ℂ → ℂ},
    WeakData.HasWeakDzOn U u v → ∀ r z, z ∈ innerDomain U r →
      WeakData.wirtinger (fderiv ℝ (localSmooth U r u) z 1)
        (fderiv ℝ (localSmooth U r u) z Complex.I) = localSmooth U r v z

def commute_weak_dbar_type : Prop :=
  ∀ {U : Set ℂ} {u v : ℂ → ℂ},
    WeakData.HasWeakDbarOn U u v → ∀ r z, z ∈ innerDomain U r →
      WeakData.wirtingerBar (fderiv ℝ (localSmooth U r u) z 1)
        (fderiv ℝ (localSmooth U r u) z Complex.I) = localSmooth U r v z

def tendsto_local_w12_type : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u dx dy : ℂ → 𝕜},
    WeakData.HasWeakGradientOn U u dx dy → ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun r =>
        eLpNorm (localSmooth U r u - u) 2 (planeArea.restrict K) +
        eLpNorm ((fun z => fderiv ℝ (localSmooth U r u) z 1) - dx) 2 (planeArea.restrict K) +
        eLpNorm ((fun z => fderiv ℝ (localSmooth U r u) z Complex.I) - dy) 2 (planeArea.restrict K))
        smallRadii (𝓝 0)

abbrev Radius_type := Type
abbrev bump_type := Radius → ContDiffBump (0 : ℂ)
abbrev kernel_type := Radius → ℂ → ℝ
abbrev smooth_type := {E : Type*} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → Radius → (ℂ → E) → ℂ → E
abbrev smallRadii_type := Filter Radius
abbrev innerDomain_type := Set ℂ → Radius → Set ℂ
abbrev localSmooth_type := {E : Type*} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → Set ℂ → Radius → (ℂ → E) → ℂ → E

end Specs.YeChenExp.Mollify
