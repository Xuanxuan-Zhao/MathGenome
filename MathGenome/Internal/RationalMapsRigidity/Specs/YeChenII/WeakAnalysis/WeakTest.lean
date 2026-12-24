import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

open Filter MeasureTheory Set TopologicalSpace WithLp
open scoped ENNReal Topology ContDiff

noncomputable section

namespace YeChenII.WeakTestSpec

open DiskSpec QcSpec

abbrev PlaneL2 (𝕜 : Type) [RCLike 𝕜] (U : Set ℂ) :=
  Lp 𝕜 2 (planeArea.restrict U)

/-- The norm of a tuple of derivatives is the square root of the sum of their
squared L² norms. -/
abbrev GradientL2 (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (U : Set ℂ) :=
  PiLp 2 (fun _ : ι => PlaneL2 𝕜 U)

def testL2 {𝕜 : Type} [RCLike 𝕜] {U : Opens ℂ} (φ : PlaneTest U 𝕜) :
    PlaneL2 𝕜 U :=
  (show MemLp (φ : ℂ → 𝕜) 2 (planeArea.restrict U) by
    unfold planeArea
    exact φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ

def vectorTestL2 {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {U : Opens ℂ}
    (φ : ι → PlaneTest U 𝕜) : GradientL2 𝕜 ι U :=
  toLp 2 (fun i => testL2 (φ i))

def gradientPairing {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {U : Set ℂ}
    (g t : GradientL2 𝕜 ι U) : 𝕜 :=
  ∑ i, planeTestPairing U (g i) (t i)

def bounded_test : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] (U : Opens ℂ) (e : ℂ) (u : ℂ → 𝕜) (C : ℝ),
    0 ≤ C → LocallyIntegrableOn u U planeArea →
    (∀ φ : PlaneTest U 𝕜, ‖planeTestPairing U u (planePartial e φ)‖ ≤ C * ‖testL2 φ‖) →
    ∃ g : PlaneL2 𝕜 U, HasWeakPartial U e u g ∧ ‖g‖ ≤ C

def bounded_vector_test : Prop :=
  ∀ {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] (U : Opens ℂ)
    (e : ι → ℂ) (u : ℂ → 𝕜) (C : ℝ),
    0 ≤ C → LocallyIntegrableOn u U planeArea →
    (∀ φ : ι → PlaneTest U 𝕜,
      ‖∑ i, planeTestPairing U u (planePartial (e i) (φ i))‖ ≤ C * ‖vectorTestL2 φ‖) →
    ∃ g : GradientL2 𝕜 ι U, (∀ i, HasWeakPartial U (e i) u (g i)) ∧ ‖g‖ ≤ C

/-- Weak compactness and the quantitative norm bound on a single open subdomain
where the functions already converge in L². -/
def gradient_limit : Prop :=
  ∀ {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] (V : Opens ℂ) (e : ι → ℂ)
    (u : ℕ → PlaneL2 𝕜 V) (v : PlaneL2 𝕜 V)
    (g : ℕ → GradientL2 𝕜 ι V) (C : ℝ),
    0 ≤ C → Tendsto u atTop (𝓝 v) →
    (∀ n i, HasWeakPartial V (e i) (u n) (g n i)) → (∀ n, ‖g n‖ ≤ C) →
    ∃ d : GradientL2 𝕜 ι V, (∀ i, HasWeakPartial V (e i) v (d i)) ∧
      (∀ t : GradientL2 𝕜 ι V,
        Tendsto (fun n => gradientPairing (g n) t) atTop (𝓝 (gradientPairing d t))) ∧
      ‖d‖ ≤ liminf (fun n => ‖g n‖) atTop

/-- Apply local L² convergence on the compact closure of a smaller domain. -/
def local_gradient_limit : Prop :=
  ∀ {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] (U V : Opens ℂ) (e : ι → ℂ)
    (u : ℕ → ℂ → 𝕜) (v : ℂ → 𝕜)
    (g : ℕ → GradientL2 𝕜 ι V) (C : ℝ),
    IsCompact (closure (V : Set ℂ)) → closure (V : Set ℂ) ⊆ U →
    (∀ n, PlaneLocallyL2 U (u n)) → PlaneLocallyL2 U v →
    (∀ K : Set ℂ, IsCompact K → K ⊆ U →
      Tendsto (fun n => eLpNorm (u n - v) 2 (planeArea.restrict K)) atTop (𝓝 0)) →
    0 ≤ C → (∀ n i, HasWeakPartial V (e i) (u n) (g n i)) →
    (∀ n, ‖g n‖ ≤ C) →
    ∃ d : GradientL2 𝕜 ι V, (∀ i, HasWeakPartial V (e i) v (d i)) ∧
      (∀ t : GradientL2 𝕜 ι V,
        Tendsto (fun n => gradientPairing (g n) t) atTop (𝓝 (gradientPairing d t))) ∧
      ‖d‖ ≤ liminf (fun n => ‖g n‖) atTop

/-- Real metric factors are evaluated on a fixed compact chart set. The pairing
and lower bound also apply when the factors include square roots of localization
weights. -/
def weighted_gradient_limit : Prop :=
  ∀ {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] (V K : Set ℂ) (g : ℕ → GradientL2 𝕜 ι V)
    (d : GradientL2 𝕜 ι V) (C : ℝ) (a : ℕ → ℂ → ℝ) (b : ℂ → ℝ),
    MeasurableSet V → V ⊆ K → IsCompact K → (∀ n, ContinuousOn (a n) K) → ContinuousOn b K →
    TendstoUniformlyOn a b atTop K →
    (∀ n, ‖g n‖ ≤ C) →
    (∀ t : GradientL2 𝕜 ι V,
      Tendsto (fun n => gradientPairing (g n) t) atTop (𝓝 (gradientPairing d t))) →
    ∃ (h : ℕ → GradientL2 𝕜 ι V) (k : GradientL2 𝕜 ι V),
      (∀ n i, ∀ᵐ z ∂(planeArea.restrict V), h n i z = a n z • g n i z) ∧
      (∀ i, ∀ᵐ z ∂(planeArea.restrict V), k i z = b z • d i z) ∧
      (∀ t : GradientL2 𝕜 ι V,
        Tendsto (fun n => gradientPairing (h n) t) atTop (𝓝 (gradientPairing k t))) ∧
      ‖k‖ ≤ liminf (fun n => ‖h n‖) atTop

end YeChenII.WeakTestSpec
