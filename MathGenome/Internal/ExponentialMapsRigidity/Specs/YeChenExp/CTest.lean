import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnDef

/-! # Testing an intermediate return (Lemma 4.3) -/

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.CTest

open CReturnDef (returnMap)
open Limits (CompactConvergesOn)

variable {ι : Type*}

/-- The coordinate return in a globally invertible affine chart. -/
noncomputable abbrev planeReturn (f : ℂ → ℂ) (chart : ι → ℂ → ℂ)
    (k : ι → ℕ) (i : ι) : ℂ → ℂ :=
  returnMap f (chart i) univ (k i)

/-- Local uniform convergence on the plane. The returns here have domain the whole plane. -/
abbrev PlaneConverges (l : Filter ι) (F : ι → ℂ → ℂ) (G : ℂ → ℂ) : Prop :=
  CompactConvergesOn l (fun _ => univ) univ F G

def AffineReturnHypotheses (l : Filter ι) (f : ℂ → ℂ) (chart : ι → ℂ → ℂ)
    (p T : ι → ℕ) (β : ℝ) : Prop :=
  Differentiable ℂ f ∧ (∃ z w, f z ≠ f w) ∧
    (∀ i, ∃ b a : ℂ, a ≠ 0 ∧ ∀ z, chart i z = b + a * z) ∧
    (∀ᶠ i in l, 0 < p i ∧ p i < T i) ∧ 0 ≤ β ∧ β ≤ 1 ∧
    PlaneConverges l (planeReturn f chart p) (fun z => z + Complex.I) ∧
    PlaneConverges l (planeReturn f chart T) (fun z => z - (β : ℂ) * Complex.I) ∧
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ᶠ i in l, ∀ k : ℕ, 1 ≤ k → k ≤ T i →
        ¬ MapsTo (returnMap f (chart i) univ k) (Metric.closedBall 0 R) (Metric.ball 0 R)

def BoundedIntermediateReturn (l : Filter ι) (f : ℂ → ℂ) (chart : ι → ℂ → ℂ)
    (T t : ι → ℕ) (Z : ι → ℂ) : Prop :=
  (∀ᶠ i in l, 0 < t i ∧ t i < T i) ∧
    ∃ B : ℝ, ∀ᶠ i in l, ‖Z i‖ ≤ B ∧ ‖planeReturn f chart t i (Z i)‖ ≤ B

/-- The same sign is used in the two first-order tests. -/
def IntermediateReturnTests (l : Filter ι) (f : ℂ → ℂ) (chart : ι → ℂ → ℂ)
    (T t : ι → ℕ) (β : ℝ) (YT Yt : ι → ℂ) (ε : ℝ) : Prop :=
  (ε = -1 ∨ ε = 1) ∧ Tendsto YT l (𝓝 ((β : ℂ) * Complex.I)) ∧
    (∀ᶠ i in l, Yt i = planeReturn f chart (fun i => T i - t i) i (YT i)) ∧
    ∀ δ > (0 : ℝ), ∀ᶠ i in l,
      1 - δ ≤ ‖Yt i‖ ∧ -δ ≤ ε * (Yt i).re ∧
      -δ ≤ ε * (planeReturn f chart t i 0).re

/-- The intermediate-return condition (4.3) of the overlap lemma. -/
def IntermediateReturnCondition (l : Filter ι) (f : ℂ → ℂ) (chart : ι → ℂ → ℂ)
    (T : ι → ℕ) : Prop :=
  ∀ t Z, BoundedIntermediateReturn l f chart T t Z →
    ∃ θ : ℝ, 1 ≤ |θ| ∧
      PlaneConverges l (planeReturn f chart t) (fun w => w + (θ : ℂ) * Complex.I)

def intermediate_return_limits_type : Prop :=
  ∀ {ι : Type*} (U : Ultrafilter ι) (f : ℂ → ℂ) (chart : ι → ℂ → ℂ)
    (p T t : ι → ℕ) (β : ℝ) (Z : ι → ℂ),
    AffineReturnHypotheses U.toFilter f chart p T β →
    BoundedIntermediateReturn U.toFilter f chart T t Z →
    ∃ v : ℂ,
      PlaneConverges U.toFilter (planeReturn f chart t) (fun w => w + v) ∧
      PlaneConverges U.toFilter (planeReturn f chart (fun i => T i - t i))
        (fun w => w - (β : ℂ) * Complex.I - v)

def intermediate_return_test_type : Prop :=
  ∀ {ι : Type*} (U : Ultrafilter ι) (f : ℂ → ℂ) (chart : ι → ℂ → ℂ)
    (p T t : ι → ℕ) (β : ℝ) (Z YT Yt : ι → ℂ) (ε : ℝ),
    AffineReturnHypotheses U.toFilter f chart p T β →
    BoundedIntermediateReturn U.toFilter f chart T t Z →
    IntermediateReturnTests U.toFilter f chart T t β YT Yt ε →
    ∃ θ : ℝ, 1 ≤ |θ| ∧
      PlaneConverges U.toFilter (planeReturn f chart t) (fun w => w + (θ : ℂ) * Complex.I) ∧
      PlaneConverges U.toFilter (planeReturn f chart (fun i => T i - t i))
        (fun w => w - (β : ℂ) * Complex.I - (θ : ℂ) * Complex.I)

def intermediate_return_condition_type : Prop :=
  ∀ {ι : Type*} (U : Ultrafilter ι) (f : ℂ → ℂ) (chart : ι → ℂ → ℂ)
    (p T : ι → ℕ) (β : ℝ),
    AffineReturnHypotheses U.toFilter f chart p T β →
    (∀ t Z, BoundedIntermediateReturn U.toFilter f chart T t Z →
      ∃ YT Yt ε, IntermediateReturnTests U.toFilter f chart T t β YT Yt ε) →
    IntermediateReturnCondition U.toFilter f chart T

end Specs.YeChenExp.CTest
