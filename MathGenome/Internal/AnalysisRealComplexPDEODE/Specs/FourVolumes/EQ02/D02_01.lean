import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Caratheodory
import Mathlib.Analysis.Convex.Basic

open Set MeasureTheory
open scoped Topology
namespace FourVolumes.EQ02.D02_01.Spec
universe u

def commonBound : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set ℝ} {B : Set E} {f : ℝ → E → E} {m : ℝ → ℝ},
    (∀ᵐ t ∂volume.restrict J, ContinuousOn (f t) B) →
    (∀ x ∈ B, ∀ᵐ t ∂volume.restrict J, ‖f t x‖ ≤ m t) →
    AEForAllStates J B (fun t x => ‖f t x‖ ≤ m t)

def commonLipschitz : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set ℝ} {B : Set E} {f : ℝ → E → E} {l : ℝ → ℝ},
    (∀ᵐ t ∂volume.restrict J, ContinuousOn (f t) B) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ᵐ t ∂volume.restrict J, ‖f t x - f t y‖ ≤ l t * ‖x - y‖) →
    AEForAllStates J (B ×ˢ B) (fun t p => ‖f t p.1 - f t p.2‖ ≤ l t * ‖p.1 - p.2‖)

def compactBound : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set ℝ} {B : Set E} {f : ℝ → E → E},
    IsCompact (J ×ˢ B) →
    (∀ z ∈ J ×ˢ B, ∃ I : Set ℝ, ∃ S : Set E,
      MeasurableSet I ∧ I ∈ 𝓝[J] z.1 ∧ S ∈ 𝓝 z.2 ∧
      ∃ m : ℝ → ℝ, IntegrableOn m I volume ∧ (∀ᵐ t ∂volume.restrict I, 0 ≤ m t) ∧
        AEForAllStates I S (fun t x => ‖f t x‖ ≤ m t)) →
    ∃ m : ℝ → ℝ, IntegrableOn m J volume ∧ (∀ᵐ t ∂volume.restrict J, 0 ≤ m t) ∧
      AEForAllStates J B (fun t x => ‖f t x‖ ≤ m t)

def compactLipschitz : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set ℝ} {B : Set E} {f : ℝ → E → E},
    IsCompact (J ×ˢ B) → Convex ℝ B →
    (∀ z ∈ J ×ˢ B, ∃ I : Set ℝ, ∃ S : Set E,
      MeasurableSet I ∧ I ∈ 𝓝[J] z.1 ∧ S ∈ 𝓝 z.2 ∧ IntegrableStateLipschitzOn I S f) →
    IntegrableStateLipschitzOn J B f

end FourVolumes.EQ02.D02_01.Spec
