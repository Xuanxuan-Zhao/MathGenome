import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear
import Mathlib.Analysis.SpecialFunctions.Exponential

open D13Unified FourVolumes.EQ02
open scoped Matrix Matrix.Norms.Operator
namespace Specs.FourVolumes.EQ02.C04_03

def abelLiouville : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A X : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    ContinuousOn A I.carrier → ContinuousOn X I.carrier →
    (∀ t ∈ I.carrier, HasDerivWithinAt X (A t * X t) I.carrier t) →
    ∀ s ∈ I.carrier, ∀ t ∈ I.carrier,
      (X t).det = (X s).det * NormedSpace.exp (∫ r in s..t, (A r).trace)

def transitionPositive : Prop :=
  ∀ {n : ℕ} (I : TimeInterval) (A : ℝ → Matrix (Fin n) (Fin n) ℝ),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    ∀ s ∈ I.carrier, ∀ t ∈ I.carrier, 0 < (evolution I A t s).det

def dependence : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A X : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    (∀ j, HomogeneousSolution I A (fun t i => X t i j)) →
    ∀ s ∈ I.carrier, (X s).det = 0 ↔
      ¬ LinearIndependent 𝕂 (fun j (t : I.carrier) i => X t i j)

def counterexample : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (I : TimeInterval), I.carrier.Nontrivial →
    let X : ℝ → Matrix (Fin 2) (Fin 2) 𝕂 := fun t =>
      !![1, (t : 𝕂); (t : 𝕂), (t : 𝕂)^2]
    (∀ t, (X t).det = 0) ∧
      LinearIndependent 𝕂 (fun j (t : I.carrier) i => X t i j)

end Specs.FourVolumes.EQ02.C04_03
