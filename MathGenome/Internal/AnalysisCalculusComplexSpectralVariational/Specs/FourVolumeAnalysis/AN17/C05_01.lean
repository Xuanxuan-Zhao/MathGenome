import Mathlib.Analysis.Calculus.ContDiff.Defs

open Filter Topology

namespace FourVolumeAnalysis.AN17

universe u

namespace Expected

def PointPredicate := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (J : X → ℝ), ContDiff ℝ 1 J → X → Prop

def LevelPredicate := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (J : X → ℝ), ContDiff ℝ 1 J → ℝ → Prop

end Expected

/-- A critical point of a continuously Fréchet differentiable real functional. -/
def IsCriticalPoint : Expected.PointPredicate.{u} :=
  fun J _ u => fderiv ℝ J u = 0

/-- A level attained at a critical point. -/
def IsCriticalValue : Expected.LevelPredicate.{u} :=
  fun J hJ c => ∃ u, J u = c ∧ IsCriticalPoint J hJ u

/-- The Palais–Smale condition at the specified energy level, in the norm topology. -/
def PalaisSmaleAt : Expected.LevelPredicate.{u} :=
  fun {X} _ _ _ J _ c => ∀ v : ℕ → X,
    Tendsto (fun n => J (v n)) atTop (𝓝 c) →
    Tendsto (fun n => ‖fderiv ℝ J (v n)‖) atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 x)

end FourVolumeAnalysis.AN17
