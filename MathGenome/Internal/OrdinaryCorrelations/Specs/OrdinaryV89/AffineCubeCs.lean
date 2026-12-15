import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open scoped BigOperators

namespace OrdinaryV89.AffineCubeCsSpec

open LocalUniformity (CubeVertex ShortInterval finiteAverage)
open LocalUniformity.CubeSpec

universe u

def groupCubePowerStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : G → ℂ), 0 < s →
    let z := groupCubeMean (j := s) (fun _ => f)
    z.im = 0 ∧ 0 ≤ z.re ∧ z = ((groupGowers s f ^ (2 ^ s : ℕ) : ℝ) : ℂ)

def intervalCubePowerStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : IntegerSequence), 0 < s →
    let z := intervalCubeMean (j := s) I (fun _ => f)
    z.im = 0 ∧ 0 ≤ z.re ∧ z = ((intervalGowers s I f ^ (2 ^ s : ℕ) : ℝ) : ℂ)

def groupCubeMixedStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ}
    (f : CubeVertex s → G → ℂ), 0 < s →
    ‖groupCubeMean f‖ ≤ ∏ ω, groupGowers s (f ω)

def intervalCubeMixedStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : CubeVertex s → IntegerSequence), 0 < s →
    ‖intervalCubeMean I f‖ ≤ ∏ ω, intervalGowers s I (f ω)

def groupGowersBoundsStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : G → ℂ), 0 < s →
    (∀ x, ‖f x‖ ≤ 1) → 0 ≤ groupGowers s f ∧ groupGowers s f ≤ 1

def intervalGowersBoundsStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : IntegerSequence), 0 < s →
    (∀ x ∈ I.integers, ‖f x‖ ≤ 1) →
    0 ≤ intervalGowers s I f ∧ intervalGowers s I f ≤ 1

/-- The factors in the single-vertex estimate have no parity conjugations. -/
def groupCornerBoundStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ}
    (f : CubeVertex s → G → ℂ), 0 < s →
    (∀ ω ≠ ∅, ∀ x, ‖f ω x‖ ≤ 1) →
    ‖finiteAverage Finset.univ (fun c : G × (Fin s → G) =>
      ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω))‖ ≤ groupGowers s (f ∅)

end OrdinaryV89.AffineCubeCsSpec
