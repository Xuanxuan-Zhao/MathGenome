import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHyper
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClParamdefs

noncomputable section

namespace YeChenII.ClBallSpec

open DiskSpec (S)
open ClParamdefsSpec (ParameterSpace CoefficientIndex rationalChartDomain
  ratInCoefficientChart ParameterSphereHolomorphicOn)
open RatdefsSpec (Rat)
open DegreeDefsSpec (criticalSet localDegree)
open DynSpec (HasExactPeriod)
open CyclesSpec (Cycle IsAttractingCycle TendsToCycle)

/-- The rational map at a parameter of a ball contained in a full coefficient chart. -/
def ratOnBall {d : ℕ} (hd : 2 ≤ d) (chart : CoefficientIndex d)
    {center : ParameterSpace (2 * d + 1)} {radius : ℝ}
    (hchart : Metric.ball center radius ⊆ rationalChartDomain chart)
    (t : Metric.ball center radius) : Rat d :=
  ratInCoefficientChart (le_trans (by decide : 1 ≤ 2) hd) chart ⟨t.val, hchart t.property⟩

/-- The ball B of §18 with marked critical points and all attracting cycles. -/
structure ParameterBall (d : ℕ) where
  degree_ge_two : 2 ≤ d
  chart : CoefficientIndex d
  center : ParameterSpace (2 * d + 1)
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset_chart : Metric.ball center radius ⊆ rationalChartDomain chart
  criticalPoint : Fin (2 * d - 2) → ParameterSpace (2 * d + 1) → S
  critical_holomorphic : ∀ i,
    ParameterSphereHolomorphicOn (Metric.ball center radius) (criticalPoint i)
  critical_injective : ∀ t ∈ Metric.ball center radius,
    Function.Injective (fun i => criticalPoint i t)
  critical_exhaustive : ∀ t : Metric.ball center radius,
    Set.range (fun i => criticalPoint i t.val) =
      criticalSet Set.univ (ratOnBall degree_ge_two chart ball_subset_chart t).val
  critical_simple : ∀ (t : Metric.ball center radius) i,
    localDegree (ratOnBall degree_ge_two chart ball_subset_chart t).val
      (criticalPoint i t.val) = 2
  cycleCount : ℕ
  period : Fin cycleCount → ℕ
  period_pos : ∀ j, 0 < period j
  cyclePoint : (j : Fin cycleCount) → Fin (period j) → ParameterSpace (2 * d + 1) → S
  cycle_holomorphic : ∀ j i,
    ParameterSphereHolomorphicOn (Metric.ball center radius) (cyclePoint j i)
  cycle_injective : ∀ t ∈ Metric.ball center radius, ∀ j,
    Function.Injective (fun i => cyclePoint j i t)
  cycle_exact_period : ∀ (t : Metric.ball center radius) j i,
    HasExactPeriod (ratOnBall degree_ge_two chart ball_subset_chart t)
      (cyclePoint j i t.val) (period j)
  cycle_next : ∀ (t : Metric.ball center radius) j (i : Fin (period j)),
    (ratOnBall degree_ge_two chart ball_subset_chart t).val (cyclePoint j i t.val) =
      cyclePoint j ⟨(i.val + 1) % period j, Nat.mod_lt _ (period_pos j)⟩ t.val
  cycle : (t : Metric.ball center radius) →
    Fin cycleCount → Cycle (ratOnBall degree_ge_two chart ball_subset_chart t)
  cycle_points : ∀ t j, (cycle t j).val = Set.range (fun i => cyclePoint j i t.val)
  cycle_attracting : ∀ t j, IsAttractingCycle (cycle t j)
  cycle_disjoint : ∀ t, Pairwise (fun j l => Disjoint (cycle t j).val (cycle t l).val)
  cycle_exhaustive : ∀ (t : Metric.ball center radius)
    (C : Cycle (ratOnBall degree_ge_two chart ball_subset_chart t)),
    IsAttractingCycle C → ∃ j, cycle t j = C
  attracted : Finset (Fin (2 * d - 2))
  attracted_lt : attracted.card < 2 * d - 2
  assignedCycle : (↥attracted) → Fin cycleCount
  assignedCycle_surjective : Function.Surjective assignedCycle
  attracted_tends : ∀ (t : Metric.ball center radius) (i : ↥attracted),
    TendsToCycle (criticalPoint i.val t.val) (cycle t (assignedCycle i))
  remaining_unattracted : ∀ (t : Metric.ball center radius) i, i ∉ attracted →
    ∀ C : Cycle (ratOnBall degree_ge_two chart ball_subset_chart t),
      IsAttractingCycle C → ¬ TendsToCycle (criticalPoint i t.val) C

abbrev ParameterBall_type := ℕ → Type
abbrev parameterBall : ParameterBall_type := ParameterBall

namespace ParameterBall

/-- The parameter domain in the full affine coefficient coordinates. -/
def ball {d : ℕ} (B : ParameterBall d) : Set (ParameterSpace (2 * d + 1)) :=
  Metric.ball B.center B.radius

/-- The map f_t at a parameter t of B. -/
def rat {d : ℕ} (B : ParameterBall d) (t : B.ball) : Rat d :=
  ratOnBall B.degree_ge_two B.chart B.ball_subset_chart t

end ParameterBall

abbrev parameterBall_type := ∀ {d : ℕ}, (B : ParameterBall d) → Set (ParameterSpace (2 * d + 1))
abbrev parameterBallRat_type := ∀ {d : ℕ} (B : ParameterBall d), B.ball → Rat d

end YeChenII.ClBallSpec
