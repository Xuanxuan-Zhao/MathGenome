import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Params
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LocalAttract

noncomputable section

namespace YeChenII.ClTrapSpec

open Set Filter
open scoped Topology
open DiskSpec (S)
open RatdefsSpec (Rat ratIterate ratTopology)
open CyclesSpec (Cycle IsAttractingCycle cycleMultiplier TendsToCycle)
open DynSpec (HasExactPeriod)
open ClParamdefsSpec (CoefficientIndex rationalChartDomain ratInCoefficientChart
  ParameterSpace ParameterSphereHolomorphicOn)
open GermSpec (chart chosenChart)

local instance (d : ℕ) : TopologicalSpace (Rat d) := ratTopology d

/-- The forward successor in an ordered cycle. -/
def next {p : ℕ} (j : Fin p) : Fin p :=
  ⟨(j.val + 1) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- Fixed sphere coordinates at the original cycle points. -/
def coord (a : S) : PartialEquiv S ℂ := chart (chosenChart .sphere a)

/-- The coordinate disk with the stated radius and center. -/
def disk (a : S) (r : ℝ) : Set S :=
  (coord a).symm '' Metric.ball (coord a a) r

/-- The radii can be chosen inside arbitrary open neighborhoods of the cycle
points. A single open parameter neighborhood preserves all strict inclusions,
and the continued cycles and their multipliers are holomorphic in coefficients. -/
def attracting_cycle_trapping_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d) (t₀ : rationalChartDomain i)
    (C : Cycle (ratInCoefficientChart (by omega : 1 ≤ d) i t₀)),
    IsAttractingCycle C →
    ∀ (a : S) (p : ℕ), a ∈ C.val →
    HasExactPeriod (ratInCoefficientChart (by omega : 1 ≤ d) i t₀) a p →
    ∀ W : Fin p → Set S,
    (∀ j, IsOpen (W j) ∧ ratIterate (ratInCoefficientChart (by omega : 1 ≤ d) i t₀)
      j.val a ∈ W j) →
    let base : Rat d := ratInCoefficientChart (by omega : 1 ≤ d) i t₀
    let x : Fin p → S := fun j => ratIterate base j.val a
    ∃ (r : Fin p → ℝ) (V : Set (ParameterSpace (2 * d + 1))),
      let D : Fin p → Set S := fun j => disk (x j) (r j)
      IsOpen V ∧ t₀.val ∈ V ∧
      ∃ hV : V ⊆ rationalChartDomain i,
      let f : V → Rat d := fun t => ratInCoefficientChart (by omega : 1 ≤ d) i
        ⟨t.val, hV t.property⟩
      ∃ (b : ParameterSpace (2 * d + 1) → Fin p → S) (μ : ParameterSpace (2 * d + 1) → ℂ)
        (C' : (t : V) → Cycle (f t)),
        Pairwise (fun j k => Disjoint (closure (D j)) (closure (D k))) ∧
        (∀ j, 0 < r j ∧ IsOpen (D j) ∧ x j ∈ D j ∧ closure (D j) ⊆ W j ∧
          Metric.closedBall (coord (x j) (x j)) (r j) ⊆ (coord (x j)).target) ∧
        b t₀.val = x ∧
        (∀ j, ParameterSphereHolomorphicOn V (fun t => b t j)) ∧
        DifferentiableOn ℂ μ V ∧
        (∀ t : V, IsAttractingCycle (C' t) ∧ μ t.val = cycleMultiplier (C' t) ∧
          (C' t).val = range (b t.val) ∧
          ∀ j, b t.val j ∈ D j ∧ HasExactPeriod (f t) (b t.val j) p ∧
            (f t).val (b t.val j) = b t.val (next j) ∧
            MapsTo (f t).val (closure (D j)) (D (next j)) ∧
            ∃ q : NNReal, q < 1 ∧
              LipschitzOnWith q (fun z => coord (x j)
                (ratIterate (f t) p ((coord (x j)).symm z)))
                (Metric.closedBall (coord (x j) (x j)) (r j))) ∧
        (∀ (t : V) (y : S) (n : ℕ) (j : Fin p),
          ratIterate (f t) n y ∈ D j → TendsToCycle y (C' t))

/-- Strict entry at prescribed finite times persists for finitely many points
moving continuously at the base map, in the uniform spherical topology. -/
def finite_strict_entries_type : Prop :=
  ∀ {d : ℕ} (f₀ : Rat d) {ι : Type} [Finite ι]
    (y : ι → Rat d → S) (n : ι → ℕ) (D : ι → Set S),
    (∀ j, ContinuousAt (y j) f₀) → (∀ j, IsOpen (D j)) →
    (∀ j, ratIterate f₀ (n j) (y j f₀) ∈ D j) →
    ∃ U : Set (Rat d), IsOpen U ∧ f₀ ∈ U ∧
      ∀ f ∈ U, ∀ j, ratIterate f (n j) (y j f) ∈ D j

end YeChenII.ClTrapSpec
