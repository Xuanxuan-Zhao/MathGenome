import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.BaseRepelling

namespace YeChenII.RepellerBranchesSpec

open Set Filter
open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)
open DegreeDefsSpec (criticalSet)

open scoped Topology

/-- A common disk coordinate for the two contracting branches. Each branch
is defined holomorphically beyond the closed disk. The avoidance condition
is on the sphere, including the images at time zero. -/
def contractingInverseBranches_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ (K : Set S), IsCompact K → K ⊂ juliaSet f → MapsTo f.val K K →
    ∀ (E : Finset S),
      ∃ (b : S) (_ : b ∈ juliaSet f) (limit : S → S) (E' : Set S),
        E' = limit '' ((E : Set S) ∪ criticalSet univ f.val ∪ {b}) ∧ E'.Finite ∧
        (∀ x ∈ ((E : Set S) ∪ criticalSet univ f.val ∪ {b}),
          ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => ratIterate f (n i) x)
            atTop (𝓝 (limit x))) ∧
        ∃ (N : ℕ) (c : D12Complex.SphereCoordinate) (a : ℂ)
          (r R : ℝ) (g₀ g₁ : ℂ → ℂ),
          0 < N ∧ 0 < r ∧ r < R ∧
          Metric.ball a R ⊆ (D12Complex.sphereCoordinate c).target ∧
          Disjoint (g₀ '' Metric.closedBall a r) (g₁ '' Metric.closedBall a r) ∧
          (∀ i : Fin 2,
            let g := if i = 0 then g₀ else g₁
            let ψ := (D12Complex.sphereCoordinate c).symm
            AnalyticOnNhd ℂ g (Metric.ball a R) ∧
            MapsTo g (Metric.ball a R) (D12Complex.sphereCoordinate c).target ∧
            EqOn (fun z => ratIterate f N (ψ (g z))) ψ (Metric.ball a R) ∧
            IsCompact (g '' Metric.closedBall a r) ∧
            MapsTo g (Metric.closedBall a r) (Metric.ball a r) ∧
            (∀ z ∈ Metric.closedBall a r, ‖deriv g z‖ < (1 / 4 : ℝ)) ∧
            ∀ j < N, Disjoint
              ((fun z => ratIterate f j (ψ (g z))) '' Metric.closedBall a r) (K ∪ E'))

end YeChenII.RepellerBranchesSpec
