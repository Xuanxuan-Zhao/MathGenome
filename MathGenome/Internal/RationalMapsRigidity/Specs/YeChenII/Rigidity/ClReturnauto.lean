import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.FatouComponents

open Set Filter Function
open scoped Topology

namespace YeChenII.ClReturnautoSpec

open DiskSpec (S sphericalDist)
open RatdefsSpec (Rat ratIterate)
open DynSpec (fatouSet fatouComponent HasExactPeriod)
open CyclesSpec (returnMultiplier)
open LimitSpec (TendstoLocallyUniformlyOn)

/-- An interior accumulation point in a periodic Fatou component without
attracting periodic points forces the first return to be a conformal
automorphism with positive powers converging locally uniformly to the identity. -/
def periodicFatouReturnAutomorphism_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {x : S}, x ∈ fatouSet f →
    ∀ {m : ℕ}, 0 < m →
      let U := fatouComponent f x
      let G := ratIterate f m
      fatouComponent f (G x) = U →
      (∀ k : ℕ, 0 < k → k < m → fatouComponent f (ratIterate f k x) ≠ U) →
      (∀ a ∈ U, ∀ p : ℕ, HasExactPeriod f a p → 1 ≤ ‖returnMultiplier f a p‖) →
      (∃ (a : S) (n : ℕ → ℕ), a ∈ U ∧ StrictMono n ∧
        Tendsto (fun j => G^[n j] x) atTop (𝓝 a)) →
      (∃ l : ℕ → ℕ, (∀ j, 0 < l j) ∧
        TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U)
          (fun j => G^[l j]) U id) ∧
      GermSpec.Holomorphic (M := .sphere) (N := .sphere) U G ∧ MapsTo G U U ∧
      ∃ inv : S → S, GermSpec.Holomorphic (M := .sphere) (N := .sphere) U inv ∧
        MapsTo inv U U ∧ LeftInvOn inv G U ∧ RightInvOn inv G U

end YeChenII.ClReturnautoSpec
