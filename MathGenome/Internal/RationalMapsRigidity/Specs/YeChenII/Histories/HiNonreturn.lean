import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled

open Filter Set Metric
open scoped Topology

noncomputable section

namespace YeChenII.HiNonreturnSpec

open DiskSpec HiRescaledSpec LimitSpec RatdefsSpec

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter}

/-- The actual prefix in the spherical terminal coordinate. The complement of
the finite coordinate domain maps to its pole, including on the test disk. -/
def sphericalPrefix (h : RescaledHistory f u) (j n : ℕ) (z : ℂ) : S := by
  classical
  exact
  if z ∈ h.prefixDomain j n then sphereFinite (h.prefix j n z) else sphereInfty

/-- The minimum over positive lags of the supremal chordal displacement
from the actual full iterate on the test disk. History lengths are positive. -/
def prefixSeparation (h : RescaledHistory f u) (K : Set ℂ) (n : ℕ) : ℝ :=
  sInf ((fun j : ℕ =>
    sSup ((fun z => D12Complex.Chordal.chordal
      (sphericalPrefix h j n z) (sphericalPrefix h 0 n z)) '' K)) ''
    Set.Icc 1 (h.levels.history n).length)

/-- The positive chordal separation in (tr:NR), including its consequence
for every finite limit at a positive lag. -/
def rescaledPrefixNonreturn_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    ∀ a : ℂ, ∀ r > 0, closedBall a r ⊆ h.kernel →
      ∃ δ > 0, Tendsto (prefixSeparation h (closedBall a r)) (freeFilter u) (𝓝 δ) ∧
        ∀ (j : RescaledLag h) (G : ℂ → ℂ), IsPositiveRescaledLag j →
          HasRescaledPrefixLimit j G →
          δ ≤ sSup ((fun z => D12Complex.Chordal.chordal
            (sphereFinite (G z)) (sphereFinite (h.F z))) '' closedBall a r)

/-- Equality of a nonconstant finite limit forces agreement of the lags on
a member of the common ultrafilter, as encoded by the lag quotient. -/
def rescaledPrefixLagUnique_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    ∀ (i j : RescaledLag h) (G : ℂ → ℂ),
      HasRescaledPrefixLimit i G → HasRescaledPrefixLimit j G →
      (∃ z ∈ h.kernel, ∃ w ∈ h.kernel, G z ≠ G w) → i = j

end YeChenII.HiNonreturnSpec
