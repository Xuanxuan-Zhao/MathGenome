import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
open Filter Topology
namespace FourVolumes.AN05
abbrev JetIndex (n k : ℕ) := {α : MultiIndex n // ∑ j, α j < k}

namespace Expected
def germDomain : Prop := ∀ n, _root_.IsDomain (Rn n)
def germLocal : Prop := ∀ n, IsLocalRing (Rn n)
def germUnit : Prop := ∀ {n} (u : Rn n), IsUnit u ↔ germValue 0 u ≠ 0
def germMaximal : Prop := ∀ (n : ℕ) [IsLocalRing (Rn n)],
  IsLocalRing.maximalIdeal (Rn n) = RingHom.ker (germValue (0 : Cn n))
def germCoordinates : Prop := ∀ n,
  RingHom.ker (germValue (0 : Cn n)) = Ideal.span (Set.range (@coordinateGerm n))
def germZeroDim : Prop := Function.Bijective (germValue (0 : Cn 0))
def germJets : Prop := ∀ n k : ℕ, ∃ J : Rn n →+ (JetIndex n k → ℂ),
  Function.Surjective J ∧
  (∀ u, J u = 0 ↔ u ∈ RingHom.ker (germValue (0 : Cn n)) ^ k) ∧
  ∀ (u : Rn n) (f : Cn n → ℂ) (c : MultiIndex n → ℂ) (r : Polyradius n),
    (f : Germ (𝓝 (0 : Cn n)) ℂ) = u.val → HasPolydiscSeries f c 0 r →
    ∀ α, J u α = c α.val
def germChange : Prop := ∀ {n} (p q : Cn n → Cn n) (U V : Set (Cn n)),
  HolomorphicMapOn p U → HolomorphicMapOn q V → 0 ∈ U → 0 ∈ V →
  p 0 = 0 → q 0 = 0 → q ∘ p =ᶠ[𝓝 0] id → p ∘ q =ᶠ[𝓝 0] id →
  ∃ e : Rn n ≃+* Rn n, ∀ (u : Rn n) (f : Cn n → ℂ),
    (f : Germ (𝓝 (0 : Cn n)) ℂ) = u.val →
    (e u).val = (↑(f ∘ p) : Germ (𝓝 (0 : Cn n)) ℂ)
end Expected
end FourVolumes.AN05
