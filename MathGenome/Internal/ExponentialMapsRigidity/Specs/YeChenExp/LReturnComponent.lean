import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecoverWidth
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M163

noncomputable section

open Set D12Complex
open scoped Topology

namespace Specs.YeChenExp.LReturnComponent

open Limits Scales LReturns LRecoverWidth CPuzzleDef MImages MWidthTail Base

/-- For the maximal return, (16.2) holds at each fixed depth. The terminal
source-disk limit is the limiting conformal chart of the return component
and covers the complementary component through the marked point. -/
def maximalReturnComponent_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {d : ℕ → ℕ} {a : ℂ} (m : ℕ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r → a ≠ 0 →
    RecoveryReturn c U r d a →
    let A := returnComponent c U r d a
    let B := MSingularSet.closedSingularSet c U r
    Disjoint A B →
    WidthTailStable U c Γ true (returnStart r a) d (fun _ => m) r ∧
    (∃ (H : SourceDiskData) (X J : ℂ → ℂ),
      H.x = returnStart r a ∧ H.q = d ∧ IsSourceDiskHistory c μ Γ U r m H ∧
      BiholomorphicPair unitDisk A X J ∧ X 0 = a ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
        (fun n z => H.chart n (d n) z / (r n : ℂ)) X ∧
      SourceCapHypotheses c Γ U r m H X ∧
      Geometry.PlaneHolomorphicCover unitDisk (connectedComponentIn Bᶜ a) X ∧
      IsSimplyConnected unitDisk) ∧
    A = connectedComponentIn Bᶜ a

end Specs.YeChenExp.LReturnComponent
