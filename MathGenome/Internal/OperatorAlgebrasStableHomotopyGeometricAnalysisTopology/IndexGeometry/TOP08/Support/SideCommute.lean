import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideExchangeCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideExchangeFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideExchangeBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideExchangeProducts

namespace IndexGeometry.TOP08.SideMorse
open Set
universe u

namespace Exchange

/-- Realize the exchanged scalar on the same region, preserving the original
transport germs outside the exchange and on a smaller marked side strip. -/
theorem Prepared.realize {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} {S : Schedule P Q}
    (p : Prepared P Q S) :
    ∃ K : Height C, K.h = S.read ∧ Fixed H K a c := by
  have ab := P.interval.2.1
  have bc := Q.interval.2.1
  have left : regular C H.h a a :=
    regularSide P le_rfl ab.le (fun h => by linarith [h.2])
  have right : regular C H.h c c :=
    regularSide Q bc.le le_rfl (fun h => by linarith [h.1])
  exact relativeHeight H S.read P.interval.1 (ab.trans bc) Q.interval.2.2 left right
    p.morse S.bounds (S.critical p.left p.right) (S.distinct p.left p.right)
    S.outsideLevel ⟨S.inactive, isOpen_interior, fun t ht => S.inactiveOutside t ht,
      fun _ hx => S.inactiveRead hx⟩ S.strip

end Exchange

/-- Disjoint closed footprints permit an adjacent exchange with the original
parametrizations, including when one of the marked walls is empty. -/
theorem commuteDisjoint : commuteType.{u} := by
  intro d k q i j C H a b c P Q apart
  obtain ⟨P', Q', S, pf, pg, pe, qf, qg, qe, p⟩ := Exchange.prepare P Q apart
  have dis : Disjoint (range P'.free) (range Q'.foot) := by
    rwa [pg, qf]
  obtain ⟨K, e, fixed⟩ := p.realize
  obtain ⟨blocks⟩ := Exchange.markedBlocks dis p
  obtain ⟨R, T, h₁, h₂, h₃, h₄, _⟩ := Exchange.exchangeProducts dis p blocks e
  rw [pe, qf] at h₁
  rw [pf] at h₂
  rw [qe, pg] at h₃
  rw [qg] at h₄
  exact ⟨K, Exchange.cut a b c, R, T, fixed, h₁, h₂, h₃, h₄, S.retain e⟩

end IndexGeometry.TOP08.SideMorse
