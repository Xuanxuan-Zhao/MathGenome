import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideCommute

namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData Set
universe u

def relativeHeightType : Prop :=
  ∀ {d : ℕ} {C : Region.{u} d} (H : Height C) {a c : ℝ} (g : C.W.X → ℝ),
    0 ≤ a → a < c → c ≤ 1 → regular C H.h a a → regular C H.h c c →
    IsMorse C.W.smooth g → (∀ x, g x ∈ Icc (0:ℝ) 1) →
    (∀ x, IsCritical C.W.smooth g x ↔ IsCritical C.W.smooth H.h x) →
    InjOn g {x | IsCritical C.W.smooth g x} →
    (∀ t ∉ Ioo a c, level g t = level H.h t) →
    (∃ V : Set ℝ, IsOpen V ∧ (Ioo a c)ᶜ ⊆ V ∧ EqOn g H.h (H.h ⁻¹' V)) →
    (∃ r : Radius, ∀ p, p.1.2.val < r.val → g (C.side p) = p.2.val) →
    ∃ K : Height C, K.h = g ∧ Fixed H K a c

end IndexGeometry.TOP08.SideMorse.Exchange
