import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestMarkedBirth

namespace IndexGeometry.TOP08.BirthBall
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology
universe u

def linkedType : Prop :=
  ∀ {d k r : ℕ} {C : Region.{u} d} (K : Height C) (a b : ℝ),
    6 ≤ d+1 → 1 ≤ k → k ≤ d+1-4 → k+1+r = d →
    0 ≤ a → a < b → b ≤ 1 → regular C K.h a b →
    ∀ z : level K.h a,
    ∃ (J : Height C) (t : ℝ) (P : Piece J a t (k+1) (r+1)) (Q : Piece J t b (k+2) r),
      (∀ v ∈ Icc 0 a, level J.h v = level K.h v ∧
        ∀ x ∈ level K.h v, J.h =ᶠ[𝓝 x] K.h) ∧
      (∀ v ∈ Icc b 1, level J.h v = level K.h v ∧
        ∀ x ∈ level K.h v, J.h =ᶠ[𝓝 x] K.h) ∧
      Once P Q ∧
      (∃ χ : V d → level J.h a, openProduct (ambient id) (plotsOn C _) χ ∧
        range P.foot ⊆ range (Subtype.val ∘ χ) ∧
        ∀ p, Q.foot p ∈ range P.free ∨ ∃ x, P.graph (χ x).val (Q.foot p)) ∧
      ∃ (ψ : V (k+1) × V r → level J.h a) (L₀ : V (r+1) ≃L[ℝ] (ℝ × V r)),
        openProduct (ambient id) (plotsOn C _) ψ ∧
        (∀ᶠ v in 𝓝 (0 : V (r+1)), ∀ x : HandleData.Sphere (k+1),
          P.foot (x,Crossing.disk v) = (ψ ((1-(L₀ v).1) • x.val,(L₀ v).2)).val) ∧
        ∃ z' : level J.h a, z'.val = z.val ∧ Joined (ψ 0) z'

end IndexGeometry.TOP08.BirthBall
