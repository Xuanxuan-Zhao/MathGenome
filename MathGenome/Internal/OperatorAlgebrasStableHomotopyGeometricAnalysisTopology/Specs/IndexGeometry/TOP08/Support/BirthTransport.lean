import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestMarkedBirth

noncomputable section
namespace IndexGeometry.TOP08.BirthTransport
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology TestSphere
universe u

def transportType : Prop :=
  ∀ {d k r : ℕ} {C : Region.{u} d}, 6 ≤ d+1 → 1 ≤ k → k ≤ d+1-4 → k+1+r = d →
  ∀ L : V (r+1) ≃L[ℝ] (ℝ × V r), ∃ ε : ℝ, 0 < ε ∧
  ∀ (J : Height C) {a t b : ℝ}, 0 ≤ a → a < t → t < b → b ≤ 1 →
  ∀ (P : Piece J a t (k+1) (r+1)) (Q : Piece J t b (k+2) r), Once P Q →
  ∀ χ : V d → level J.h a, openProduct (ambient id) (plotsOn C _) χ →
  range P.foot ⊆ range (Subtype.val ∘ χ) →
  (∀ p, Q.foot p ∈ range P.free ∨ ∃ x, P.graph (χ x).val (Q.foot p)) →
  ∀ (ψ : V (k+1) × V r → level J.h a) (L₀ : V (r+1) ≃L[ℝ] (ℝ × V r)),
  openProduct (ambient id) (plotsOn C _) ψ →
  (∀ᶠ v in 𝓝 (0 : V (r+1)), ∀ x : HandleData.Sphere (k+1),
    P.foot (x,Crossing.disk v) = (ψ ((1-(L₀ v).1) • x.val,(L₀ v).2)).val) →
  ∀ φ : V (k+1) × V r → level J.h a, openProduct (ambient id) (plotsOn C _) φ →
  Joined (ψ 0) (φ 0) → ∀ s : ℝ, 0 < s → s < ε →
  ∃ (P' : Piece J a t (k+1) (r+1)) (Q' : Piece J t b (k+2) r)
    (χ' : V d → level J.h a), Once P' Q' ∧ openProduct (ambient id) (plotsOn C _) χ' ∧
    range P'.foot ⊆ range (Subtype.val ∘ χ') ∧
    (∀ p, Q'.foot p ∈ range P'.free ∨ ∃ x, P'.graph (χ' x).val (Q'.foot p)) ∧
    ∀ p, P'.foot p = (φ ((1-(L (s • p.2.val)).1) • p.1.val,(L (s • p.2.val)).2)).val

end IndexGeometry.TOP08.BirthTransport
