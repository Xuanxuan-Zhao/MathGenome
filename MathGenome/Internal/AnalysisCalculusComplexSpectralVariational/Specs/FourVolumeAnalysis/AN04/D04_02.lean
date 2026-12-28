import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.DeckAction

open D12Complex.Surfaces FourVolumeAnalysis.AN04 P202Specs.Topology
universe u v
namespace Specs.FourVolumeAnalysis.AN04

/-- The quotient by the deck group identified with π₁ carries the quotient
topology. Its projection is locally biholomorphic in the transported atlas. -/
def deckQuotient_type : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {S : RiemannSurface X} {T : RiemannSurface Y} {p : X → Y} {x : X} {y : Y}
    (hp : PointedUniversalCovering S T p x y),
    (∃ Φ : Pi1 Y y ≃* deckGroup S p,
      ∀ g, (Φ g).val x = (fiberAction p y ⟨x, hp.2⟩ g).val) ∧
    (∀ a : X, ∀ F : deckGroup S p, F.val a = a → F = 1) ∧
    (∀ a b : X, p a = p b → ∃ F : deckGroup S p, F.val a = b) ∧
    (∀ a : X, ∃ U, EvenlyCovered p U ∧ ∃ s : CoveringSheet p U,
      a ∈ s.chart.source ∧ ∀ F : deckGroup S p, F ≠ 1 →
        Disjoint s.chart.source (F.val '' s.chart.source)) ∧
    let r := MulAction.orbitRel (deckGroup S p) X
    ∃ (e : Quotient r ≃ₜ Y) (R : RiemannSurface (Quotient r)),
      (∀ a, e (Quotient.mk r a) = p a) ∧
      R.atlas = (fun c : ComplexChart Y =>
        (⟨e.transOpenPartialHomeomorph c.val, c.property⟩ : ComplexChart (Quotient r))) '' T.atlas ∧
      Biholomorphism R T e.toEquiv ∧ HolomorphicCovering S R (Quotient.mk r)

end Specs.FourVolumeAnalysis.AN04
