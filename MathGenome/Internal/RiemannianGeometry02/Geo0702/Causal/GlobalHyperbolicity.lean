import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Relations
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity

set_option autoImplicit false

namespace Geo0702.Causal

abbrev causalFuture.{u} : Specs.Geo0702.Causal.GlobalHyperbolicity.causalFutureType.{u} :=
  @Specs.Geo0702.Causal.GlobalHyperbolicity.causalFuture.{u}

abbrev causalPast.{u} : Specs.Geo0702.Causal.GlobalHyperbolicity.causalPastType.{u} :=
  @Specs.Geo0702.Causal.GlobalHyperbolicity.causalPast.{u}

abbrev causalRelation.{u} : Specs.Geo0702.Causal.GlobalHyperbolicity.causalRelationType.{u} :=
  @Specs.Geo0702.Causal.GlobalHyperbolicity.causalRelation.{u}

abbrev causalDiamond.{u} : Specs.Geo0702.Causal.GlobalHyperbolicity.causalDiamondType.{u} :=
  @Specs.Geo0702.Causal.GlobalHyperbolicity.causalDiamond.{u}

abbrev IsCausallyConvex.{u} : Specs.Geo0702.Causal.GlobalHyperbolicity.IsCausallyConvexType.{u} :=
  @Specs.Geo0702.Causal.GlobalHyperbolicity.IsCausallyConvex.{u}

abbrev StronglyCausal.{u} : Specs.Geo0702.Causal.GlobalHyperbolicity.StronglyCausalType.{u} :=
  @Specs.Geo0702.Causal.GlobalHyperbolicity.StronglyCausal.{u}

abbrev GloballyHyperbolic.{u} :
    Specs.Geo0702.Causal.GlobalHyperbolicity.GloballyHyperbolicType.{u} :=
  @Specs.Geo0702.Causal.GlobalHyperbolicity.GloballyHyperbolic.{u}

noncomputable def timeSeparation.{u} :
    Specs.Geo0702.Causal.GlobalHyperbolicity.timeSeparationType.{u} :=
  @Specs.Geo0702.Causal.GlobalHyperbolicity.timeSeparation.{u}

open SmoothManifolds.AtlasData (SmoothManifold)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

theorem timeSeparation_eq_zero_of_not_causalReachable
    (X : Spacetime S) (p q : M) (h : ¬ CausalReachable X p q) :
    timeSeparation X p q = 0 := by
  unfold timeSeparation Specs.Geo0702.Causal.GlobalHyperbolicity.timeSeparation
  apply le_antisymm (sSup_le ?_) zero_le
  rintro L ⟨a, b, c, hc, ha, hb, _⟩
  exact (h ⟨a, b, c, hc, ha, hb⟩).elim

end Geo0702.Causal
