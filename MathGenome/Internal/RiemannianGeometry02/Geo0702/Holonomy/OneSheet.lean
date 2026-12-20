import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OneSheet
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringLifting

set_option autoImplicit false

namespace Geo0702.Holonomy

universe u v

/-- Lifting the identity gives a section. Uniqueness of lifts on the connected total space
shows that this section is also a left inverse. -/
theorem oneSheet : Specs.Geo0702.Holonomy.OneSheet.OneSheetType.{u, v} := by
  intro E B _ _ _ _ _ p hp hsurj
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨e₀, he₀⟩ := hsurj b₀
  obtain ⟨s, ⟨hs₀, hs⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id B) b₀ e₀ he₀
  have hleft : Function.LeftInverse s p := by
    have hcomp : s ∘ p = id :=
      hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id
        (funext fun e => congrFun hs (p e)) e₀
        (show s (p e₀) = e₀ by rw [he₀, hs₀])
    exact congrFun hcomp
  let h : E ≃ₜ B :=
    { toFun := p
      invFun := s
      left_inv := hleft
      right_inv := congrFun hs
      continuous_toFun := hp.continuous
      continuous_invFun := s.continuous }
  refine ⟨h, fun _ => rfl, ?_⟩
  intro b e he
  change s b = e
  rw [← he]
  exact hleft e

/-- The open-sheet definition of covering gives the same homeomorphism conclusion. -/
theorem oneSheet_of_covering : Specs.Geo0702.Holonomy.OneSheet.OneSheetOfCovering.{u, v} := by
  intro E B _ _ _ _ _ p hp
  obtain ⟨hcov, hsurj⟩ := (P202.Topology.coveringBridge E B p).mp hp
  exact oneSheet p hcov hsurj

end Geo0702.Holonomy
