import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.FramePrincipalUpgrade
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Bundles.FramePrincipalUpgrade
open Specs.Geo0702.Core.PrincipalGluing Geo0702.PrincipalGluing
open private bundleCover bundleCharts inducedCocycle induced_transition transportBundle from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

/-- Glue the transition cocycle and transport the smooth atlas along the
isomorphism which is the identity in each prescribed trivialization. -/
theorem result : statement := by
  intro n d X P G _ _ _ _ S L H B h
  let U := bundleCover B
  let A := bundleCharts B
  let C := inducedCocycle A
  have hs : C.IsSmooth S L := by
    intro i j
    exact h i.val i.property j.val j.property
  have hall : B.charts = Set.range A.chart := by
    ext c
    constructor
    · exact fun hc => ⟨⟨c, hc⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact A.mem_charts i
  obtain ⟨Q, t, D, F, hF⟩ := smoothGluing H C hs
  let := t
  let a : (i : B.charts) → U.U i → G := fun _ _ => 1
  have ha : Compatible C C a := by simp [Compatible, a]
  obtain ⟨φ, hφ⟩ := (changeOfSections F A C C hF (induced_transition A) a).mp
    ⟨fun _ => continuous_const, ha⟩
  have he (i : B.charts) (x : U.U i) (v : G) :
      φ.toHomeomorph (F.point i x v) = A.point i x v := by
    simpa only [a, one_mul] using hφ i x v
  exact ⟨transportBundle D F A hall φ he, rfl⟩

end JointTopology.Bundles.FramePrincipalUpgrade
