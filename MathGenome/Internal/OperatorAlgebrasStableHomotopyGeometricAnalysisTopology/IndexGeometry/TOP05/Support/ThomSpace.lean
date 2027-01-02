import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSpace

noncomputable section
namespace IndexGeometry.TOP05.ThomSpace

/- Keep the quotient and all its maps definitionally shared with downstream Specs. -/
abbrev pullbackMetric.{u,v} := @Thom.pullbackMetric.{u,v}
abbrev pullbackTotal.{u,v} := @Thom.pullbackTotal.{u,v}
abbrev normSq.{u} := @Thom.normSq.{u}
abbrev Disk.{u} := @Thom.Disk.{u}
abbrev boundary.{u} := @Thom.boundary.{u}
abbrev Sphere.{u} := @Thom.Sphere.{u}
abbrev space.{u} := @Thom.space.{u}
abbrev mk.{u} := @Thom.mk.{u}
abbrev diskMap.{u} := @Thom.diskMap.{u}
abbrev sphereMap.{u} := @Thom.sphereMap.{u}
abbrev map.{u} := @Thom.map.{u}
abbrev pullbackMap.{u} := @Thom.pullbackMap.{u}
abbrev isometryMap.{u} := @Thom.isometryMap.{u}

end IndexGeometry.TOP05.ThomSpace

namespace IndexGeometry.TOP05.Thom

universe u
variable {𝕜 : Type} [RCLike 𝕜] {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y]
  (V : PlaneBundle 𝕜 X) (g : V.Metric)

@[simp] theorem mk_eq_point_iff (p : Disk V g) :
    mk V g p = (space V g).point ↔ p ∈ boundary V g := by
  let test : space V g → Prop := Quot.lift (atInfinity V g)
    (fun _ _ e => propext ⟨fun _ => e.2, fun _ => e.1⟩)
  constructor
  · intro e
    have ht : test (mk V g p) := by rw [e]; exact True.intro
    exact ht
  · intro hp
    exact Quot.sound (r := JointGeometry.Spectra.Specs.collapseRel (atInfinity V g))
      (a := Sum.inl p) (b := Sum.inr PUnit.unit) ⟨hp,True.intro⟩

theorem point_or_mk (q : space V g) :
    q = (space V g).point ∨ ∃ p, mk V g p = q := by
  refine Quot.inductionOn q ?_
  rintro (p|⟨⟩)
  · exact .inr ⟨p,rfl⟩
  · exact .inl rfl

@[simp] theorem map_mk (W : PlaneBundle 𝕜 Y) (h : W.Metric)
    (F : C(V.Total, W.Total)) (e : ∀ p, normSq W h (F p) = normSq V g p)
    (p : Disk V g) :
    map V g W h F e (mk V g p) = mk W h (diskMap V g W h F e p) := rfl

end IndexGeometry.TOP05.Thom
