import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGauge

namespace JointTopology.Bundles.BGauge
open private same_fiber from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
noncomputable section

abbrev gaugeGroup : GaugeExpected.gaugeGroupType := @GaugeData.gaugeGroup
abbrev Mark : GaugeExpected.MarkType := @GaugeData.Mark
abbrev basedGauge : GaugeExpected.basedGaugeType := @GaugeData.basedGauge
abbrev conjugation : GaugeExpected.conjugationType := @GaugeData.conjugation
abbrev AdP : GaugeExpected.AdPType := @GaugeData.AdP
abbrev adProj : GaugeExpected.adProjType := @GaugeData.adProj
abbrev AdFiber : GaugeExpected.AdFiberType := @GaugeData.AdFiber
abbrev adMk : GaugeExpected.adMkType := @GaugeData.adMk
abbrev frameEquiv : GaugeExpected.frameEquivType := @GaugeData.frameEquiv
abbrev adGroup : GaugeExpected.adGroupType := @GaugeData.adGroup
abbrev SmoothAdSection : GaugeExpected.SmoothAdSectionType := @GaugeData.SmoothAdSection
abbrev IsFlat : GaugeExpected.IsFlatType := @GaugeData.IsFlat
abbrev IsFlatIso : GaugeExpected.IsFlatIsoType := @GaugeData.IsFlatIso
abbrev IsMarkedFlatIso : GaugeExpected.IsMarkedFlatIsoType := @GaugeData.IsMarkedFlatIso

/-- The transported group operation is ordinary multiplication in every frame. -/
theorem adMk_mul : GaugeExpected.adMk_mulType := by
  intro n d M G P _ _ _ _ X L H B x p a b
  let q := GaugeData.frame B x
  let e := (GaugeData.frameEquiv B q).symm
  obtain ⟨g, hg, _⟩ := same_fiber B.toPrincipalBundle q.val p.val
    (q.property.trans p.property.symm)
  have coord (v : G) : e (GaugeData.adMk B p v) = MulAut.conj g v := by
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    symm
    refine Subtype.ext (Quotient.sound ⟨g, hg.symm, ?_⟩)
    change v = GaugeData.conjugation G g⁻¹ (GaugeData.conjugation G g v)
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  apply e.injective
  change e (e.symm (e (GaugeData.adMk B p a) * e (GaugeData.adMk B p b))) = _
  rw [Equiv.apply_symm_apply, coord, coord, coord, map_mul]

end
end JointTopology.Bundles.BGauge
