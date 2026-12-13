import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSite

open AlgebraicGeometry CategoryTheory

noncomputable section
namespace GeoVolumeTwo.EtaSite

@[reducible] def Site_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.SiteType.{u} :=
  @GeoVolumeTwo.Etale.Site.{u}

@[reducible] def topology_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.topologyType.{u} :=
  @GeoVolumeTwo.Etale.topology.{u}

@[reducible] def Point_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.PointType.{u} :=
  @GeoVolumeTwo.Etale.Point.{u}

@[reducible] def integerCoefficients_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.integerCoefficientsType.{u} :=
  @GeoVolumeTwo.Etale.integerCoefficients.{u}

@[reducible] def cyclicCoefficients_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.cyclicCoefficientsType.{u} :=
  @GeoVolumeTwo.Etale.cyclicCoefficients.{u}

@[reducible] def SetSheaf_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.SetSheafType.{u} :=
  @GeoVolumeTwo.Etale.SetSheaf.{u}

@[reducible] def constantSet_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.constantSetType.{u} :=
  @GeoVolumeTwo.Etale.constantSet.{u}

@[reducible] def stalkSet_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.stalkSetType.{u} :=
  @GeoVolumeTwo.Etale.stalkSet.{u}

def finiteLocallyConstantSet_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.finiteLocallyConstantSetType.{u} :=
  @GeoVolumeTwo.Etale.finiteLocallyConstantSet.{u}

@[reducible] def AbSheaf_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.AbSheafType.{u} :=
  @GeoVolumeTwo.Etale.AbSheaf.{u}

@[reducible] def constantAb_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.constantAbType.{u} :=
  @GeoVolumeTwo.Etale.constantAb.{u}

@[reducible] def stalkAb_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.stalkAbType.{u} :=
  @GeoVolumeTwo.Etale.stalkAb.{u}

def torsionAb_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.torsionAbType.{u} :=
  @GeoVolumeTwo.Etale.torsionAb.{u}

def finiteLocallyConstantAb_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.finiteLocallyConstantAbType.{u} :=
  @GeoVolumeTwo.Etale.finiteLocallyConstantAb.{u}

@[reducible] def ModSheaf_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.ModSheafType.{u} :=
  @GeoVolumeTwo.Etale.ModSheaf.{u}

@[reducible] def constantMod_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.constantModType.{u} :=
  @GeoVolumeTwo.Etale.constantMod.{u}

@[reducible] def stalkMod_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.stalkModType.{u} :=
  @GeoVolumeTwo.Etale.stalkMod.{u}

def torsionMod_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.torsionModType.{u} :=
  @GeoVolumeTwo.Etale.torsionMod.{u}

def finiteLocallyConstantMod_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.finiteLocallyConstantModType.{u} :=
  @GeoVolumeTwo.Etale.finiteLocallyConstantMod.{u}

def free_conditional.{u} : Specs.GeoVolumeTwo.EtaSite.freeType.{u} :=
  @GeoVolumeTwo.Etale.free.{u}

theorem coverIff_conditional.{v,u} : Specs.GeoVolumeTwo.EtaSite.coverIff.{v,u} := by
  intro X W ι Z f
  exact Scheme.ofArrows_mem_smallEtaleTopology_iff f

end GeoVolumeTwo.EtaSite

universe v8_closure_19a3ad9144899f44_u0 v8_closure_19a3ad9144899f44_u1
abbrev _root_.«GeoVolumeTwo».«EtaSite».«AbSheaf» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«AbSheafType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«AbSheaf_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«ModSheaf» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«ModSheafType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«ModSheaf_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«Point» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«PointType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«Point_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«SetSheaf» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«SetSheafType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«SetSheaf_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«Site» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«SiteType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«Site_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«constantAb» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«constantAbType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«constantAb_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«constantMod» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«constantModType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«constantMod_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«constantSet» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«constantSetType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«constantSet_conditional».{v8_closure_19a3ad9144899f44_u0}
theorem _root_.«GeoVolumeTwo».«EtaSite».«coverIff» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«coverIff».{v8_closure_19a3ad9144899f44_u0, v8_closure_19a3ad9144899f44_u1} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«coverIff_conditional».{v8_closure_19a3ad9144899f44_u0, v8_closure_19a3ad9144899f44_u1}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«cyclicCoefficients» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«cyclicCoefficientsType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«cyclicCoefficients_conditional».{v8_closure_19a3ad9144899f44_u0}
noncomputable def _root_.«GeoVolumeTwo».«EtaSite».«finiteLocallyConstantAb» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«finiteLocallyConstantAbType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«finiteLocallyConstantAb_conditional».{v8_closure_19a3ad9144899f44_u0}
noncomputable def _root_.«GeoVolumeTwo».«EtaSite».«finiteLocallyConstantMod» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«finiteLocallyConstantModType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«finiteLocallyConstantMod_conditional».{v8_closure_19a3ad9144899f44_u0}
noncomputable def _root_.«GeoVolumeTwo».«EtaSite».«finiteLocallyConstantSet» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«finiteLocallyConstantSetType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«finiteLocallyConstantSet_conditional».{v8_closure_19a3ad9144899f44_u0}
noncomputable def _root_.«GeoVolumeTwo».«EtaSite».«free» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«freeType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«free_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«integerCoefficients» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«integerCoefficientsType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«integerCoefficients_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«stalkAb» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«stalkAbType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«stalkAb_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«stalkMod» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«stalkModType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«stalkMod_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«stalkSet» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«stalkSetType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«stalkSet_conditional».{v8_closure_19a3ad9144899f44_u0}
abbrev _root_.«GeoVolumeTwo».«EtaSite».«topology» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«topologyType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«topology_conditional».{v8_closure_19a3ad9144899f44_u0}
noncomputable def _root_.«GeoVolumeTwo».«EtaSite».«torsionAb» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«torsionAbType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«torsionAb_conditional».{v8_closure_19a3ad9144899f44_u0}
noncomputable def _root_.«GeoVolumeTwo».«EtaSite».«torsionMod» : _root_.«Specs».«GeoVolumeTwo».«EtaSite».«torsionModType».{v8_closure_19a3ad9144899f44_u0} :=
  @_root_.«GeoVolumeTwo».«EtaSite».«torsionMod_conditional».{v8_closure_19a3ad9144899f44_u0}
