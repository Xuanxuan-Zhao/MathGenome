import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleData

universe u
noncomputable section

namespace GeoVolumeTwo.ModuleData

def ModuleSheaf_conditional : Specs.GeoVolumeTwo.ModuleData.ModuleSheafType.{u} :=
  @GeoVolumeTwo.ModuleSheaf.{u}

def associatedSheaf_conditional : Specs.GeoVolumeTwo.ModuleData.associatedSheafType.{u} :=
  @GeoVolumeTwo.associatedSheaf.{u}

def IsQuasicoherent_conditional : Specs.GeoVolumeTwo.ModuleData.modulePredicateType.{u} :=
  @GeoVolumeTwo.IsQuasicoherent.{u}

def IsCoherent_conditional : Specs.GeoVolumeTwo.ModuleData.modulePredicateType.{u} :=
  @GeoVolumeTwo.IsCoherent.{u}

def IsFiniteLocallyFree_conditional : Specs.GeoVolumeTwo.ModuleData.modulePredicateType.{u} :=
  @GeoVolumeTwo.IsFiniteLocallyFree.{u}

def IsLocallyFreeOfRank_conditional : Specs.GeoVolumeTwo.ModuleData.IsLocallyFreeOfRankType.{u} :=
  @GeoVolumeTwo.IsLocallyFreeOfRank.{u}

def IsRelativelyFlat_conditional : Specs.GeoVolumeTwo.ModuleData.IsRelativelyFlatType.{u} :=
  @GeoVolumeTwo.IsRelativelyFlat.{u}

def modulePullback_conditional : Specs.GeoVolumeTwo.ModuleData.modulePullbackType.{u} :=
  @GeoVolumeTwo.modulePullback.{u}

def moduleBaseChange_conditional : Specs.GeoVolumeTwo.ModuleData.moduleBaseChangeType.{u} :=
  @GeoVolumeTwo.moduleBaseChange.{u}

end GeoVolumeTwo.ModuleData

abbrev _root_.«GeoVolumeTwo».«ModuleData».«IsCoherent» : _root_.«Specs».«GeoVolumeTwo».«ModuleData».«modulePredicateType» :=
  @_root_.«GeoVolumeTwo».«ModuleData».«IsCoherent_conditional»
abbrev _root_.«GeoVolumeTwo».«ModuleData».«IsFiniteLocallyFree» : _root_.«Specs».«GeoVolumeTwo».«ModuleData».«modulePredicateType» :=
  @_root_.«GeoVolumeTwo».«ModuleData».«IsFiniteLocallyFree_conditional»
noncomputable def _root_.«GeoVolumeTwo».«ModuleData».«IsLocallyFreeOfRank» : _root_.«Specs».«GeoVolumeTwo».«ModuleData».«IsLocallyFreeOfRankType» :=
  @_root_.«GeoVolumeTwo».«ModuleData».«IsLocallyFreeOfRank_conditional»
abbrev _root_.«GeoVolumeTwo».«ModuleData».«IsQuasicoherent» : _root_.«Specs».«GeoVolumeTwo».«ModuleData».«modulePredicateType» :=
  @_root_.«GeoVolumeTwo».«ModuleData».«IsQuasicoherent_conditional»
noncomputable def _root_.«GeoVolumeTwo».«ModuleData».«IsRelativelyFlat» : _root_.«Specs».«GeoVolumeTwo».«ModuleData».«IsRelativelyFlatType» :=
  @_root_.«GeoVolumeTwo».«ModuleData».«IsRelativelyFlat_conditional»
abbrev _root_.«GeoVolumeTwo».«ModuleData».«ModuleSheaf» : _root_.«Specs».«GeoVolumeTwo».«ModuleData».«ModuleSheafType» :=
  @_root_.«GeoVolumeTwo».«ModuleData».«ModuleSheaf_conditional»
noncomputable def _root_.«GeoVolumeTwo».«ModuleData».«associatedSheaf» : _root_.«Specs».«GeoVolumeTwo».«ModuleData».«associatedSheafType» :=
  @_root_.«GeoVolumeTwo».«ModuleData».«associatedSheaf_conditional»
noncomputable def _root_.«GeoVolumeTwo».«ModuleData».«moduleBaseChange» : _root_.«Specs».«GeoVolumeTwo».«ModuleData».«moduleBaseChangeType» :=
  @_root_.«GeoVolumeTwo».«ModuleData».«moduleBaseChange_conditional»
noncomputable def _root_.«GeoVolumeTwo».«ModuleData».«modulePullback» : _root_.«Specs».«GeoVolumeTwo».«ModuleData».«modulePullbackType» :=
  @_root_.«GeoVolumeTwo».«ModuleData».«modulePullback_conditional»
