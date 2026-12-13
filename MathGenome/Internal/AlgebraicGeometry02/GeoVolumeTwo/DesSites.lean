import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesSites

open CategoryTheory CategoryTheory.Pseudofunctor.DescentData'
namespace GeoVolumeTwo.DesSites
noncomputable section

def fpqcPrecoverage_conditional.{u} : Specs.GeoVolumeTwo.DesSites.precoverageType.{u} :=
  @GeoVolumeTwo.Descent.fpqcPrecoverage.{u}

def fppfPrecoverage_conditional.{u} : Specs.GeoVolumeTwo.DesSites.precoverageType.{u} :=
  @GeoVolumeTwo.Descent.fppfPrecoverage.{u}

def fpqcTopology_conditional.{u} : Specs.GeoVolumeTwo.DesSites.topologyType.{u} :=
  @GeoVolumeTwo.Descent.fpqcTopology.{u}

def fppfTopology_conditional.{u} : Specs.GeoVolumeTwo.DesSites.topologyType.{u} :=
  @GeoVolumeTwo.Descent.fppfTopology.{u}

def fpqcPrecoverageOver_conditional.{u} : Specs.GeoVolumeTwo.DesSites.precoverageOverType.{u} :=
  @GeoVolumeTwo.Descent.fpqcPrecoverageOver.{u}

def fppfPrecoverageOver_conditional.{u} : Specs.GeoVolumeTwo.DesSites.precoverageOverType.{u} :=
  @GeoVolumeTwo.Descent.fppfPrecoverageOver.{u}

def fpqcTopologyOver_conditional.{u} : Specs.GeoVolumeTwo.DesSites.topologyOverType.{u} :=
  @GeoVolumeTwo.Descent.fpqcTopologyOver.{u}

def fppfTopologyOver_conditional.{u} : Specs.GeoVolumeTwo.DesSites.topologyOverType.{u} :=
  @GeoVolumeTwo.Descent.fppfTopologyOver.{u}

def Data_conditional.{u,v,w,z,t} : Specs.GeoVolumeTwo.DesSites.dataType.{u,v,w,z,t} :=
  @GeoVolumeTwo.Descent.Data.{u,v,w,z,t}

def restriction_conditional.{u,v,w,z,t} : Specs.GeoVolumeTwo.DesSites.restrictionType.{u,v,w,z,t} :=
  @GeoVolumeTwo.Descent.restriction.{u,v,w,z,t}

def Effective_conditional.{u,v,w,z,t} : Specs.GeoVolumeTwo.DesSites.effectiveType.{u,v,w,z,t} :=
  @GeoVolumeTwo.Descent.Effective.{u,v,w,z,t}

/-- Pull the triple equation back along the small diagonal. The resulting
idempotent is invertible because pullback preserves the overlap isomorphism. -/
theorem diagonal_conditional.{u,v,w,z,t} :
    Specs.GeoVolumeTwo.DesSites.diagonal.{u,v,w,z,t} := by
  intro C inst F ι S X f sq tr obj θ hθ hc i
  let d := pullHom' θ (f i) (𝟙 (X i)) (𝟙 (X i))
  have hd : d ≫ d = d :=
    comp_pullHom'' θ hc (f i) (𝟙 (X i)) (𝟙 (X i)) (𝟙 (X i))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  have : IsIso d := by
    unfold d pullHom' Pseudofunctor.LocallyDiscreteOpToCat.pullHom
    infer_instance
  exact (cancel_epi d).mp (hd.trans (Category.comp_id d).symm)

end
end GeoVolumeTwo.DesSites

universe v8_closure_93d59518f75a471f_u0 v8_closure_93d59518f75a471f_u1 v8_closure_93d59518f75a471f_u2 v8_closure_93d59518f75a471f_u3 v8_closure_93d59518f75a471f_u4
abbrev _root_.«GeoVolumeTwo».«DesSites».«Data» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«dataType».{v8_closure_93d59518f75a471f_u0, v8_closure_93d59518f75a471f_u1, v8_closure_93d59518f75a471f_u2, v8_closure_93d59518f75a471f_u3, v8_closure_93d59518f75a471f_u4} :=
  @_root_.«GeoVolumeTwo».«DesSites».«Data_conditional».{v8_closure_93d59518f75a471f_u0, v8_closure_93d59518f75a471f_u1, v8_closure_93d59518f75a471f_u2, v8_closure_93d59518f75a471f_u3, v8_closure_93d59518f75a471f_u4}
abbrev _root_.«GeoVolumeTwo».«DesSites».«Effective» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«effectiveType».{v8_closure_93d59518f75a471f_u0, v8_closure_93d59518f75a471f_u1, v8_closure_93d59518f75a471f_u2, v8_closure_93d59518f75a471f_u3, v8_closure_93d59518f75a471f_u4} :=
  @_root_.«GeoVolumeTwo».«DesSites».«Effective_conditional».{v8_closure_93d59518f75a471f_u0, v8_closure_93d59518f75a471f_u1, v8_closure_93d59518f75a471f_u2, v8_closure_93d59518f75a471f_u3, v8_closure_93d59518f75a471f_u4}
theorem _root_.«GeoVolumeTwo».«DesSites».«diagonal» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«diagonal».{v8_closure_93d59518f75a471f_u0, v8_closure_93d59518f75a471f_u1, v8_closure_93d59518f75a471f_u2, v8_closure_93d59518f75a471f_u3, v8_closure_93d59518f75a471f_u4} :=
  @_root_.«GeoVolumeTwo».«DesSites».«diagonal_conditional».{v8_closure_93d59518f75a471f_u0, v8_closure_93d59518f75a471f_u1, v8_closure_93d59518f75a471f_u2, v8_closure_93d59518f75a471f_u3, v8_closure_93d59518f75a471f_u4}
abbrev _root_.«GeoVolumeTwo».«DesSites».«fppfPrecoverage» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«precoverageType».{v8_closure_93d59518f75a471f_u0} :=
  @_root_.«GeoVolumeTwo».«DesSites».«fppfPrecoverage_conditional».{v8_closure_93d59518f75a471f_u0}
abbrev _root_.«GeoVolumeTwo».«DesSites».«fppfPrecoverageOver» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«precoverageOverType».{v8_closure_93d59518f75a471f_u0} :=
  @_root_.«GeoVolumeTwo».«DesSites».«fppfPrecoverageOver_conditional».{v8_closure_93d59518f75a471f_u0}
abbrev _root_.«GeoVolumeTwo».«DesSites».«fppfTopology» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«topologyType».{v8_closure_93d59518f75a471f_u0} :=
  @_root_.«GeoVolumeTwo».«DesSites».«fppfTopology_conditional».{v8_closure_93d59518f75a471f_u0}
abbrev _root_.«GeoVolumeTwo».«DesSites».«fppfTopologyOver» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«topologyOverType».{v8_closure_93d59518f75a471f_u0} :=
  @_root_.«GeoVolumeTwo».«DesSites».«fppfTopologyOver_conditional».{v8_closure_93d59518f75a471f_u0}
abbrev _root_.«GeoVolumeTwo».«DesSites».«fpqcPrecoverage» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«precoverageType».{v8_closure_93d59518f75a471f_u0} :=
  @_root_.«GeoVolumeTwo».«DesSites».«fpqcPrecoverage_conditional».{v8_closure_93d59518f75a471f_u0}
abbrev _root_.«GeoVolumeTwo».«DesSites».«fpqcPrecoverageOver» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«precoverageOverType».{v8_closure_93d59518f75a471f_u0} :=
  @_root_.«GeoVolumeTwo».«DesSites».«fpqcPrecoverageOver_conditional».{v8_closure_93d59518f75a471f_u0}
abbrev _root_.«GeoVolumeTwo».«DesSites».«fpqcTopology» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«topologyType».{v8_closure_93d59518f75a471f_u0} :=
  @_root_.«GeoVolumeTwo».«DesSites».«fpqcTopology_conditional».{v8_closure_93d59518f75a471f_u0}
abbrev _root_.«GeoVolumeTwo».«DesSites».«fpqcTopologyOver» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«topologyOverType».{v8_closure_93d59518f75a471f_u0} :=
  @_root_.«GeoVolumeTwo».«DesSites».«fpqcTopologyOver_conditional».{v8_closure_93d59518f75a471f_u0}
noncomputable def _root_.«GeoVolumeTwo».«DesSites».«restriction» : _root_.«Specs».«GeoVolumeTwo».«DesSites».«restrictionType».{v8_closure_93d59518f75a471f_u0, v8_closure_93d59518f75a471f_u1, v8_closure_93d59518f75a471f_u2, v8_closure_93d59518f75a471f_u3, v8_closure_93d59518f75a471f_u4} :=
  @_root_.«GeoVolumeTwo».«DesSites».«restriction_conditional».{v8_closure_93d59518f75a471f_u0, v8_closure_93d59518f75a471f_u1, v8_closure_93d59518f75a471f_u2, v8_closure_93d59518f75a471f_u3, v8_closure_93d59518f75a471f_u4}
