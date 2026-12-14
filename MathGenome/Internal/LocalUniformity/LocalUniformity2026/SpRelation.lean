import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRelation

namespace LocalUniformity.SpRelation

open SpRelationSpec

noncomputable section

def windowFamily.{u,v,w} : windowFamilyType.{u,v,w} :=
  @WindowFamily.{u,v,w}

def window.{u,v,w} : windowType.{u,v,w} :=
  @SpRelationSpec.window.{u,v,w}

def position.{u,v,w} : positionType.{u,v,w} :=
  @SpRelationSpec.position.{u,v,w}

def hasWeight.{u,v} : hasWeightType.{u,v} :=
  @HasWeight.{u,v}

def hasDiameter.{u,v} : hasDiameterType.{u,v} :=
  @HasDiameter.{u,v}

def comparison.{u,v,w} : comparisonType.{u,v,w} :=
  @Comparison.{u,v,w}

def related.{u,v,w} : relatedType.{u,v,w} :=
  @Related.{u,v,w}

def isCluster.{u,v,w} : isClusterType.{u,v,w} :=
  @IsCluster.{u,v,w}

def labelMultiplicity.{w} : labelMultiplicityType.{w} :=
  @SpRelationSpec.labelMultiplicity.{w}

def isRootAt.{u,v,w} : isRootAtType.{u,v,w} :=
  @IsRootAt.{u,v,w}

end

end LocalUniformity.SpRelation
