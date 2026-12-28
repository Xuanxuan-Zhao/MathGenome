import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Descent.StrictComplexDescent

namespace Specs.JointFoundations.FND08

universe u v w

noncomputable section

set_option linter.checkUnivs false
private def signatureOf {T : Sort*} (_ : T) := T

/- Use ordered tensor powers throughout. Position 0 carries N on the left,
position 1 on the right. The category uses the commuting square as its Hom. -/

abbrev StrictModuleDatum := @StrictModuleDataSpec.Datum.{u,v,w}
def StrictModuleDatumType := signatureOf (@StrictModuleDatum.{u,v,w})

abbrev StrictModuleHom := @StrictModuleDataSpec.Hom.{u,v,w}
def StrictModuleHomType := signatureOf (@StrictModuleHom.{u,v,w})

abbrev strictModuleCategory := @StrictModuleDataSpec.category.{u,v,w}
def strictModuleCategoryType := signatureOf (@strictModuleCategory.{u,v,w})

abbrev StrictComplexDatum := @StrictComplexDescentSpec.Datum.{u,v,w}
def StrictComplexDatumType := signatureOf (@StrictComplexDatum.{u,v,w})

abbrev StrictComplexHom := @StrictComplexDescentSpec.Hom.{u,v,w}
def StrictComplexHomType := signatureOf (@StrictComplexHom.{u,v,w})

abbrev DegreewiseDescent := @StrictComplexDescentSpec.Degreewise.{u,v,w}
def DegreewiseDescentType := signatureOf (@DegreewiseDescent.{u,v,w})

def strictOrderedPowersType : Prop := StrictModuleDataSpec.OrderedPowers.{u,v}

def strictBinaryModelsType : Prop := StrictModuleDataSpec.BinaryModuleModels.{u,v,w}

def strictDegreewisePresentationType : Prop := StrictComplexDescentSpec.DegreewisePresentation.{u,v,w}

end

end Specs.JointFoundations.FND08
