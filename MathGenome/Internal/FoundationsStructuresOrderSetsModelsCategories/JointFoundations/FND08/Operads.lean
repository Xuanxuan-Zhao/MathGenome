import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Operads

namespace JointFoundations.FND08

set_option linter.checkUnivs false in
/-- Ordinary symmetric colored operads, with the common finite-set interface. -/
abbrev SymmetricColoredOperad.{u,v,w} := ColoredOperad.{u,v,w}

/-- Maps of ordinary operads with a possibly nonidentity color map. -/
abbrev OperadMap.{u,v,w,s,t} (P : SymmetricColoredOperad.{u,v,w})
    (Q : SymmetricColoredOperad.{s,t,w}) := ColoredOperad.Hom P Q

end JointFoundations.FND08
