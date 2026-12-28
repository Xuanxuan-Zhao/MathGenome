import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SpaceOperads

noncomputable section
namespace JointFoundations.FND08
universe u v w s t

set_option linter.checkUnivs false in
abbrev SimplicialColoredOperad.{a,b,c} := SimplicialOperad.{a,b,c}
set_option linter.checkUnivs false in
abbrev TopologicalColoredOperad.{a,b,c} := TopologicalOperad.{a,b,c}

abbrev SimplicialOperadMap (P : SimplicialOperad.{u,v,w}) (Q : SimplicialOperad.{s,t,w}) :=
  P.Hom Q

abbrev TopologicalOperadMap (P : TopologicalOperad.{u,v,w}) (Q : TopologicalOperad.{s,t,w}) :=
  P.Hom Q

abbrev discreteTop := Specs.JointFoundations.FND08.discreteTop.{u,v,w}
abbrev discreteTopMap := @Specs.JointFoundations.FND08.discreteTopMap.{u,v,w,s,t}

abbrev discreteSimp := Specs.JointFoundations.FND08.discreteSimp.{u,v,w}
abbrev discreteSimpMap := @Specs.JointFoundations.FND08.discreteSimpMap.{u,v,w,s,t}

abbrev singularOperad := Specs.JointFoundations.FND08.singularOperad.{u,v,w}
abbrev singularOperadMap := @Specs.JointFoundations.FND08.singularOperadMap.{u,v,w,s,t}

end JointFoundations.FND08
