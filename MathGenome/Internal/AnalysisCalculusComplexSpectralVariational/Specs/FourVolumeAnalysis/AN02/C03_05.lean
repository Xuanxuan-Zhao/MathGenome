import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C04.RegularLevel

namespace Specs.FourVolumeAnalysis.AN02

-- The D04 propositions use the same level in the open domain and the same
-- coordinate graphs for the local theorem, changes of charts and atlas.
def regular_level_local : Prop := Specs.D04.C04.RegularLevel.regular_level_localType

def graph_geometry : Prop := Specs.D04.C04.RegularLevel.graph_geometryType

def graph_transitions : Prop := Specs.D04.C04.RegularLevel.graph_transitionsType

def regular_level_manifold : Prop := Specs.D04.C04.RegularLevel.regular_level_manifoldType

def empty_level : Prop := Specs.D04.C04.RegularLevel.empty_levelType

end Specs.FourVolumeAnalysis.AN02
