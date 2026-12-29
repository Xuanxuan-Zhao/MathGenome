import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GScanAlgorithm

noncomputable section
namespace A056.GScanAlgorithm

-- Reuse the canonical definitions available to downstream Specs.
abbrev lexLE := GScan.lexLE
abbrev sort := GScan.sort
abbrev samePoint := GScan.samePoint
abbrev unique := GScan.unique
abbrev turn := GScan.turn
abbrev trim := GScan.trim
abbrev push := GScan.push
abbrev scan := GScan.scan
abbrev joinChains := GScan.joinChains
abbrev hull := GScan.hull
abbrev lexCost := GScan.lexCost
abbrev mergeCost := GScan.mergeCost
abbrev sortCost := GScan.sortCost
abbrev uniqueCost := GScan.uniqueCost
abbrev trimCost := GScan.trimCost
abbrev scanCost := GScan.scanCost
abbrev cost := GScan.cost
abbrev exposedEdge := GScan.exposedEdge
abbrev cyclicHull := GScan.cyclicHull

end A056.GScanAlgorithm
