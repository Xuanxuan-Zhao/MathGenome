import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Stein

noncomputable section
universe u
namespace FourVolumes.AN05.Stein

abbrev GlobalHolomorphic := @FourVolumes.AN05.GlobalHolomorphic.{u}
abbrev globalGerm := @FourVolumes.AN05.globalGerm.{u}
abbrev globalValue := @FourVolumes.AN05.globalValue.{u}
abbrev holomorphicHull := @FourVolumes.AN05.ComplexSpace.holomorphicHull.{u}
abbrev HolomorphicallyConvex := @FourVolumes.AN05.ComplexSpace.HolomorphicallyConvex.{u}
abbrev HolomorphicallySeparable := @FourVolumes.AN05.HolomorphicallySeparable.{u}
abbrev GlobalChartCoordinates := @FourVolumes.AN05.GlobalChartCoordinates.{u}
abbrev IsStein := @FourVolumes.AN05.IsStein.{u}

@[simp] theorem holomorphicHull_empty {X : TopCat.{u}} (A : ComplexSpace X) :
    holomorphicHull A ∅ = ∅ := by
  ext x
  simp [holomorphicHull, FourVolumes.AN05.ComplexSpace.holomorphicHull]

end FourVolumes.AN05.Stein
