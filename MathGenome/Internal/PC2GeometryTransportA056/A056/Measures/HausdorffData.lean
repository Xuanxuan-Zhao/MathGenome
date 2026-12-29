import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

namespace A056

namespace HausdorffData
noncomputable section

-- Reuse the shared definitions in the independent interface.
abbrev c := A056.c
abbrev diameterCost {X : Type*} [EMetricSpace X] := A056.diameterCost (X := X)
abbrev HContent {X : Type*} [EMetricSpace X] := A056.HContent (X := X)
abbrev H {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :=
  A056.H (X := X)
abbrev upperIntegral {X : Type*} [MeasurableSpace X] := A056.upperIntegral (X := X)

end
end HausdorffData

@[simp] theorem c_natCast (m : ℕ) : c m = ω m / 2 ^ m := by
  simp [c]

theorem c_of_not_natCast (s : ℝ) (hs : ∀ m : ℕ, s ≠ m) : c s = 1 :=
  ite_eq_right (hs _)

end A056
