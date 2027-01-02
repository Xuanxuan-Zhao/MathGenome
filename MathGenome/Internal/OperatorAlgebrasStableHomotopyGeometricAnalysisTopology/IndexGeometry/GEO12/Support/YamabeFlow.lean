import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace IndexGeometry.GEO12.Support.Yamabe
open _root_.IndexGeometry.GEO12

abbrev a := _root_.IndexGeometry.GEO12.Yamabe.a
abbrev p := _root_.IndexGeometry.GEO12.Yamabe.p
abbrev q := _root_.IndexGeometry.GEO12.Yamabe.q
abbrev c := _root_.IndexGeometry.GEO12.Yamabe.c
abbrev L₀ := @_root_.IndexGeometry.GEO12.Yamabe.L₀
abbrev integral := @_root_.IndexGeometry.GEO12.Yamabe.integral
abbrev volume := @_root_.IndexGeometry.GEO12.Yamabe.volume
abbrev r := @_root_.IndexGeometry.GEO12.Yamabe.r
abbrev flow := @_root_.IndexGeometry.GEO12.Yamabe.flow
abbrev conformal := @_root_.IndexGeometry.GEO12.Yamabe.conformal
abbrev factor := @_root_.IndexGeometry.GEO12.Yamabe.factor

/-- D03.04 calls this exponent p. -/
theorem q_eq_critical (n : ℕ) (hn : 3 ≤ n) :
    q n = 2 * (n : ℝ) / ((n : ℝ) - 2) := by
  have h : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
  have hne := sub_ne_zero.mpr h.ne'
  change ((n : ℝ) + 2) / ((n : ℝ) - 2) + 1 = _
  field_simp
  <;> ring

end IndexGeometry.GEO12.Support.Yamabe
