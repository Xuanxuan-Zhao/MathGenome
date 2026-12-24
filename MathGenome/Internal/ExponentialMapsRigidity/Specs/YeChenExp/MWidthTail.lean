import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.Order.Real

noncomputable section

open Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.MWidthTail

/-- Select the width in the relative coordinate (`true`) or the additive
coordinate (`false`). The choice is fixed for the history. -/
def terminalWidth : Bool → CWidthDef.terminalWidth_type
  | true => CWidthDef.relativeWidth
  | false => CWidthDef.additiveWidth

abbrev terminalWidth_type := Bool → CWidthDef.terminalWidth_type

abbrev WidthTailStable_type :=
  Limits.FreeUltrafilter → ℂ → Set ℂ → Bool →
    (ℕ → ℂ) → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℝ) → Prop

/-- The tail condition in (16.2). Each test lag may vary along the same
ultrafilter as the history. -/
def WidthTailStable : WidthTailStable_type := fun U c Γ relative x q m r =>
  let l := Limits.freeFilter U
  let W n i := terminalWidth relative c Γ (x n) (q n) (m n) i
  ∀ t : ℕ → ℕ, (∀ᶠ n in l, 1 ≤ t n ∧ t n ≤ q n) →
    Tendsto (fun n => Exp.b c (t n) / ENNReal.ofReal (r n)) l (𝓝 0) →
    Tendsto (fun n => W n (q n) / W n (t n)) l (𝓝 1)

abbrev IsWidthDropReturn_type :=
  Limits.FreeUltrafilter → ℂ → Set ℂ → Bool →
    (ℕ → ℂ) → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℝ) → (ℕ → ℕ) → Prop

/-- The return condition in (16.3) at lag `D` and scale `e`. The width
comparison uses extended-real limits, allowing the earlier width ratio
to tend to infinity. -/
def IsWidthDropReturn : IsWidthDropReturn_type := fun U c Γ relative x q m e D =>
  let l := Limits.freeFilter U
  let W n i := terminalWidth relative c Γ (x n) (q n) (m n) i
  let y n i := CPuzzleDef.lagPoint c (x n) (q n) i
  let τ n := if relative then CWidthDef.relativeTerminal (y n 0)
    else CWidthDef.additiveTerminal (y n 0)
  let τinv n := if relative then CWidthDef.relativeTerminalInv (y n 0)
    else CWidthDef.additiveTerminalInv (y n 0)
  let A n := CWidthDef.affineForwardIterate c (D n) (τ n) (τinv n)
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, 0 < e n ∧ e n ≤ C) ∧
  (∀ᶠ n in l, 1 ≤ D n ∧ D n < q n) ∧
  (∃ Lq LD : EReal, Lq < LD ∧
    Tendsto (fun n => ((W n (q n) / e n : ℝ) : EReal)) l (𝓝 Lq) ∧
    Tendsto (fun n => ((W n (D n) / e n : ℝ) : EReal)) l (𝓝 LD)) ∧
  Asymptotics.IsLittleO l (fun n => τinv n (y n (D n))) e ∧
  ∃ s : ℝ, 0 < s ∧
    Limits.CompactConvergesOn l (fun _ => Set.univ) (Base.disk 0 s)
      (fun n z => A n ((e n : ℂ) * z) / (e n : ℂ)) id

end Specs.YeChenExp.MWidthTail
