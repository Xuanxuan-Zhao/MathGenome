import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MWidthTail
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthDef

noncomputable section

namespace YeChenExp

/-- Width in the chosen terminal coordinate. -/
abbrev terminalWidth := Specs.YeChenExp.MWidthTail.terminalWidth

/-- The width is asymptotically unchanged from every lag at which the
rescaled singular minimum already tends to zero. -/
abbrev WidthTailStable := Specs.YeChenExp.MWidthTail.WidthTailStable

/-- A positive shorter lag with strictly larger limiting scaled width,
vanishing scaled displacement of its mark, and a scaled forward iterate
converging to the identity near zero. -/
abbrev IsWidthDropReturn := Specs.YeChenExp.MWidthTail.IsWidthDropReturn

end YeChenExp
