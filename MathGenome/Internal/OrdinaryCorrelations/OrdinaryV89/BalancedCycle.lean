import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BalancedCycle
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCToE
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BalancedFromE
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BToU
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicWindows

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCToE
namespace OrdinaryV89.BalancedCycle

/-- Close the cycle through the frozen implication from the logarithmic test
to mixed affine cancellation. -/
theorem balancedCycle_conditional (cToE : AffineCToESpec.cToEStatement) :
    BalancedCycleSpec.balancedCycleStatement := by
  intro b hb hmul
  have eToBalanced := balancedCorrelations_of_E b hb hmul
  have balancedToB := B_of_balancedCorrelations b
  have bToU := b_to_u b hb
  have uToC := DyadicWindows.ordinaryImpliesLogarithmic b hb
  have cToE' := cToE b hb hmul.2
  have eIffBalanced : E b ↔ BalancedCorrelations b :=
    ⟨eToBalanced, cToE' ∘ uToC ∘ bToU ∘ balancedToB⟩
  exact ⟨eIffBalanced,
    ⟨balancedToB, eToBalanced ∘ cToE' ∘ uToC ∘ bToU⟩,
    ⟨bToU, balancedToB ∘ eToBalanced ∘ cToE' ∘ uToC⟩,
    ⟨uToC, bToU ∘ balancedToB ∘ eToBalanced ∘ cToE'⟩,
    fun hreal => eIffBalanced.trans (balancedCorrelations_iff_evenOrder_of_real b hreal)⟩

end OrdinaryV89.BalancedCycle

theorem _root_.«OrdinaryV89».«BalancedCycle».«balancedCycle» : _root_.«OrdinaryV89».«BalancedCycleSpec».«balancedCycleStatement» :=
  @_root_.«OrdinaryV89».«BalancedCycle».«balancedCycle_conditional» (@_root_.«OrdinaryV89».«AffineCToE».«cToE»)
