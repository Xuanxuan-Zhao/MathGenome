import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MultiplicativeInverse
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Conductor
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Distance
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Fixed
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Height
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Model

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Conductor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Distance
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Height
namespace LocalUniformity.MultiplicativeInverse

theorem chosenPairBounds_conditional.{u,v}
    (conductor : ConductorSpec.boundedConductorStatement.{u,v})
    (distance : DistanceSpec.boundedDistanceStatement.{u,v})
    (polynomialBox : FixedSpec.polynomialBoxStatement.{u,v})
    (height : HeightSpec.heightBoundStatement.{u,v}) :
    MultiplicativeInverseSpec.chosenPairBoundsStatement.{u,v} := by
  intro N k dim M B F hF η hη
  obtain ⟨C, A, Xbox, Hbox, _, _, hbox⟩ := polynomialBox B F hF η hη
  obtain ⟨Q, Hcond, hcond⟩ := conductor hF.1 B F hF η hη
  obtain ⟨Xcond, hcond⟩ := hcond A C
  obtain ⟨D, Xdist, Hdist, hD, hdist⟩ := distance hF.1 B F hF η hη
  obtain ⟨K, Hheight, hK, hheight⟩ := height hF.1 B F hF η hη
  obtain ⟨Xheight, hheight⟩ := hheight A C
  refine ⟨max 1 (max Xbox (max Xcond (max Xdist Xheight))),
    max 1 (max Hbox (max Hcond (max Hdist Hheight))), max 1 Q, D, K,
    zero_lt_one.trans_le (le_max_left _ _), zero_lt_one.trans_le (le_max_left _ _),
    Nat.zero_lt_one.trans_le (le_max_left _ _), hD, hK, ?_⟩
  intro X H f a hX hH hHX hf hm ha hb
  have ⟨_, hXbox, hXcond, hXdist, hXheight⟩ :
      1 ≤ X ∧ Xbox ≤ X ∧ Xcond ≤ X ∧ Xdist ≤ X ∧ Xheight ≤ X := by
    simpa only [max_le_iff] using hX
  have ⟨hHone, hHbox, hHcond, hHdist, hHheight⟩ :
      1 ≤ H ∧ Hbox ≤ H ∧ Hcond ≤ H ∧ Hdist ≤ H ∧ Hheight ≤ H := by
    simpa only [max_le_iff] using hH
  have hshort : ShortAdmissible X H := ⟨zero_lt_one.trans_le hHone, hHX⟩
  obtain ⟨hq, ht⟩ := hbox X H f a hXbox hHbox hshort hf hm ha hb
  exact ⟨(hcond X H f a hXcond hHcond hshort hf hm ha hb hq ht).trans (le_max_right _ _),
    hdist X H f a hXdist hHdist hshort hf hm ha hb,
    hheight X H f a hXheight hHheight hshort hf hm ha hb hq ht⟩

theorem inverseTheorem_conditional.{u,v}
    (conductor : ConductorSpec.boundedConductorStatement.{u,v})
    (distance : DistanceSpec.boundedDistanceStatement.{u,v})
    (polynomialBox : FixedSpec.polynomialBoxStatement.{u,v})
    (height : HeightSpec.heightBoundStatement.{u,v}) :
    MultiplicativeInverseSpec.inverseTheoremStatement.{u,v} := by
  intro N k dim M B F hF η hη
  obtain ⟨X₀, H₀, Q, D, C, hX₀, hH₀, hQ, hD, hC, hbounds⟩ :=
    chosenPairBounds_conditional conductor distance polynomialBox height B F hF η hη
  refine ⟨max X₀ (Real.exp 1), H₀, Q, D, C, hX₀.trans_le (le_max_left _ _),
    hH₀, hQ, hD, hC, ?_⟩
  intro X H f hX hH hHX hf hm hb
  have hlarge : ModelSpec.LargeScale X := (le_max_right _ _).trans hX
  obtain ⟨a, ha⟩ := Model.choice_exists f X hf hm hlarge
  exact ⟨a.xi, a.tau, hbounds X H f a ((le_max_left _ _).trans hX) hH hHX hf hm ha hb⟩

end LocalUniformity.MultiplicativeInverse

universe v8_closure_097b8351251aa6eb_u0 v8_closure_097b8351251aa6eb_u1
theorem _root_.«LocalUniformity».«MultiplicativeInverse».«chosenPairBounds» : _root_.«LocalUniformity».«MultiplicativeInverseSpec».«chosenPairBoundsStatement».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1} :=
  @_root_.«LocalUniformity».«MultiplicativeInverse».«chosenPairBounds_conditional».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1} (@_root_.«LocalUniformity».«Conductor».«boundedConductor».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1}) (@_root_.«LocalUniformity».«Distance».«boundedDistance».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1}) (@_root_.«LocalUniformity».«Fixed».«polynomialBox».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1}) (@_root_.«LocalUniformity».«Height».«heightBound».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1})
theorem _root_.«LocalUniformity».«MultiplicativeInverse».«inverseTheorem» : _root_.«LocalUniformity».«MultiplicativeInverseSpec».«inverseTheoremStatement».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1} :=
  @_root_.«LocalUniformity».«MultiplicativeInverse».«inverseTheorem_conditional».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1} (@_root_.«LocalUniformity».«Conductor».«boundedConductor».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1}) (@_root_.«LocalUniformity».«Distance».«boundedDistance».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1}) (@_root_.«LocalUniformity».«Fixed».«polynomialBox».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1}) (@_root_.«LocalUniformity».«Height».«heightBound».{v8_closure_097b8351251aa6eb_u0, v8_closure_097b8351251aa6eb_u1})
