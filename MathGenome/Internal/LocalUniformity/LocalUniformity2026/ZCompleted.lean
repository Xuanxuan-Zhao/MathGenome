import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCompleted

namespace LocalUniformity.Eisenstein.ZCompleted

open CompletedSpec

noncomputable section

def psi_conditional : psiType := psiValue

def coefficient_conditional : coefficientType := coefficientValue

def T_conditional : tType := tValue

def T0_conditional : t0Type := t0Value

/-- Evaluation on a good ideal agrees with evaluation on its primary residue. -/
theorem psiValue_of_represents {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f n : GoodIdeal S)
    (v : FixedSpec.PrimaryResidues D.modulus D.three_dvd)
    (hv : FixedSpec.Represents n.val v) :
    psiValue D ξ k f n =
      ξ (Additive.ofMul v) * sexticSymbol n.val (k.val * normalizedGenerator f.val ^ 4) := by
  let u : FixedSpec.PrimaryResidues D.modulus D.three_dvd :=
    Classical.epsilon (FixedSpec.Represents n.val)
  have hu : FixedSpec.Represents n.val u := Classical.epsilon_spec ⟨v, hv⟩
  have huv : u = v := Subtype.ext (Units.ext (hu.symm.trans hv))
  change ξ (Additive.ofMul u) * _ = _
  rw [huv]

/-- Every good ideal has a residue on which the defining character can be evaluated. -/
theorem exists_psiValue_residue (representatives : FixedSpec.representativesStatement)
    {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f n : GoodIdeal S) :
    ∃ v : FixedSpec.PrimaryResidues D.modulus D.three_dvd,
      FixedSpec.Represents n.val v ∧
        psiValue D ξ k f n =
          ξ (Additive.ofMul v) * sexticSymbol n.val (k.val * normalizedGenerator f.val ^ 4) := by
  obtain ⟨v, hv⟩ :=
    (representatives moduli S D.modulus D.three_dvd D.valid D.admissible).2.1 n.val n.property
  exact ⟨v, hv, psiValue_of_represents D ξ k f n v hv⟩

end

end LocalUniformity.Eisenstein.ZCompleted

noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZCompleted».«T» : _root_.«LocalUniformity».«Eisenstein».«CompletedSpec».«tType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZCompleted».«T_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZCompleted».«T0» : _root_.«LocalUniformity».«Eisenstein».«CompletedSpec».«t0Type» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZCompleted».«T0_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZCompleted».«coefficient» : _root_.«LocalUniformity».«Eisenstein».«CompletedSpec».«coefficientType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZCompleted».«coefficient_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZCompleted».«psi» : _root_.«LocalUniformity».«Eisenstein».«CompletedSpec».«psiType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZCompleted».«psi_conditional»
