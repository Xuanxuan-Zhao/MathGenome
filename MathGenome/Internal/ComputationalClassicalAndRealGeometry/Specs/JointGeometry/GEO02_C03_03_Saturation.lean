import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_VariableBlocks

/-! Saturation and radical membership by adjoining one inverse. -/

namespace JointGeometry.Specs.Saturation

open VariableBlocks

universe u

def adjoinInverseIdealType :=
  ∀ {K : Type u} [Field K] {n : ℕ},
    Ideal (MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K →
      Ideal (MvPolynomial (Fin (n + 1)) K)

noncomputable def adjoinInverseIdealValue : adjoinInverseIdealType :=
  fun {K} _ {n} I t =>
    Ideal.map (inclusionValue K n 1).toRingHom I ⊔
      Ideal.span {MvPolynomial.X (Fin.last n) * inclusionValue K n 1 t - 1}

def memContractionIffType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (t a : MvPolynomial (Fin n) K),
    a ∈ contractionValue (adjoinInverseIdealValue I t) ↔
      ∃ e : ℕ, t ^ e * a ∈ I

def memRadicalIffType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (h : MvPolynomial (Fin n) K),
    h ∈ I.radical ↔ 1 ∈ adjoinInverseIdealValue I h

end JointGeometry.Specs.Saturation
