import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.Permutability
import Mathlib.Tactic.FinCases

universe s u

namespace UniversalAlgebra

/-- A Mal'cev term forces every pair of congruences of the algebra to permute. -/
theorem Term.IsMalcev.congruencePermutable
    {S : Signature.{s}} {A : Type u} [Nonempty A] {M : Algebra S A}
    {p : Term S (Fin 3)} (hp : p.IsMalcev M) : M.CongruencePermutable := by
  intro β γ
  apply (Congruence.permutes_iff_comp_le β γ).2
  rintro a c ⟨b, hab, hbc⟩
  have hγ : γ (p.eval M ![a, b, b]) (p.eval M ![a, b, c]) := by
    apply γ.compatible.eval
    intro i
    fin_cases i
    · exact γ.toSetoid.refl' a
    · exact γ.toSetoid.refl' b
    · exact hbc
  have hβ : β (p.eval M ![a, b, c]) (p.eval M ![a, a, c]) := by
    apply β.compatible.eval
    intro i
    fin_cases i
    · exact β.toSetoid.refl' a
    · exact β.toSetoid.symm' hab
    · exact β.toSetoid.refl' c
  rw [hp.2 a b] at hγ
  rw [hp.1 a c] at hβ
  exact ⟨p.eval M ![a, b, c], hγ, hβ⟩

end UniversalAlgebra
