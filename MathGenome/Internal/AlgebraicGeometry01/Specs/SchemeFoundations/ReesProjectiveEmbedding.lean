import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupOfIdeal
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace Specs.SchemeFoundations.ReesProjectiveEmbedding

open BlowupOfIdeal (blowup)
open RelativeProjectiveSpace (projectiveSpace)

/-- Affine generators that differ on restriction by a common unit give a
closed immersion of the canonical blowup into the specified projective space
over the base. -/
def ProjectiveOfLocalGenerators : Prop :=
  ∀ (X : Scheme.{u}) (I : X.IdealSheafData) (n : ℕ) (F : X.affineOpens → Prop),
    (∀ x : X, ∃ U : X.affineOpens, F U ∧ x ∈ U.1) →
    (∀ {U V : X.affineOpens}, V ≤ U → F U → F V) →
    ∀ (s : ∀ U : {U : X.affineOpens // F U}, Fin (n + 1) → I.ideal U.1),
      (∀ U, Ideal.span (Set.range fun j => (s U j : Γ(X, U.1.1))) = I.ideal U.1) →
      (∀ {U V : {U : X.affineOpens // F U}} (h : V ≤ U),
        ∃ z : Γ(X, V.1.1)ˣ, ∀ j,
          (s V j).val = (z : Γ(X, V.1.1)) *
            X.presheaf.map (homOfLE (show V.1.1 ≤ U.1.1 from h)).op (s U j).val) →
      ∃ f : (blowup X I).left ⟶ (projectiveSpace X n).left,
        IsClosedImmersion f ∧ f ≫ (projectiveSpace X n).hom = (blowup X I).hom

end Specs.SchemeFoundations.ReesProjectiveEmbedding
