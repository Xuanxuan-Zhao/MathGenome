import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace

/-! The exceptional projective line, with its two affine coordinates. -/

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace Specs.SchemeFoundations.ExceptionalProjectiveLineGluing

open GluedAffineLines (affineLine puncturedOpen)
open RelativeProjectiveSpace (StandardCharts projectiveSpace lineIndex)

/-- Two affine lines over (k), glued along the principal opens of their
coordinates with reciprocal restrictions, give the canonical projective line.
The isomorphism matches the two charts and the ratios on them. -/
def TwoChartProjectiveLineStatement : Prop :=
  ∀ (k : Type u) [Field k] (T : Scheme.{u}) (p : T ⟶ Spec (CommRingCat.of k))
    (j : Bool → (affineLine k ⟶ T)),
    ∀ [∀ b, IsOpenImmersion (j b)],
    (∀ b, j b ≫ p = Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))) →
    (∀ x : T, x ∈ Set.range (j false) ∨ x ∈ Set.range (j true)) →
    let U := fun b => (j b).opensRange
    (∀ b, j b ⁻¹ᵁ (U false ⊓ U true) = puncturedOpen k) →
    ∀ (t : ∀ b, Γ(T, U b)),
    (∀ b, (j b).appLE (U b) ⊤ (by simp [U]) (t b) =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X) →
    (T.presheaf.map (homOfLE (inf_le_right : U false ⊓ U true ≤ U true)).op (t true) *
      T.presheaf.map (homOfLE (inf_le_left : U false ⊓ U true ≤ U false)).op (t false) = 1) →
    ∀ C : StandardCharts (Spec (CommRingCat.of k)) 1,
    ∃ e : T ≅ (projectiveSpace (Spec (CommRingCat.of k)) 1).left,
      e.hom ≫ (projectiveSpace (Spec (CommRingCat.of k)) 1).hom = p ∧
      ∀ b : Bool,
        (j b ≫ e.hom).opensRange = C.opens (lineIndex b) ∧
        ∀ h : ⊤ ≤ (j b ≫ e.hom) ⁻¹ᵁ C.opens (lineIndex b),
          (j b ≫ e.hom).appLE (C.opens (lineIndex b)) ⊤ h
              (C.coord (lineIndex b) (lineIndex (!b))) =
            (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X

end Specs.SchemeFoundations.ExceptionalProjectiveLineGluing
