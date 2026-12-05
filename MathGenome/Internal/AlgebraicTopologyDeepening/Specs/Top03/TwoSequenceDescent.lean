import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso

open CategoryTheory CategoryTheory.Limits

universe u

namespace Specs.Top03.TwoSequenceDescent

/-- The cohomology of `K` vanishes in all sufficiently negative degrees. -/
def CohomologicallyBoundedBelow (K : CochainComplex Ab.{u} ℤ) : Prop :=
  ∃ n : ℤ, ∀ p : ℤ, p < n → IsZero (K.homology p)

/-- Lemma 2.11. The four rows are short exact, and the squares have vertical
maps `(F, U, G)` and `(G, U, F)`, respectively. Short exactness of complexes
is equivalent to degreewise short exactness. -/
def twoSequenceDescentType : Prop :=
  ∀ {A A' B B' C D : CochainComplex Ab.{u} ℤ}
    (F : A ⟶ B) (G : A' ⟶ B') (U : C ⟶ D)
    (iA : A ⟶ C) (pA' : C ⟶ A') (iB : B ⟶ D) (pB' : D ⟶ B')
    (iA' : A' ⟶ C) (pA : C ⟶ A) (iB' : B' ⟶ D) (pB : D ⟶ B)
    (w₁ : iA ≫ pA' = 0) (w₂ : iB ≫ pB' = 0)
    (w₃ : iA' ≫ pA = 0) (w₄ : iB' ≫ pB = 0),
    (ShortComplex.mk iA pA' w₁).ShortExact → (ShortComplex.mk iB pB' w₂).ShortExact →
    (ShortComplex.mk iA' pA w₃).ShortExact → (ShortComplex.mk iB' pB w₄).ShortExact →
    iA ≫ U = F ≫ iB → pA' ≫ G = U ≫ pB' →
    iA' ≫ U = G ≫ iB' → pA ≫ F = U ≫ pB →
    QuasiIso U →
    CohomologicallyBoundedBelow A → CohomologicallyBoundedBelow A' →
    CohomologicallyBoundedBelow B → CohomologicallyBoundedBelow B' →
    QuasiIso F ∧ QuasiIso G

end Specs.Top03.TwoSequenceDescent
