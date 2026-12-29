import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GermBridge

noncomputable section
open Filter Topology FourVolumes.AN05
namespace JointExpansions.AN19.TaylorSpec
open GermSpec

abbrev Poly (n m : ℕ) := MvPolynomial (Fin m) (Rn n)

def Hom {n m : ℕ} (d : ℤ) (p : Poly n m) : Prop :=
  ∀ α ∈ p.support, (∑ j, (α j : ℤ)) = d

/-- Work in coordinates centered at x. L is pullback along the base projection. -/
def generators : Prop :=
  ∀ (n m r s : ℕ) (L : Rn n →+* Rn (n+m)),
    (∀ (a : Rn n) (f : Cn n → ℂ), (f : Germ (𝓝 (0 : Cn n)) ℂ) = a.val →
      (L a).val = (fun z : Cn (n+m) => f (fun i => z (i.castAdd m)) :
        Germ (𝓝 (0 : Cn (n+m))) ℂ)) →
    ∀ (b : Fin r → ℤ) (c : Fin s → ℤ) (D : Matrix (Fin s) (Fin r) (Poly n m)),
    (∀ i j, Hom (b j - c i) (D i j)) →
    let E := MvPolynomial.eval₂Hom L (@fiberVar n m)
    ∃ S : Finset (Fin r → Poly n m),
      (∀ v ∈ S, (∃ d : ℤ, ∀ j, Hom (d - b j) (v j)) ∧
        ∀ i, ∑ j, D i j * v j = 0) ∧
      ∀ u : Fin r → Rn (n+m), (∀ i, ∑ j, E (D i j) * u j = 0) ↔
        u ∈ Submodule.span (Rn (n+m)) ((fun v j => E (v j)) '' (S : Set (Fin r → Poly n m)))

end JointExpansions.AN19.TaylorSpec
