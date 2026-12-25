import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressivePageIdentification

/-! Polynomial evaluation from the normalized transgressions on the skeletal pages. -/

noncomputable section

open CategoryTheory AdvancedHomologicalAlgebra
open scoped DirectSum

universe u

namespace JointGeometry.TransgressiveModelComparison.Specs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.PathLayers.Specs (fiber)
open JointGeometry.PathSerre.Specs
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing)
open JointGeometry.TransgressiveBasis.Specs (Cohomology Grade Total squarefreeProduct)
open JointGeometry.TransgressivePageIdentification.Specs (NormalizedTransgression)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace Expected

/-- The polynomial algebra on the chosen base representatives, using the
normalized transgressions on the same multiplicative path pages. -/
def polynomialGenerators : Prop :=
  ∀ (B : BasedCW.{u}) {F : Filtration (pathCochains B)}
    (D : F03Specs.PageData F) (C : PageCohomology.Data F D)
    (P : FilteredPairing F F F) (M : PagePairing P D D D) (E : SecondPage D P M),
    FirstQuadrant D → SuccessiveProducts D C P M → PageAlgebra D P M → Abutment D →
    ∀ (ι : Type u) (d : ι → ℕ) (x : ∀ i, Cohomology (fiber B) (d i))
      (y : ∀ i, Cohomology B.space (d i+1)),
    (∀ i, 0 < d i) →
    (∀ q, Set.Finite {i | d i = q}) →
    (∃ b : Module.Basis (Finset ι) F₂ (Total (fiber B)),
      ∀ s, b s = squarefreeProduct d x s) →
    (∀ i, NormalizedTransgression C E (d i) (x i) (y i)) →
    ∃ e : MvPolynomial ι F₂ ≃ₐ[F₂] Total B.space,
      ∀ i, e (MvPolynomial.X i) = DirectSum.of (Grade B.space) (d i+1) (y i)

end Expected
end JointGeometry.TransgressiveModelComparison.Specs
