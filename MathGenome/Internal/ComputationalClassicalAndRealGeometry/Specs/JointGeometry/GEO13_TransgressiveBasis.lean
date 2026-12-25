import Mathlib.Algebra.MvPolynomial.Basic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre

/-! Polynomial generators from a squarefree basis of the loop fiber. -/

noncomputable section

open CategoryTheory Opposite
open scoped DirectSum

universe u

namespace JointGeometry.TransgressiveBasis.Specs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs (pathSpace endpoint fiber)
open P202Specs.CohomologyPairs (relativeToAbsolute)
open P202Specs.ChainLES (connecting)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Cohomology (X : TopCat.{u}) (q : ℕ) := HC F₂ X (q : ℤ)

abbrev Grade (X : TopCat.{u}) (q : ℕ) : Type u := Cohomology X q

abbrev Total (X : TopCat.{u}) := ⨁ q : ℕ, Grade X q

instance (X : TopCat.{u}) : DirectSum.GRing (Grade X) :=
  (JointGeometry.CohomologyRing.Specs.naturalRing.ring X).gradedRing

instance (X : TopCat.{u}) : DirectSum.GAlgebra F₂ (Grade X) :=
  (JointGeometry.CohomologyRing.Specs.naturalRing.ring X).algebra

/-- The base with its chosen point. -/
def basePair (B : BasedCW.{u}) : Pair.{u} := ⟨B.space, {B.point}⟩

/-- The based path space with the inverse image of the basepoint. -/
def pathPair (B : BasedCW.{u}) : Pair.{u} :=
  ⟨pathSpace B, (endpoint B) ⁻¹' (basePair B).subspace⟩

def endpointPair (B : BasedCW.{u}) : pathPair B ⟶ basePair B :=
  ⟨endpoint B, fun _ h => h⟩

/-- Regard a path that ends at the basepoint as a loop. -/
def toLoop (B : BasedCW.{u}) : (pathPair B).sub ⟶ fiber B :=
  TopCat.ofHom ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩,
    continuous_induced_rng.mpr (continuous_subtype_val.comp continuous_subtype_val)⟩

/-- The pair description of transgression for the specified representative
on the base. A relative lift of the base class pulls back to the connecting
image of the fiber class. -/
def PairTransgression (B : BasedCW.{u}) (d : ℕ)
    (x : Cohomology (fiber B) d) (y : Cohomology B.space (d+1)) : Prop :=
  ∃ a : HCR F₂ (basePair B) ((d+1 : ℕ) : ℤ),
    (HomologicalComplex.homologyMap (relativeToAbsolute F₂ F₂ (basePair B))
      ((d+1 : ℕ) : ℤ)) a = y ∧
    (relativeCohomologyFunctor F₂ ((d+1 : ℕ) : ℤ)).map (endpointPair B).op a =
      connecting (P202.CohomologyPairs.short_exact F₂ F₂ (pathPair B))
        (d : ℤ) ((d+1 : ℕ) : ℤ) (by simp)
        ((cohomologyFunctor F₂ (d : ℤ)).map (toLoop B).op x)

/-- Products indexed by finite subsets, including the empty product.
The factors are homogeneous, and their order does not affect the products
by graded commutativity over F₂. -/
def squarefreeProduct {ι : Type u} {X : TopCat.{u}} (d : ι → ℕ)
    (x : ∀ i, Cohomology X (d i)) (s : Finset ι) : Total X :=
  (s.toList.map (fun i => DirectSum.of (Grade X) (d i) (x i))).prod

namespace Expected

/-- The chosen representatives of the transgressions freely generate the
ordinary mod-two cup algebra of the base. -/
def polynomialGenerators : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n+1) B →
    ∀ (ι : Type u) (d : ι → ℕ) (x : ∀ i, Cohomology (fiber B) (d i))
      (y : ∀ i, Cohomology B.space (d i+1)),
    (∀ i, 0 < d i) →
    (∀ q, Set.Finite {i | d i = q}) →
    (∃ b : Module.Basis (Finset ι) F₂ (Total (fiber B)),
      ∀ s, b s = squarefreeProduct d x s) →
    (∀ i, PairTransgression B (d i) (x i) (y i)) →
    ∃ e : MvPolynomial ι F₂ ≃ₐ[F₂] Total B.space,
      ∀ i, e (MvPolynomial.X i) = DirectSum.of (Grade B.space) (d i+1) (y i)

end Expected
end JointGeometry.TransgressiveBasis.Specs
