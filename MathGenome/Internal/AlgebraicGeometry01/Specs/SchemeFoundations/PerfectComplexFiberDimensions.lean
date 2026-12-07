import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Topology.Semicontinuity.Basic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeFoundations.PerfectComplex

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

abbrev Cochain (A : Type u) [CommRing A] := CochainComplex (ModuleCat.{u} A) ℤ

def BoundedFiniteProjective (K : Cochain A) : Prop :=
  (∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → IsZero (K.X i)) ∧
  (∀ i, Module.Finite A (K.X i) ∧ Module.Projective A (K.X i))

noncomputable abbrev extend (f : A →+* B) : ModuleCat.{u} A ⥤ ModuleCat.{u} B :=
  ModuleCat.extendScalars f

noncomputable def baseChange (f : A →+* B) (K : Cochain A) : Cochain B :=
  ((extend f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

noncomputable def fiberDimension (K : Cochain A) (i : ℤ) (p : PrimeSpectrum A) : ℕ :=
  Module.finrank p.asIdeal.ResidueField
    ((baseChange (algebraMap A p.asIdeal.ResidueField) K).homology i)

noncomputable def cycleComparison (f : A →+* B) (S : ShortComplex (ModuleCat.{u} A)) :
    (extend f).obj S.cycles ⟶ (S.map (extend f)).cycles :=
  (S.map (extend f)).liftCycles ((extend f).map S.iCycles)
    (by
      change (extend f).map S.iCycles ≫ (extend f).map S.g = 0
      rw [← Functor.map_comp, ShortComplex.iCycles_g, Functor.map_zero])

lemma toCycles_cycleComparison (f : A →+* B) (S : ShortComplex (ModuleCat.{u} A)) :
    (extend f).map S.toCycles ≫ cycleComparison f S = (S.map (extend f)).toCycles := by
  rw [← cancel_mono (S.map (extend f)).iCycles]
  simp [cycleComparison, ← Functor.map_comp]

/-- The scalar extension comparison, induced by tensoring the inclusion of cycles
and taking the class of the resulting cycle. -/
noncomputable def comparison (f : A →+* B) (S : ShortComplex (ModuleCat.{u} A)) :
    (extend f).obj S.homology ⟶ (S.map (extend f)).homology :=
  (CokernelCofork.mapIsColimit _ S.homologyIsCokernel (extend f)).desc
    (CokernelCofork.ofπ (cycleComparison f S ≫ (S.map (extend f)).homologyπ)
      (by rw [← Category.assoc, toCycles_cycleComparison, ShortComplex.toCycles_comp_homologyπ]))

namespace Specs

abbrev FiberDimensionUpperSemicontinuous : Prop :=
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] (K : Cochain A),
    BoundedFiniteProjective K → ∀ i, UpperSemicontinuous (fiberDimension K i)

/-- An affine open in `Spec A` is presented by an open immersion `Spec B ⟶ Spec A`.
The free locus condition asks for local freeness of every ordinary cohomology
module at the points of the given open `U`. -/
abbrev AffineOpenCohomologyBaseChange : Prop :=
  ∀ {A B C : Type u} [CommRing A] [IsNoetherianRing A] [CommRing B] [CommRing C]
    (K : Cochain A), BoundedFiniteProjective K → ∀ (U : TopologicalSpace.Opens (PrimeSpectrum A)),
    (∀ i, (U : Set (PrimeSpectrum A)) ⊆ Module.freeLocus A (K.homology i)) →
    ∀ (f : A →+* B), IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) →
    Set.range (PrimeSpectrum.comap f) ⊆ U → ∀ (g : B →+* C) (i : ℤ),
    IsIso (comparison g ((baseChange f K).sc i))

/-- Compatibility with restriction is the comparison square for successive scalar
extensions. This formulation also covers arbitrary composable base changes. -/
abbrev CohomologyBaseChangeComposition : Prop :=
  ∀ {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (K : Cochain A) (i : ℤ),
    let S := K.sc i
    let e : extend (g.comp f) ≅ extend f ⋙ extend g := ModuleCat.extendScalarsComp f g
    comparison (g.comp f) S ≫ ShortComplex.homologyMap (S.mapNatTrans e.hom) =
      e.hom.app S.homology ≫ (extend g).map (comparison f S) ≫
        comparison g ((baseChange f K).sc i)

end Specs
end SchemeFoundations.PerfectComplex
