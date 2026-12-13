import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZMT
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteZariskiMainFactorization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperQuasiFiniteIsFinite
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeFibers
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

namespace GeoVolumeTwo.ZMT
variable {X S : Scheme.{u}}

theorem finiteFactorization [IsNoetherian S] (f : X ⟶ S)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite f] :
    ∃ (T : Scheme.{u}) (j : X ⟶ T) (p : T ⟶ S),
      j ≫ p = f ∧ IsOpenImmersion j ∧ QuasiCompact j ∧ IsFinite p :=
  SchemeFoundations.FiniteZariskiMainFactorization.finite_factorization X S f

theorem properQuasiFiniteIsFinite (f : X ⟶ S) [IsProper f] [LocallyQuasiFinite f] :
    IsFinite f :=
  SchemeFoundations.isFinite_of_isProper_of_locallyQuasiFinite f

theorem finiteFieldFiber (f : X ⟶ S) [QuasiCompact f] [LocallyQuasiFinite f]
    {K : Type u} [Field K] (g : Spec (CommRingCat.of K) ⟶ S) :
    Finite ↑(pullback f g : Scheme.{u}) := by
  apply Finite.of_finite_univ
  simpa using (pullback.snd f g).finite_preimage Set.finite_univ

open Specs.SchemeFoundations.SchemeFibers

theorem iffFiniteClosureFibers (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] :
    LocallyQuasiFinite f ↔ ∀ (s : S) (K : Type u) [Field K]
      [Algebra (S.residueField s) K] [IsAlgClosure (S.residueField s) K],
      Finite (geometricFiberValue f s K) := by
  constructor
  · intro hf s K _ _ _
    exact finiteFieldFiber (f.fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K)))
  intro h
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro s
  let K := AlgebraicClosure (S.residueField s)
  let g := Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K))
  let p := f.fiberToSpecResidueField s
  have : Finite ↑(pullback p g : Scheme.{u}) := h s K
  -- The spectrum of the residue field has only one point, so every fibre
  -- point lifts along the extension to its algebraic closure.
  have : Finite ↑(f.fiber s) := by
    apply Finite.of_surjective (pullback.fst p g)
    intro x
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := p) (g := g) x (Classical.arbitrary _) (Subsingleton.elim _ _)
    exact ⟨z, hz⟩
  exact Finite.of_surjective _ (f.fiberHomeo s).surjective

theorem iffFiniteGeometricFibers (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] :
    LocallyQuasiFinite f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (g : Spec (CommRingCat.of K) ⟶ S), Finite ↑(pullback f g : Scheme.{u}) := by
  refine ⟨fun _ _ _ _ g => finiteFieldFiber f g, fun h => ?_⟩
  apply (iffFiniteClosureFibers f).mpr
  intro s K _ _ _
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed (S.residueField s)
  obtain ⟨e, _⟩ := SchemeFoundations.SchemeFibers.geometric_fiber_comparison f s K
  exact (Scheme.homeoOfIso e).toEquiv.finite_iff.mpr (h K _)

theorem iffFiniteSepClosedFibers (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] :
    LocallyQuasiFinite f ↔ ∀ (K : Type u) [Field K] [IsSepClosed K]
      (g : Spec (CommRingCat.of K) ⟶ S), Finite ↑(pullback f g : Scheme.{u}) := by
  refine ⟨fun _ _ _ _ g => finiteFieldFiber f g, fun h => ?_⟩
  exact (iffFiniteGeometricFibers f).mpr fun K _ _ g => h K g

end GeoVolumeTwo.ZMT
