import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFreeCone
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

open CategoryTheory HomologicalComplex

universe u v

namespace JointTopology.Homotopy.HFreeCone

theorem equivalence :
  ∀ {R : Type u} [Ring R] {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    [∀ n, Projective (K.X n)] [∀ n, Projective (L.X n)]
    (f : K ⟶ L), QuasiIso f → homotopyEquivalences _ _ f := by
  intro R _ K L _ _ f hf
  exact (ChainComplex.quasiIso_iff_of_projective f).mp hf

theorem contractible :
  ∀ {R : Type u} [Ring R] (K : ChainComplex (ModuleCat.{v} R) ℕ)
    [∀ n, Projective (K.X n)], K.Acyclic → Nonempty (Homotopy (𝟙 K) 0) := by
  intro R _ K _ h
  -- On an acyclic complex even the zero endomorphism is a quasi-isomorphism.
  have hz : QuasiIso (0 : K ⟶ K) := by
    rw [quasiIso_iff]
    exact fun i => (quasiIsoAt_iff_exactAt _ i (h i)).mpr (h i)
  obtain ⟨e, he⟩ := equivalence (0 : K ⟶ K) hz
  have H := e.homotopyHomInvId.symm
  rw [he, Limits.zero_comp] at H
  exact ⟨H⟩

theorem tensorHomotopy :
  ∀ {R : Type u} [CommRing R] (M : ModuleCat.{v} R) {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    {f g : K ⟶ L}, Homotopy f g →
    Nonempty (Homotopy
      (((tensorCoefficients M).mapHomologicalComplex _).map f)
      (((tensorCoefficients M).mapHomologicalComplex _).map g)) := by
  intro R _ M K L f g h
  exact ⟨(tensorCoefficients M).mapHomotopy h⟩

theorem tensorEquivalence :
  ∀ {R : Type u} [CommRing R] (M : ModuleCat.{v} R) {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    (f : K ⟶ L), homotopyEquivalences _ _ f →
    homotopyEquivalences _ _ (((tensorCoefficients M).mapHomologicalComplex _).map f) := by
  intro R _ M K L f hf
  exact (tensorCoefficients M).homotopyEquivalences_mapHomologicalComplex_map f hf

theorem homHomotopy :
  ∀ {R : Type u} [Ring R] (M : ModuleCat.{v} R) {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    {f g : K ⟶ L}, Homotopy f g →
    Nonempty (Homotopy
      (((preadditiveYoneda.obj M).mapHomologicalComplex _).map ((opFunctor _ (.down ℕ)).map f.op))
      (((preadditiveYoneda.obj M).mapHomologicalComplex _).map ((opFunctor _ (.down ℕ)).map g.op))) := by
  intro R _ M K L f g h
  exact ⟨(preadditiveYoneda.obj M).mapHomotopy h.op⟩

theorem homEquivalence :
  ∀ {R : Type u} [Ring R] (M : ModuleCat.{v} R) {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    (f : K ⟶ L), homotopyEquivalences _ _ f →
    homotopyEquivalences _ _ (((preadditiveYoneda.obj M).mapHomologicalComplex _).map ((opFunctor _ (.down ℕ)).map f.op)) := by
  intro R _ M K L f hf
  obtain ⟨e, rfl⟩ := hf
  apply (preadditiveYoneda.obj M).homotopyEquivalences_mapHomologicalComplex_map
  -- Opposite complexes reverse composition, exchanging the two inverse equations.
  refine ⟨⟨_, (opFunctor _ (.down ℕ)).map e.inv.op, ?_, ?_⟩, rfl⟩
  · exact e.homotopyInvHomId.op
  · exact e.homotopyHomInvId.op

open P103.Specs.Ch11.TorBalance (leftTensorFunctor)
universe w

theorem rightModuleTensorHomotopy :
  ∀ {R : Type u} [Ring R] (M : ModuleCat.{w} Rᵐᵒᵖ)
    {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    {f g : K ⟶ L}, Homotopy f g →
    Nonempty (Homotopy
      (((leftTensorFunctor (R := R) M).mapHomologicalComplex _).map f)
      (((leftTensorFunctor (R := R) M).mapHomologicalComplex _).map g)) := by
  intro R _ M K L f g h
  exact ⟨(leftTensorFunctor (R := R) M).mapHomotopy h⟩

theorem rightModuleTensorEquivalence :
  ∀ {R : Type u} [Ring R] (M : ModuleCat.{w} Rᵐᵒᵖ)
    {K L : ChainComplex (ModuleCat.{v} R) ℕ}
    (f : K ⟶ L), homotopyEquivalences _ _ f →
    homotopyEquivalences _ _ (((leftTensorFunctor (R := R) M).mapHomologicalComplex _).map f) := by
  intro R _ M K L f hf
  exact (leftTensorFunctor (R := R) M).homotopyEquivalences_mapHomologicalComplex_map f hf

end JointTopology.Homotopy.HFreeCone
