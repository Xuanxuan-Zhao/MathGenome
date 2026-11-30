import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.ReconstructEquationalAlgebra

universe u

namespace UniversalAlgebra.EquationalSetAlgebra

open CategoryTheory

variable (S : Signature.{u}) (E : Set (ContextualIdentity S))

/-- The comparison functor induced by the free–forgetful adjunction. -/
def termMonadComparison : EquationalSetAlgebra.{u, u} S E ⥤ (termMonad S E).Algebra :=
  Monad.comparison (freeAdjunction S E)

/-- The comparison action is the underlying map of the extension of the identity assignment. -/
theorem termMonadComparison_action (A : EquationalSetAlgebra.{u, u} S E) :
    ((termMonadComparison S E).obj A).a =
      (forget S E).map (freeLift S E A.Carrier A id) :=
  rfl

/-- The comparison action sends a term class to its value in the original model. -/
@[simp]
theorem termMonadComparison_action_mk (A : EquationalSetAlgebra.{u, u} S E)
    (t : Term S A.Carrier) :
    ((termMonadComparison S E).obj A).a.hom.toFun
      (Quotient.mk (contextualCongruence S E A.Carrier).toSetoid t) = t.eval A.algebra id :=
  freeAdjunction_counit_mk S E A t

/-- The comparison carries a model homomorphism to its underlying map. -/
@[simp]
theorem termMonadComparison_map_f {A B : EquationalSetAlgebra.{u, u} S E} (f : A ⟶ B) :
    ((termMonadComparison S E).map f).f = (forget S E).map f :=
  rfl

/-- Reconstruction on objects and morphisms defines a functor to Set-models. -/
def termMonadReconstruction : (termMonad S E).Algebra ⥤ EquationalSetAlgebra.{u, u} S E where
  obj := reconstruct S E
  map := reconstructHom S E
  map_id _ := Hom.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => rfl

/-- Applying reconstruction to the comparison algebra recovers every basic operation. -/
theorem reconstruct_comparison_algebra (A : EquationalSetAlgebra.{u, u} S E) :
    reconstructedAlgebra S E ((termMonadComparison S E).obj A) = A.algebra := by
  apply Algebra.mk.injEq _ _ |>.mpr
  funext σ a
  exact (reconstructedAlgebra_op S E ((termMonadComparison S E).obj A) σ a).trans
    (termMonadComparison_action_mk S E A (Term.app σ (fun i => Term.var (a i))))

/-- The comparison of the reconstructed model recovers the original monad action. -/
theorem comparison_reconstruct_action (A : (termMonad S E).Algebra) :
    ((termMonadComparison S E).obj (reconstruct S E A)).a = A.a := by
  apply ConcreteCategory.hom_ext
  intro q
  refine Quotient.inductionOn q (fun t => ?_)
  exact (termMonadComparison_action_mk S E (reconstruct S E A) t).trans
    (eval_reconstructed S E A t)

private def reconstructComparisonIso (A : EquationalSetAlgebra.{u, u} S E) :
    A ≅ (termMonadReconstruction S E).obj ((termMonadComparison S E).obj A) where
  hom := ⟨id, fun σ a => by
    change A.algebra.op σ a =
      (reconstructedAlgebra S E ((termMonadComparison S E).obj A)).op σ a
    rw [reconstruct_comparison_algebra]⟩
  inv := ⟨id, fun σ a => by
    change (reconstructedAlgebra S E ((termMonadComparison S E).obj A)).op σ a =
      A.algebra.op σ a
    rw [reconstruct_comparison_algebra]⟩
  hom_inv_id := Hom.ext fun _ => rfl
  inv_hom_id := Hom.ext fun _ => rfl

private def comparisonReconstructIso (A : (termMonad S E).Algebra) :
    (termMonadComparison S E).obj ((termMonadReconstruction S E).obj A) ≅ A :=
  Monad.Algebra.isoMk (Iso.refl A.A) (by
    change (termMonad S E).map (𝟙 A.A) ≫ A.a =
      ((termMonadComparison S E).obj (reconstruct S E A)).a ≫ 𝟙 A.A
    have h := congrArg (fun f => f ≫ A.a) ((termMonad S E).toFunctor.map_id A.A)
    exact (h.trans (Category.id_comp A.a)).trans
      ((Category.comp_id _).trans (comparison_reconstruct_action S E A)).symm)

/-- The comparison and the reconstruction give an equivalence with the Eilenberg–Moore category. -/
def termMonadEquivalence : EquationalSetAlgebra.{u, u} S E ≌ (termMonad S E).Algebra where
  functor := termMonadComparison S E
  inverse := termMonadReconstruction S E
  unitIso := NatIso.ofComponents (reconstructComparisonIso S E)
    (fun _ => Hom.ext fun _ => rfl)
  counitIso := NatIso.ofComponents (comparisonReconstructIso S E)
    (fun _ => Monad.Algebra.Hom.ext rfl)
  functor_unitIso_comp _ := Monad.Algebra.Hom.ext rfl

instance termMonadComparison_isEquivalence : (termMonadComparison S E).IsEquivalence :=
  (termMonadEquivalence S E).isEquivalence_functor

/-- Both functors commute with forgetting to sets, and both isomorphisms have identity
underlying maps. The inverse interprets each basic operation by the reconstructed action. -/
theorem termMonadEquivalence_overSet :
    ∃ e : EquationalSetAlgebra.{u, u} S E ≌ (termMonad S E).Algebra,
      e.functor = termMonadComparison S E ∧
      e.functor ⋙ (termMonad S E).forget = forget S E ∧
      e.inverse ⋙ forget S E = (termMonad S E).forget ∧
      (∀ A, HEq (e.inverse.obj A).algebra (reconstructedAlgebra S E A)) ∧
      (∀ A, HEq ((forget S E).map (e.unitIso.hom.app A)) (𝟙 ((forget S E).obj A))) ∧
      (∀ A, HEq ((e.counitIso.hom.app A).f) (𝟙 A.A)) :=
  ⟨termMonadEquivalence S E, rfl, rfl, rfl, fun _ => HEq.rfl,
    fun _ => HEq.rfl, fun _ => HEq.rfl⟩

end UniversalAlgebra.EquationalSetAlgebra
