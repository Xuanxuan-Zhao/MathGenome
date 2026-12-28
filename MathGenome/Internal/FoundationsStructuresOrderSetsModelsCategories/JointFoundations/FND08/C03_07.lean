import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_07
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FreeAlgebras

open CategoryTheory
namespace JointFoundations.FND08
universe u v w z

private theorem monad_ext_components {A : Type u} [Category.{v} A]
    (S T : CategoryTheory.Monad A) (ho : S.obj = T.obj)
    (hf : ∀ (X Y : A) (f : X ⟶ Y), HEq (S.map f) (T.map f))
    (hu : ∀ X, HEq (S.η.app X) (T.η.app X))
    (hm : ∀ X, HEq (S.μ.app X) (T.μ.app X)) : S = T := by
  rcases S with ⟨⟨o, m, _, _⟩, η, μ, _⟩
  rcases T with ⟨⟨p, n, _, _⟩, ε, δ, _⟩
  change o = p at ho
  subst p
  have h : @m = @n := by funext X Y f; exact eq_of_heq (hf X Y f)
  subst n
  have e : η = ε := NatTrans.ext (funext fun X => eq_of_heq (hu X))
  have d : μ = δ := NatTrans.ext (funext fun X => eq_of_heq (hm X))
  subst ε δ
  rfl

theorem kleisli_adjunction : Specs.JointFoundations.FND08.kleisli_adjunction.{u,v} := by
  intro A _ T
  refine ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro X Y f
    rw [Kleisli.Adjunction.adj, Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  · refine monad_ext_components _ _ rfl ?_ (fun _ => HEq.rfl) ?_
    · intro X Y f
      apply heq_of_eq
      change T.map (f ≫ T.η.app Y) ≫ T.μ.app Y = T.map f
      rw [T.map_comp, Category.assoc, T.right_unit]
      exact Category.comp_id (T.map f)
    · intro X
      apply heq_of_eq
      change T.map (𝟙 (T.obj X)) ≫ T.μ.app X = T.μ.app X
      simp

/-- Transpose a Kleisli arrow into the category realizing the monad. -/
def kleisliTranspose {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U) : Kleisli a.toMonad ⥤ B where
  obj X := F.obj X.of
  map {X Y} f := (a.homEquiv X.of (F.obj Y.of)).symm f.of
  map_id X := a.homEquiv_symm_unit X.of
  map_comp {X Y Z} f g := by
    refine Eq.trans ?_ (a.homEquiv_naturality_right_symm (Y := F.obj Y.of) f.of
      ((a.homEquiv Y.of (F.obj Z.of)).symm g.of))
    exact congrArg (a.homEquiv X.of (F.obj Z.of)).symm
      (congrArg (fun k => f.of ≫ k) (U.map_comp (F.map g.of) (a.counit.app (F.obj Z.of))).symm)

theorem kleisli_comparison : Specs.JointFoundations.FND08.kleisli_comparison.{u,v,w,z} := by
  intro A _ B _ F U a
  let J := kleisliTranspose a
  have full : J.Full := by
    constructor
    intro X Y h
    exact ⟨⟨a.homEquiv X.of (F.obj Y.of) h⟩, (a.homEquiv X.of (F.obj Y.of)).symm_apply_apply h⟩
  have faithful : J.Faithful := by
    constructor
    intro X Y f g h
    exact Kleisli.hom_ext ((a.homEquiv X.of (F.obj Y.of)).symm.injective h)
  refine ⟨J, full, faithful, fun _ => rfl, fun _ _ _ => HEq.rfl, ?_⟩
  let L := F.essImage.lift J (fun X => F.obj_mem_essImage X.of)
  have ess : L.EssSurj := by
    constructor
    rintro ⟨Y, X, ⟨e⟩⟩
    exact ⟨Kleisli.mk a.toMonad X, ⟨F.essImage.isoMk e⟩⟩
  have iso : L ⋙ F.essImage.ι ≅ J := Iso.refl _
  have : L.IsEquivalence := ⟨Functor.Faithful.of_comp_iso iso,
    Functor.Full.of_comp_faithful_iso iso, ess⟩
  exact ⟨L.asEquivalence, rfl⟩

theorem kleisli_free_equivalence :
    Specs.JointFoundations.FND08.kleisli_free_equivalence.{u,v} := by
  intro A _ T
  obtain ⟨_, _, _, _, _, E, _⟩ := kleisli_comparison T.adj
  have h : T.adj.toMonad = T := (free_algebra_adjunction T).2.2.2.2.2
  rw [h] at E
  exact ⟨E⟩

end JointFoundations.FND08
