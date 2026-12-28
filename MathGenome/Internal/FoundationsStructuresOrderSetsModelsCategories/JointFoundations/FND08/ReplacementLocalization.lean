import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ReplacementLocalization
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C01_03

open CategoryTheory CategoryTheory.Functor HomotopicalAlgebra DerivedFormalization

namespace JointFoundations.FND08.ReplacementLocalization

universe v u v' u'
variable {C : Type u} [Category.{v} C] [ModelCategory C] (r : Model.Replacement C)

/-- In the formal localization, the replacement zigzag gives a natural
identification of the original functor with its restriction along RQ. -/
private noncomputable def zigzag :
    (weakEquivalences C).Q ≅ r.toBifibrant ⋙ BifibrantObject.ι ⋙ (weakEquivalences C).Q := by
  let T := (weakEquivalences C).Q
  let p : r.Q ⋙ T ⟶ T := whiskerRight r.p T
  let i : r.Q ⋙ T ⟶ r.toBifibrant ⋙ BifibrantObject.ι ⋙ T :=
    whiskerRight (whiskerLeft r.Q r.i) T
  haveI : ∀ X, IsIso (p.app X) :=
    fun X => (weakEquivalences C).Q_inverts _ (r.trivialFibration X).2
  haveI : ∀ X, IsIso (i.app X) :=
    fun X => (weakEquivalences C).Q_inverts _ (r.trivialCofibration (r.Q.obj X)).2
  haveI := NatIso.isIso_of_isIso_app p
  haveI := NatIso.isIso_of_isIso_app i
  exact (asIso p).symm ≪≫ asIso i

theorem isLocalization : r.localization.IsLocalization (weakEquivalences C) := by
  let T := (weakEquivalences C).Q
  let J := BifibrantObject.ι ⋙ T
  let W := weakEquivalences (BifibrantObject C)
  let e := Localization.uniq J BifibrantObject.toHoCat W
  apply Functor.IsLocalization.of_equivalence_target T (weakEquivalences C) r.localization e
  exact isoWhiskerRight (zigzag r) e.functor ≪≫
    associator r.toBifibrant J e.functor ≪≫
    isoWhiskerLeft r.toBifibrant (Localization.compUniqFunctor J BifibrantObject.toHoCat W)

theorem inverts : (weakEquivalences C).IsInvertedBy r.localization := by
  have := isLocalization r
  exact Localization.inverts r.localization (weakEquivalences C)

theorem precomposition (E : Type u') [Category.{v'} E] :
    ∃ h : r.localization.IsLocalization (weakEquivalences C),
      letI := h
      let P := Localization.whiskeringLeftFunctor r.localization (weakEquivalences C) E
      P.IsEquivalence ∧ HasQuasiInverse P ∧
        ∀ F G : BifibrantObject.HoCat C ⥤ E,
          Function.Bijective (fun α : F ⟶ G => Functor.whiskerLeft r.localization α) := by
  have h := isLocalization r
  let P := Localization.whiskeringLeftFunctor r.localization (weakEquivalences C) E
  refine ⟨h, inferInstanceAs P.IsEquivalence, (hasQuasiInverse_iff P).2 ?_, ?_⟩
  · exact ⟨inferInstanceAs P.Full, inferInstanceAs P.Faithful, inferInstanceAs P.EssSurj⟩
  · exact (Localization.fullyFaithfulWhiskeringLeft r.localization (weakEquivalences C) E).map_bijective

end JointFoundations.FND08.ReplacementLocalization
