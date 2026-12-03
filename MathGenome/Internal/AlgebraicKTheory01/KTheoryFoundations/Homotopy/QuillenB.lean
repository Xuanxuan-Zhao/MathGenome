import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.QuillenB
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.SimplicialFiberCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SimplicialFiberCriterion
noncomputable section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Opposite
open scoped CategoryTheory Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.QuillenB

open TopologyModelSpec

set_option backward.isDefEq.respectTransparency false

private abbrev Bmap {A B : Type u} [SmallCategory A] [SmallCategory B] (G : A ⥤ B) :=
  (classifyingSpace.map G.toCatHom).hom

private lemma weakComp {A B D : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] {a : C(A, B)} {b : C(B, D)}
    (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b) :
    IsWeakEquivalence (b.comp a) :=
  (Topology.whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_comp _ _
    ((Topology.whiteheadCompatibility _).mp ha) ((Topology.whiteheadCompatibility _).mp hb))

private lemma weakCancel {A B D : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] {a : C(A, B)} {b : C(B, D)}
    (hb : IsWeakEquivalence b) (hab : IsWeakEquivalence (b.comp a)) :
    IsWeakEquivalence a :=
  (Topology.whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_of_comp _ _
    ((Topology.whiteheadCompatibility _).mp hb) ((Topology.whiteheadCompatibility _).mp hab))

private lemma weakIso {A B : TopCat.{u}} (e : A ≅ B) : IsWeakEquivalence e.hom.hom :=
  (Topology.whiteheadCompatibility _).mpr
    (P202.Topology.homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso e))

open private weakEquivalence_of_homotopyInverse from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private lemma weakOfInverse {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a : C(A, B)} (h : P202Specs.Topology.HasHomotopyInverse a) : IsWeakEquivalence a := by
  exact weakEquivalence_of_homotopyInverse a h

variable {X Y A D : Type u} [SmallCategory X] [SmallCategory Y]
  [SmallCategory A] [SmallCategory D]

private abbrev Total (F : X ⥤ Y) := Comma (𝟭 Y) F

/-- Change the indexing functor on the left of a comma category. -/
private abbrev reindex (F : X ⥤ Y) (G : A ⥤ Y) (K : D ⥤ A) :
    Comma (K ⋙ G) F ⥤ Comma G F where
  obj a := ⟨K.obj a.left, a.right, a.hom⟩
  map f := ⟨K.map f.left, f.right, f.w⟩

private def toTotal (F : X ⥤ Y) (G : A ⥤ Y) : Comma G F ⥤ Total F :=
  reindex F (𝟭 Y) G

private lemma commaObj_ext {F : X ⥤ Y} {G : A ⥤ Y} {a b : Comma G F}
    (h₁ : a.left = b.left) (h₂ : a.right = b.right)
    (h₃ : G.map (eqToHom h₁) ≫ b.hom = a.hom ≫ F.map (eqToHom h₂)) : a = b := by
  cases a
  cases b
  dsimp at h₁ h₂
  subst_vars
  simpa using h₃.symm

private lemma commaFunctor_ext {F : X ⥤ Y} {G : A ⥤ Y}
    {L M : D ⥤ Comma G F} (h₁ : L ⋙ Comma.fst G F = M ⋙ Comma.fst G F)
    (h₂ : L ⋙ toTotal F G = M ⋙ toTotal F G) : L = M := by
  have hleft a : (L.obj a).left = (M.obj a).left := Functor.congr_obj h₁ a
  have htot a : (toTotal F G).obj (L.obj a) = (toTotal F G).obj (M.obj a) :=
    Functor.congr_obj h₂ a
  have hright a : (L.obj a).right = (M.obj a).right := congrArg (fun z : Total F ↦ z.right) (htot a)
  have hobj a : L.obj a = M.obj a := by
    refine commaObj_ext (hleft a) (hright a) ?_
    have h := (eqToHom (htot a)).w
    simpa only [Comma.eqToHom_left, Comma.eqToHom_right, Functor.id_map, eqToHom_map, toTotal, reindex]
      using h
  refine CategoryTheory.Functor.ext hobj ?_
  intro a b f
  apply Comma.hom_ext
  · simpa only [Comma.comp_left, Comma.eqToHom_left, Functor.comp_map, Comma.fst_map] using
      Functor.congr_hom h₁ f
  · have hh := congrArg (fun g : (toTotal F G).obj (L.obj a) ⟶ (toTotal F G).obj (L.obj b) ↦ g.right) (Functor.congr_hom h₂ f)
    simpa only [Comma.comp_right, Comma.eqToHom_right, Functor.comp_map, toTotal, reindex] using hh

private def commaPullbackLift (F : X ⥤ Y) (G : A ⥤ Y)
    (L : D ⥤ Total F) (K : D ⥤ A) (h : L ⋙ Comma.fst (𝟭 Y) F = K ⋙ G) :
    D ⥤ Comma G F where
  obj a := ⟨K.obj a, (L.obj a).right, eqToHom (Functor.congr_obj h a).symm ≫ (L.obj a).hom⟩
  map {a b} f := ⟨K.map f, (L.map f).right, by
    have hh := Functor.congr_hom h.symm f
    change G.map (K.map f) = eqToHom _ ≫ (L.map f).left ≫ eqToHom _ at hh
    change G.map (K.map f) ≫ (eqToHom _ ≫ (L.obj b).hom) =
      (eqToHom _ ≫ (L.obj a).hom) ≫ F.map (L.map f).right
    rw [hh]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (fun k ↦ eqToHom (Functor.congr_obj h a).symm ≫ k) (L.map f).w⟩

private lemma commaPullbackLift_toTotal (F : X ⥤ Y) (G : A ⥤ Y)
    (L : D ⥤ Total F) (K : D ⥤ A) (h : L ⋙ Comma.fst (𝟭 Y) F = K ⋙ G) :
    commaPullbackLift F G L K h ⋙ toTotal F G = L := by
  have hh a : ((commaPullbackLift F G L K h ⋙ toTotal F G).obj a).left = (L.obj a).left :=
    (Functor.congr_obj h a).symm
  have hobj a : (commaPullbackLift F G L K h ⋙ toTotal F G).obj a = L.obj a := by
    apply commaObj_ext (hh a) rfl
    change eqToHom (hh a) ≫ (L.obj a).hom =
      (eqToHom (hh a) ≫ (L.obj a).hom) ≫ F.map (𝟙 (L.obj a).right)
    rw [F.map_id, Category.comp_id]
  refine CategoryTheory.Functor.ext hobj ?_
  intro a b f
  apply Comma.hom_ext
  · simpa only [Comma.comp_left, Comma.eqToHom_left, Functor.comp_map, commaPullbackLift,
      toTotal, reindex, Functor.id_map, Comma.fst_map] using Functor.congr_hom h.symm f
  · simp only [Comma.comp_right, Comma.eqToHom_right, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    rfl

private lemma commaPullback (F : X ⥤ Y) (G : A ⥤ Y) :
    IsPullback (toTotal F G).toCatHom (Comma.fst G F).toCatHom
      (Comma.fst (𝟭 Y) F).toCatHom G.toCatHom := by
  have hw : (toTotal F G).toCatHom ≫ (Comma.fst (𝟭 Y) F).toCatHom =
      (Comma.fst G F).toCatHom ≫ G.toCatHom := rfl
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_)
  · intro s
    exact (commaPullbackLift F G s.fst.toFunctor s.snd.toFunctor
      (congrArg Cat.Hom.toFunctor s.condition)).toCatHom
  · intro s
    exact Cat.ext (commaPullbackLift_toTotal F G _ _ (congrArg Cat.Hom.toFunctor s.condition))
  · intro s
    rfl
  · intro s m hm₁ hm₂
    apply Cat.ext
    change m.toFunctor = commaPullbackLift F G s.fst.toFunctor s.snd.toFunctor
      (congrArg Cat.Hom.toFunctor s.condition)
    apply commaFunctor_ext
    · exact congrArg Cat.Hom.toFunctor hm₂
    · exact (congrArg Cat.Hom.toFunctor hm₁).trans
        (commaPullbackLift_toTotal F G _ _ (congrArg Cat.Hom.toFunctor s.condition)).symm

private lemma nerveCommaPullback (F : X ⥤ Y) (G : A ⥤ Y) :
    IsPullback (nerveMap (toTotal F G)) (nerveMap (Comma.fst G F))
      (nerveMap (Comma.fst (𝟭 Y) F)) (nerveMap G) :=
  (commaPullback F G).map nerveFunctor

open private classifyingMap classifyingMap_comp classifyingMap_id from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private lemma Bmap_id {U : Type u} [SmallCategory U] :
    Bmap (𝟭 U) = ContinuousMap.id _ := classifyingMap_id

private lemma Bmap_comp {U V W : Type u} [SmallCategory U] [SmallCategory V] [SmallCategory W]
    (f : U ⥤ V) (g : V ⥤ W) : Bmap (f ⋙ g) = (Bmap g).comp (Bmap f) :=
  classifyingMap_comp f g

section OrdinalComma

variable {J K : Type u} [Preorder J] [Preorder K]

private abbrev atIndex (F : X ⥤ Y) (G : J ⥤ Y) (i : J) :
    StructuredArrow (G.obj i) F ⥤ Comma G F where
  obj a := ⟨i, a.right, a.hom⟩
  map f := ⟨𝟙 i, f.right, by simp⟩
  map_comp _ _ := Comma.hom_ext _ _ (by simp) rfl

private abbrev toFirst (F : X ⥤ Y) (G : J ⥤ Y) (i : J) (hi : ∀ j, i ≤ j) :
    Comma G F ⥤ StructuredArrow (G.obj i) F where
  obj a := StructuredArrow.mk (G.map (homOfLE (hi a.left)) ≫ a.hom)
  map {a b} f := StructuredArrow.homMk f.right (by
    change (G.map (homOfLE (hi a.left)) ≫ a.hom) ≫ F.map f.right =
      G.map (homOfLE (hi b.left)) ≫ b.hom
    rw [Category.assoc, ← f.w, ← Category.assoc, ← G.map_comp]
    congr 2)
  map_id _ := StructuredArrow.ext _ _ rfl
  map_comp _ _ := StructuredArrow.ext _ _ rfl

private lemma structuredRight_conj {F : X ⥤ Y} {y : Y}
    {a b a' b' : StructuredArrow y F} (h₁ : a = a') (h₂ : b = b')
    (f : a' ⟶ b') :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂.symm).right =
      eqToHom (congrArg StructuredArrow.right h₁) ≫ f.right ≫
        eqToHom (congrArg StructuredArrow.right h₂).symm := by
  subst a'
  subst b'
  simp

private lemma atIndex_toFirst (F : X ⥤ Y) (G : J ⥤ Y) (i : J) (hi : ∀ j, i ≤ j) :
    atIndex F G i ⋙ toFirst F G i hi = 𝟭 _ := by
  have hobj (a : StructuredArrow (G.obj i) F) :
      (atIndex F G i ⋙ toFirst F G i hi).obj a = a := by
    cases a with
    | mk left right hom =>
      cases left
      change StructuredArrow.mk (G.map (homOfLE (hi i)) ≫ hom) = ⟨⟨PUnit.unit⟩, right, hom⟩
      simp [StructuredArrow.mk]
  refine CategoryTheory.Functor.ext hobj ?_
  intro a b f
  apply StructuredArrow.ext
  change f.right = (eqToHom (hobj a) ≫ f ≫ eqToHom (hobj b).symm).right
  rw [structuredRight_conj (hobj a) (hobj b)]
  change f.right = 𝟙 a.right ≫ f.right ≫ 𝟙 b.right
  simp

private def firstTransformation (F : X ⥤ Y) (G : J ⥤ Y) (i : J) (hi : ∀ j, i ≤ j) :
    toFirst F G i hi ⋙ atIndex F G i ⟶ 𝟭 _ where
  app a := ⟨homOfLE (hi a.left), 𝟙 a.right, by simp [toFirst, atIndex]⟩
  naturality _ _ _ := Comma.hom_ext _ _ (Subsingleton.elim _ _) (by simp)

private lemma toFirstWeak (F : X ⥤ Y) (G : J ⥤ Y) (i : J) (hi : ∀ j, i ≤ j) :
    IsWeakEquivalence (Bmap (toFirst F G i hi)) := by
  apply weakOfInverse
  refine ⟨Bmap (atIndex F G i), ?_, ?_⟩
  · rw [← Bmap_comp]
    have h := Topology.classifyingNatTrans (firstTransformation F G i hi)
    change (Bmap _).Homotopic (Bmap (𝟭 (Comma G F))) at h
    rw [Bmap_id] at h
    exact h
  · rw [← Bmap_comp, atIndex_toFirst, Bmap_id]

private lemma reindex_toFirst (F : X ⥤ Y) (G : J ⥤ Y) (L : K ⥤ J)
    (i : J) (k : K) (hi : ∀ j, i ≤ j) (hk : ∀ j, k ≤ j) :
    reindex F G L ⋙ toFirst F G i hi =
      toFirst F (L ⋙ G) k hk ⋙ StructuredArrow.map (T := F) (G.map (homOfLE (hi (L.obj k)))) := by
  have hobj (a : Comma (L ⋙ G) F) :
      (reindex F G L ⋙ toFirst F G i hi).obj a =
        (toFirst F (L ⋙ G) k hk ⋙
          StructuredArrow.map (T := F) (G.map (homOfLE (hi (L.obj k))))).obj a := by
    change StructuredArrow.mk (G.map (homOfLE (hi (L.obj a.left))) ≫ a.hom) =
      StructuredArrow.mk (G.map (homOfLE (hi (L.obj k))) ≫
        G.map (L.map (homOfLE (hk a.left))) ≫ a.hom)
    rw [← Category.assoc, ← G.map_comp]
    congr 2
  refine CategoryTheory.Functor.ext hobj ?_
  intro a b f
  apply StructuredArrow.ext
  change f.right = ((eqToHom (hobj a)) ≫ _ ≫ eqToHom (hobj b).symm).right
  rw [structuredRight_conj (hobj a) (hobj b)]
  change f.right = 𝟙 a.right ≫ f.right ≫ 𝟙 b.right
  simp

private lemma reindexWeak (F : X ⥤ Y)
    (hF : ∀ {y y' : Y} (h : y ⟶ y'), IsWeakEquivalence (Bmap (StructuredArrow.map (T := F) h)))
    (G : J ⥤ Y) (L : K ⥤ J) (i : J) (k : K)
    (hi : ∀ j, i ≤ j) (hk : ∀ j, k ≤ j) :
    IsWeakEquivalence (Bmap (reindex F G L)) := by
  apply weakCancel (b := Bmap (toFirst F G i hi)) (toFirstWeak F G i hi)
  rw [← Bmap_comp, reindex_toFirst F G L i k hi hk, Bmap_comp]
  exact weakComp (toFirstWeak F (L ⋙ G) k hk) (hF _)

end OrdinalComma

private abbrev Ordinal (n : ℕ) := ULift.{u} (Fin (n + 1))

private def ordinalMap {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : Ordinal.{u} m ⥤ Ordinal.{u} n :=
  θ.toOrderHom.uliftMap.monotone.functor

private def ordinalIso (n : ℕ) : (Δ[n] : SSet.{u}) ≅ nerve (Ordinal.{u} n) :=
  (Functor.RepresentableBy.equivUliftYonedaIso _ ⦋n⦌)
    (nerve.representableBy _ ULift.orderIso)

private lemma ordinalIso_natural {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    SSet.stdSimplex.map θ ≫ (ordinalIso n).hom =
      (ordinalIso m).hom ≫ nerveMap (ordinalMap.{u} θ) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  apply nerve.ext_of_isThin
  rfl

private abbrev projection (F : X ⥤ Y) : nerve (Total F) ⟶ nerve Y :=
  nerveMap (Comma.fst (𝟭 Y) F)

private lemma simplexCommaPullback (F : X ⥤ Y) {n : ℕ} (G : Ordinal.{u} n ⥤ Y) :
    IsPullback (nerveMap (toTotal F G)) (nerveMap (Comma.fst G F) ≫ (ordinalIso n).inv)
      (projection F) ((ordinalIso n).hom ≫ nerveMap G) := by
  apply (nerveCommaPullback F G).of_iso (Iso.refl _) (Iso.refl _) (ordinalIso n).symm (Iso.refl _)
  all_goals simp

private lemma nerveMap_comp' {U V W : Type u} [SmallCategory U] [SmallCategory V] [SmallCategory W]
    (f : U ⥤ V) (g : V ⥤ W) : nerveMap (f ⋙ g) = nerveMap f ≫ nerveMap g :=
  nerveFunctor.map_comp f.toCatHom g.toCatHom

private lemma simplexOperatorWeak (F : X ⥤ Y)
    (hF : ∀ {y y' : Y} (h : y ⟶ y'), IsWeakEquivalence (Bmap (StructuredArrow.map (T := F) h)))
    (m n : ℕ) (a : (Δ[n] : SSet.{u}) ⟶ nerve Y) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    IsWeakEquivalence (realization.map
      (SimplicialFiberCriterionSpec.simplexFiberMap (projection F) a θ)).hom := by
  let G : Ordinal.{u} n ⥤ Y :=
    (nerveFunctor.preimage (X := Cat.of (Ordinal.{u} n)) (Y := Cat.of Y)
      ((ordinalIso n).inv ≫ a)).toFunctor
  have hG : (ordinalIso n).hom ≫ nerveMap G = a := by
    change (ordinalIso n).hom ≫ nerveFunctor.map (nerveFunctor.preimage (X := Cat.of (Ordinal.{u} n))
      (Y := Cat.of Y) ((ordinalIso n).inv ≫ a)) = a
    rw [CategoryTheory.Functor.map_preimage]
    exact Iso.hom_inv_id_assoc (ordinalIso n) a
  rw [← hG]
  let L := ordinalMap.{u} θ
  let baseSimplex := (ordinalIso n).hom ≫ nerveMap G
  have hsmall : (ordinalIso m).hom ≫ nerveMap (L ⋙ G) = SSet.stdSimplex.map θ ≫ baseSimplex := by
    rw [nerveMap_comp', ← Category.assoc, ← ordinalIso_natural, Category.assoc]
  let en := (simplexCommaPullback F G).isoPullback
  have smallSquare :
      IsPullback (nerveMap (toTotal F (L ⋙ G)))
        (nerveMap (Comma.fst (L ⋙ G) F) ≫ (ordinalIso m).inv)
        (projection F) (SSet.stdSimplex.map θ ≫ baseSimplex) := by
    rw [← hsmall]
    exact simplexCommaPullback F (L ⋙ G)
  let em := smallSquare.isoPullback
  let b := SimplicialFiberCriterionSpec.simplexFiberMap (projection F) baseSimplex θ
  have hn : en.hom ≫ pullback.fst _ _ = nerveMap (toTotal F G) :=
    (simplexCommaPullback F G).isoPullback_hom_fst
  have hm : em.hom ≫ pullback.fst _ _ = nerveMap (toTotal F (L ⋙ G)) :=
    smallSquare.isoPullback_hom_fst
  have he : em.hom ≫ b = nerveMap (reindex F G L) ≫ en.hom := by
    apply pullback.hom_ext
    · have hb : b ≫ pullback.fst (projection F) baseSimplex =
          pullback.fst (projection F) (SSet.stdSimplex.map θ ≫ baseSimplex) :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, Category.assoc, hb, hm, hn, ← nerveMap_comp']
      rfl
    · -- Both maps select the same simplex in the ordinal.
      have hns : en.hom ≫ pullback.snd _ _ =
          nerveMap (Comma.fst G F) ≫ (ordinalIso n).inv :=
        (simplexCommaPullback F G).isoPullback_hom_snd
      have hms : em.hom ≫ pullback.snd _ _ =
          nerveMap (Comma.fst (L ⋙ G) F) ≫ (ordinalIso m).inv :=
        smallSquare.isoPullback_hom_snd
      have ho : (ordinalIso m).inv ≫ SSet.stdSimplex.map θ =
          nerveMap L ≫ (ordinalIso n).inv := by
        rw [← cancel_mono (ordinalIso n).hom, Category.assoc, ordinalIso_natural,
          Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hb : b ≫ pullback.snd (projection F) baseSimplex =
          pullback.snd (projection F) (SSet.stdSimplex.map θ ≫ baseSimplex) ≫
            SSet.stdSimplex.map θ := pullback.lift_snd _ _ _
      rw [Category.assoc, Category.assoc, hb, ← Category.assoc em.hom, hms, hns,
        Category.assoc, ho, ← Category.assoc, ← Category.assoc, ← nerveMap_comp', ← nerveMap_comp']
      rfl
  have hw : IsWeakEquivalence (realization.map (nerveMap (reindex F G L))).hom :=
    reindexWeak F hF G L ⟨0⟩ ⟨0⟩ (fun _ ↦ Fin.zero_le _) (fun _ ↦ Fin.zero_le _)
  have heq : b = em.inv ≫ nerveMap (reindex F G L) ≫ en.hom := by
    rw [← he, Iso.inv_hom_id_assoc]
  change IsWeakEquivalence (realization.map b).hom
  rw [heq, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact weakComp (weakIso (realization.mapIso em.symm))
    (weakComp hw (weakIso (realization.mapIso en)))


section PathFiber

set_option allowUnsafeReducibility true in
attribute [local reducible] HomotopyFiber fiberPath

variable {U V W : Type u} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]

/-- Join families of paths whose endpoints may move with the parameter. -/
private def joinPaths {a b c : U → W} (p : ∀ x, Path (a x) (b x))
    (q : ∀ x, Path (b x) (c x)) (hp : Continuous ↿p) (hq : Continuous ↿q) :
    C(U, C(I, W)) :=
  ⟨fun x ↦ ((p x).trans (q x)).toContinuousMap,
    ContinuousMap.continuous_of_continuous_uncurry _
      (Path.trans_continuous_family p hp q hq)⟩

private lemma continuous_fiberPath {f : C(U, W)} {w : W} :
    Continuous ↿(fiberPath (f := f) (y := w)) := by
  change Continuous (fun z : HomotopyFiber f w × I ↦ z.1.val.2 z.2)
  fun_prop

private def addInitialWait {f : C(U, W)} {w : W}
    (t : I) (z : HomotopyFiber f w) : HomotopyFiber f w := by
  let γ := fiberPath z
  let α : C(ℝ, ℝ) := ⟨fun s ↦ (1 + (t : ℝ)) * s - t, by fun_prop⟩
  refine ⟨(z.val.1, γ.extend.comp (α.comp ⟨Subtype.val, continuous_subtype_val⟩)), ?_, ?_⟩
  · change γ.extend ((1 + (t : ℝ)) * 0 - t) = _
    rw [mul_zero, zero_sub, Path.extend_of_le_zero _ (by linarith [t.2.1])]
  · change γ.extend ((1 + (t : ℝ)) * 1 - t) = _
    rw [show (1 + (t : ℝ)) * 1 - t = 1 by ring, Path.extend_one]

private lemma continuous_addInitialWait {f : C(U, W)} {w : W} :
    Continuous (fun z : I × HomotopyFiber f w ↦ addInitialWait z.1 z.2) := by
  apply Continuous.subtype_mk
  apply (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (Path.continuous_uncurry_extend_of_continuous_family _ continuous_fiberPath).comp (show Continuous (fun z : (I × HomotopyFiber f w) × I ↦
      (z.1.2, (1 + (z.1.1 : ℝ)) * (z.2 : ℝ) - z.1.1)) by fun_prop)

private lemma addInitialWait_zero {f : C(U, W)} {w : W} (z : HomotopyFiber f w) :
    addInitialWait 0 z = z := by
  apply Subtype.ext
  refine Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
  change (fiberPath z).extend ((1 + (0 : ℝ)) * t - 0) = z.val.2 t
  simp

private lemma addInitialWait_one {f : C(U, W)} {w : W} (z : HomotopyFiber f w) :
    (addInitialWait 1 z).val.2 = ((Path.refl (f z.val.1)).trans (fiberPath z)).toContinuousMap := by
  ext t
  change (fiberPath z).extend ((1 + (1 : ℝ)) * t - 1) =
    ((Path.refl (f z.val.1)).trans (fiberPath z)) t
  rw [Path.trans_apply]
  rw [show (1 + (1 : ℝ)) = 2 by norm_num]
  split_ifs with h
  · rw [Path.extend_of_le_zero _ (by linarith)]
    rfl
  · exact Path.extend_apply _ _

private def addFinalWait {f : C(U, W)} {w : W}
    (t : I) (z : HomotopyFiber f w) : HomotopyFiber f w := by
  let γ := fiberPath z
  let α : C(ℝ, ℝ) := ⟨fun s ↦ (1 + (t : ℝ)) * s, by fun_prop⟩
  refine ⟨(z.val.1, γ.extend.comp (α.comp ⟨Subtype.val, continuous_subtype_val⟩)), ?_, ?_⟩
  · change γ.extend ((1 + (t : ℝ)) * 0) = _
    rw [mul_zero, Path.extend_zero]
  · change γ.extend ((1 + (t : ℝ)) * 1) = _
    rw [Path.extend_of_one_le _ (by linarith [t.2.1])]

private lemma continuous_addFinalWait {f : C(U, W)} {w : W} :
    Continuous (fun z : I × HomotopyFiber f w ↦ addFinalWait z.1 z.2) := by
  apply Continuous.subtype_mk
  apply (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (Path.continuous_uncurry_extend_of_continuous_family _ continuous_fiberPath).comp (show Continuous (fun z : (I × HomotopyFiber f w) × I ↦
      (z.1.2, (1 + (z.1.1 : ℝ)) * (z.2 : ℝ))) by fun_prop)

private lemma addFinalWait_zero {f : C(U, W)} {w : W} (z : HomotopyFiber f w) :
    addFinalWait 0 z = z := by
  apply Subtype.ext
  refine Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
  change (fiberPath z).extend ((1 + (0 : ℝ)) * t) = z.val.2 t
  simp

private lemma addFinalWait_one {f : C(U, W)} {w : W} (z : HomotopyFiber f w) :
    (addFinalWait 1 z).val.2 = ((fiberPath z).trans (Path.refl w)).toContinuousMap := by
  ext t
  change (fiberPath z).extend ((1 + (1 : ℝ)) * t) = ((fiberPath z).trans (Path.refl w)) t
  rw [Path.trans_apply]
  rw [show (1 + (1 : ℝ)) = 2 by norm_num]
  split_ifs with h
  · exact Path.extend_apply _ _
  · rw [Path.extend_of_one_le _ (by linarith)]
    rfl

variable {p : C(U, W)} {f : C(V, W)} {r : C(U, V)} {j : C(V, U)} {w : W}

/-- The initial portion of a deformation path with its direction reversed. -/
private def deformationSegment
    (H : (ContinuousMap.id U).Homotopy (j.comp r)) (t : I) (x : U) :
    Path (p (H (t, x))) (p x) :=
  ⟨⟨fun s ↦ p (H (t * unitInterval.symm s, x)), by fun_prop⟩,
    by simp, by simp [H.apply_zero]⟩

private lemma continuous_deformationSegment
    (H : (ContinuousMap.id U).Homotopy (j.comp r)) :
    Continuous ↿(fun z : I × HomotopyFiber p w ↦ deformationSegment (p := p) H z.1 z.2.val.1) := by
  change Continuous (fun z : (I × HomotopyFiber p w) × I ↦
    p (H (z.1.1 * unitInterval.symm z.2, z.1.2.val.1)))
  fun_prop

private def deformFiber (H : (ContinuousMap.id U).Homotopy (j.comp r)) :
    C(I × HomotopyFiber p w, HomotopyFiber p w) :=
  let q := joinPaths
    (fun z : I × HomotopyFiber p w ↦ deformationSegment H z.1 z.2.val.1)
    (fun z ↦ fiberPath z.2) (continuous_deformationSegment H)
    (continuous_fiberPath.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  ⟨fun z ↦ ⟨(H (z.1, z.2.val.1), q z), Path.source _, Path.target _⟩,
    ((H.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      q.continuous).subtype_mk _⟩

/-- The deformation gives the map on fibers by running backwards along the
deformation path and then along the original fiber path. -/
private def fiberRetract (H : (ContinuousMap.id U).Homotopy (j.comp r))
    (hj : ∀ b, p (j b) = f b) : C(HomotopyFiber p w, HomotopyFiber f w) :=
  let q : C(HomotopyFiber p w, HomotopyFiber p w) :=
    (deformFiber H).comp ⟨fun z ↦ (1, z), continuous_const.prodMk continuous_id⟩
  ⟨fun z ↦ ⟨(r z.val.1, (q z).val.2),
      (q z).property.1.trans (by change p (H (1, z.val.1)) = _; rw [H.apply_one]; exact hj _),
      (q z).property.2⟩,
    ((r.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp q.continuous))).subtype_mk _⟩

private def fiberSection (hj : ∀ b, p (j b) = f b) :
    C(HomotopyFiber f w, HomotopyFiber p w) :=
  ⟨fun z ↦ ⟨(j z.val.1, z.val.2), z.property.1.trans (hj _).symm, z.property.2⟩,
    ((j.continuous.comp continuous_fst).prodMk continuous_snd |>.comp
      continuous_subtype_val).subtype_mk _⟩

private lemma fiberRetractWeak (H : (ContinuousMap.id U).Homotopy (j.comp r))
    (hj : ∀ b, p (j b) = f b) (hr : ∀ b, r (j b) = b)
    (hfix : ∀ t b, p (H (t, j b)) = f b) :
    IsWeakEquivalence (fiberRetract (w := w) H hj) := by
  apply weakOfInverse
  refine ⟨fiberSection hj, ?_, ?_⟩
  · let L : (ContinuousMap.id (HomotopyFiber p w)).Homotopy
        ⟨fun z ↦ addInitialWait 1 z,
          continuous_addInitialWait.comp (continuous_const.prodMk continuous_id)⟩ :=
      ⟨⟨_, continuous_addInitialWait⟩, addInitialWait_zero, fun _ ↦ rfl⟩
    refine ⟨(L.trans ⟨deformFiber H, ?_, ?_⟩).symm⟩
    · intro z
      apply Subtype.ext
      refine Prod.ext (H.apply_zero _) ?_
      change (deformFiber H (0, z)).val.2 = (addInitialWait 1 z).val.2
      rw [addInitialWait_one]
      ext t
      change ((deformationSegment (p := p) H 0 z.val.1).trans (fiberPath z)) t =
        ((Path.refl (p z.val.1)).trans (fiberPath z)) t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · change p (H (0 * _, z.val.1)) = _
        rw [zero_mul, H.apply_zero]
        rfl
      · rfl
    · intro z
      apply Subtype.ext
      exact Prod.ext (H.apply_one _) rfl
  · refine ⟨(show (ContinuousMap.id (HomotopyFiber f w)).Homotopy _ from
      ⟨⟨_, continuous_addInitialWait⟩, addInitialWait_zero, ?_⟩).symm⟩
    intro z
    apply Subtype.ext
    refine Prod.ext (hr _).symm ?_
    rw [addInitialWait_one]
    change ((Path.refl (f z.val.1)).trans (fiberPath z)).toContinuousMap = _
    ext t
    simp only [fiberRetract, fiberSection, deformFiber, joinPaths, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Path.coe_toContinuousMap]
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · change _ = p (H (1 * unitInterval.symm _, j z.val.1))
      rw [hfix]
      rfl
    · rfl

end PathFiber


open private productProjection productInverse productInverseCurried productInverse_projection
  productInverse_endpoint intervalVertex_zero intervalVertex_one
  natTransSimplicialCylinder natTransSimplicialCylinder_zero natTransSimplicialCylinder_one
  natTransCylinderFunctor classifyingMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private abbrev cylinderPoint (S : SSet.{u}) (z : I × realization.obj S) :
    realization.obj (S ⊗ Δ[1]) :=
  productInverse (z.2, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up z.1))

private lemma continuous_cylinderPoint (S : SSet.{u}) : Continuous (cylinderPoint S) := by
  let : LocallyCompactSpace (realization.obj (Δ[1] : SSet.{u})) :=
    (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).locallyCompactSpace_iff.mpr inferInstance
  exact (ContinuousMap.continuous_uncurry_of_continuous (productInverseCurried S Δ[1])).comp
    (continuous_snd.prodMk (SSet.stdSimplex.toTopObjIsoI.inv.hom.continuous.comp
      (continuous_uliftUp.comp continuous_fst)))

private lemma productInverse_pair {S T : SSet.{u}}
    (x : realization.obj S) (y : realization.obj T) :
    productProjection S T (productInverse (x, y)) = (x, y) := by
  obtain ⟨e, he⟩ := Topology.realizationProduct S T
  have h : Function.Surjective (productProjection S T) := by
    intro z
    exact ⟨e.inv z, (he (e.inv z)).symm.trans ((TopCat.homeoOfIso e).apply_symm_apply z)⟩
  obtain ⟨z, hz⟩ := h (x, y)
  rw [← hz, productInverse_projection]

private lemma cylinderPoint_natural {S T : SSet.{u}} (f : S ⟶ T)
    (t : I) (x : realization.obj S) :
    cylinderPoint T (t, realization.map f x) =
      realization.map (f ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) (cylinderPoint S (t, x)) := by
  let z := cylinderPoint S (t, x)
  have h := productInverse_pair (S := S) (T := Δ[1]) x
    (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t))
  have hf : realization.map (fst S Δ[1]) z = x := congrArg Prod.fst h
  have hs : realization.map (snd S Δ[1]) z = SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t) :=
    congrArg Prod.snd h
  let g := f ⊗ₘ 𝟙 (Δ[1] : SSet.{u})
  have h₁ : realization.map (fst T Δ[1]) (realization.map g z) = realization.map f x := by
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, tensorHom_fst,
      CategoryTheory.Functor.map_comp, TopCat.comp_app, hf]
  have h₂ : realization.map (snd T Δ[1]) (realization.map g z) =
      SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t) := by
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, tensorHom_snd,
      Category.comp_id, hs]
  have ht : productProjection T Δ[1] (realization.map g z) =
      (realization.map f x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t)) := Prod.ext h₁ h₂
  change productInverse _ = realization.map g z
  rw [← ht, productInverse_projection]

private lemma cylinderPoint_at {S : SSet.{u}} (z : realization.obj (S ⊗ Δ[1])) :
    cylinderPoint S
      ((SSet.stdSimplex.toTopObjIsoI.hom (realization.map (snd S Δ[1]) z)).down,
       realization.map (fst S Δ[1]) z) = z := by
  have h := (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).symm_apply_apply
    (realization.map (snd S Δ[1]) z)
  change productInverse (_, SSet.stdSimplex.toTopObjIsoI.inv
    (SSet.stdSimplex.toTopObjIsoI.hom _)) = _
  rw [show SSet.stdSimplex.toTopObjIsoI.inv
    (SSet.stdSimplex.toTopObjIsoI.hom (realization.map (snd S Δ[1]) z)) =
      realization.map (snd S Δ[1]) z from h]
  exact productInverse_projection S Δ[1] z

private def realizedCylinder {S T : SSet.{u}} (h : S ⊗ Δ[1] ⟶ T) :
    C(I × realization.obj S, realization.obj T) :=
  ⟨fun z ↦ realization.map h (cylinderPoint S z),
    (realization.map h).hom.continuous.comp (continuous_cylinderPoint S)⟩

private def cylinderHomotopy {A B : Type u} [SmallCategory A] [SmallCategory B]
    {f g : A ⥤ B} (α : f ⟶ g) : (Bmap f).Homotopy (Bmap g) where
  toContinuousMap := realizedCylinder (natTransSimplicialCylinder α)
  map_zero_left x := by
    change realization.map (natTransSimplicialCylinder α)
      (productInverse (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 0))) = _
    rw [← intervalVertex_zero, productInverse_endpoint]
    change realization.map (natTransSimplicialCylinder α) (realization.map SSet.ι₀ x) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, natTransSimplicialCylinder_zero]
    rfl
  map_one_left x := by
    change realization.map (natTransSimplicialCylinder α)
      (productInverse (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1))) = _
    rw [← intervalVertex_one, productInverse_endpoint]
    change realization.map (natTransSimplicialCylinder α) (realization.map SSet.ι₁ x) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, natTransSimplicialCylinder_one]
    rfl

private abbrev totalSection (F : X ⥤ Y) : X ⥤ Total F where
  obj x := ⟨F.obj x, x, 𝟙 _⟩
  map f := ⟨F.map f, f, by simp⟩
  map_comp f g := Comma.hom_ext _ _ (F.map_comp f g) rfl

private abbrev totalRight (F : X ⥤ Y) := Comma.snd (𝟭 Y) F
private abbrev totalLeft (F : X ⥤ Y) := Comma.fst (𝟭 Y) F

private def totalDeformation (F : X ⥤ Y) :
    𝟭 (Total F) ⟶ totalRight F ⋙ totalSection F where
  app a := ⟨a.hom, 𝟙 a.right, by simp⟩
  naturality a b f := by
    apply Comma.hom_ext
    · simpa using f.w
    · simp

private def realizationDeformation (F : X ⥤ Y) :
    (ContinuousMap.id (classifyingSpace.obj (Cat.of (Total F)))).Homotopy
      ((Bmap (totalSection F)).comp (Bmap (totalRight F))) :=
  (cylinderHomotopy (totalDeformation F)).cast Bmap_id (Bmap_comp ..)

private def includeVertex (F : X ⥤ Y) (y : Y) : StructuredArrow y F ⥤ Total F where
  obj a := ⟨y, a.right, a.hom⟩
  map f := ⟨𝟙 y, f.right, by simp⟩
  map_comp _ _ := Comma.hom_ext _ _ (by simp) rfl

private lemma vertexSimplex (y : Y) :
    (ordinalIso 0).hom ≫ nerveMap ((CategoryTheory.Functor.const (Ordinal.{u} 0)).obj y) =
      SSet.yonedaEquiv.symm (nerveEquiv.symm y) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply ComposableArrows.ext₀
  rfl

private lemma atIndexWeak {J : Type u} [Preorder J] (F : X ⥤ Y) (G : J ⥤ Y)
    (i : J) (hi : ∀ j, i ≤ j) : IsWeakEquivalence (Bmap (atIndex F G i)) := by
  apply weakOfInverse
  refine ⟨Bmap (toFirst F G i hi), ?_, ?_⟩
  · rw [← Bmap_comp, atIndex_toFirst, Bmap_id]
  · rw [← Bmap_comp]
    have h := Topology.classifyingNatTrans (firstTransformation F G i hi)
    change (Bmap _).Homotopic (Bmap (𝟭 (Comma G F))) at h
    rw [Bmap_id] at h
    exact h

private abbrev fiberVertex (y : Y) : (nerve Y) _⦋0⦌ := nerveEquiv.symm y

private def vertexPullbackMap (F : X ⥤ Y) (y : Y) :
    nerve (StructuredArrow y F) ⟶ pullback (projection F) (SSet.yonedaEquiv.symm (fiberVertex y)) :=
  let G := (CategoryTheory.Functor.const (Ordinal.{u} 0)).obj y
  have h : IsPullback (nerveMap (toTotal F G)) (nerveMap (Comma.fst G F) ≫ (ordinalIso 0).inv)
      (projection F) (SSet.yonedaEquiv.symm (fiberVertex y)) := by
    rw [← vertexSimplex y]
    exact simplexCommaPullback F G
  nerveMap (atIndex F G ⟨0⟩) ≫ h.isoPullback.hom

private lemma vertexPullbackMap_fst (F : X ⥤ Y) (y : Y) :
    vertexPullbackMap F y ≫ pullback.fst _ _ = nerveMap (includeVertex F y) := by
  dsimp only [vertexPullbackMap]
  rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← nerveMap_comp']
  rfl

private lemma vertexPullbackMapWeak (F : X ⥤ Y) (y : Y) :
    IsWeakEquivalence (realization.map (vertexPullbackMap F y)).hom := by
  dsimp only [vertexPullbackMap]
  rw [CategoryTheory.Functor.map_comp]
  refine weakComp (atIndexWeak F ((CategoryTheory.Functor.const (Ordinal.{u} 0)).obj y)
    ⟨0⟩ (fun _ ↦ Fin.zero_le _)) ?_
  exact weakIso (realization.mapIso _)


private lemma cylinderFunctor_natural {A B D E : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory D] [SmallCategory E]
    {f g : A ⥤ B} (α : f ⟶ g) (J : D ⥤ A) (K : B ⥤ E) :
    (𝟭 (Fin 2)).prod J ⋙ natTransCylinderFunctor α ⋙ K =
      natTransCylinderFunctor (CategoryTheory.Functor.whiskerLeft J (CategoryTheory.Functor.whiskerRight α K)) := by
  let R : (A ⥤ B) ⥤ (D ⥤ E) :=
    (CategoryTheory.Functor.whiskeringLeft D A B).obj J ⋙
      (CategoryTheory.Functor.whiskeringRight D B E).obj K
  have h : ComposableArrows.mk₁ α ⋙ R =
      ComposableArrows.mk₁ (CategoryTheory.Functor.whiskerLeft J (CategoryTheory.Functor.whiskerRight α K)) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp
    rfl
  change _ = CategoryTheory.Functor.uncurry.obj
    (ComposableArrows.mk₁ (CategoryTheory.Functor.whiskerLeft J (CategoryTheory.Functor.whiskerRight α K)))
  rw [← h]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro a b φ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change K.map (_ ≫ _) = _
  rw [K.map_comp]
  rfl

private lemma cylinder_natural {A B D E : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory D] [SmallCategory E]
    {f g : A ⥤ B} (α : f ⟶ g) (J : D ⥤ A) (K : B ⥤ E) :
    (nerveMap J ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ natTransSimplicialCylinder α ≫ nerveMap K =
      natTransSimplicialCylinder (CategoryTheory.Functor.whiskerLeft J (CategoryTheory.Functor.whiskerRight α K)) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  let L := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone.functor.prod' x.1
  change L ⋙ (((𝟭 (Fin 2)).prod J) ⋙ natTransCylinderFunctor α ⋙ K) =
    L ⋙ natTransCylinderFunctor (CategoryTheory.Functor.whiskerLeft J (CategoryTheory.Functor.whiskerRight α K))
  rw [cylinderFunctor_natural]

private lemma cylinder_id {A B : Type u} [SmallCategory A] [SmallCategory B]
    (f : A ⥤ B) :
    natTransSimplicialCylinder (𝟙 f) = fst (nerve A) Δ[1] ≫ nerveMap f := by
  have h : ComposableArrows.mk₁ (𝟙 f) = (CategoryTheory.Functor.const (Fin 2)).obj f := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change (_ ⋙ CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ (𝟙 f))) = x.1 ⋙ f
  rw [h]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro a b φ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (𝟙 f : f ⟶ f).app _ ≫ _ = _
  rw [NatTrans.id_app, Category.id_comp]
  rfl

private lemma realizationDeformation_on_vertex (F : X ⥤ Y) (y : Y)
    (t : I) (x : classifyingSpace.obj (Cat.of (StructuredArrow y F))) :
    Bmap (totalLeft F) (realizationDeformation F (t, Bmap (includeVertex F y) x)) =
      realizedCylinder (QuillenBSpec.commaCylinder F y) (t, x) := by
  let J := includeVertex F y
  let K := totalLeft F
  let α := totalDeformation F
  have hh : natTransSimplicialCylinder (CategoryTheory.Functor.whiskerLeft J (CategoryTheory.Functor.whiskerRight α K)) =
      QuillenBSpec.commaCylinder F y := by rfl
  have he := (cylinder_natural α J K).trans hh
  change realization.map (nerveMap K)
    (realization.map (natTransSimplicialCylinder α) (cylinderPoint _ (t, realization.map (nerveMap J) x))) =
    realization.map (QuillenBSpec.commaCylinder F y) (cylinderPoint _ (t, x))
  rw [cylinderPoint_natural, ← TopCat.comp_app, ← TopCat.comp_app,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    he]

private lemma realizationDeformation_on_section (F : X ⥤ Y)
    (t : I) (x : classifyingSpace.obj (Cat.of X)) :
    Bmap (totalLeft F) (realizationDeformation F (t, Bmap (totalSection F) x)) = Bmap F x := by
  let J := totalSection F
  let K := totalLeft F
  let α := totalDeformation F
  have hh : natTransSimplicialCylinder (CategoryTheory.Functor.whiskerLeft J (CategoryTheory.Functor.whiskerRight α K)) =
      natTransSimplicialCylinder (𝟙 F) := rfl
  have he := (cylinder_natural α J K).trans (hh.trans (cylinder_id F))
  change realization.map (nerveMap K)
    (realization.map (natTransSimplicialCylinder α) (cylinderPoint _ (t, realization.map (nerveMap J) x))) =
    realization.map (nerveMap F) x
  rw [cylinderPoint_natural, ← TopCat.comp_app, ← TopCat.comp_app,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    he, CategoryTheory.Functor.map_comp, TopCat.comp_app]
  exact congrArg (realization.map (nerveMap F))
    (congrArg Prod.fst (productInverse_pair (S := nerve X) (T := Δ[1]) x _))


set_option allowUnsafeReducibility true in
attribute [local reducible] HomotopyFiber fiberPath

private def commaToProjectionFiber (F : X ⥤ Y) (y : Y) :
    C(classifyingSpace.obj (Cat.of (StructuredArrow y F)),
      HomotopyFiber (Bmap (totalLeft F)) (classifyingVertex y)) :=
  (SimplicialFiberCriterionSpec.vertexFiberComparison (projection F) (fiberVertex y)).comp
    (realization.map (vertexPullbackMap F y)).hom

private lemma commaToProjectionFiber_point (F : X ⥤ Y) (y : Y)
    (x : classifyingSpace.obj (Cat.of (StructuredArrow y F))) :
    (commaToProjectionFiber F y x).val.1 = Bmap (includeVertex F y) x := by
  change realization.map (pullback.fst _ _) (realization.map (vertexPullbackMap F y) x) = _
  rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, vertexPullbackMap_fst]
  rfl

private lemma commaToProjectionFiber_path (F : X ⥤ Y) (y : Y)
    (x : classifyingSpace.obj (Cat.of (StructuredArrow y F))) (t : I) :
    (commaToProjectionFiber F y x).val.2 t = classifyingVertex y := rfl

private lemma section_over_base (F : X ⥤ Y) (x : classifyingSpace.obj (Cat.of X)) :
    Bmap (totalLeft F) (Bmap (totalSection F) x) = Bmap F x := by
  change ((Bmap (totalLeft F)).comp (Bmap (totalSection F))) x = _
  rw [← Bmap_comp]
  rfl

private lemma section_over_source (F : X ⥤ Y) (x : classifyingSpace.obj (Cat.of X)) :
    Bmap (totalRight F) (Bmap (totalSection F) x) = x := by
  change ((Bmap (totalRight F)).comp (Bmap (totalSection F))) x = _
  rw [← Bmap_comp, show totalSection F ⋙ totalRight F = 𝟭 X from rfl, Bmap_id]
  rfl

private def canonicalComparison (F : X ⥤ Y) (y : Y) :
    C(classifyingSpace.obj (Cat.of (StructuredArrow y F)),
      HomotopyFiber (Bmap F) (classifyingVertex y)) := by
  let H := cylinderHomotopy (QuillenBSpec.commaTransformation F y)
  let a := Bmap (StructuredArrow.proj y F)
  let q := (⟨fun z ↦ H (unitInterval.symm z.2, z.1),
    H.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst)⟩ :
      C(classifyingSpace.obj (Cat.of (StructuredArrow y F)) × I,
        classifyingSpace.obj (Cat.of Y))).curry
  refine ⟨fun x ↦ ⟨(a x, q x), ?_, ?_⟩, (a.continuous.prodMk q.continuous).subtype_mk _⟩
  · change H (unitInterval.symm 0, x) = _
    rw [unitInterval.symm_zero, H.apply_one, Bmap_comp]
    rfl
  · change H (unitInterval.symm 1, x) = _
    rw [unitInterval.symm_one, H.apply_zero]
    let g := StructuredArrow.proj y F ⋙ F
    let k := (CategoryTheory.Functor.const Y).obj y
    change Bmap (g ⋙ k) x = _
    rw [Bmap_comp]
    change classifyingMap k (Bmap g x) = _
    rw [classifyingMap_const]
    rfl

private lemma canonicalComparison_time (F : X ⥤ Y) (y : Y)
    (x : classifyingSpace.obj (Cat.of (StructuredArrow y F))) (t : I) :
    (canonicalComparison F y x).val.2 t =
      realizedCylinder (QuillenBSpec.commaCylinder F y) (unitInterval.symm t, x) := rfl

private lemma comparison_with_wait (F : X ⥤ Y) (y : Y)
    (x : classifyingSpace.obj (Cat.of (StructuredArrow y F))) :
    addFinalWait 1 (canonicalComparison F y x) =
      fiberRetract (realizationDeformation F) (section_over_base F)
        (commaToProjectionFiber F y x) := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change Bmap (StructuredArrow.proj y F) x =
      Bmap (totalRight F) (commaToProjectionFiber F y x).val.1
    rw [commaToProjectionFiber_point]
    change _ = ((Bmap (totalRight F)).comp (Bmap (includeVertex F y))) x
    rw [← Bmap_comp]
    rfl
  · rw [addFinalWait_one]
    let z := commaToProjectionFiber F y x
    ext t
    change ((fiberPath (canonicalComparison F y x)).trans (Path.refl (classifyingVertex y))) t =
      ((deformationSegment (p := Bmap (totalLeft F)) (realizationDeformation F) 1 z.val.1).trans
        (fiberPath z)) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · change (canonicalComparison F y x).val.2 _ =
        Bmap (totalLeft F) (realizationDeformation F (1 * unitInterval.symm _, z.val.1))
      rw [canonicalComparison_time, one_mul, commaToProjectionFiber_point,
        realizationDeformation_on_vertex]
    · exact (commaToProjectionFiber_path F y x _).symm

/-- Quillen's criterion conditional on the simplexwise comparison for simplicial
fibers. The comparison in this statement traces the reversed comma-arrow
cylinder. -/
theorem quillenB_conditional
    (criterion : SimplicialFiberCriterionSpec.simplicialFiberCriterion.{u}) :
    QuillenBSpec.quillenB.{u} := by
  intro X Y _ _ F hF y
  let c := canonicalComparison F y
  let b := commaToProjectionFiber F y
  let a := fiberRetract (w := classifyingVertex y) (realizationDeformation F) (section_over_base F)
  have hb : IsWeakEquivalence b := weakComp (vertexPullbackMapWeak F y)
    (criterion (projection F) (simplexOperatorWeak F hF) (fiberVertex y))
  have ha : IsWeakEquivalence a := fiberRetractWeak (realizationDeformation F) (section_over_base F)
    (section_over_source F) (realizationDeformation_on_section F)
  have H : c.Homotopy (a.comp b) :=
    ⟨⟨fun z ↦ addFinalWait z.1 (c z.2),
      continuous_addFinalWait.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd))⟩,
      fun x ↦ addFinalWait_zero (c x), comparison_with_wait F y⟩
  refine ⟨c, ?_, fun _ ↦ rfl, ?_⟩
  · exact (Topology.whiteheadCompatibility _).mpr
      (P202.Topology.weakHomotopyEquivalence_of_homotopic ⟨H.symm⟩
        ((Topology.whiteheadCompatibility _).mp (weakComp hb ha)))
  · intro z
    dsimp only [c]
    rw [canonicalComparison_time, unitInterval.symm_symm]
    change realization.map (QuillenBSpec.commaCylinder F y) (cylinderPoint _ _) = _
    rw [cylinderPoint_at]

end KTheoryFoundations.QuillenB

universe v8_closure_28d14023ac48ae24_u0
theorem _root_.«KTheoryFoundations».«QuillenB».«quillenB» : _root_.«KTheoryFoundations».«QuillenBSpec».«quillenB».{v8_closure_28d14023ac48ae24_u0} :=
  @_root_.«KTheoryFoundations».«QuillenB».«quillenB_conditional».{v8_closure_28d14023ac48ae24_u0} (@_root_.«KTheoryFoundations».«SimplicialFiberCriterion».«simplicialFiberCriterion».{v8_closure_28d14023ac48ae24_u0})
