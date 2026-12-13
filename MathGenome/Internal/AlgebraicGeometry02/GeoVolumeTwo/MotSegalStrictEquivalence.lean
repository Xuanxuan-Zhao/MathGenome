import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalStrictEquivalence
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalDiagrams
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCopowers

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalStrictEquivalence
open Mot Mot.SegalModel MotCategoriesComparison MotCategoriesComparison.Strict
open MotMappingCore MotMappingEnriched SSet.HomotopyCategory
abbrev CompleteModel := @Mot.SegalModel.CompleteModel.{u}
abbrev Realizes := @Mot.SegalModel.Realizes.{u}

private abbrev pt (X : Space.{u}) : Vertex Spaces.{u} := spaceSimplex X ⦋0⦌

private def arr (X Y : Space.{u}) (f : X.val ⟶ Y.val) : Edge (pt X) (pt Y) :=
  Edge.mk (coherent (𝟙 ⦋1⦌) X Y (snd _ _ ≫ f)) (vertex_eq _) (vertex_eq _)

/-- The action on the full zero-dimensional flag determines the entire edge. -/
private lemma eta (e : Spaces.{u} _⦋1⦌) :
    e = (arr (e.ob 0) (e.ob 1) (edgeMap e)).edge := by
  apply LongHom.row_ext
  · funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  intro i j m s h
  change Fin 2 at i j
  fin_cases i <;> fin_cases j
  · apply heq_of_eq
    funext x
    exact e.unit _ _ _ h (LongHom.singletonFlag h) x
  · have hs := allFlag (show Admissible 0 1 s from h)
    subst s
    apply heq_of_eq
    funext x
    have eq := e.natural _ _ _ _ (edgeFlag ⦋0⦌) _ (m.const ⦋0⦌ 0) (edgeFlag m)
    change run (e.act _ _ _ _ (edgeFlag m)) x = (edgeMap e).app _ x
    exact congrArg (fun z : Family m (e.ob 0).val (e.ob 1).val => run z x) eq
  · have bad : (1 : Fin 2) ≤ 0 := ((h.2 0).2.2 (h.2 0).1).2
    contradiction
  · apply heq_of_eq
    funext x
    exact e.unit _ _ _ h (LongHom.singletonFlag h) x

private lemma composition (X Y Z : Space.{u}) (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) :
    homMk (arr X Y f) ≫ homMk (arr Y Z g) = homMk (arr X Z (f ≫ g)) := by
  let F := ComposableArrows.mk₂ f g
  have h : ∀ i, (F.obj i).KanComplex := by
    intro i
    fin_cases i
    · exact X.property
    · exact Y.property
    · exact Z.property
  let t : Spaces.{u} _⦋2⦌ := fromDiagram (n := ⦋2⦌) F h
  apply homMk_comp_homMk
  exact Edge.CompStruct.mk t (eta (Spaces.δ 2 t)) (eta (Spaces.δ 0 t)) (eta (Spaces.δ 1 t))

private lemma face (X Y : Space.{u}) (z : Family ⦋1⦌ X.val Y.val) :
    coherent (𝟙 ⦋1⦌) X Y z =
      (arr X Y (lift (SSet.const (stdSimplex.const 1 0 _)) (𝟙 _) ≫ z)).edge := by
  let e : Spaces.{u} _⦋1⦌ := coherent (𝟙 ⦋1⦌) X Y z
  refine (eta e).trans ?_
  apply congrArg (fun f => (arr X Y f).edge)
  have a : lastLower (𝟙 ⦋1⦌) (edgeFlag ⦋0⦌) rfl = ⦋0⦌.const ⦋1⦌ 0 := by
    ext i : 3
    exact (last_spec (𝟙 ⦋1⦌) (edgeFlag ⦋0⦌) rfl i).1.2
  change lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 X.val) ≫
    (stdSimplex.map (lastLower (𝟙 ⦋1⦌) (edgeFlag ⦋0⦌) rfl) ▷ _) ≫ z = _
  rw [a]
  rfl

/-- Use the coherent triangle with vertices X, X, Y. Its short side at X is degenerate. -/
private lemma homotopic (X Y : Space.{u}) (f g : X.val ⟶ Y.val)
    (w : MotMappingCopowers.Step f g) : homMk (arr X Y f) = homMk (arr X Y g) := by
  obtain ⟨H,rfl,rfl⟩ := w
  let t : Spaces.{u} _⦋2⦌ := coherent (SimplexCategory.σ 0) X Y
    ((stdSimplex.σ 1 ▷ _) ≫ (β_ _ _).hom ≫ H)
  have e : homMk (Edge.id (pt X)) ≫ homMk (arr X Y (ι₁ ≫ H)) =
      homMk (arr X Y (ι₀ ≫ H)) := by
    apply homMk_comp_homMk
    refine Edge.CompStruct.mk t ?_ ?_ ?_
    · change CoherentSimplex.restrict _ (coherent _ _ _ _) = _
      rw [coherent_restrict]
      rw [show (SimplexCategory.δ (2 : Fin 3)).op.unop ≫ SimplexCategory.σ 0 =
          ⦋1⦌.const ⦋1⦌ 0 by ext i : 3; fin_cases i <;> rfl]
      rfl
    · change CoherentSimplex.restrict _ (coherent _ _ _ _) = _
      rw [coherent_restrict,show (SimplexCategory.δ (0 : Fin 3)).op.unop ≫ SimplexCategory.σ 0 =
          𝟙 ⦋1⦌ by ext i : 3; fin_cases i <;> rfl, face]
      rfl
    · change CoherentSimplex.restrict _ (coherent _ _ _ _) = _
      rw [coherent_restrict,show (SimplexCategory.δ (1 : Fin 3)).op.unop ≫ SimplexCategory.σ 0 =
          𝟙 ⦋1⦌ by ext i : 3; fin_cases i <;> rfl, face]
      rfl

  rw [homMk_id,Category.id_comp] at e
  exact e.symm

private lemma identity (X : Space.{u}) : homMk (arr X X (𝟙 _)) = 𝟙 _ := by
  rw [← homMk_id]
  apply congrArg homMk
  apply Edge.ext
  exact (eta (Edge.id (pt X)).edge).symm

theorem edgeIso : Mot.SegalModel.Expected.edgeIso.{u} := by
  intro e he
  let X := e.ob 0
  let Y := e.ob 1
  let f := edgeMap e
  have : KanComplex X.val := X.property
  have : KanComplex Y.val := Y.property
  obtain ⟨g,h,k⟩ := MotMappingCopowers.inverse (A := X.val) (B := Y.val) f he
  change Pointwise.Good e
  rw [eta e]
  apply (Pointwise.good_iff (arr X Y f)).mpr
  refine ⟨homMk (arr Y X g),?_,?_⟩
  · rw [composition,← homotopic X X _ _ k,identity]
  · rw [composition,← homotopic Y Y _ _ h,identity]

/-- On a degenerate index edge, the strict cylinder acts by the given component. -/
private lemma component (F G : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (p : F ⟶ G)
    (h : ∀ i j, (((ComposableArrows.mk₁ p).obj i).obj j).KanComplex)
    (hp : ∀ d, Mot.WeakEquivalence (p.app d)) (j : Vertex simplexIndex.{u}.op) :
    Pointwise.Good ((MappingCore.evaluate Spaces j).app _
      (SSet.yonedaEquiv (curry (cylinder (ComposableArrows.mk₁ p) h)))) := by
  let c := cylinder (ComposableArrows.mk₁ p) h
  have w := Pointwise.Prism.evaluate_un (SSet.yonedaEquiv (curry c)) j
  rw [Pointwise.Prism.un,Equiv.symm_apply_apply,uncurry_curry] at w
  have ev := congrArg (fun a : Δ[1] ⟶ Spaces.{u} => SSet.yonedaEquiv a) w
  dsimp only at ev
  rw [Equiv.apply_symm_apply] at ev
  change (MappingCore.evaluate Spaces j).app _ (SSet.yonedaEquiv (curry c)) =
    c.app _ (simplexIndex.op.map (⦋1⦌.const ⦋0⦌ 0).op j,stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) at ev
  rw [ev]
  let make (J : Index ⦋1⦌ ⥤ SimplexCategoryᵒᵖ) : Spaces.{u} _⦋1⦌ :=
    fromDiagram (n := ⦋1⦌)
      (((SimplexCategory.Hom.toOrderHom (𝟙 ⦋1⦌)).toFunctor).prod' J ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ p))
      (fun _ => h _ _)
  change Pointwise.Good (make (indices (simplexIndex.op.map (⦋1⦌.const ⦋0⦌ 0).op j)))
  rw [indices_nat]
  apply edgeIso
  let d := (indices j).obj 0
  change Mot.WeakEquivalence (p.app d ≫ G.map ((indices j).map (𝟙 0)))
  rw [(indices j).map_id,G.map_id,Category.comp_id]
  exact hp d

theorem realizeIso : Mot.SegalModel.Expected.realizeIso.{u} := by
  intro F G hF hG p hp
  have h : ∀ i j, (((ComposableArrows.mk₁ p).obj i).obj j).KanComplex := by
    intro i
    fin_cases i
    · exact hF
    · exact hG
  let e : simplicialSpaces.{u} _⦋1⦌ := SSet.yonedaEquiv (curry (cylinder (ComposableArrows.mk₁ p) h))
  let a : Edge (Named (realize F hF)) (Named (realize G hG)) :=
    Edge.mk e (cylinderFace _ h 1) (cylinderFace _ h 0)
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : IsIso (homMk a) := by
    apply (MotMappingCore.pointwiseIso _).mpr
    intro j
    exact (Pointwise.good_iff (a.map (MappingCore.evaluate _ j))).mp (component F G p h hp j)
  exact ⟨asIso (homMk a)⟩

end GeoVolumeTwo.MotSegalStrictEquivalence
