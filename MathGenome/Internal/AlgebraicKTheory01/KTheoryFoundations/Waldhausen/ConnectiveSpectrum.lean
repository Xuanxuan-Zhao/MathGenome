import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.LocalizedFlagAdditivity
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.StrictSplitBarModel
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.IsoCat

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology

universe u

namespace KTheoryFoundations.Waldhausen

open ConnectiveSpectrumSpec TopologyModelSpec
open SConstructionSpec (S restrict zeroFlag)
open private realizationIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison
open private compactlyGenerated_prod_of_compact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-- The relative flags, finite families and split coproducts of the Waldhausen model. -/
@[instance_reducible]
def connectiveSpectrumModels : RelativeSModels.{u} where
  flags := localizedFlagModel
  relativeOnSubquotients := relativeOnSubquotients
  pushoutIsPointwise := sPushout_isPointwise
  evalExact := evalS_exact
  restrictExact := restrictS_exact
  zeroUnique := sZero_unique

attribute [local instance] connectiveSpectrumModels

theorem spectrumAdditivity :
    SpectrumAdditivity.{u} :=
  ⟨quotientFunctorExact, realizationOfFamily, kSpaceOfFamily, realizedFlagAdditivity,
    loopedFlagAdditivity, exactFunctorAdditivity⟩

theorem iteratedIntervalOperators :
    IteratedIntervalOperators.{u} := by
  intro r C m n α i
  change (iteratedNerve r).map ((sRestriction α).app C) ≫
    (iteratedNerve r).map ((sRestriction (SimplexCategory.mkOfSucc i)).app C) ≫
    (iteratedNerve r).map (oneEvaluation C) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Every positive iterated nerve has just one vertex, since its diagonal
at zero consists only of zero-length flags. -/
theorem iteratedNerve_vertex_unique (r : ℕ) (C : WaldhausenCat.{u}) :
    Subsingleton (((iteratedNerve (r + 1)).obj C) _⦋0⦌) :=
  ⟨fun a b => (iteratedBar r C).zeroUnique (op ⦋0⦌) |>.uniq a |>.trans
    (((iteratedBar r C).zeroUnique (op ⦋0⦌)).uniq b).symm⟩

private theorem pathConnected_realization_of_vertex {X : SSet.{u}} (a : X _⦋0⦌)
    (h : ∀ b : X _⦋0⦌, b = a) : PathConnectedSpace (realization.obj X) := by
  suffices hjoin : ∀ x : realization.obj X, Joined (vertex a) x from
    ⟨⟨vertex a⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩
  intro x
  obtain ⟨n, z, t, rfl⟩ := Topology.exists_simplexMap_eq X x
  let α : ⦋0⦌ ⟶ n := SimplexCategory.const _ _ 0
  have e : simplexMap z (SimplexCategory.toTop.map α default) = vertex a := by
    rw [← TopCat.comp_app, Topology.simplexOperators α z]
    let i := SSet.toTopSimplex.app ⦋0⦌
    have he : (SSet.toTopSimplex.inv.app ⦋0⦌) (default :
        SimplexCategory.toTop.{u}.obj ⦋0⦌) =
        (default : (SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌))) :=
      (TopCat.homeoOfIso i).injective ((i.inv_hom_id_apply _).trans (Subsingleton.elim _ _))
    change (SSet.toTop.map (SSet.yonedaEquiv.symm (X.map α.op z)))
      ((SSet.toTopSimplex.inv.app ⦋0⦌) default) = vertex a
    rw [he]
    exact congrArg (fun b => vertex b) (h (X.map α.op z))
  rw [← e]
  let : PathConnectedSpace (SimplexCategory.toTop.{u}.obj n) :=
    (Homeomorph.ulift : SimplexCategory.toTop.{u}.obj n ≃ₜ _).symm.pathConnectedSpace
  exact (PathConnectedSpace.joined _ _).map (simplexMap z).hom.continuous

theorem iteratedRealization_pathConnected (r : ℕ) (C : WaldhausenCat.{u}) :
    PathConnectedSpace ((iteratedRealization (r + 1)).obj C) :=
  pathConnected_realization_of_vertex (chosenVertex (r + 1) C)
    (fun _ => (iteratedNerve_vertex_unique r C).elim _ _)

private abbrev barDiagram (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :=
  ReducedBarSpec.realizationDiagram (ReducedBarSpec.realizedRows X).space

private abbrev ordinaryDiagram (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :=
  Functor.curry.obj ((X.rows ⋙ realization).prod SimplexCategory.toTop ⋙
    TopologyBisimplicialSpec.topologicalProduct)

private def barFactorIso (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (m : SimplexCategoryᵒᵖ) (n : SimplexCategory) :
    ((barDiagram X).obj m).obj n ≅ ((ordinaryDiagram X).obj m).obj n := by
  let Y := X.rows.obj m
  let V := SimplexCategory.toTop.{u}.obj n
  let h := TopCat.homeoOfIso (realizationIso Y)
  let : CompactlyGeneratedSpace (realization.obj Y) := Topology.compactlyGeneratedRealization Y
  let D := Convexity.StdSimplex ℝ (Fin (n.len + 1))
  let : T2Space D := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let j : V ≃ₜ D := Homeomorph.ulift
  let : T2Space V := j.isEmbedding.t2Space
  let : CompactSpace V := j.symm.compactSpace
  let : CompactlyGeneratedSpace (realization.obj Y × V) := compactlyGenerated_prod_of_compact
  let A := TopCat.of (realization.obj Y × V)
  let A' := TopCat.of (DerivedBarSegalComparisonSpec.kRealization.obj Y × V)
  have k : A' ≅ A := TopCat.isoOfHomeo (h.prodCongr (Homeomorph.refl V))
  let e : kification A ≃ₜ A :=
    { toEquiv := Equiv.refl A
      continuous_toFun := ReducedBarSpec.continuous_from_kification (A := A) (B := A) continuous_id
      continuous_invFun := (Topology.kificationContinuity A A id).2 continuous_id }
  change kification A' ≅ A
  exact DerivedBarSegalComparisonSpec.kificationFunctor.mapIso k ≪≫ TopCat.isoOfHomeo e

private lemma barFactorIso_apply (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (m : SimplexCategoryᵒᵖ) (n : SimplexCategory) (p : ((barDiagram X).obj m).obj n) :
    (barFactorIso X m n).hom p = (p.1, p.2) := rfl

private def barDiagramIso (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    barDiagram X ≅ ordinaryDiagram X :=
  NatIso.ofComponents (fun m => NatIso.ofComponents (barFactorIso X m) (by
    intro n n' f
    ext p
    simp only [TopCat.comp_app, barFactorIso_apply]
    change (p.1, SimplexCategory.toTop.map f p.2) =
      ((X.rows ⋙ realization).map (𝟙 m) p.1, SimplexCategory.toTop.map f p.2)
    rw [(X.rows ⋙ realization).map_id]
    rfl)) (by
      intro m m' f
      ext n p
      change ((X.rows ⋙ realization).map f p.1, p.2) =
        ((X.rows ⋙ realization).map f p.1, SimplexCategory.toTop.map (𝟙 n) p.2)
      rw [SimplexCategory.toTop.map_id]
      rfl)

private def barOrdinaryIso (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    ReducedBarSpec.realize (ReducedBarSpec.realizedRows X).space ≅
      TopologyBisimplicialSpec.simplicialSpaceRealization.obj (X.rows ⋙ realization) :=
  (coendFunctor _ _).mapIso (barDiagramIso X)

private theorem barOrdinaryIso_chart (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (n : SimplexCategory) (p : ((barDiagram X).obj (op n)).obj n) :
    (barOrdinaryIso X).hom (ReducedBarSpec.characteristic _ n p) =
      coend.ι (ordinaryDiagram X) n (p.1, p.2) := by
  have h := coend.ι_map (barDiagramIso X).hom n
  exact congrArg (fun f : ((barDiagram X).obj (op n)).obj n ⟶ _ => f p) h

private theorem barOrdinaryIso_natural {X Y : ReducedBarSpec.ReducedSimplicialBar.{u}}
    (f : X.rows ⟶ Y.rows) :
    ReducedBarSpec.realizeMap (ReducedBarSpec.realizedRowsMap f) ≫ (barOrdinaryIso Y).hom =
      (barOrdinaryIso X).hom ≫ TopologyBisimplicialSpec.simplicialSpaceRealization.map
        (Functor.whiskerRight f realization) := by
  change coend.map _ ≫ coend.map _ = coend.map _ ≫ coend.map _
  rw [coend.map_comp, coend.map_comp]
  congr 1


private abbrev iteratedBisimplicial (r : ℕ) := iteratedRows.{u} r ⋙ CategoryTheory.Functor.uncurry

private def ordinaryRowsIso (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    X.rows ⋙ realization ≅ TopologyBisimplicialSpec.realizedRows.obj (Functor.uncurry.obj X.rows) :=
  Functor.isoWhiskerRight (CategoryTheory.Functor.currying.unitIso.app X.rows) realization

private lemma ordinaryRowsIso_natural {X Y : ReducedBarSpec.ReducedSimplicialBar.{u}}
    (f : X.rows ⟶ Y.rows) :
    Functor.whiskerRight f realization ≫ (ordinaryRowsIso Y).hom =
      (ordinaryRowsIso X).hom ≫ TopologyBisimplicialSpec.realizedRows.map
        (Functor.uncurry.map f) := by
  ext n : 1
  change realization.map (f.app n) ≫ realization.map
      ((CategoryTheory.Functor.currying.unitIso.hom.app Y.rows).app n) =
    realization.map ((CategoryTheory.Functor.currying.unitIso.hom.app X.rows).app n) ≫
      realization.map ((CategoryTheory.Functor.curry.map (Functor.uncurry.map f)).app n)
  rw [← realization.map_comp, ← realization.map_comp]
  exact congrArg (fun a => realization.map (a.app n))
    (CategoryTheory.Functor.currying.unitIso.hom.naturality f)

private def barIteratedIso (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    ReducedBarSpec.realize (ReducedBarSpec.realizedRows X).space ≅
      TopologyBisimplicialSpec.iteratedRealization.obj (Functor.uncurry.obj X.rows) :=
  barOrdinaryIso X ≪≫ TopologyBisimplicialSpec.simplicialSpaceRealization.mapIso (ordinaryRowsIso X)

private theorem barIteratedIso_natural {X Y : ReducedBarSpec.ReducedSimplicialBar.{u}}
    (f : X.rows ⟶ Y.rows) :
    ReducedBarSpec.realizeMap (ReducedBarSpec.realizedRowsMap f) ≫ (barIteratedIso Y).hom =
      (barIteratedIso X).hom ≫ TopologyBisimplicialSpec.iteratedRealization.map
        (Functor.uncurry.map f) := by
  change _ ≫ (barOrdinaryIso Y).hom ≫
      TopologyBisimplicialSpec.simplicialSpaceRealization.map (ordinaryRowsIso Y).hom =
    ((barOrdinaryIso X).hom ≫
      TopologyBisimplicialSpec.simplicialSpaceRealization.map (ordinaryRowsIso X).hom) ≫
        TopologyBisimplicialSpec.simplicialSpaceRealization.map
          (TopologyBisimplicialSpec.realizedRows.map (Functor.uncurry.map f))
  rw [← Category.assoc, barOrdinaryIso_natural, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ordinaryRowsIso_natural]

private theorem barIteratedIso_chart (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (n : SimplexCategory) (p : ((barDiagram X).obj (op n)).obj n) :
    (barIteratedIso X).hom (ReducedBarSpec.characteristic _ n p) =
      TopologyBisimplicialSpec.iteratedChart (Functor.uncurry.obj X.rows) n
        ((ordinaryRowsIso X).hom.app (op n) p.1, p.2) := by
  change (TopologyBisimplicialSpec.simplicialSpaceRealization.map (ordinaryRowsIso X).hom)
    ((barOrdinaryIso X).hom (ReducedBarSpec.characteristic _ n p)) = _
  rw [barOrdinaryIso_chart]
  exact congrArg (fun f : ((ordinaryDiagram X).obj (op n)).obj n ⟶ _ => f (p.1, p.2)) (coend.ι_map _ n)

private theorem simplexMap_at_zero {X : SSet.{u}} (a : X _⦋0⦌) :
    simplexMap a (ULift.up (Convexity.StdSimplex.single 0)) = vertex a := by
  let i := SSet.toTopSimplex.{u}.app ⦋0⦌
  let t : SimplexCategory.toTop.{u}.obj ⦋0⦌ := ULift.up (Convexity.StdSimplex.single 0)
  have h : i.inv t = (default : (SSet.toTop.obj (SSet.stdSimplex.obj ⦋0⦌))) :=
    (TopCat.homeoOfIso i).injective ((i.inv_hom_id_apply t).trans (Subsingleton.elim _ _))
  exact congrArg (fun t => realization.map (SSet.yonedaEquiv.symm a) t) h

/-- The reduced bar coend and the diagonal realization agree on the marked
vertex and commute with strict exact functors. -/
theorem iteratedBar_comparison (r : ℕ) : Nonempty (BarComparison.{u} r) := by
  obtain ⟨e, he⟩ := Topology.diagonalIteratedComparison.{u}
  let i (C : WaldhausenCat.{u}) : barTotal r C ≅ (iteratedRealization (r + 1)).obj C :=
    barIteratedIso (iteratedBar r C) ≪≫ (e.app ((iteratedBisimplicial r).obj C)).symm
  refine ⟨⟨fun C => TopCat.homeoOfIso (i C), ?_, ?_⟩⟩
  · intro C
    let X := iteratedBar r C
    let Y := (iteratedBisimplicial r).obj C
    let a := chosenVertex (r + 1) C
    let t : SimplexCategory.toTop.{u}.obj ⦋0⦌ := ULift.up (Convexity.StdSimplex.single 0)
    apply (TopCat.homeoOfIso (e.app Y)).injective
    change (e.app Y).hom ((e.app Y).inv ((barIteratedIso X).hom
        (ReducedBarSpec.characteristic _ ⦋0⦌ ((ReducedBarSpec.realizedRows X).zero, t)))) =
      (e.app Y).hom (vertex a)
    rw [Iso.inv_hom_id_apply, barIteratedIso_chart]
    have hv : simplexMap a t = vertex a := simplexMap_at_zero a
    refine Eq.trans ?_ ((he Y ⦋0⦌ a t).symm.trans (congrArg (e.app Y).hom hv))
    apply congrArg (fun p => TopologyBisimplicialSpec.iteratedChart Y ⦋0⦌ p)
    let : Subsingleton (((X.rows ⋙ realization).obj (op ⦋0⦌)) : Type u) :=
      ⟨fun a b => ((ReducedBarSpec.realizedRows X).eq_zero a).trans
        ((ReducedBarSpec.realizedRows X).eq_zero b).symm⟩
    let j := TopCat.homeoOfIso ((ordinaryRowsIso X).app (op ⦋0⦌))
    exact Prod.ext (j.surjective.subsingleton |>.elim _ _) rfl
  · intro C D f x
    let g := (iteratedBisimplicial r).map f
    change ((barTotalMap r f ≫ (i D).hom) x) =
      (((i C).hom ≫ (iteratedRealization (r + 1)).map f) x)
    apply congrArg (fun k : barTotal r C ⟶ _ => k x)
    change _ ≫ (barIteratedIso (iteratedBar r D)).hom ≫ e.inv.app _ =
      ((barIteratedIso (iteratedBar r C)).hom ≫ e.inv.app _) ≫ bisimplicialRealization.map g
    rw [← Category.assoc, barIteratedIso_natural, Category.assoc, Category.assoc]
    exact congrArg (fun k => (barIteratedIso (iteratedBar r C)).hom ≫ k) (e.inv.naturality g)


section Families

open SConstructionSpec (Ar across)
open RelativeCofibrationSpec (cofibrations horizontalSquare)
open private family_pushout family_pushout_app from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

local notation "Rel" => _root_.Specs.KTheoryFoundations.Waldhausen.isRelativeCofibration
local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

private def familyProjection (C : WaldhausenCat.{u}) {n : ℕ} (i : Fin n) : family C n ⟶ C :=
  ⟨FlagAdditivitySpec.familyProjection C.carrier i,
    familyProjection_exact C.waldhausen _ ⟨rfl, fun _ _ _ => Iff.rfl,
      fun _ _ _ => Iff.rfl⟩ i, rfl⟩

private def familyLift {C D : WaldhausenCat.{u}} {n : ℕ} (f : Fin n → (D ⟶ C)) :
    D ⟶ family C n :=
  ⟨CategoryTheory.Functor.pi' fun i => (f i).functor,
    ⟨by
        have h : (fun i => (f i).functor.obj D.waldhausen.zero) =
            (family C n).waldhausen.zero := funext fun i => (f i).zero
        change IsZero (fun i => (f i).functor.obj D.waldhausen.zero)
        rw [h]
        exact (family C n).waldhausen.zeroIsZero,
      fun {_ _} g hg i => (f i).exactness.2.1 g hg,
      fun {_ _} g hg i => (f i).exactness.2.2.1 g hg,
      fun {_ _ _ _ _ _ _ _} hi hp => family_pushout fun i => (f i).exactness.2.2.2 hi hp⟩,
    funext fun i => (f i).zero⟩

private theorem familyLift_projection {C D : WaldhausenCat.{u}} {n : ℕ}
    (f : Fin n → (D ⟶ C)) (i : Fin n) :
    familyLift f ≫ familyProjection C i = f i := by
  apply StrictExact.ext_functor
  exact CategoryTheory.Functor.pi'_eval (fun i => (f i).functor) i

private def assembleFlags (C : WaldhausenCat.{u}) (n m : ℕ) :
    (Fin n → S C.waldhausen m) ⥤ S (family C n).waldhausen m where
  obj X :=
    ⟨CategoryTheory.Functor.pi' fun i => (X i).obj,
      fun j => funext fun i => (X i).property.1 j,
      fun i j k h l t => (X t).property.2.1 i j k h l,
      fun i j k h l => family_pushout fun t => (X t).property.2.2 i j k h l⟩
  map f := ⟨
    { app := fun p t => (f t).hom.app p
      naturality := fun _ _ g => funext fun t => (f t).hom.naturality g }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem assembleFlags_exact (C : WaldhausenCat.{u}) (n m : ℕ) :
    Exact (family ((sLevel m).obj C) n).waldhausen ((sLevel m).obj (family C n)).waldhausen
      (assembleFlags C n m) := by
  have h₀ : (assembleFlags C n m).obj ((family ((sLevel m).obj C) n).waldhausen.zero) =
      ((sLevel m).obj (family C n)).waldhausen.zero := rfl
  refine ⟨h₀.symm ▸ ((sLevel m).obj (family C n)).waldhausen.zeroIsZero, ?_, ?_, ?_⟩
  · intro A B f hf
    refine ⟨fun j t => (hf t).1 j, fun i j h => ?_⟩
    choose P l r hp hc using fun t => (hf t).2 i j h
    let hp' := family_pushout hp
    refine ⟨P, l, r, hp', fun t => ?_⟩
    have eq : hp'.desc _ _ (horizontalSquare ((assembleFlags C n m).map f)
        (Fin.zero_le i) h.le).w t =
        (hp t).desc _ _ (horizontalSquare (f t) (Fin.zero_le i) h.le).w := by
      apply (hp t).hom_ext
      · exact (congrFun (hp'.inl_desc _ _ _) t).trans ((hp t).inl_desc _ _ _).symm
      · exact (congrFun (hp'.inr_desc _ _ _) t).trans ((hp t).inr_desc _ _ _).symm
    rw [eq]
    exact hc t
  · intro A B f hf p t
    exact hf t p
  · intro A B X P i f j k hi hp
    apply IsPushout.of_map_of_faithful (ObjectProperty.ι
      (SConstructionSpec.IsSObject (family C n).waldhausen))
    apply IsPushout.of_forall_isPushout_app
    intro p
    apply family_pushout
    intro t
    exact sPushout_isPointwise C.waldhausen m (hi t) (family_pushout_app hi hp t) p

private def splitFamilyIso (C : WaldhausenCat.{u}) (n m : ℕ) :
    (sLevel m).obj (family C n) ≅ family ((sLevel m).obj C) n where
  hom := familyLift fun i => (sLevel m).map (familyProjection C i)
  inv := ⟨assembleFlags C n m, assembleFlags_exact C n m, rfl⟩
  hom_inv_id := by
    apply StrictExact.ext_functor
    refine CategoryTheory.Functor.ext (fun A => ?_) (fun A B f => ?_)
    ·
      apply ObjectProperty.FullSubcategory.ext
      exact CategoryTheory.Functor.ext (fun _ => rfl) (by intros; simp; rfl)
    · apply ObjectProperty.hom_ext
      ext p t
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
  inv_hom_id := by
    apply StrictExact.ext_functor
    refine CategoryTheory.Functor.ext (fun A => ?_) (fun A B f => ?_)
    ·
      funext t
      apply ObjectProperty.FullSubcategory.ext
      exact CategoryTheory.Functor.ext (fun _ => rfl) (by intros; simp; rfl)
    · funext t
      apply ObjectProperty.hom_ext
      ext p
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl

open DerivedBarSegalComparisonSpec (simplicialPower powerProjection)

private def familyPowerMap (r : ℕ) (C : WaldhausenCat.{u}) (n : ℕ) :
    (iteratedNerve r).obj (family C n) ⟶ simplicialPower ((iteratedNerve r).obj C) n where
  app m := ↾fun x i => ((iteratedNerve r).map (familyProjection C i)).app m x
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (((iteratedNerve r).map (familyProjection C i)).naturality f) x

private theorem familyPowerMap_projection (r : ℕ) (C : WaldhausenCat.{u}) {n : ℕ} (i : Fin n) :
    familyPowerMap r C n ≫ powerProjection ((iteratedNerve r).obj C) i =
      (iteratedNerve r).map (familyProjection C i) := rfl

private def assembleChains (C : WaldhausenCat.{u}) (n k : ℕ)
    (x : Fin n → ComposableArrows (weakCategory C) k) :
    ComposableArrows (weakCategory (family C n)) k where
  obj a := ⟨fun i => ((x i).obj a).obj⟩
  map f := ⟨fun i => ((x i).map f).hom, fun i => ((x i).map f).property⟩
  map_id a := WideSubcategory.hom_ext _ (funext fun i =>
    congrArg (fun g : (x i).obj a ⟶ _ => g.hom) ((x i).map_id a))
  map_comp {a b c} f g := WideSubcategory.hom_ext _ (funext fun i =>
    congrArg (fun g : (x i).obj a ⟶ (x i).obj c => g.hom) ((x i).map_comp f g))

private theorem familyPowerMap_isIso (r : ℕ) (C : WaldhausenCat.{u}) (n : ℕ) :
    IsIso (familyPowerMap r C n) := by
  induction r generalizing C with
  | zero =>
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro m
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    refine ⟨?_, ?_⟩
    · intro a b hab
      have aux (x : ((iteratedNerve 0).obj (family C n)).obj m) :
          assembleChains C n m.unop.len ((familyPowerMap 0 C n).app m x) = x := by
        refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
        simp
        rfl
      exact (aux a).symm.trans ((congrArg (assembleChains C n m.unop.len) hab).trans (aux b))
    · intro b
      refine ⟨assembleChains C n m.unop.len b, funext fun i => ?_⟩
      refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
      simp
      rfl
  | succ r ih =>
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro m
    let j := splitFamilyIso C n m.unop.len
    let T := iteratedNerve r
    let h := (T.mapIso j).hom.app m ≫ (familyPowerMap r ((sLevel m.unop.len).obj C) n).app m
    have e : (familyPowerMap (r + 1) C n).app m = h := by
      apply ConcreteCategory.hom_ext
      intro x
      funext i
      have e₁ := familyLift_projection (fun i => (sLevel m.unop.len).map (familyProjection C i)) i
      change (T.map ((sLevel m.unop.len).map (familyProjection C i))).app m x =
        (T.map (familyProjection ((sLevel m.unop.len).obj C) i)).app m
          ((T.map j.hom).app m x)
      have he : j.hom ≫ familyProjection ((sLevel m.unop.len).obj C) i =
          (sLevel m.unop.len).map (familyProjection C i) := e₁
      have hm := ((congrArg T.map he).symm).trans (T.map_comp _ _)
      exact congrArg (fun g : T.obj ((sLevel m.unop.len).obj (family C n)) ⟶
        T.obj ((sLevel m.unop.len).obj C) => g.app m x) hm
    rw [e]
    let := ih ((sLevel m.unop.len).obj C)
    dsimp [h]
    infer_instance

private def successiveQuotientsStrict (hQ : FlagAdditivitySpec.QuotientFunctorExact.{u})
    (C : WaldhausenCat.{u}) (n : ℕ) : (sLevel n).obj C ⟶ family C n :=
  ⟨FlagAdditivitySpec.successiveQuotients C.waldhausen n,
    hQ C.waldhausen n _ _ ⟨rfl, rfl, rfl⟩ ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩, rfl⟩

private theorem successiveQuotients_projection (hQ : FlagAdditivitySpec.QuotientFunctorExact.{u})
    (C : WaldhausenCat.{u}) {n : ℕ} (i : Fin n) :
    successiveQuotientsStrict hQ C n ≫ familyProjection C i =
      intervalEvaluation C (FlagAdditivitySpec.successiveInterval i) := by
  apply StrictExact.ext_functor
  exact CategoryTheory.Functor.pi'_eval _ i

private def powerMap {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    simplicialPower X n ⟶ simplicialPower Y n where
  app m := ↾fun x i => f.app m (x i)
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (f.naturality g) (x i)

private theorem iteratedSegal_composition (hQ : FlagAdditivitySpec.QuotientFunctorExact.{u})
    (r : ℕ) (C : WaldhausenCat.{u}) (n : ℕ) :
    ReducedBarSpec.segalMap (iteratedBar r C) n ≫
      powerMap ((iteratedNerve r).map (oneEvaluation C)) n =
    (iteratedNerve r).map (successiveQuotientsStrict hQ C n) ≫ familyPowerMap r C n := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  funext i
  let T := iteratedNerve r
  change (T.map (oneEvaluation C)).app m
      ((T.map ((sRestriction (SimplexCategory.mkOfSucc i)).app C)).app m x) =
    (T.map (familyProjection C i)).app m ((T.map (successiveQuotientsStrict hQ C n)).app m x)
  have h : (sRestriction (SimplexCategory.mkOfSucc i)).app C ≫ oneEvaluation C =
    successiveQuotientsStrict hQ C n ≫ familyProjection C i :=
    (successiveQuotients_projection hQ C i).symm
  have hm := (T.map_comp ((sRestriction (SimplexCategory.mkOfSucc i)).app C)
    (oneEvaluation C)).symm.trans ((congrArg T.map h).trans (T.map_comp _ _))
  exact congrArg (fun g : T.obj ((sLevel n).obj C) ⟶ T.obj C => g.app m x) hm


open MonoidalCategory
open private simplicialPowerSucc from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison
open private realizedComp_weakEquivalence realizedIso_weakEquivalence realizedWeakEquivalence_of_compIso
  weakEquivalence_of_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

private abbrev Weak {X Y : SSet.{u}} (f : X ⟶ Y) :=
  IsWeakEquivalence (realization.map f).hom

private theorem powerMap_weak {X Y : SSet.{u}} (f : X ⟶ Y) (hf : Weak f) (n : ℕ) :
    Weak (powerMap f n) := by
  induction n with
  | zero =>
    let : IsIso (powerMap f 0) :=
      (NatTrans.isIso_iff_isIso_app _).mpr (by
        intro m
        apply (CategoryTheory.isIso_iff_bijective _).mpr
        exact ⟨fun _ _ _ => funext fun i => Fin.elim0 i,
          fun y => ⟨fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩⟩)
    exact realizedIso_weakEquivalence _
  | succ n ih =>
    apply realizedWeakEquivalence_of_compIso _ (simplicialPowerSucc Y n).hom
    have h : powerMap f (n + 1) ≫ (simplicialPowerSucc Y n).hom =
        (simplicialPowerSucc X n).hom ≫ (powerMap f n ⊗ₘ f) := by
      apply NatTrans.ext
      funext m
      exact ConcreteCategory.hom_ext _ _ (fun x => rfl)
    rw [h]
    exact realizedComp_weakEquivalence _ _ (realizedIso_weakEquivalence _)
      (Topology.realizationWeakEquivalenceOfProduct _ _ ih hf)

private theorem singletonProjection_isIso (r : ℕ) (C : WaldhausenCat.{u}) :
    IsIso ((iteratedNerve r).map (familyProjection C (0 : Fin 1))) := by
  rw [← familyPowerMap_projection r C (0 : Fin 1)]
  let := familyPowerMap_isIso r C 1
  let : IsIso (powerProjection ((iteratedNerve r).obj C) (0 : Fin 1)) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro m
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    refine ⟨fun a b h => funext fun i => ?_, fun x => ⟨fun _ => x, rfl⟩⟩
    fin_cases i
    exact h
  infer_instance

private theorem successiveQuotients_weak_one (hQ : FlagAdditivitySpec.QuotientFunctorExact.{u})
    (hAdd : FlagAdditivitySpec.RealizedFlagAdditivity.{u}) (C : WaldhausenCat.{u}) (n : ℕ) :
    Weak ((iteratedNerve 1).map (successiveQuotientsStrict hQ C n)) := by
  let hU : RelativeCofibrationSpec.IsRelativeStructure C.waldhausen n
      ((sLevel n).obj C).waldhausen := ⟨rfl, rfl, rfl⟩
  let hV : RelativeCofibrationSpec.pointwiseFamily C.waldhausen n (family C n).waldhausen :=
    ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  exact (hAdd C.waldhausen n _ _ hU hV (successiveQuotientsStrict hQ C n).exactness
    (splitFlag C.waldhausen n) (splitFlag_isExact _ _ hV hU) (splitFlag_data C.waldhausen n)).1

private theorem oneEvaluation_weak_of_quotient (hQ : FlagAdditivitySpec.QuotientFunctorExact.{u})
    (r : ℕ) (C : WaldhausenCat.{u})
    (h : Weak ((iteratedNerve r).map (successiveQuotientsStrict hQ C 1))) :
    Weak ((iteratedNerve r).map (oneEvaluation C)) := by
  change Weak ((iteratedNerve r).map
    (intervalEvaluation C (FlagAdditivitySpec.successiveInterval (0 : Fin 1))))
  rw [← successiveQuotients_projection hQ C (0 : Fin 1), CategoryTheory.Functor.map_comp]
  let := singletonProjection_isIso r C
  exact realizedComp_weakEquivalence _ _ h (realizedIso_weakEquivalence _)

private theorem iteratedSegal_of_quotients (hQ : FlagAdditivitySpec.QuotientFunctorExact.{u})
    (r : ℕ) (C : WaldhausenCat.{u})
    (hq : ∀ n, Weak ((iteratedNerve r).map (successiveQuotientsStrict hQ C n))) :
    ReducedBarSpec.IsSegal (iteratedBar r C) := by
  intro n
  let a := ReducedBarSpec.segalMap (iteratedBar r C) n
  let b := powerMap ((iteratedNerve r).map (oneEvaluation C)) n
  let := familyPowerMap_isIso r C n
  have hw : Weak (a ≫ b) := by
    rw [iteratedSegal_composition hQ]
    exact realizedComp_weakEquivalence _ _ (hq n) (realizedIso_weakEquivalence _)
  simp only [Weak, CategoryTheory.Functor.map_comp] at hw
  exact weakEquivalence_of_comp _ _
    (powerMap_weak _ (oneEvaluation_weak_of_quotient hQ r C (hq 1)) n) hw

private theorem bisimplicialMap_weak_of_rows {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (f : X ⟶ Y) (hf : ∀ n, Weak (f.app n)) :
    IsWeakEquivalence (bisimplicialRealization.map (Functor.uncurry.map f)).hom := by
  apply Topology.bisimplicialWeakEquivalence (Functor.uncurry.map f)
  refine Or.inl fun n => ?_
  let e : 𝟭 (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ≅ Functor.uncurry ⋙ Functor.curry :=
    Functor.currying.unitIso
  have h : (Functor.curry.map (Functor.uncurry.map f)).app n =
      (e.inv.app X).app n ≫ f.app n ≫ (e.hom.app Y).app n := by
    have hn := congrArg (fun g => g.app n) (e.hom.naturality f)
    change f.app n ≫ (e.hom.app Y).app n = (e.hom.app X).app n ≫ _ at hn
    let j := (e.app X).app n
    exact (j.inv_hom_id_assoc _).symm.trans (congrArg (fun z => j.inv ≫ z) hn.symm)
  change Weak ((Functor.curry.map (Functor.uncurry.map f)).app n)
  rw [h]
  exact realizedComp_weakEquivalence _ _ (realizedIso_weakEquivalence _)
    (realizedComp_weakEquivalence _ _ (hf n) (realizedIso_weakEquivalence _))

private theorem iteratedMap_weak_of_one (hQ : FlagAdditivitySpec.QuotientFunctorExact.{u})
    (hAdd : FlagAdditivitySpec.RealizedFlagAdditivity.{u}) (r : ℕ) :
    ∀ {C D : WaldhausenCat.{u}} (f : C ⟶ D),
      Weak ((iteratedNerve 1).map f) → Weak ((iteratedNerve (r + 1)).map f) := by
  induction r with
  | zero => exact fun f h => h
  | succ r ih =>
    have hq (C : WaldhausenCat.{u}) (n : ℕ) :=
      ih (successiveQuotientsStrict hQ C n) (successiveQuotients_weak_one hQ hAdd C n)
    have hs (C : WaldhausenCat.{u}) := iteratedSegal_of_quotients hQ (r + 1) C (hq C)
    intro C D f hf
    have h₁ (E : WaldhausenCat.{u}) :=
      oneEvaluation_weak_of_quotient hQ 1 E (successiveQuotients_weak_one hQ hAdd E 1)
    have hfe : Weak ((iteratedNerve 1).map ((sLevel 1).map f)) := by
      let T := iteratedNerve 1
      have h : (sLevel 1).map f ≫ oneEvaluation D = oneEvaluation C ≫ f :=
        StrictExact.ext_functor rfl
      have hw : Weak (T.map ((sLevel 1).map f) ≫ T.map (oneEvaluation D)) := by
        rw [← T.map_comp, h, T.map_comp]
        exact realizedComp_weakEquivalence _ _ (h₁ C) hf
      simp only [Weak, CategoryTheory.Functor.map_comp] at hw
      exact weakEquivalence_of_comp _ _ (h₁ D) hw
    have hrow (k : SimplexCategoryᵒᵖ) :
        Weak ((iteratedBarMap (r + 1) f).app k) := by
      obtain ⟨⟨n⟩⟩ := k
      let a := (iteratedBarMap (r + 1) f).app (op ⦋n⦌)
      let b := ReducedBarSpec.segalMap (iteratedBar (r + 1) D) n
      have hh : a ≫ b =
          ReducedBarSpec.segalMap (iteratedBar (r + 1) C) n ≫
            powerMap ((iteratedBarMap (r + 1) f).app (op ⦋1⦌)) n := by
        apply NatTrans.ext
        funext m
        apply ConcreteCategory.hom_ext
        intro x
        funext i
        have k := (iteratedBarMap (r + 1) f).naturality (SimplexCategory.mkOfSucc i).op
        exact congrArg (fun g => g.app m x) k.symm
      have hw : Weak (a ≫ b) := by
        rw [hh]
        exact realizedComp_weakEquivalence _ _ (hs C n)
          (powerMap_weak _ (ih ((sLevel 1).map f) hfe) _)
      simp only [Weak, CategoryTheory.Functor.map_comp] at hw
      exact weakEquivalence_of_comp _ _ (hs D n) hw
    exact bisimplicialMap_weak_of_rows (iteratedBarMap (r + 1) f) hrow

open private weakEquivalence_comp homeomorph_weakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

private theorem iteratedBar_grouplike (r : ℕ) (C : WaldhausenCat.{u}) :
    BarDeloopingSpec.IsGrouplike (iteratedBar (r + 1) C) := by
  let X := realizedBar (r + 1) C
  let A := (iteratedNerve (r + 1)).obj ((sLevel 1).obj C)
  let : PathConnectedSpace (realization.obj A) :=
    iteratedRealization_pathConnected r ((sLevel 1).obj C)
  let h : (X.space.obj (op ⦋1⦌)) ≃ₜ realization.obj A := TopCat.homeoOfIso (realizationIso A)
  let : PathConnectedSpace (X.space.obj (op ⦋1⦌)) := h.symm.pathConnectedSpace
  let e := ReducedBarSpec.monoidalUnit X
  let z : X.space.obj (op ⦋2⦌) := X.space.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op X.zero
  intro a
  exact ⟨e, z, z, PathConnectedSpace.joined _ _, PathConnectedSpace.joined _ _,
    PathConnectedSpace.joined _ _, PathConnectedSpace.joined _ _, PathConnectedSpace.joined _ _,
    PathConnectedSpace.joined _ _⟩

theorem iteratedBarDelooping :
    IteratedBarDelooping.{u} := by
  refine ⟨iteratedBar_comparison, fun r C => ?_⟩
  have hQ : FlagAdditivitySpec.QuotientFunctorExact.{u} := quotientFunctorExact
  have hAdd : FlagAdditivitySpec.RealizedFlagAdditivity.{u} := realizedFlagAdditivity
  have hq (n : ℕ) := iteratedMap_weak_of_one hQ hAdd r (successiveQuotientsStrict hQ C n)
    (successiveQuotients_weak_one hQ hAdd C n)
  have hs := iteratedSegal_of_quotients hQ (r + 1) C hq
  have hg := iteratedBar_grouplike r C
  refine ⟨hs, hg, iteratedRealization_pathConnected r C, ?_, Topology.barDelooping _ hs hg⟩
  let A := (iteratedNerve (r + 1)).obj ((sLevel 1).obj C)
  let B := (realizedBar (r + 1) C).space.obj (op ⦋1⦌)
  let h : B ≃ₜ realization.obj A := TopCat.homeoOfIso (realizationIso A)
  let k : C(realization.obj A, (iteratedRealization (r + 1)).obj C) :=
    ((iteratedRealization (r + 1)).map (oneEvaluation C)).hom
  change IsWeakEquivalence (k.comp (h : C(B, realization.obj A)))
  exact weakEquivalence_comp (h : C(B, realization.obj A)) k (homeomorph_weakEquivalence h)
    (oneEvaluation_weak_of_quotient hQ (r + 1) C (hq 1))

end Families


section OneFlag

open SConstructionSpec (Ar row diagonal FlagQuotients)
open private lengthOneFlag from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SConstruction

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

private theorem oneFlagInterval (p : Ar 1) : (∃ i, p = diagonal i) ∨ p = row 1 := by
  rcases p with ⟨⟨i,j⟩, h⟩
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr rfl
  · exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h |>.elim
  · exact Or.inl ⟨1, rfl⟩

private theorem oneEvaluation_object_bijective (C : WaldhausenCat.{u}) :
    Function.Bijective (oneEvaluation C).functor.obj := by
  let W := C.waldhausen
  constructor
  · intro A B h
    apply ObjectProperty.FullSubcategory.ext
    let e (p : Ar 1) : A.obj.obj p = B.obj.obj p := by
      rcases oneFlagInterval p with ⟨i, rfl⟩ | rfl
      · exact (A.property.1 i).trans (B.property.1 i).symm
      · exact h
    refine CategoryTheory.Functor.ext e (fun p q f => ?_)
    rcases oneFlagInterval p with ⟨i, rfl⟩ | rfl
    · exact (diagonalIsZero A i).eq_of_src _ _
    · rcases oneFlagInterval q with ⟨j, rfl⟩ | rfl
      · exact (diagonalIsZero A j).eq_of_tgt _ _
      · rw [Subsingleton.elim f (𝟙 (row 1)), A.obj.map_id, B.obj.map_id]
        simp
  · intro X
    let F := lengthOneFlag W X
    let Q := FlagQuotients.choose F
    let p : Ar 1 := row 1
    have hn : p.val.1 ≠ p.val.2 := by decide
    have hp : IsPushout (F.obj.map (homOfLE p.property)) (W.zeroIsZero.from_ _)
        (𝟙 X) (W.zeroIsZero.to_ X) := by
      change IsPushout (W.zeroIsZero.to_ X) (W.zeroIsZero.from_ W.zero)
        (𝟙 X) (W.zeroIsZero.to_ X)
      rw [show W.zeroIsZero.from_ W.zero = 𝟙 W.zero from W.zeroIsZero.eq_of_src _ _]
      exact IsPushout.of_id_snd
    exact ⟨(Q.replace p hn X (𝟙 X) hp).extend, Q.replace_entry p hn X (𝟙 X) hp⟩

private theorem oneEvaluation_functor_isIso (C : WaldhausenCat.{u}) :
    (oneEvaluation C).functor.IsIso :=
  ⟨(evalOneFullyFaithful C.waldhausen).faithful, (evalOneFullyFaithful C.waldhausen).full,
    oneEvaluation_object_bijective C⟩

private theorem oneEvaluation_reflects_cofibration (C : WaldhausenCat.{u})
    {A B : ((sLevel 1).obj C).carrier} (f : A ⟶ B)
    (h : C.waldhausen.cofibrations ((oneEvaluation C).functor.map f)) :
    ((sLevel 1).obj C).waldhausen.cofibrations f := by
  let W := C.waldhausen
  have ha : IsIso (f.hom.app (diagonal (0 : Fin 2))) :=
    (diagonalIsZero A 0).isIso (diagonalIsZero B 0) _
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · fin_cases j
    · change W.cofibrations (f.hom.app (diagonal (0 : Fin 2)))
      exact W.isomorphisms_le_cofibrations _ (MorphismProperty.isomorphisms.infer_property _)
    · exact h
  · have hi : i = 0 := by
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      change i.val < j.val at hij
      simp only [Fin.val_zero]
      omega
    have hj : j = 1 := by
      apply Fin.ext
      have := j.isLt
      change i.val < j.val at hij
      simp only [Fin.val_one]
      omega
    subst i
    subst j
    let sq := RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le (0 : Fin 2))
      (show (0 : Fin 2) ≤ 1 by decide)
    let a := f.hom.app (diagonal (0 : Fin 2))
    let b := A.obj.map (SConstructionSpec.across (show (0 : Fin 2) ≤ 0 by decide)
      (show (0 : Fin 2) ≤ 1 by decide))
    have hp : IsPushout b a (𝟙 _) (inv a ≫ b) := by
      apply IsPushout.of_vert_isIso
      constructor
      simp [a]
    refine ⟨_, _, _, hp, ?_⟩
    have he : hp.desc _ _ sq.w = f.hom.app (row 1) :=
      (Category.id_comp _).symm.trans (hp.inl_desc (f.hom.app (row 1)) _ sq.w)
    rw [he]
    exact h

private theorem oneEvaluation_reflects_weak (C : WaldhausenCat.{u})
    {A B : ((sLevel 1).obj C).carrier} (f : A ⟶ B)
    (h : C.waldhausen.weakEquivalences ((oneEvaluation C).functor.map f)) :
    ((sLevel 1).obj C).waldhausen.weakEquivalences f := by
  intro p
  rcases oneFlagInterval p with ⟨i, rfl⟩ | rfl
  · let := (diagonalIsZero A i).isIso (diagonalIsZero B i) (f.hom.app (diagonal i))
    exact C.waldhausen.isomorphisms_le_weakEquivalences _
      (MorphismProperty.isomorphisms.infer_property _)
  · exact h

private def oneEvaluationIso (C : WaldhausenCat.{u}) : (sLevel 1).obj C ≅ C := by
  let F := (oneEvaluation C).functor
  letI : F.IsIso := oneEvaluation_functor_isIso C
  let I := F.asIsomorphism
  let G := I.inverse
  have hzero : G.obj C.waldhausen.zero = ((sLevel 1).obj C).waldhausen.zero :=
    (congrArg G.obj (oneEvaluation C).zero).symm.trans
      (CategoryTheory.Functor.congr_obj I.unit_eq _).symm
  have hc : G ⋙ F = 𝟭 C.carrier := I.counit_eq
  have hG : Exact C.waldhausen ((sLevel 1).obj C).waldhausen G := by
    refine ⟨hzero.symm ▸ ((sLevel 1).obj C).waldhausen.zeroIsZero, ?_, ?_, ?_⟩
    · intro A B f hf
      apply oneEvaluation_reflects_cofibration C
      change C.waldhausen.cofibrations ((G ⋙ F).map f)
      rw [hc]
      exact hf
    · intro A B f hf
      apply oneEvaluation_reflects_weak C
      change C.waldhausen.weakEquivalences ((G ⋙ F).map f)
      rw [hc]
      exact hf
    · intro A B X P i f j k hi hp
      apply IsPushout.of_map_of_faithful F
      change IsPushout ((G ⋙ F).map i) ((G ⋙ F).map f) ((G ⋙ F).map j) ((G ⋙ F).map k)
      rw [hc]
      exact hp
  exact ⟨oneEvaluation C, ⟨G, hG, hzero⟩,
    StrictExact.ext_functor I.unit_eq.symm, StrictExact.ext_functor I.counit_eq⟩

end OneFlag


section HomotopyShift

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private def basedLoopHomeo {x : X} {y : Y} (e : X ≃ₜ Y) (h : e x = y) : Loops x ≃ₜ Loops y where
  toFun := (loopMap (⟨e, h⟩ : BasedMap x y)).map
  invFun := (loopMap (⟨e.symm, e.symm_apply_eq.mpr h.symm⟩ : BasedMap y x)).map
  left_inv p := Path.ext (funext fun t => e.symm_apply_apply (p t))
  right_inv p := Path.ext (funext fun t => e.apply_symm_apply (p t))
  continuous_toFun := (loopMap (⟨e, h⟩ : BasedMap x y)).map.continuous
  continuous_invFun :=
    (loopMap (⟨e.symm, e.symm_apply_eq.mpr h.symm⟩ : BasedMap y x)).map.continuous

private def genLoopTargetHomeo {N : Type*} {x : X} {y : Y}
    (e : X ≃ₜ Y) (h : e x = y) :
    GenLoop N X x ≃ₜ GenLoop N Y y where
  toFun p := ⟨(e : C(X, Y)).comp p.val, fun t ht => (congrArg e (p.property t ht)).trans h⟩
  invFun q := ⟨(e.symm : C(Y, X)).comp q.val,
    fun t ht => (congrArg e.symm (q.property t ht)).trans (e.symm_apply_eq.mpr h.symm)⟩
  left_inv p := by ext t; exact e.symm_apply_apply (p t)
  right_inv p := by ext t; exact e.apply_symm_apply (p t)
  continuous_toFun := ((ContinuousMap.continuous_postcomp (e : C(X, Y))).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((ContinuousMap.continuous_postcomp (e.symm : C(Y, X))).comp
    continuous_subtype_val).subtype_mk _

private def oneCubeHomeo (x : X) : GenLoop (Fin 1) X x ≃ₜ Loops x where
  toEquiv := genLoopEquivOfUnique (Fin 1)
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : GenLoop (Fin 1) X x × unitInterval => z.1 (fun _ => z.2))
    fun_prop
  continuous_invFun := by
    let f : C((Fin 1 → unitInterval), unitInterval) := ⟨fun z => z 0, continuous_apply 0⟩
    exact ((ContinuousMap.continuous_precomp f).comp continuous_induced_dom).subtype_mk _

private theorem cubeHomotopic_iff_joined {N : Type*} {x : X}
    {p q : GenLoop N X x} : GenLoop.Homotopic p q ↔ Joined p q := by
  constructor
  · rintro ⟨h⟩
    let h' : C(unitInterval, C((N → unitInterval), X)) :=
      ContinuousMap.curry h.toHomotopy.toContinuousMap
    refine ⟨⟨⟨fun t => ⟨h' t, fun z hz => (h.eq_fst t hz).trans (p.property z hz)⟩,
      h'.continuous.subtype_mk _⟩, ?_, ?_⟩⟩
    · ext z
      exact h.apply_zero z
    · ext z
      exact h.apply_one z
  · rintro ⟨h⟩
    let H : C(unitInterval × (N → unitInterval), X) :=
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(GenLoop N X x, C((N → unitInterval), X))).comp
        h.toContinuousMap).uncurry
    refine ⟨⟨⟨H, ?_, ?_⟩, ?_⟩⟩
    · intro z
      exact congrArg (fun c : GenLoop N X x => c z) h.source
    · intro z
      exact congrArg (fun c : GenLoop N X x => c z) h.target
    · intro t z hz
      exact (h t).property z hz |>.trans (p.property z hz).symm

private def homotopyGroupComponents (N : Type*) (x : X) :
    HomotopyGroup N X x ≃ ZerothHomotopy (GenLoop N X x) :=
  Quotient.congr (Equiv.refl _) (fun _ _ => cubeHomotopic_iff_joined)

private def piLoopShift (d : ℕ) (x : X) :
    HomotopyGroup.Pi (d + 1) X x ≃ HomotopyGroup.Pi d (Loops x) (loopBasepoint x) := by
  let j : GenLoop (Fin d) (GenLoop (Fin 1) X x) GenLoop.const ≃ₜ
      GenLoop (Fin d ⊕ Fin 1) X x := GenLoop.genLoopGenLoopEquiv x
  let e : GenLoop (Fin (d + 1)) X x ≃ₜ GenLoop (Fin d) (Loops x) (loopBasepoint x) :=
    (GenLoop.congr x finSumFinEquiv).symm.trans
      (j.symm.trans (genLoopTargetHomeo (oneCubeHomeo x) (by
        ext t
        rfl)))
  let eq : ZerothHomotopy (GenLoop (Fin (d + 1)) X x) ≃
      ZerothHomotopy (GenLoop (Fin d) (Loops x) (loopBasepoint x)) :=
    Quotient.congr e.toEquiv (fun a b => by
      change Joined a b ↔ Joined (e a) (e b)
      exact ⟨fun h => h.map e.continuous, fun h => by simpa using h.map e.symm.continuous⟩)
  exact (homotopyGroupComponents _ x).trans (eq.trans
    (homotopyGroupComponents _ (loopBasepoint x)).symm)

private theorem piSucc_subsingleton_of_weak {x : X} {y : Y} (f : BasedMap x y)
    (hf : IsWeakEquivalence f.map) (d : ℕ) (h : Subsingleton (PiSucc d x)) :
    Subsingleton (PiSucc d y) := by
  rcases f with ⟨f, rfl⟩
  exact (hf.2 d x).surjective.subsingleton

private theorem spectrum_connectivity
    (s : ∀ (C : WaldhausenCat.{u}) (r : ℕ),
      BasedMap (spectrumBasepoint C r) (loopBasepoint (spectrumBasepoint C (r + 1))))
    (hs : ∀ C r, IsWeakEquivalence (s C r).map) (C : WaldhausenCat.{u}) (r d : ℕ)
    (h : d < r) : Subsingleton (PiSucc d (spectrumBasepoint C (r + 1))) := by
  induction r generalizing d with
  | zero => omega
  | succ r ih =>
    let b := spectrumBasepoint C (r + 2)
    let f := s C (r + 1)
    cases d with
    | zero =>
      have : PathConnectedSpace (spectrumSpace C (r + 1)) :=
        iteratedRealization_pathConnected r C
      let : Subsingleton (ZerothHomotopy (spectrumSpace C (r + 1))) :=
        (pathConnectedSpace_iff_zerothHomotopy.mp ‹PathConnectedSpace (spectrumSpace C (r + 1))›).2
      let : Subsingleton (ZerothHomotopy (Loops b)) := (hs C (r + 1)).1.surjective.subsingleton
      exact ((piLoopShift 0 b).trans HomotopyGroup.pi0EquivZerothHomotopy).injective.subsingleton
    | succ d =>
      let : Subsingleton (PiSucc d (spectrumBasepoint C (r + 1))) := ih d (by omega)
      let : Subsingleton (PiSucc d (loopBasepoint b)) :=
        piSucc_subsingleton_of_weak f (hs C (r + 1)) d inferInstance
      exact (piLoopShift (d + 1) b).injective.subsingleton

end HomotopyShift


section StructureMaps

open ReducedBarSpec (completionUnit completionMap realizedRowsMap monoidalUnit basepoint)
open private homeomorph_weakEquivalence weakEquivalence_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

local instance structureOneCG (r : ℕ) (C : WaldhausenCat.{u}) :
    CompactlyGeneratedSpace ((realizedBar r C).space.obj (op ⦋1⦌)) :=
  ReducedBarSpec.kification_cg _

private def oneFlagHomeo (r : ℕ) (C : WaldhausenCat.{u}) :
    (realizedBar r C).space.obj (op ⦋1⦌) ≃ₜ (iteratedRealization r).obj C :=
  TopCat.homeoOfIso (realizationIso ((iteratedNerve r).obj ((sLevel 1).obj C)) ≪≫
    (iteratedRealization r).mapIso (oneEvaluationIso C))

private theorem oneFlagHomeo_natural (r : ℕ) {C D : WaldhausenCat.{u}}
    (f : C ⟶ D) (x : (realizedBar r C).space.obj (op ⦋1⦌)) :
    oneFlagHomeo r D ((realizedRowsMap (iteratedBarMap r f)).app (op ⦋1⦌) x) =
      (iteratedRealization r).map f (oneFlagHomeo r C x) := by
  let T := iteratedRealization r
  have h : (sLevel 1).map f ≫ oneEvaluation D = oneEvaluation C ≫ f :=
    StrictExact.ext_functor rfl
  have hh := (T.map_comp _ _).symm.trans ((congrArg T.map h).trans (T.map_comp _ _))
  exact congrArg (fun g : T.obj ((sLevel 1).obj C) ⟶ T.obj D => g x) hh

private theorem oneFlagHomeo_based (r : ℕ) (C : WaldhausenCat.{u}) :
    oneFlagHomeo r C (monoidalUnit (realizedBar r C)) = iteratedBasepoint r C := by
  let X := realizedBar r C
  let a := chosenVertex r ((sLevel 0).obj C)
  let F := (sRestriction (SimplexCategory.σ (0 : Fin 1))).app C ≫ oneEvaluation C
  have hbase : X.zero = vertex a := (X.eq_zero _).symm
  have h : X.space.map (SimplexCategory.σ (0 : Fin 1)).op (vertex a) =
      realization.map ((iteratedNerve r).map ((sRestriction (SimplexCategory.σ (0 : Fin 1))).app C))
        (vertex a) := rfl
  change oneFlagHomeo r C (X.space.map (SimplexCategory.σ (0 : Fin 1)).op X.zero) = _
  rw [hbase, h]
  change (((iteratedRealization r).map ((sRestriction (SimplexCategory.σ (0 : Fin 1))).app C) ≫
      (iteratedRealization r).map (oneEvaluation C)) (vertex a)) = _
  rw [← (iteratedRealization r).map_comp]
  exact (iteratedBasedMap r F).point

private def positiveStructureMap (r : ℕ) (e : BarComparison.{u} (r + 1))
    (C : WaldhausenCat.{u}) :
    BasedMap (spectrumBasepoint C (r + 1)) (loopBasepoint (spectrumBasepoint C (r + 2))) where
  map := by
    change C((iteratedRealization (r + 1)).obj C, Loops (iteratedBasepoint (r + 2) C))
    let e' := basedLoopHomeo (e.homeo C) (e.based C)
    exact (e' : C(_, _)).comp ((completionUnit (realizedBar (r + 1) C)).comp
      ((oneFlagHomeo (r + 1) C).symm : C(_, _)))
  point := by
    change (loopMap (⟨e.homeo C, e.based C⟩ :
      BasedMap (basepoint (realizedBar (r + 1) C)) (iteratedBasepoint (r + 2) C))).map
      (completionUnit (realizedBar (r + 1) C)
        ((oneFlagHomeo (r + 1) C).symm (iteratedBasepoint (r + 1) C))) = _
    have hz := (oneFlagHomeo (r + 1) C).symm_apply_eq.mpr (oneFlagHomeo_based (r + 1) C).symm
    rw [hz, Topology.groupCompletionUnit_basepoint]
    ext t
    exact e.based C

private theorem positiveStructureMap_natural (h : BarDeloopingSpec.barDeloopingNaturality.{u})
    (r : ℕ) (e : BarComparison.{u} (r + 1)) {C D : WaldhausenCat.{u}} (f : C ⟶ D) :
    (loopMap (spectrumMap f (r + 2))).map.comp (positiveStructureMap r e C).map =
      (positiveStructureMap r e D).map.comp (spectrumMap f (r + 1)).map := by
  apply ContinuousMap.ext
  intro x
  apply Path.ext
  funext t
  let a := (oneFlagHomeo (r + 1) C).symm x
  let g := iteratedBarMap (r + 1) f
  have k : (oneFlagHomeo (r + 1) D).symm ((iteratedRealization (r + 1)).map f x) =
      (realizedRowsMap g).app (op ⦋1⦌) a := by
    apply (oneFlagHomeo (r + 1) D).injective
    rw [(oneFlagHomeo (r + 1) D).apply_symm_apply, oneFlagHomeo_natural]
    exact congrArg ((iteratedRealization (r + 1)).map f) ((oneFlagHomeo (r + 1) C).apply_symm_apply x).symm
  have he := e.natural f (completionUnit (realizedBar (r + 1) C) a t)
  have hu := congrArg (fun p : ReducedBarSpec.groupCompletion (realizedBar (r + 1) D) => p t) (h g a)
  change (iteratedRealization (r + 2)).map f (e.homeo C (completionUnit (realizedBar (r + 1) C) a t)) =
    e.homeo D (completionUnit (realizedBar (r + 1) D)
      ((oneFlagHomeo (r + 1) D).symm ((iteratedRealization (r + 1)).map f x)) t)
  exact he.symm.trans ((congrArg (e.homeo D) hu).trans
    (congrArg (fun x => e.homeo D (completionUnit (realizedBar (r + 1) D) x t)) k.symm))

/-- The adjoints of the spectrum structure maps are the canonical bar edge loops. -/
def waldhausenSpectrumStructure : WaldhausenSpectrumStructure.{u} := by
  let hD := iteratedBarDelooping.2
  let e (r : ℕ) := (iteratedBar_comparison r).some
  let s (C : WaldhausenCat.{u}) (r : ℕ) :
      BasedMap (spectrumBasepoint C r) (loopBasepoint (spectrumBasepoint C (r + 1))) := by
    cases r with
    | zero => exact ⟨ContinuousMap.id _, rfl⟩
    | succ r => exact positiveStructureMap r (e (r + 1)) C
  have hw (C : WaldhausenCat.{u}) (r : ℕ) : IsWeakEquivalence (s C r).map := by
    cases r with
    | zero => exact homeomorph_weakEquivalence (Homeomorph.refl _)
    | succ r =>
      let i := (oneFlagHomeo (r + 1) C).symm
      let j := basedLoopHomeo ((e (r + 1)).homeo C) ((e (r + 1)).based C)
      let A := (realizedBar (r + 1) C).space.obj (op ⦋1⦌)
      let B := (iteratedRealization (r + 1)).obj C
      let Y := ReducedBarSpec.groupCompletion (realizedBar (r + 1) C)
      let Z := Loops (iteratedBasepoint (r + 2) C)
      let a : C(B, A) := i
      let b : C(A, Y) := completionUnit (realizedBar (r + 1) C)
      let c : C(Y, Z) := j
      change IsWeakEquivalence (c.comp (b.comp a))
      exact weakEquivalence_comp _ c
        (weakEquivalence_comp a b (homeomorph_weakEquivalence i) (hD r C).2.2.2.2)
        (homeomorph_weakEquivalence j)
  refine ⟨s, hw, ?_, fun _ => rfl, e, ?_⟩
  · intro C D f r x
    cases r with
    | zero =>
      apply Path.ext
      funext t
      rfl
    | succ r =>
      exact DFunLike.congr_fun (positiveStructureMap_natural Topology.barDelooping_natural
        r (e (r + 1)) f) x
  · intro C r x
    have h := (oneFlagHomeo (r + 1) C).symm_apply_apply x
    exact congrArg (fun y => (loopMap (⟨(e (r + 1)).homeo C, (e (r + 1)).based C⟩ :
      BasedMap (basepoint (realizedBar (r + 1) C)) (iteratedBasepoint (r + 2) C))).map
      (completionUnit (realizedBar (r + 1) C) y)) h

theorem connectiveSpectrum : ConnectiveSpectrum.{u} := by
  let A := waldhausenSpectrumStructure
  refine ⟨A.adjoint, A.weak, fun _ => rfl, fun C r => iteratedRealization_pathConnected r C,
    spectrum_connectivity A.adjoint A.weak, A.zero, ?_, A.bar, ?_⟩
  · intro C D f r
    have h : (loopMap (spectrumMap f (r + 1))).map.comp (A.adjoint C r).map =
        (A.adjoint D r).map.comp (spectrumMap f r).map :=
      ContinuousMap.ext (A.natural f r)
    rw [h]
    exact ContinuousMap.HomotopicRel.refl _
  · intro C r
    have h : (A.adjoint C (r + 1)).map.comp (realizedOneEvaluation (r + 1) C) =
        (loopMap (⟨(A.bar (r + 1)).homeo C, (A.bar (r + 1)).based C⟩ :
          BasedMap (basepoint (realizedBar (r + 1) C)) (iteratedBasepoint (r + 2) C))).map.comp
            (completionUnit (realizedBar (r + 1) C)) :=
      ContinuousMap.ext (A.barAdjoint C r)
    rw [h]
    exact ContinuousMap.HomotopicRel.refl _

end StructureMaps


section SplitBlocks

open SConstructionSpec (Ar arMap)
open RelativeCofibrationSpec (summands)
open FlagAdditivitySpec (successiveInterval)

private abbrev blockInterval {m n : SimplexCategory} (α : m ⟶ n) (i : Fin m.len) :=
  arMap α (successiveInterval i)

private abbrev forgetBlock {m n : SimplexCategory} (α : m ⟶ n) (p : Ar m.len)
    (a : Σ i : summands p, summands (blockInterval α i.val)) :
    summands (arMap α p) := by
  refine ⟨a.2.val, ?_, ?_⟩
  · have hm : (α.toOrderHom p.val.1).val ≤ (α.toOrderHom a.1.val.castSucc).val :=
      α.toOrderHom.monotone (show p.val.1 ≤ a.1.val.castSucc from a.1.property.1)
    exact hm.trans a.2.property.1
  · have hm : (α.toOrderHom a.1.val.succ).val ≤ (α.toOrderHom p.val.2).val :=
      α.toOrderHom.monotone (show a.1.val.succ ≤ p.val.2 from a.1.property.2)
    exact a.2.property.2.trans_le hm

private theorem forgetBlock_bijective {m n : SimplexCategory} (α : m ⟶ n) (p : Ar m.len) :
    Function.Bijective (forgetBlock α p) := by
  constructor
  · intro a b h
    have ht : a.2.val = b.2.val := congrArg Subtype.val h
    have ha : a.1 = b.1 := by
      apply Subtype.ext
      rcases lt_trichotomy a.1.val b.1.val with hab | hab | hab
      · have hle : a.1.val.succ ≤ b.1.val.castSucc := hab
        have hm : (α.toOrderHom a.1.val.succ).val ≤ (α.toOrderHom b.1.val.castSucc).val :=
          α.toOrderHom.monotone hle
        have hbad := a.2.property.2.trans_le (hm.trans b.2.property.1)
        exact False.elim (hbad.ne (congrArg Fin.val ht))
      · exact hab
      · have hle : b.1.val.succ ≤ a.1.val.castSucc := hab
        have hm : (α.toOrderHom b.1.val.succ).val ≤ (α.toOrderHom a.1.val.castSucc).val :=
          α.toOrderHom.monotone hle
        have hbad := b.2.property.2.trans_le (hm.trans a.2.property.1)
        exact False.elim (hbad.ne (congrArg Fin.val ht.symm))
    rcases a with ⟨a, a'⟩
    rcases b with ⟨b, b'⟩
    dsimp only at ha
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext ht)
  · intro t
    classical
    let P (k : ℕ) := ∃ a : Fin (m.len + 1), a.val = k ∧
      t.val.val < (α.toOrderHom a).val
    have hex : ∃ k, P k := ⟨p.val.2.val, p.val.2, rfl, t.property.2⟩
    obtain ⟨a, hka, ha⟩ := Nat.find_spec hex
    have hmin : a.val ≤ p.val.2.val := hka.trans_le (Nat.find_min' hex ⟨_, rfl, t.property.2⟩)
    have hleft : p.val.1.val < a.val := by
      by_contra! h
      have hm : (α.toOrderHom a).val ≤ (α.toOrderHom p.val.1).val :=
        α.toOrderHom.monotone (show a ≤ p.val.1 from h)
      exact (ha.trans_le (hm.trans t.property.1)).false
    let i : Fin m.len := ⟨a.val - 1, by have := a.isLt; omega⟩
    have hsucc : i.succ = a := Fin.ext (by change a.val - 1 + 1 = a.val; omega)
    have hbelow : (α.toOrderHom i.castSucc).val ≤ t.val.val := by
      by_contra! ht
      have hi : i.val < Nat.find hex := by change a.val - 1 < _; omega
      exact Nat.find_min hex hi ⟨i.castSucc, rfl, ht⟩
    refine ⟨⟨⟨i, ?_, ?_⟩, ⟨t.val, hbelow, ?_⟩⟩, rfl⟩
    · change p.val.1.val ≤ a.val - 1
      omega
    · change a.val - 1 < p.val.2.val
      omega
    · exact (congrArg (fun j => (α.toOrderHom j).val) hsucc).symm ▸ ha

variable {C : Type u} [Category.{u} C] (W : WaldhausenStructure C)
variable {m n : SimplexCategory} (α : m ⟶ n)

private abbrev blockFlag := splitBlocks W α ⋙ splitFlag W m.len
private abbrev restrictedFlag := splitFlag W n.len ⋙ restrict W α

private def blockJoin (X : Fin n.len → C) (p : Ar m.len) :
    ((blockFlag W α).obj X).obj.obj p ⟶ ((restrictedFlag W α).obj X).obj.obj p :=
  Cofan.IsColimit.desc ((splitFlag_data W m.len).isColimit ((splitBlocks W α).obj X) p)
    fun i => Cofan.IsColimit.desc ((splitFlag_data W n.len).isColimit X (blockInterval α i.val))
      fun t => (splitFlag_data W n.len).ι X (arMap α p) (forgetBlock α p ⟨i,t⟩)

private abbrev blockLeg (X : Fin n.len → C) (p : Ar m.len)
    (i : summands p) (t : summands (blockInterval α i.val)) :
    X t.val ⟶ ((blockFlag W α).obj X).obj.obj p :=
  (splitFlag_data W n.len).ι X (blockInterval α i.val) t ≫
    (splitFlag_data W m.len).ι ((splitBlocks W α).obj X) p i

private theorem blockJoin_leg (X : Fin n.len → C) (p : Ar m.len)
    (i : summands p) (t : summands (blockInterval α i.val)) :
    blockLeg W α X p i t ≫ blockJoin W α X p =
      (splitFlag_data W n.len).ι X (arMap α p) (forgetBlock α p ⟨i,t⟩) := by
  let D := splitFlag_data W n.len
  let E := splitFlag_data W m.len
  let B := (splitBlocks W α).obj X
  let g (i : summands p) := Cofan.IsColimit.desc (D.isColimit X (blockInterval α i.val))
    (fun t => D.ι X (arMap α p) (forgetBlock α p ⟨i,t⟩))
  have h : E.ι B p i ≫ blockJoin W α X p = g i :=
    Cofan.IsColimit.fac (E.isColimit B p) g i
  exact (Category.assoc _ _ _).trans ((congrArg (fun f => D.ι X _ t ≫ f) h).trans
    (Cofan.IsColimit.fac (D.isColimit X _) _ t))

private theorem blockLeg_hom_ext (X : Fin n.len → C) (p : Ar m.len) {Z : C}
    {f g : ((blockFlag W α).obj X).obj.obj p ⟶ Z}
    (h : ∀ i t, blockLeg W α X p i t ≫ f = blockLeg W α X p i t ≫ g) : f = g := by
  apply Cofan.IsColimit.hom_ext ((splitFlag_data W m.len).isColimit ((splitBlocks W α).obj X) p)
  intro i
  apply Cofan.IsColimit.hom_ext ((splitFlag_data W n.len).isColimit X (blockInterval α i.val))
  intro t
  exact (Category.assoc _ _ _).symm.trans ((h i t).trans (Category.assoc _ _ _))

private theorem blockJoin_isIso (X : Fin n.len → C) (p : Ar m.len) :
    IsIso (blockJoin W α X p) := by
  let e := Equiv.ofBijective (forgetBlock α p) (forgetBlock_bijective α p)
  have idx (t : summands (arMap α p)) : (e.symm t).2.val = t.val :=
    congrArg Subtype.val (e.apply_symm_apply t)
  let D := splitFlag_data W n.len
  let L := ((restrictedFlag W α).obj X).obj.obj p
  let R := ((blockFlag W α).obj X).obj.obj p
  let g (t : summands (arMap α p)) : X t.val ⟶ R :=
    eqToHom (congrArg X (idx t).symm) ≫ blockLeg W α X p (e.symm t).1 (e.symm t).2
  let k : L ⟶ R := Cofan.IsColimit.desc (D.isColimit X (arMap α p)) g
  have hk (i : summands p) (t : summands (blockInterval α i.val)) :
      D.ι X (arMap α p) (forgetBlock α p ⟨i,t⟩) ≫ k = blockLeg W α X p i t := by
    refine (Cofan.IsColimit.fac (D.isColimit X (arMap α p)) g _).trans ?_
    have transport (a b : Σ i : summands p, summands (blockInterval α i.val)) (h : a = b) :
        eqToHom (congrArg (fun c => X c.2.val) h) ≫ blockLeg W α X p b.1 b.2 =
          blockLeg W α X p a.1 a.2 := by
      subst b
      simp
    exact transport _ _ (e.symm_apply_apply ⟨i,t⟩).symm
  refine ⟨⟨k, ?_, ?_⟩⟩
  · apply blockLeg_hom_ext W α X p
    intro i t
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ k) (blockJoin_leg W α X p i t)).trans
        ((hk i t).trans (Category.comp_id _).symm))
  · apply Cofan.IsColimit.hom_ext (D.isColimit X (arMap α p))
    intro t
    obtain ⟨⟨i,a⟩, rfl⟩ := (forgetBlock_bijective α p).surjective t
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ blockJoin W α X p) (hk i a)).trans
      ((blockJoin_leg W α X p i a).trans (Category.comp_id _).symm))

private theorem blockJoin_interval (X : Fin n.len → C) {p q : Ar m.len} (f : p ⟶ q) :
    ((blockFlag W α).obj X).obj.map f ≫ blockJoin W α X q =
      blockJoin W α X p ≫ ((restrictedFlag W α).obj X).obj.map f := by
  apply blockLeg_hom_ext W α X p
  intro i t
  let D := splitFlag_data W n.len
  let E := splitFlag_data W m.len
  let B := (splitBlocks W α).obj X
  let f' : arMap α p ⟶ arMap α q := (arMap α).toFunctor.map f
  let A := (splitFlag W m.len).obj B
  suffices h : (blockLeg W α X p i t ≫ A.obj.map f) ≫ blockJoin W α X q =
      D.ι X (arMap α p) (forgetBlock α p ⟨i,t⟩) ≫ (splitFlag W n.len |>.obj X).obj.map f' by
    exact (Category.assoc _ _ _).symm.trans (h.trans
      ((congrArg (fun g => g ≫ ((restrictedFlag W α).obj X).obj.map f)
        (blockJoin_leg W α X p i t).symm).trans (Category.assoc _ _ _)))
  by_cases hi : q.val.1.val ≤ i.val.val
  · have hm : (α.toOrderHom q.val.1).val ≤ (α.toOrderHom i.val.castSucc).val :=
      α.toOrderHom.monotone (show q.val.1 ≤ i.val.castSucc from hi)
    have ht : (arMap α q).val.1.val ≤ t.val.val := hm.trans t.property.1
    let j : summands q := ⟨i.val, hi, i.property.2.trans_le (leOfHom f).2⟩
    have h : blockLeg W α X p i t ≫ A.obj.map f = blockLeg W α X q j t :=
      (Category.assoc _ _ _).trans (congrArg (fun g => D.ι X _ t ≫ g) (E.retains B f i hi))
    exact (congrArg (fun g => g ≫ blockJoin W α X q) h).trans
      ((blockJoin_leg W α X q j t).trans (D.retains X f' (forgetBlock α p ⟨i,t⟩) ht).symm)
  · have hm : (α.toOrderHom i.val.succ).val ≤ (α.toOrderHom q.val.1).val :=
      α.toOrderHom.monotone (show i.val.succ ≤ q.val.1 from Nat.lt_of_not_ge hi)
    have ht : t.val.val < (arMap α q).val.1.val := t.property.2.trans_le hm
    have h : blockLeg W α X p i t ≫ A.obj.map f =
        D.ι X _ t ≫ W.zeroIsZero.from_ _ ≫ W.zeroIsZero.to_ _ :=
      (Category.assoc _ _ _).trans
        (congrArg (fun g => D.ι X _ t ≫ g) (E.kills B f i (Nat.lt_of_not_ge hi)))
    refine (congrArg (fun g => g ≫ blockJoin W α X q) h).trans
      (Eq.trans ?_ (D.kills X f' (forgetBlock α p ⟨i,t⟩) ht).symm)
    rw [Category.assoc, Category.assoc]
    have hz : W.zeroIsZero.to_ _ ≫ blockJoin W α X q =
        W.zeroIsZero.to_ _ := W.zeroIsZero.eq_of_src _ _
    have ha : D.ι X _ t ≫ W.zeroIsZero.from_ _ = W.zeroIsZero.from_ _ :=
      W.zeroIsZero.eq_of_tgt _ _
    exact (congrArg (fun g => D.ι X _ t ≫ W.zeroIsZero.from_ _ ≫ g) hz).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ W.zeroIsZero.to_ _) ha))

private theorem blockJoin_natural {X Y : Fin n.len → C} (f : X ⟶ Y) (p : Ar m.len) :
    ((blockFlag W α).map f).hom.app p ≫ blockJoin W α Y p =
      blockJoin W α X p ≫ ((restrictedFlag W α).map f).hom.app p := by
  apply blockLeg_hom_ext W α X p
  intro i t
  let D := splitFlag_data W n.len
  let E := splitFlag_data W m.len
  let B := splitBlocks W α
  let R := splitFlag W m.len
  let L := splitFlag W n.len
  have h : blockLeg W α X p i t ≫ (R.map (B.map f)).hom.app p =
      f t.val ≫ blockLeg W α Y p i t := calc
    _ = D.ι X _ t ≫ (B.map f) i.val ≫ E.ι (B.obj Y) p i :=
      (Category.assoc _ _ _).trans (congrArg (fun g => D.ι X _ t ≫ g) (E.naturality (B.map f) p i))
    _ = (D.ι X _ t ≫ (L.map f).hom.app (blockInterval α i.val)) ≫ E.ι (B.obj Y) p i :=
      (Category.assoc _ _ _).symm
    _ = _ := (congrArg (fun g => g ≫ E.ι (B.obj Y) p i) (D.naturality f _ t)).trans
      (Category.assoc _ _ _)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ blockJoin W α Y p) h).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun g => f t.val ≫ g) (blockJoin_leg W α Y p i t)).trans
          ((D.naturality f _ (forgetBlock α p ⟨i,t⟩)).symm.trans
            ((congrArg (fun g => g ≫ (L.map f).hom.app (arMap α p)) (blockJoin_leg W α X p i t).symm).trans
              (Category.assoc _ _ _))))))

theorem coherentSplitFlags :
    CoherentSplitFlags.{u} := by
  intro C _ W m n α
  let e (X : Fin n.len → C) : (blockFlag W α).obj X ≅ (restrictedFlag W α).obj X :=
    ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun p => let := blockJoin_isIso W α X p; asIso (blockJoin W α X p))
      (fun f => blockJoin_interval W α X f))
  refine ⟨(NatIso.ofComponents e (fun f => ?_)).symm⟩
  apply ObjectProperty.hom_ext
  exact NatTrans.ext (funext fun p => blockJoin_natural W α f p)

end SplitBlocks


section ExactHomotopies

open MonoidalCategory CartesianMonoidalCategory
open SConstructionSpec (mapSStrict)
open private productInverse productInverseCurried productInverse_projection productInverse_endpoint
  intervalVertex_zero intervalVertex_one realizationMap_const
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

private def atEndpoint (A : Type u) [Category.{u} A] (i : Fin 2) : A ⥤ Fin 2 × A :=
  ((CategoryTheory.Functor.const A).obj i).prod' (𝟭 A)

/-- An exact functor at each end of the interval, with weak equivalences
across the interval. The parameter lives in the weak-equivalence nerve. -/
private structure ExactInterval (C D : WaldhausenCat.{u}) where
  functor : Fin 2 × C.carrier ⥤ D.carrier
  exactness : ∀ i, Exact C.waldhausen D.waldhausen (atEndpoint C.carrier i ⋙ functor)
  zero : ∀ i, functor.obj (i, C.waldhausen.zero) = D.waldhausen.zero
  weakAcross : ∀ {a b : Fin 2 × C.carrier} (f : a ⟶ b),
    C.waldhausen.weakEquivalences f.2 → D.waldhausen.weakEquivalences (functor.map f)

private theorem ExactInterval.ext_functor {C D : WaldhausenCat.{u}} {F G : ExactInterval C D}
    (e : F.functor = G.functor) : F = G := by
  cases F
  cases G
  cases e
  rfl

private def ExactInterval.endpoint {C D : WaldhausenCat.{u}} (H : ExactInterval C D) (i : Fin 2) :
    C ⟶ D :=
  ⟨atEndpoint C.carrier i ⋙ H.functor, H.exactness i, H.zero i⟩

private def ExactInterval.pre {A C D : WaldhausenCat.{u}} (f : A ⟶ C) (H : ExactInterval C D) :
    ExactInterval A D where
  functor := (𝟭 (Fin 2)).prod f.functor ⋙ H.functor
  exactness i := by
    change Exact A.waldhausen D.waldhausen (f.functor ⋙ (atEndpoint C.carrier i ⋙ H.functor))
    exact SConstructionSpec.exactComposite f.exactness (H.exactness i)
  zero i := (congrArg (fun x => H.functor.obj (i, x)) f.zero).trans (H.zero i)
  weakAcross h hw := H.weakAcross _ (f.exactness.2.2.1 _ hw)

private def ExactInterval.post {C D E : WaldhausenCat.{u}} (H : ExactInterval C D) (g : D ⟶ E) :
    ExactInterval C E where
  functor := H.functor ⋙ g.functor
  exactness i := by
    change Exact C.waldhausen E.waldhausen ((atEndpoint C.carrier i ⋙ H.functor) ⋙ g.functor)
    exact SConstructionSpec.exactComposite (H.exactness i) g.exactness
  zero i := (congrArg g.functor.obj (H.zero i)).trans g.zero
  weakAcross h hw := g.exactness.2.2.1 _ (H.weakAcross _ hw)

private def ExactInterval.flags {C D : WaldhausenCat.{u}} (H : ExactInterval C D) (n : ℕ) :
    ExactInterval ((sLevel n).obj C) ((sLevel n).obj D) := by
  let F : Fin 2 × ((sLevel n).obj C).carrier ⥤ ((sLevel n).obj D).carrier :=
    { obj := fun X => ((sLevel n).map (H.endpoint X.1)).functor.obj X.2
      map := fun {X Y} f => ⟨{
        app := fun p => H.functor.map (CategoryTheory.Prod.mkHom f.1 (f.2.hom.app p))
        naturality := fun p q k => by
          have hn := f.2.hom.naturality k
          change H.functor.map (CategoryTheory.Prod.mkHom (𝟙 X.1) (X.2.obj.map k)) ≫
            H.functor.map (CategoryTheory.Prod.mkHom f.1 (f.2.hom.app q)) =
            H.functor.map (CategoryTheory.Prod.mkHom f.1 (f.2.hom.app p)) ≫
              H.functor.map (CategoryTheory.Prod.mkHom (𝟙 Y.1) (Y.2.obj.map k))
          rw [← H.functor.map_comp, ← H.functor.map_comp]
          congr 1
          exact CategoryTheory.Prod.hom_ext (by simp) hn }⟩
      map_id := fun X => by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext p
        exact H.functor.map_id (X.1, X.2.obj.obj p)
      map_comp := fun f g => by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext p
        exact H.functor.map_comp (CategoryTheory.Prod.mkHom f.1 (f.2.hom.app p))
          (CategoryTheory.Prod.mkHom g.1 (g.2.hom.app p)) }
  refine ⟨F, fun i => ?_, fun i => ?_, fun f hf p => H.weakAcross _ (hf p)⟩
  · have h : atEndpoint ((sLevel n).obj C).carrier i ⋙ F =
        ((sLevel n).map (H.endpoint i)).functor := rfl
    rw [h]
    exact ((sLevel n).map (H.endpoint i)).exactness
  · exact ((sLevel n).map (H.endpoint i)).zero

private theorem flags_pre {A C D : WaldhausenCat.{u}} (f : A ⟶ C) (H : ExactInterval C D) (n : ℕ) :
    (H.pre f).flags n = (H.flags n).pre ((sLevel n).map f) :=
  by
    apply ExactInterval.ext_functor
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

private theorem flags_post {C D E : WaldhausenCat.{u}} (H : ExactInterval C D) (g : D ⟶ E) (n : ℕ) :
    (H.post g).flags n = (H.flags n).post ((sLevel n).map g) :=
  by
    apply ExactInterval.ext_functor
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

private theorem flags_restrict {C D : WaldhausenCat.{u}} (H : ExactInterval C D)
    {m n : SimplexCategory} (α : m ⟶ n) :
    (H.flags n.len).post ((sRestriction α).app D) =
      (H.flags m.len).pre ((sRestriction α).app C) :=
  by
    apply ExactInterval.ext_functor
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

private def ExactInterval.weakFunctor {C D : WaldhausenCat.{u}} (H : ExactInterval C D) :
    Fin 2 × weakCategory C ⥤ weakCategory D where
  obj a := ⟨H.functor.obj (a.1, a.2.obj)⟩
  map f := ⟨H.functor.map (CategoryTheory.Prod.mkHom f.1 f.2.hom), H.weakAcross _ f.2.property⟩
  map_id _ := WideSubcategory.hom_ext _ (H.functor.map_id _)
  map_comp f g := WideSubcategory.hom_ext _ (H.functor.map_comp
    (CategoryTheory.Prod.mkHom f.1 f.2.hom) (CategoryTheory.Prod.mkHom g.1 g.2.hom))

private def intervalAt (r : ℕ) {C D : WaldhausenCat.{u}} (H : ExactInterval C D)
    {m : SimplexCategory} (x : ((iteratedNerve r).obj C).obj (op m)) (θ : m ⟶ ⦋1⦌) :
    ((iteratedNerve r).obj D).obj (op m) :=
  match r with
  | 0 => (θ.toOrderHom.monotone.functor.prod' x) ⋙ H.weakFunctor
  | r + 1 => intervalAt r (H.flags m.len) x θ

private theorem intervalAt_pre (r : ℕ) {A C D : WaldhausenCat.{u}} (f : A ⟶ C)
    (H : ExactInterval C D) {m : SimplexCategory} (x : ((iteratedNerve r).obj A).obj (op m))
    (θ : m ⟶ ⦋1⦌) :
    intervalAt r (H.pre f) x θ = intervalAt r H (((iteratedNerve r).map f).app (op m) x) θ := by
  induction r generalizing A C D with
  | zero =>
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  | succ r ih =>
    change intervalAt r ((H.pre f).flags m.len) x θ = _
    rw [flags_pre]
    exact ih ((sLevel m.len).map f) (H.flags m.len) x

private theorem intervalAt_post (r : ℕ) {C D E : WaldhausenCat.{u}}
    (H : ExactInterval C D) (g : D ⟶ E) {m : SimplexCategory} (x : ((iteratedNerve r).obj C).obj (op m))
    (θ : m ⟶ ⦋1⦌) :
    intervalAt r (H.post g) x θ = ((iteratedNerve r).map g).app (op m) (intervalAt r H x θ) := by
  induction r generalizing C D E with
  | zero =>
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  | succ r ih =>
    change intervalAt r ((H.post g).flags m.len) x θ = _
    rw [flags_post]
    exact ih (H.flags m.len) ((sLevel m.len).map g) x

private theorem intervalAt_restrict (r : ℕ) {C D : WaldhausenCat.{u}} (H : ExactInterval C D)
    {m n : SimplexCategory} (α : m ⟶ n) (x : ((iteratedNerve r).obj C).obj (op n))
    (θ : n ⟶ ⦋1⦌) :
    ((iteratedNerve r).obj D).map α.op (intervalAt r H x θ) =
      intervalAt r H (((iteratedNerve r).obj C).map α.op x) (α ≫ θ) := by
  induction r generalizing C D m n with
  | zero => rfl
  | succ r ih =>
    let f := (sRestriction α).app C
    let g := (sRestriction α).app D
    let TD := (iteratedNerve r).obj ((sLevel m.len).obj D)
    change TD.map α.op (((iteratedNerve r).map g).app (op n) (intervalAt r (H.flags n.len) x θ)) = _
    rw [← intervalAt_post]
    have e : (H.flags n.len).post g = (H.flags m.len).pre f := flags_restrict H α
    rw [e, intervalAt_pre, ih]
    rfl

private def intervalNerve (r : ℕ) {C D : WaldhausenCat.{u}} (H : ExactInterval C D) :
    (iteratedNerve r).obj C ⊗ Δ[1] ⟶ (iteratedNerve r).obj D where
  app m := ↾fun x => intervalAt r H x.1 (SSet.stdSimplex.objEquiv x.2)
  naturality m n α := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (intervalAt_restrict r H α.unop x.1 (SSet.stdSimplex.objEquiv x.2)).symm

private theorem intervalAt_constant (r : ℕ) {C D : WaldhausenCat.{u}} (H : ExactInterval C D)
    {m : SimplexCategory} (x : ((iteratedNerve r).obj C).obj (op m)) (i : Fin 2) :
    intervalAt r H x (SimplexCategory.const _ _ i) =
      ((iteratedNerve r).map (H.endpoint i)).app (op m) x := by
  induction r generalizing C D with
  | zero =>
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  | succ r ih => exact ih (H.flags m.len) x

private def isoEndpoint {C D : WaldhausenCat.{u}} (f g : C ⟶ D) (i : Fin 2) : C ⟶ D :=
  if i = 0 then f else g

private def isoAt {C D : WaldhausenCat.{u}} (f g : C ⟶ D)
    (e : f.functor ≅ g.functor) (i : Fin 2) : f.functor ≅ (isoEndpoint f g i).functor :=
  if h : i = 0 then eqToIso (congrArg StrictExact.functor (ite_eq_left h).symm)
  else e ≪≫ eqToIso (congrArg StrictExact.functor (ite_eq_right h).symm)

private def intervalIsoFunctor {C D : WaldhausenCat.{u}} (f g : C ⟶ D)
    (e : f.functor ≅ g.functor) : Fin 2 × C.carrier ⥤ D.carrier where
  obj a := (isoEndpoint f g a.1).functor.obj a.2
  map {a b} p := (isoAt f g e a.1).inv.app a.2 ≫ f.functor.map p.2 ≫ (isoAt f g e b.1).hom.app b.2
  map_id _ := by simp
  map_comp _ _ := by simp

private theorem intervalIsoFunctor_at {C D : WaldhausenCat.{u}} (f g : C ⟶ D)
    (e : f.functor ≅ g.functor) (i : Fin 2) :
    atEndpoint C.carrier i ⋙ intervalIsoFunctor f g e = (isoEndpoint f g i).functor := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun a b p => ?_)
  let E := isoAt f g e i
  change E.inv.app a ≫ f.functor.map p ≫ E.hom.app b =
    eqToHom rfl ≫ (isoEndpoint f g i).functor.map p ≫ eqToHom rfl
  rw [E.hom.naturality, ← Category.assoc]
  simp

private def ExactInterval.ofIso {C D : WaldhausenCat.{u}} (f g : C ⟶ D)
    (e : f.functor ≅ g.functor) : ExactInterval C D where
  functor := intervalIsoFunctor f g e
  exactness i := by
    rw [intervalIsoFunctor_at]
    exact (isoEndpoint f g i).exactness
  zero i := (isoEndpoint f g i).zero
  weakAcross {a b} p hp := by
    let V := D.waldhausen
    exact V.weakEquivalences.comp_mem _ _
      (V.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _))
      (V.weakEquivalences.comp_mem _ _ (f.exactness.2.2.1 _ hp)
        (V.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)))

private theorem intervalIso_endpoint {C D : WaldhausenCat.{u}} (f g : C ⟶ D)
    (e : f.functor ≅ g.functor) (i : Fin 2) :
    (ExactInterval.ofIso f g e).endpoint i = isoEndpoint f g i :=
  StrictExact.ext_functor (intervalIsoFunctor_at f g e i)

open private chosenVertex_map from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum

private abbrev degenerateZero (r : ℕ) (C : WaldhausenCat.{u}) (m : SimplexCategory) :
    ((iteratedNerve r).obj C).obj (op m) :=
  ((iteratedNerve r).obj C).map (SimplexCategory.const m ⦋0⦌ 0).op (chosenVertex r C)

private theorem degenerateZero_succ (r : ℕ) (C : WaldhausenCat.{u}) (m : SimplexCategory) :
    degenerateZero (r + 1) C m = degenerateZero r ((sLevel m.len).obj C) m := by
  let α := SimplexCategory.const m ⦋0⦌ 0
  change ((iteratedNerve r).obj ((sLevel m.len).obj C)).map α.op
      (((iteratedNerve r).map ((sRestriction α).app C)).app (op ⦋0⦌)
        (chosenVertex r ((sLevel 0).obj C))) = _
  exact congrArg (fun x => ((iteratedNerve r).obj ((sLevel m.len).obj C)).map α.op x)
    (chosenVertex_map r ((sRestriction α).app C))

private theorem intervalAt_base (r : ℕ) {C D : WaldhausenCat.{u}} (H : ExactInterval C D)
    {m : SimplexCategory} (θ : m ⟶ ⦋1⦌) :
    intervalAt r H (degenerateZero r C m) θ = degenerateZero r D m := by
  induction r generalizing C D with
  | zero =>
    refine CategoryTheory.Functor.ext (fun a => congrArg WideSubcategory.mk (H.zero (θ.toOrderHom a)))
      (fun a b f => ?_)
    apply WideSubcategory.hom_ext
    exact (show IsZero (H.functor.obj (θ.toOrderHom a, C.waldhausen.zero)) from
      (H.zero (θ.toOrderHom a)).symm ▸ D.waldhausen.zeroIsZero).eq_of_src _ _
  | succ r ih =>
    rw [degenerateZero_succ r C m, degenerateZero_succ r D m]
    exact ih (H.flags m.len)

private abbrev prismIntervalIso := SSet.stdSimplex.toTopObjIsoI.{u}

private def realizedPrism (X : SSet.{u}) :
    C(unitInterval × realization.obj X, realization.obj (X ⊗ Δ[1])) := by
  let : LocallyCompactSpace (realization.obj (Δ[1] : SSet.{u})) :=
    (TopCat.homeoOfIso prismIntervalIso).locallyCompactSpace_iff.mpr inferInstance
  have h := ContinuousMap.continuous_uncurry_of_continuous (productInverseCurried X Δ[1])
  exact ⟨fun p => productInverse (p.2, prismIntervalIso.inv (ULift.up p.1)),
    h.comp (continuous_snd.prodMk
      (prismIntervalIso.inv.hom.continuous.comp (continuous_uliftUp.comp continuous_fst)))⟩

private abbrev prismMark {X : SSet.{u}} (a : X _⦋0⦌) :
    Δ[1] ⟶ X ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _)

private theorem realizedPrism_mark {X : SSet.{u}} (a : X _⦋0⦌) (t : unitInterval) :
    realizedPrism X (t, vertex a) =
      realization.map (prismMark a) (prismIntervalIso.inv (ULift.up t)) := by
  let z := prismIntervalIso.inv (ULift.up t)
  let w := realization.map (prismMark a) z
  have hx : realization.map (fst X Δ[1]) w = vertex a := by
    change realization.map (fst X Δ[1]) (realization.map (prismMark a) z) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
    exact realizationMap_const a z
  have hy : realization.map (snd X Δ[1]) w = z := by
    change realization.map (snd X Δ[1]) (realization.map (prismMark a) z) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
    exact congrArg (fun f => f z) (realization.map_id (Δ[1] : SSet.{u}))
  change productInverse (vertex a, z) = w
  exact (congrArg productInverse (Prod.ext hx hy).symm).trans (productInverse_projection X Δ[1] w)

private theorem realizedPrism_zero {X : SSet.{u}} (x : realization.obj X) :
    realizedPrism X (0, x) = realization.map SSet.ι₀ x := by
  change productInverse (x, prismIntervalIso.inv (ULift.up 0)) = _
  rw [← intervalVertex_zero]
  exact productInverse_endpoint 0 x

private theorem realizedPrism_one {X : SSet.{u}} (x : realization.obj X) :
    realizedPrism X (1, x) = realization.map SSet.ι₁ x := by
  change productInverse (x, prismIntervalIso.inv (ULift.up 1)) = _
  rw [← intervalVertex_one]
  exact productInverse_endpoint 1 x

private theorem basedHomotopy_of_prism {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : X ⊗ Δ[1] ⟶ Y) (a : X _⦋0⦌) (b : Y _⦋0⦌)
    (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g)
    (hb : prismMark a ≫ h = SSet.const b) :
    (realization.map f).hom.HomotopicRel (realization.map g).hom {vertex a} := by
  let K := (realization.map h).hom.comp (realizedPrism X)
  have k₀ (x) : K (0, x) = realization.map f x := by
    change realization.map h (realizedPrism X (0, x)) = _
    rw [realizedPrism_zero, ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, h₀]
  refine ⟨⟨⟨K, k₀, ?_⟩, ?_⟩⟩
  · intro x
    change realization.map h (realizedPrism X (1, x)) = _
    rw [realizedPrism_one, ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, h₁]
  · intro t x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change realization.map h (realizedPrism X (t, vertex a)) = realization.map f (vertex a)
    rw [realizedPrism_mark, ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, hb,
      realizationMap_const]
    have k := k₀ (vertex a)
    change realization.map h (realizedPrism X (0, vertex a)) = _ at k
    rw [realizedPrism_mark, ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, hb,
      realizationMap_const] at k
    exact k

private theorem intervalNerve_at (r : ℕ) {C D : WaldhausenCat.{u}} (H : ExactInterval C D)
    (i : Fin 2) :
    CartesianMonoidalCategory.lift (𝟙 ((iteratedNerve r).obj C))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ intervalNerve r H =
      (iteratedNerve r).map (H.endpoint i) := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro x
  change intervalAt r H x (SimplexCategory.const _ _ i) = _
  exact intervalAt_constant r H x i

private theorem intervalNerve_base (r : ℕ) {C D : WaldhausenCat.{u}} (H : ExactInterval C D) :
    prismMark (chosenVertex r C) ≫ intervalNerve r H = SSet.const (chosenVertex r D) := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro θ
  exact intervalAt_base r H (SSet.stdSimplex.objEquiv θ)

/-- Each iterated (S)-map respects a natural isomorphism of strict exact functors,
by the actual simplicial prism fixed on the chosen vertex. -/
private theorem iteratedRealization_homotopic_of_iso (r : ℕ) {C D : WaldhausenCat.{u}}
    (f g : C ⟶ D) (e : f.functor ≅ g.functor) :
    ((iteratedRealization r).map f).hom.HomotopicRel ((iteratedRealization r).map g).hom
      {iteratedBasepoint r C} := by
  let H := ExactInterval.ofIso f g e
  apply basedHomotopy_of_prism (intervalNerve r H) (chosenVertex r C) (chosenVertex r D)
  · exact (intervalNerve_at r H 0).trans (congrArg (iteratedNerve r).map
      ((intervalIso_endpoint f g e 0).trans (ite_eq_left rfl)))
  · exact (intervalNerve_at r H 1).trans (congrArg (iteratedNerve r).map
      ((intervalIso_endpoint f g e 1).trans (ite_eq_right (by decide))))
  · exact intervalNerve_base r H

private def normalizationNatIso {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) :
    𝟭 C ≅ SConstructionSpec.normalizeZeros W :=
  NatIso.ofComponents (SConstructionSpec.normalizationIso W) (fun f => by
    change f ≫ _ = _ ≫
      ((SConstructionSpec.normalizationIso W _).inv ≫ f ≫ _)
    simp)

private theorem spectrumMap_comp {A C D : WaldhausenCat.{u}} (f : A ⟶ C) (g : C ⟶ D) (r : ℕ) :
    (spectrumMap (f ≫ g) r).map = (spectrumMap g r).map.comp (spectrumMap f r).map := by
  cases r with
  | zero =>
    apply ContinuousMap.ext
    intro p
    exact KMapStrict_comp f.exactness g.exactness f.zero g.zero p
  | succ r =>
    exact congrArg TopCat.Hom.hom ((iteratedRealization (r + 1)).map_comp f g)

theorem normalizedSpectrumFunctoriality :
    NormalizedSpectrumFunctoriality.{u} := by
  refine ⟨?_, ?_, by intros; rfl⟩
  · intro C r
    cases r with
    | zero => exact KMap_id C.waldhausen (exactIdentity _)
    | succ r =>
      let f : C ⟶ C := normalizedExact (𝟭 C.carrier) (exactIdentity _)
      have e : f.functor ≅ (𝟙 C : C ⟶ C).functor := (normalizationNatIso C.waldhausen).symm
      have h := iteratedRealization_homotopic_of_iso (r + 1) f (𝟙 C) e
      change ((iteratedRealization (r + 1)).map f).hom.HomotopicRel (ContinuousMap.id _)
        {iteratedBasepoint (r + 1) C}
      simpa only [CategoryTheory.Functor.map_id, TopCat.hom_id] using h
  · intro C D E F G hF hG r
    have e : normalizedExact (F ⋙ G) (SConstructionSpec.exactComposite hF hG) =
        normalizedExact F hF ≫ normalizedExact G hG := by
      apply StrictExact.ext_functor
      exact (congrArg (fun H => F ⋙ H) (normalize_comp hG)).symm
    rw [e, spectrumMap_comp]
    exact ContinuousMap.HomotopicRel.refl _

end ExactHomotopies


section IteratedSplit

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

theorem iteratedSplitComparison :
    IteratedSplitComparison.{u} := by
  intro C n r
  let W := C.waldhausen
  let U := ((sLevel n).obj C).waldhausen
  let V := (family C n).waldhausen
  let hU : RelativeCofibrationSpec.IsRelativeStructure W n U := ⟨rfl, rfl, rfl⟩
  let hV : RelativeCofibrationSpec.pointwiseFamily W n V :=
    ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  let q := successiveQuotientsStrict quotientFunctorExact C n
  let hs : Exact V U (splitFlag W n) := splitFlag_isExact V U hV hU
  let s : family C n ⟶ (sLevel n).obj C := normalizedExact (splitFlag W n) hs
  refine ⟨q.exactness, hs, ?_⟩
  let T := iteratedRealization (r + 1)
  let Q := (T.map q).hom
  let S := (T.map s).hom
  let x := chosenVertex (r + 1) ((sLevel n).obj C)
  let y := chosenVertex (r + 1) (family C n)
  change IsWeakEquivalence Q ∧ (S.comp Q).HomotopicRel (ContinuousMap.id _) {vertex x} ∧
    (Q.comp S).HomotopicRel (ContinuousMap.id _) {vertex y}
  have hw : IsWeakEquivalence Q :=
    iteratedMap_weak_of_one quotientFunctorExact realizedFlagAdditivity r q
      (successiveQuotients_weak_one quotientFunctorExact realizedFlagAdditivity C n)
  have e : (s ≫ q).functor ≅ (𝟙 (family C n) : family C n ⟶ family C n).functor :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (splitFlag W n)
      (normalizationNatIso U).symm) q.functor ≪≫
    (splitFlagQuotientsIso W (splitFlag_data W n)).symm
  have hqs : (Q.comp S).HomotopicRel (ContinuousMap.id _) {vertex y} := by
    have h := iteratedRealization_homotopic_of_iso (r + 1) (s ≫ q) (𝟙 (family C n)) e
    change (T.map (s ≫ q)).hom.HomotopicRel (T.map (𝟙 (family C n))).hom {vertex y} at h
    rw [T.map_comp, T.map_id] at h
    exact h
  refine ⟨hw, ?_, hqs⟩
  exact Topology.realizedBasedRightInverse ((iteratedNerve (r + 1)).map q) x y
    ((iteratedNerve_vertex_unique r (family C n)).elim _ _) hw (iteratedBasedMap (r + 1) s) hqs

end IteratedSplit


section ExactEquivalences

open private weakEquivalence_of_homotopyInverse from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private def sLevel_mapIso (n : ℕ) {C D : WaldhausenCat.{u}} {f g : C ⟶ D}
    (e : f.functor ≅ g.functor) : ((sLevel n).map f).functor ≅ ((sLevel n).map g).functor := by
  refine NatIso.ofComponents (fun A => ObjectProperty.isoMk _
    (Functor.isoWhiskerLeft A.obj e)) ?_
  intro A B h
  apply ObjectProperty.hom_ext
  ext p
  exact e.hom.naturality (h.hom.app p)

private def sLevel_compositeIso (n : ℕ) {C D : WaldhausenCat.{u}} (f : C ⟶ D) (g : D ⟶ C)
    (e : f.functor ⋙ g.functor ≅ 𝟭 C.carrier) :
    ((sLevel n).map f ≫ (sLevel n).map g).functor ≅ 𝟭 ((sLevel n).obj C).carrier := by
  change _ ≅ (𝟙 _ : (sLevel n).obj C ⟶ (sLevel n).obj C).functor
  rw [← (sLevel n).map_comp, ← (sLevel n).map_id]
  exact sLevel_mapIso n (g := 𝟙 C) e

private theorem iteratedRealization_equivalence (r : ℕ) {C D : WaldhausenCat.{u}}
    (f : C ⟶ D) (g : D ⟶ C)
    (e : f.functor ⋙ g.functor ≅ 𝟭 C.carrier) (e' : g.functor ⋙ f.functor ≅ 𝟭 D.carrier) :
    FlagAdditivitySpec.IsBasedComparison (iteratedBasedMap r f) (iteratedBasedMap r g) := by
  let T := iteratedRealization r
  have h := iteratedRealization_homotopic_of_iso r (f ≫ g) (𝟙 C) e
  have h' := iteratedRealization_homotopic_of_iso r (g ≫ f) (𝟙 D) e'
  change (T.map (f ≫ g)).hom.HomotopicRel (T.map (𝟙 C)).hom _ at h
  change (T.map (g ≫ f)).hom.HomotopicRel (T.map (𝟙 D)).hom _ at h'
  rw [T.map_comp, T.map_id] at h h'
  exact ⟨weakEquivalence_of_homotopyInverse _
    ⟨(T.map g).hom, h.homotopic, h'.homotopic⟩, h, h'⟩

end ExactEquivalences

section StrictBar

open StrictSplitBarSpec (Diagram)
open private iteratedNerve_trivial iteratedNerve_const_exists
  from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum
open private weakEquivalence_of_comp weakEquivalence_comp homeomorph_weakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

private def strictBarDiagram (D : WaldhausenCat.{u})
    {b : ∀ {m n : SimplexCategory}, (m ⟶ n) → (Fin n.len → D.carrier) ⥤
      (Fin m.len → D.carrier)}
    {s : ∀ n : SimplexCategory, (Fin n.len → D.carrier) ⥤ S D.waldhausen n.len}
    (h : Diagram D.waldhausen b s) : SimplexCategoryᵒᵖ ⥤ WaldhausenCat.{u} where
  obj n := family D n.unop.len
  map α :=
    let e := h.blockExact α.unop _ _ ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
      ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    ⟨b α.unop, e.1, e.2⟩
  map_id n := StrictExact.ext_functor (h.blockId n.unop)
  map_comp α β := StrictExact.ext_functor (h.blockComp β.unop α.unop)

private def strictBarComparison (D : WaldhausenCat.{u})
    {b : ∀ {m n : SimplexCategory}, (m ⟶ n) → (Fin n.len → D.carrier) ⥤
      (Fin m.len → D.carrier)}
    {s : ∀ n : SimplexCategory, (Fin n.len → D.carrier) ⥤ S D.waldhausen n.len}
    (h : Diagram D.waldhausen b s) :
    strictBarDiagram D h ⟶ simplicialWaldhausen ⋙ (evaluation _ _).obj D where
  app n :=
    let e := h.splitExact n.unop _ _ ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
      ⟨rfl, rfl, rfl⟩
    ⟨s n.unop, e.1, e.2⟩
  naturality _ _ α := StrictExact.ext_functor (h.restrict_eq α.unop)

private theorem strictBarComparison_row_weak (D : WaldhausenCat.{u})
    {b : ∀ {m n : SimplexCategory}, (m ⟶ n) → (Fin n.len → D.carrier) ⥤
      (Fin m.len → D.carrier)}
    {s : ∀ n : SimplexCategory, (Fin n.len → D.carrier) ⥤ S D.waldhausen n.len}
    (h : Diagram D.waldhausen b s) (r : ℕ) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((iteratedRealization (r + 1)).map ((strictBarComparison D h).app n)).hom := by
  let T := iteratedRealization (r + 1)
  let f : family D n.unop.len ⟶ (sLevel n.unop.len).obj D := (strictBarComparison D h).app n
  let q := successiveQuotientsStrict quotientFunctorExact D n.unop.len
  have e : f ≫ q = 𝟙 _ := StrictExact.ext_functor (h.splitSection n.unop)
  have hc : (T.map q).hom.comp (T.map f).hom = ContinuousMap.id _ := by
    change (T.map f ≫ T.map q).hom = _
    rw [← T.map_comp, e, T.map_id]
    rfl
  have hq : IsWeakEquivalence (T.map q).hom :=
    iteratedMap_weak_of_one quotientFunctorExact realizedFlagAdditivity r q
      (successiveQuotients_weak_one quotientFunctorExact realizedFlagAdditivity D _)
  have hcomp : IsWeakEquivalence ((T.map q).hom.comp (T.map f).hom) := by
    rw [hc]
    exact homeomorph_weakEquivalence (Homeomorph.refl _)
  exact weakEquivalence_of_comp (T.map f).hom (T.map q).hom hq hcomp

private theorem strictBar_zero (D : WaldhausenCat.{u})
    {b : ∀ {m n : SimplexCategory}, (m ⟶ n) → (Fin n.len → D.carrier) ⥤
      (Fin m.len → D.carrier)}
    {s : ∀ n : SimplexCategory, (Fin n.len → D.carrier) ⥤ S D.waldhausen n.len}
    (h : Diagram D.waldhausen b s) (r : ℕ) (m : SimplexCategoryᵒᵖ) :
    Nonempty (Unique (((strictBarDiagram D h ⋙ iteratedNerve r).obj (op ⦋0⦌)).obj m)) := by
  let Z := family D 0
  have hz (x : Z.carrier) : x = Z.waldhausen.zero := funext fun i => i.elim0
  let hu := iteratedNerve_trivial r Z hz m
  exact ⟨⟨⟨(iteratedNerve_const_exists r Z m).some⟩, fun x => hu.elim x _⟩⟩

private theorem realizedBarMap_weak_of_diagonal
    {X Y : ReducedBarSpec.ReducedSimplicialBar.{u}}
    (f : X.rows ⟶ Y.rows)
    (hf : IsWeakEquivalence (bisimplicialRealization.map (Functor.uncurry.map f)).hom) :
    IsWeakEquivalence (ReducedBarSpec.realizeMap
      (ReducedBarSpec.realizedRowsMap (X := X) (Y := Y) f)).hom := by
  obtain ⟨e, _⟩ := Topology.diagonalIteratedComparison.{u}
  let i := barIteratedIso X ≪≫ (e.app (Functor.uncurry.obj X.rows)).symm
  let j := barIteratedIso Y ≪≫ (e.app (Functor.uncurry.obj Y.rows)).symm
  let g := bisimplicialRealization.map (Functor.uncurry.map f)
  let k := ReducedBarSpec.realizeMap (ReducedBarSpec.realizedRowsMap (X := X) (Y := Y) f)
  have h : k ≫ j.hom = i.hom ≫ g := by
    change _ ≫ (barIteratedIso Y).hom ≫ e.inv.app _ =
      ((barIteratedIso X).hom ≫ e.inv.app _) ≫ bisimplicialRealization.map (Functor.uncurry.map f)
    rw [← Category.assoc, barIteratedIso_natural, Category.assoc, Category.assoc]
    exact congrArg (fun a => (barIteratedIso X).hom ≫ a) (e.inv.naturality (Functor.uncurry.map f))
  have hj : IsWeakEquivalence j.hom.hom := homeomorph_weakEquivalence (TopCat.homeoOfIso j)
  have hi : IsWeakEquivalence i.hom.hom := homeomorph_weakEquivalence (TopCat.homeoOfIso i)
  have hcomp : IsWeakEquivalence (k ≫ j.hom).hom := by
    rw [h]
    exact weakEquivalence_comp i.hom.hom g.hom hi hf
  exact weakEquivalence_of_comp k.hom j.hom.hom hj hcomp

theorem strictSplitBarComparison : StrictSplitBarComparison.{u} := by
  intro C
  obtain ⟨cat, V, l, p, _, _, hl, hp, hlp, hpl, b, s, h, _, _⟩ :=
    strictSplitFlagDiagram C.waldhausen
  let D : WaldhausenCat.{u} := ⟨List C.carrier, cat, V⟩
  let a : C ⟶ D := ⟨l, hl.1, hl.2⟩
  let c : D ⟶ C := ⟨p, hp.1, hp.2⟩
  let B := strictBarDiagram D h
  let t := strictBarComparison D h
  refine ⟨D, a, c, hlp, hpl, B, fun n => Iso.refl (family D n.len), t, ?_, ?_, ?_⟩
  · intro n
    exact h.splitIso n _ (splitFlag_data V n.len)
  · intro m n α
    exact h.blockIso α _ (splitFlag_data V n.len)
  · intro r
    let h₀ := strictBar_zero D h (r + 1)
    let X : ReducedBarSpec.ReducedSimplicialBar.{u} :=
      ⟨B ⋙ iteratedNerve (r + 1), fun m => (h₀ m).some⟩
    let Y := iteratedBar (r + 1) C
    let w : X.rows ⟶ Y.rows := splitBarRowsMap t c (r + 1)
    refine ⟨h₀, ?_⟩
    change (∀ n, IsWeakEquivalence (realization.map (w.app n)).hom) ∧
      IsWeakEquivalence (bisimplicialRealization.map (Functor.uncurry.map w)).hom ∧
      IsWeakEquivalence (ReducedBarSpec.realizeMap
        (ReducedBarSpec.realizedRowsMap (X := X) (Y := Y) w)).hom
    have hw (n : SimplexCategoryᵒᵖ) :
        IsWeakEquivalence (realization.map (w.app n)).hom := by
      have he :
          IsWeakEquivalence ((iteratedRealization (r + 1)).map ((sLevel n.unop.len).map c)).hom :=
        (iteratedRealization_equivalence (r + 1) ((sLevel n.unop.len).map c)
          ((sLevel n.unop.len).map a) (sLevel_compositeIso _ c a hpl.some)
          (sLevel_compositeIso _ a c hlp.some)).1
      change IsWeakEquivalence (realization.map ((iteratedNerve (r + 1)).map (t.app n) ≫
        (iteratedNerve (r + 1)).map ((sLevel n.unop.len).map c))).hom
      rw [realization.map_comp]
      exact weakEquivalence_comp _ _ (strictBarComparison_row_weak D h r n) he
    have hd : IsWeakEquivalence (bisimplicialRealization.map (Functor.uncurry.map w)).hom :=
      bisimplicialMap_weak_of_rows w hw
    exact ⟨hw, hd, realizedBarMap_weak_of_diagonal (X := X) (Y := Y) w hd⟩

end StrictBar

section StableMaps

open LocalizedFlagAdditivitySpec (StrictExactAssignment strictQuotientsMap)
open StrictSplitBarSpec (isoSource isoTarget identityArrow)
open private loopComparison from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.FlagAdditivity

/-- Strict exact functors act by structure-compatible maps of the iterated spectra. -/
def waldhausenSpectrumFunctor (A : WaldhausenSpectrumStructure.{u}) :
    WaldhausenCat.{u} ⥤ OmegaSpectrum.{u} where
  obj := waldhausenSpectrum A
  map := waldhausenSpectrumMap A
  map_id C := by
    apply OmegaSpectrum.Hom.ext_level
    intro r
    change (spectrumMap (𝟙 C) r).map = ContinuousMap.id _
    cases r with
    | zero => exact ContinuousMap.ext (KMapStrict_id C.waldhausen (exactIdentity _))
    | succ r => exact congrArg TopCat.Hom.hom ((iteratedRealization (r + 1)).map_id C)
  map_comp f g := OmegaSpectrum.Hom.ext_level (spectrumMap_comp f g)

/-- The strict spectrum functor followed by localization at levelwise weak equivalences. -/
def waldhausenSpectrumLocalization (A : WaldhausenSpectrumStructure.{u}) :
    WaldhausenCat.{u} ⥤ spectrumWeakEquivalences.{u}.Localization :=
  waldhausenSpectrumFunctor A ⋙ spectrumWeakEquivalences.Q

private theorem spectrumMap_weak_of_equivalence (A : WaldhausenSpectrumStructure.{u})
    {C D : WaldhausenCat.{u}} (f : C ⟶ D) (g : D ⟶ C)
    (e : f.functor ⋙ g.functor ≅ 𝟭 C.carrier) (e' : g.functor ⋙ f.functor ≅ 𝟭 D.carrier) :
    spectrumWeakEquivalences (waldhausenSpectrumMap A f) := by
  intro r
  cases r with
  | zero => exact (loopComparison (iteratedRealization_equivalence 1 f g e e')).1
  | succ r => exact (iteratedRealization_equivalence (r + 1) f g e e').1

private theorem localizedSpectrumMap_of_iso (A : WaldhausenSpectrumStructure.{u})
    {C D : WaldhausenCat.{u}} (f g : C ⟶ D) (e : f.functor ≅ g.functor) :
    (waldhausenSpectrumLocalization A).map f = (waldhausenSpectrumLocalization A).map g := by
  obtain ⟨U, H, hH, h₀, h₁, hj, hf, hg, ej₀, ej₁, ⟨ej⟩⟩ :=
    factorStrictExactNaturalIso C.waldhausen D.waldhausen f.functor g.functor
      ⟨f.exactness, f.zero⟩ ⟨g.exactness, g.zero⟩ e
  let E := WaldhausenCat.of U
  let h : C ⟶ E := ⟨H, hH.1, hH.2⟩
  let p₀ : E ⟶ D := ⟨isoSource, h₀.1, h₀.2⟩
  let p₁ : E ⟶ D := ⟨isoTarget, h₁.1, h₁.2⟩
  let j : D ⟶ E := ⟨identityArrow, hj.1, hj.2⟩
  let F := waldhausenSpectrumLocalization A
  have : IsIso (F.map j) := spectrumWeakEquivalences.Q_inverts _
    (spectrumMap_weak_of_equivalence A j p₀ (eqToIso ej₀) ej)
  have ep : F.map p₀ = F.map p₁ := by
    apply (cancel_epi (F.map j)).mp
    rw [← F.map_comp, ← F.map_comp, StrictExact.ext_functor (f := j ≫ p₀) (g := 𝟙 D) ej₀,
      StrictExact.ext_functor (f := j ≫ p₁) (g := 𝟙 D) ej₁]
  change F.map f = F.map g
  rw [← StrictExact.ext_functor (f := h ≫ p₀) (g := f) hf,
    ← StrictExact.ext_functor (f := h ≫ p₁) (g := g) hg, F.map_comp, F.map_comp, ep]

private def spectrumAssignment (A : WaldhausenSpectrumStructure.{u}) :
    StrictExactAssignment.{u, _, _} spectrumWeakEquivalences.{u}.Localization where
  obj W := (waldhausenSpectrumLocalization A).obj (WaldhausenCat.of W)
  map := by
    intro C D _ _ W V F h z
    exact (waldhausenSpectrumLocalization A).map
      (⟨F, h, z⟩ : WaldhausenCat.of W ⟶ WaldhausenCat.of V)
  map_id W _ := (waldhausenSpectrumLocalization A).map_id (WaldhausenCat.of W)
  map_comp := by
    intro C D E _ _ _ W V U F G hF hG zF zG
    exact (waldhausenSpectrumLocalization A).map_comp
      (⟨F, hF, zF⟩ : WaldhausenCat.of W ⟶ WaldhausenCat.of V)
      (⟨G, hG, zG⟩ : WaldhausenCat.of V ⟶ WaldhausenCat.of U)

private theorem spectrumAssignment_respectsIso (A : WaldhausenSpectrumStructure.{u}) :
    LocalizedFlagAdditivitySpec.RespectsNaturalIso (spectrumAssignment A) := by
  intro C D _ _ W V F G hF hG zF zG e
  exact localizedSpectrumMap_of_iso A
    (⟨F, hF, zF⟩ : WaldhausenCat.of W ⟶ WaldhausenCat.of V)
    (⟨G, hG, zG⟩ : WaldhausenCat.of W ⟶ WaldhausenCat.of V) e

private theorem spectrumQuotients_weak (A : WaldhausenSpectrumStructure.{u})
    (C : WaldhausenCat.{u}) (n : ℕ) :
    spectrumWeakEquivalences
      (waldhausenSpectrumMap A (successiveQuotientsStrict quotientFunctorExact C n)) := by
  let q := successiveQuotientsStrict quotientFunctorExact C n
  intro r
  cases r with
  | zero =>
    let W := C.waldhausen
    let M := localizedFlagModel W n
    exact (loopedFlagAdditivity W n M.relative M.family M.isRelative M.isPointwise
      M.quotientsExact M.split M.splitExact M.splitData).1
  | succ r =>
    exact iteratedMap_weak_of_one quotientFunctorExact realizedFlagAdditivity r q
      (successiveQuotients_weak_one quotientFunctorExact realizedFlagAdditivity C n)

theorem stableSpectrumFunctoriality : StableSpectrumFunctoriality.{u} := by
  let A := waldhausenSpectrumStructure
  let L := spectrumAssignment A
  have hQ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ) :
      IsIso (strictQuotientsMap L (localizedFlagModel W n)) :=
    spectrumWeakEquivalences.Q_inverts _ (spectrumQuotients_weak A (WaldhausenCat.of W) n)
  obtain ⟨hId, hComp, hIso, hSplit, hAdd⟩ :=
    localizedFlagAdditivityForSplitFlag L (spectrumAssignment_respectsIso A) hQ
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    exact hId C.waldhausen (exactIdentity _)
  · intro C D E F G hF hG
    exact hComp hF hG
  · intro C D F G hF hG e
    exact hIso hF hG e
  · intro C n
    let M := localizedFlagModel C.waldhausen n
    exact ⟨M.quotientsExact, M.splitExact, hSplit C.waldhausen n⟩
  · intro C D F₁ F₂ F₃ i p h
    exact hAdd i p h

end StableMaps

theorem connectiveSpectrumConstruction : ConnectiveSpectrumConstruction.{u} :=
  ⟨connectiveSpectrumModels, iteratedIntervalOperators, coherentSplitFlags, iteratedSplitComparison,
    iteratedBarDelooping, connectiveSpectrum, normalizedSpectrumFunctoriality, strictSplitBarComparison,
    stableSpectrumFunctoriality⟩

end KTheoryFoundations.Waldhausen
