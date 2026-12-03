import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBarRealizationComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.LoopSpaceCW
import Batteries.Tactic.OpenPrivate

/-! Diagonal realizations, compact-open loop spaces, and comparison of the
canonical completion maps of monoidal classifying spaces. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Convexity MonoidalCategory Opposite P202Specs.Topology
open scoped Simplicial Topology unitInterval

universe u v

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.Topology.ReducedBarRealizationComparison

open TopologyModelSpec ReducedBarSpec
open ReducedBarRealizationComparisonSpec (classifyingModel classifyingModelMap)

open private compactlyGenerated_prod_of_compact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
open private realizationIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison

/-- On compactly generated spaces kification leaves the topology unchanged. -/
private def forgetKificationIso (A : TopCat.{u}) [CompactlyGeneratedSpace A] :
    kification A ≅ A :=
  TopCat.isoOfHomeo
    { toEquiv := Equiv.refl A
      continuous_toFun := continuous_from_kification (A := A) (B := A) continuous_id
      continuous_invFun := (Topology.kificationContinuity A A id).mpr continuous_id }

private def rowUncurrying (X : ReducedSimplicialBar.{u}) :
    X.rows ≅ TopologyBisimplicialSpec.rows.obj (barBisimplicialSet X) :=
  Functor.currying.unitIso.app X.rows

private def ordinaryRowIso (X : ReducedSimplicialBar.{u}) :
    X.rows ⋙ realization ≅ TopologyBisimplicialSpec.realizedRows.obj (barBisimplicialSet X) :=
  Functor.isoWhiskerRight (rowUncurrying X) realization

private abbrev ordinaryDiagram (X : ReducedSimplicialBar.{u}) :=
  Functor.curry.obj (((TopologyBisimplicialSpec.realizedRows.obj (barBisimplicialSet X)).prod simplex) ⋙
    TopologyBisimplicialSpec.topologicalProduct)

private def barChartIso (X : ReducedSimplicialBar.{u}) (m n : SimplexCategory) :
    ((realizationDiagram (realizedRows X).space).obj (op m)).obj n ≅
      ((ordinaryDiagram X).obj (op m)).obj n := by
  let A := (realizedRows X).space.obj (op m)
  let T := simplex.obj n
  let : CompactlyGeneratedSpace A :=
    kification_cg (realization.obj (X.rows.obj (op m)))
  let e : T ≃ₜ StdSimplex ℝ (Fin (n.len + 1)) := Homeomorph.ulift
  let : CompactSpace T := e.symm.compactSpace
  let : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : T2Space T := e.isEmbedding.t2Space
  let : CompactlyGeneratedSpace (A × T) := compactlyGenerated_prod_of_compact
  let B := (TopologyBisimplicialSpec.realizedRows.obj (barBisimplicialSet X)).obj (op m)
  let a : A ≅ B := realizationIso (X.rows.obj (op m)) ≪≫ (ordinaryRowIso X).app (op m)
  change kification (TopCat.of (A × T)) ≅ TopCat.of (B × T)
  exact forgetKificationIso (TopCat.of (A × T)) ≪≫
    TopCat.isoOfHomeo ((TopCat.homeoOfIso a).prodCongr (Homeomorph.refl T))

private def barDiagramIso (X : ReducedSimplicialBar.{u}) :
    realizationDiagram (realizedRows X).space ≅ ordinaryDiagram X :=
  NatIso.ofComponents
    (fun m ↦ NatIso.ofComponents (barChartIso X m.unop) (by
      intro i j f
      ext p : 1
      change ((ordinaryRowIso X).hom.app m p.1, simplex.map f p.2) =
        ((TopologyBisimplicialSpec.realizedRows.obj (barBisimplicialSet X)).map (𝟙 m)
          ((ordinaryRowIso X).hom.app m p.1), simplex.map f p.2)
      have h := (TopologyBisimplicialSpec.realizedRows.obj (barBisimplicialSet X)).map_id m
      exact Prod.ext (ConcreteCategory.congr_hom h ((ordinaryRowIso X).hom.app m p.1)).symm rfl))
    (by
      intro m n f
      ext j p : 2
      change ((ordinaryRowIso X).hom.app n ((X.rows ⋙ realization).map f p.1), p.2) =
        ((TopologyBisimplicialSpec.realizedRows.obj (barBisimplicialSet X)).map f
          ((ordinaryRowIso X).hom.app m p.1), simplex.map (𝟙 j) p.2)
      exact Prod.ext (ConcreteCategory.congr_hom ((ordinaryRowIso X).hom.naturality f) p.1)
        (ConcreteCategory.congr_hom (simplex.map_id j) p.2).symm)

private abbrev ordinaryBar (X : ReducedSimplicialBar.{u}) :=
  coend (ordinaryDiagram X)

private def barOrdinaryIso (X : ReducedSimplicialBar.{u}) :
    realize (realizedRows X).space ≅ ordinaryBar X :=
  (coendFunctor SimplexCategory TopCat.{u}).mapIso (barDiagramIso X)

private theorem barOrdinaryIso_chart (X : ReducedSimplicialBar.{u}) (n : SimplexCategory)
    (a : (realizedRows X).space.obj (op n)) (t : simplex.obj n) :
    (barOrdinaryIso X).hom (characteristic (realizedRows X).space n (a, t)) =
      coend.ι (ordinaryDiagram X) n
        ((ordinaryRowIso X).hom.app (op n) a, t) := by
  have h := ConcreteCategory.congr_hom (coend.ι_map (barDiagramIso X).hom n) (a, t)
  exact h

abbrev barDiagonal (X : ReducedSimplicialBar.{u}) :=
  bisimplicialDiagonal.obj (barBisimplicialSet X)

def diagonalVertex (X : ReducedSimplicialBar.{u}) : (barDiagonal X) _⦋0⦌ :=
  (X.zeroUnique (op ⦋0⦌)).default

/-- A diagonal comparison with an explicit formula on diagonal simplex charts.
In particular its unique degree-zero vertex is the common bar basepoint. -/
theorem diagonalBarComparison (X : ReducedSimplicialBar.{u}) :
    ∃ e : realization.obj (barDiagonal X) ≅ realize (realizedRows X).space,
      ReducedBarRealizationComparisonSpec.DiagonalBarCharts X e ∧
      e.hom (vertex (diagonalVertex X)) = basepoint (realizedRows X) := by
  obtain ⟨D, hD⟩ := Topology.diagonalIteratedComparison.{u}
  let e := D.app (barBisimplicialSet X) ≪≫ (barOrdinaryIso X).symm
  have chart (n : SimplexCategory) (a : (barDiagonal X).obj (op n)) (t : simplex.obj n) :
      e.hom (simplexMap a t) =
        characteristic (realizedRows X).space n
          (simplexMap (X := X.rows.obj (op n)) a t, t) := by
    apply (TopCat.homeoOfIso (barOrdinaryIso X)).injective
    change (barOrdinaryIso X).hom (e.hom (simplexMap a t)) =
      (barOrdinaryIso X).hom (characteristic (realizedRows X).space n
        (simplexMap (X := X.rows.obj (op n)) a t, t))
    rw [barOrdinaryIso_chart]
    refine (TopCat.homeoOfIso (barOrdinaryIso X)).apply_symm_apply _ |>.trans
      ((hD (barBisimplicialSet X) n a t).trans ?_)
    apply congrArg (fun p ↦ TopologyBisimplicialSpec.iteratedChart (barBisimplicialSet X) n (p, t))
    have h := ConcreteCategory.congr_hom
      (Topology.simplexMapNaturality ((rowUncurrying X).hom.app (op n)) a) t
    exact h.symm
  refine ⟨e, chart, ?_⟩
  change e.hom (simplexMap (diagonalVertex X) default) = _
  have h₀ : (default : simplex.obj ⦋0⦌) = ULift.up (StdSimplex.single 0) :=
    Subsingleton.elim _ _
  rw [h₀, chart ⦋0⦌ (diagonalVertex X)]
  exact congrArg (fun a ↦ characteristic (realizedRows X).space ⦋0⦌
    (a, ULift.up (StdSimplex.single 0))) ((realizedRows X).eq_zero _)

/-- A pointed homeomorphism induces a homeomorphism of the actual
endpoint-fixed compact-open loop spaces. -/
private def loopHomeomorph {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} (e : A ≃ₜ B) (h : e a = b) : Loops a ≃ₜ Loops b := by
  let f : BasedMap a b := ⟨(e : C(A, B)), h⟩
  let g : BasedMap b a := ⟨(e.symm : C(B, A)), by exact (congrArg e.symm h).symm.trans (e.symm_apply_apply a)⟩
  exact
    { toFun := (loopMap f).map
      invFun := (loopMap g).map
      left_inv := fun p ↦ by ext t; exact e.symm_apply_apply (p t)
      right_inv := fun p ↦ by ext t; exact e.apply_symm_apply (p t)
      continuous_toFun := (loopMap f).map.continuous
      continuous_invFun := (loopMap g).map.continuous }

/-- Whitehead applies to a map into the common group-completion loop
space by transporting along the pointed diagonal comparison. -/
theorem barLoopWhitehead (X : ReducedSimplicialBar.{u})
    {W : Type v} [TopologicalSpace W] [P202.Cellular.CWStructure W]
    (f : C(W, groupCompletion (realizedRows X))) (hf : IsWeakEquivalence f) :
    HasHomotopyInverse f := by
  obtain ⟨e, _, he⟩ := diagonalBarComparison X
  let l := loopHomeomorph (TopCat.homeoOfIso e) he
  let back : C(groupCompletion (realizedRows X), Loops (vertex (diagonalVertex X))) := l.symm
  let forward : C(Loops (vertex (diagonalVertex X)), groupCompletion (realizedRows X)) := l
  let g := back.comp f
  have hg : IsWeakEquivalence g := (Topology.whiteheadCompatibility g).mpr
    (P202.Topology.weakHomotopyEquivalence_comp _ _
      ((Topology.whiteheadCompatibility f).mp hf)
      (P202.Topology.homeomorph_weakHomotopyEquivalence l.symm))
  have hb := Topology.loopSpaceWhitehead (barDiagonal X) (diagonalVertex X) g hg
  have hc := P202.Topology.homotopyInverse_comp g forward hb
    (P202.Topology.homeomorph_hasHomotopyInverse l)
  have hfg : forward.comp g = f := by
    ext w : 1
    exact l.apply_symm_apply (f w)
  rwa [hfg] at hc

/-- The canonical map from the classifying space of a group-like monoidal
category to the loop space of its common bar has a homotopy inverse. -/
theorem monoidalClassifyingUnit_hasHomotopyInverse (C : Type u) [SmallCategory C]
    [MonoidalCategory C] (h : BarDeloopingSpec.IsGrouplike (monoidalCategoryBar C)) :
    HasHomotopyInverse (monoidalClassifyingUnit C) := by
  let A := realizationIso (nerve C)
  let d := monoidalClassifyingUnit C
  let f := d.comp A.inv.hom
  let := Topology.realizationCWStructure (nerve C)
  have hw₁ := Topology.monoidalFirstRowComparison_weakEquivalence C
  have hw₂ := Topology.barDelooping (monoidalCategoryBar C)
    (Topology.monoidalCategoryBar_isSegal C) h
  have hd : IsWeakHomotopyEquivalence d :=
    P202.Topology.weakHomotopyEquivalence_comp _ _
      ((Topology.whiteheadCompatibility _).mp hw₁) ((Topology.whiteheadCompatibility _).mp hw₂)
  have hf : IsWeakEquivalence f := (Topology.whiteheadCompatibility f).mpr
    (P202.Topology.weakHomotopyEquivalence_comp _ _
      (P202.Topology.homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso A).symm) hd)
  have hcomp := P202.Topology.homotopyInverse_comp A.hom.hom f
    (P202.Topology.homeomorph_hasHomotopyInverse (TopCat.homeoOfIso A))
    (barLoopWhitehead (monoidalCategoryBar C) f hf)
  have heq : f.comp A.hom.hom = d := by
    ext x : 1
    exact congrArg d ((TopCat.homeoOfIso A).symm_apply_apply x)
  rwa [heq] at hcomp

open private weakEquivalence_of_hasHomotopyInverse from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.LoopSpaceCW

/-- The comparison commutes with the maps induced by a natural transformation of rows. -/
theorem diagonalBarComparison_natural :
    ReducedBarRealizationComparisonSpec.diagonalBarComparison_natural.{u} := by
  intro X Y f e j he hj
  ext x : 1
  obtain ⟨n, a, t, rfl⟩ := Topology.exists_simplexMap_eq (barDiagonal X) x
  let d := bisimplicialDiagonal.map (barBisimplicialMap f)
  change j.hom (realization.map d (simplexMap a t)) =
    realizeMap (realizedRowsMap f) (e.hom (simplexMap a t))
  have hd := ConcreteCategory.congr_hom (Topology.simplexMapNaturality d a) t
  change realization.map d (simplexMap a t) =
    simplexMap (X := barDiagonal Y) ((f.app (op n)).app (op n) a) t at hd
  have hr := ConcreteCategory.congr_hom (Topology.simplexMapNaturality (f.app (op n)) a) t
  let a' := (f.app (op n)).app (op n) a
  let p := simplexMap (X := X.rows.obj (op n)) a t
  calc
    j.hom (realization.map d (simplexMap a t)) =
        j.hom (simplexMap (X := barDiagonal Y) a' t) := congrArg j.hom hd
    _ = characteristic (realizedRows Y).space n
        (simplexMap (X := Y.rows.obj (op n)) a' t, t) := hj n a' t
    _ = characteristic (realizedRows Y).space n ((realizedRowsMap f).app (op n) p, t) :=
      congrArg (fun q ↦ characteristic (realizedRows Y).space n (q, t)) hr.symm
    _ = realizeMap (realizedRowsMap f) (characteristic (realizedRows X).space n (p, t)) :=
      (realizeMap_characteristic (realizedRowsMap f) n p t).symm
    _ = realizeMap (realizedRowsMap f) (e.hom (simplexMap a t)) :=
      congrArg (realizeMap (realizedRowsMap f)) (he n a t).symm

open private basedHomotopyEquivOfHomeomorph from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel

/-- The CW model of the diagonal loop space also models the common bar loop space,
with the same marked zero-cell. -/
theorem barLoopCW : ReducedBarRealizationComparisonSpec.barLoopCW.{u} := by
  intro X
  obtain ⟨e, _, he⟩ := diagonalBarComparison X
  obtain ⟨W, t, c, w, hw, ⟨m⟩⟩ := Topology.loopSpaceCW (barDiagonal X) (diagonalVertex X)
  let : TopologicalSpace W := t
  let : P202.Cellular.CWStructure W := c
  let j := TopCat.homeoOfIso e
  let k := basedHomotopyEquivOfHomeomorph j.symm
    ((congrArg j.symm he).symm.trans (j.symm_apply_apply _))
  exact ⟨W, t, c, w, hw, ⟨PointedTelescope.composeEquivalence (loopMapHomotopyEquiv k) m⟩⟩

/-- A weak equivalence of the actual completions has a homotopy inverse. -/
theorem barLoopMap_hasHomotopyInverse {X Y : ReducedSimplicialBar.{u}}
    (f : C(groupCompletion (realizedRows X), groupCompletion (realizedRows Y)))
    (hf : IsWeakEquivalence f) : HasHomotopyInverse f := by
  obtain ⟨W, t, c, _, _, ⟨e⟩⟩ := barLoopCW X
  let : TopologicalSpace W := t
  let : P202.Cellular.CWStructure W := c
  have hForward : HasHomotopyInverse e.forward.map :=
    ⟨e.backward.map, ⟨e.left.toHomotopy⟩, ⟨e.right.toHomotopy⟩⟩
  have hBackward : HasHomotopyInverse e.backward.map :=
    ⟨e.forward.map, ⟨e.right.toHomotopy⟩, ⟨e.left.toHomotopy⟩⟩
  have hw : IsWeakEquivalence (f.comp e.backward.map) := (Topology.whiteheadCompatibility _).mpr
    (P202.Topology.weakHomotopyEquivalence_comp _ _
      (weakEquivalence_of_hasHomotopyInverse _ hBackward) ((Topology.whiteheadCompatibility f).mp hf))
  have hcomp := P202.Topology.homotopyInverse_comp _ _ hForward (barLoopWhitehead Y _ hw)
  have H : ((f.comp e.backward.map).comp e.forward.map).Homotopic f := by
    have hleft : (e.backward.map.comp e.forward.map).Homotopic (ContinuousMap.id _) :=
      ⟨e.left.toHomotopy⟩
    simpa only [← ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
      (ContinuousMap.Homotopic.refl f).comp hleft
  exact P202.Topology.homotopyInverse_of_homotopic H.symm hcomp

open private fiberMap_weakEquivalence pointFiberLoops constPoint composeWeakEquivalences
  homeomorphWeakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping

private theorem loopMap_weakEquivalence {A B : TopCat.{u}} {a : A} {b : B}
    (f : BasedMap a b) (hf : IsWeakEquivalence f.map) :
    IsWeakEquivalence (loopMap f).map := by
  obtain ⟨g, hg⟩ := f
  subst b
  let g' : A ⟶ B := TopCat.ofHom g
  let i : TopCat.of PUnit.{u + 1} ⟶ TopCat.of PUnit.{u + 1} := 𝟙 _
  have h : constPoint A a ≫ g' = i ≫ constPoint B (g a) := by ext p : 1; rfl
  have hm := fiberMap_weakEquivalence i g' h a
    (homeomorphWeakEquivalence (Homeomorph.refl (TopCat.of PUnit.{u + 1}))) hf
  let m := TopologyModelSpec.fiberMap i.hom g'.hom (congrArg TopCat.Hom.hom h) a
  let l := pointFiberLoops A a
  let k := (pointFiberLoops B (g a)).symm
  have hc : (k : C(_, _)).comp (m.comp (l : C(_, _))) =
      (loopMap (⟨g, rfl⟩ : BasedMap a (g a))).map := by
    ext p : 1
    apply Path.ext
    rfl
  rw [← hc]
  exact composeWeakEquivalences _ _
    (composeWeakEquivalences _ _ (homeomorphWeakEquivalence l) hm)
    (homeomorphWeakEquivalence k)

/-- Realized row equivalences induce equivalences of the actual completion maps. -/
theorem completionMap_of_rowEquivalences :
    ReducedBarRealizationComparisonSpec.completionMap_of_rowEquivalences.{u} := by
  intro X Y f hf
  have hr (n : SimplexCategoryᵒᵖ) :
      IsWeakEquivalence
        ((TopologyBisimplicialSpec.realizedRows.map (barBisimplicialMap f)).app n).hom := by
    let e₀ := (ordinaryRowIso X).app n
    let j₀ := (ordinaryRowIso Y).app n
    let e := realizationIso (X.rows.obj n) ≪≫ e₀
    let j := realizationIso (Y.rows.obj n) ≪≫ j₀
    let r := (TopologyBisimplicialSpec.realizedRows.map (barBisimplicialMap f)).app n
    let m := (DerivedBarSegalComparisonSpec.kRealization.map (f.app n)).hom
    have hn : f.app n ≫ (rowUncurrying Y).hom.app n =
        (rowUncurrying X).hom.app n ≫
          (TopologyBisimplicialSpec.rows.map (barBisimplicialMap f)).app n :=
      congrArg (fun α ↦ α.app n) (Functor.currying.unitIso.hom.naturality f)
    have hs : realization.map (f.app n) ≫ j₀.hom = e₀.hom ≫ r := by
      have h := congrArg (fun α ↦ realization.map α) hn
      rw [Functor.map_comp, Functor.map_comp] at h
      exact h
    have ht : e₀.inv ≫ realization.map (f.app n) ≫ j₀.hom = r := by
      rw [hs, Iso.inv_hom_id_assoc]
    have hm : j.hom.hom.comp (m.comp e.inv.hom) = r.hom := by
      ext x : 1
      exact ConcreteCategory.congr_hom ht x
    change IsWeakEquivalence r.hom
    rw [← hm]
    have hf' : IsWeakEquivalence m := hf n
    exact composeWeakEquivalences _ _
      (composeWeakEquivalences _ _ (homeomorphWeakEquivalence (TopCat.homeoOfIso e).symm) hf')
      (homeomorphWeakEquivalence (TopCat.homeoOfIso j))
  have hd := Topology.bisimplicialWeakEquivalence (barBisimplicialMap f) (Or.inl hr)
  obtain ⟨e, he, _⟩ := diagonalBarComparison X
  obtain ⟨j, hj, _⟩ := diagonalBarComparison Y
  let d := realization.map (bisimplicialDiagonal.map (barBisimplicialMap f))
  have hs : d ≫ j.hom = e.hom ≫ realizeMap (realizedRowsMap f) :=
    diagonalBarComparison_natural f he hj
  have hcomp : e.inv ≫ d ≫ j.hom = realizeMap (realizedRowsMap f) := by
    rw [hs, Iso.inv_hom_id_assoc]
  have hw : IsWeakEquivalence (basedRealizeMap (realizedRowsMap f)).map := by
    change IsWeakEquivalence (realizeMap (realizedRowsMap f)).hom
    rw [← hcomp]
    exact composeWeakEquivalences _ _
      (homeomorphWeakEquivalence (TopCat.homeoOfIso e).symm)
      (composeWeakEquivalences _ _ hd (homeomorphWeakEquivalence (TopCat.homeoOfIso j)))
  have hloop := loopMap_weakEquivalence (basedRealizeMap (realizedRowsMap f)) hw
  exact ⟨hloop, barLoopMap_hasHomotopyInverse _ hloop⟩

private def classifyingModelIso (C : Type u) [SmallCategory C] :
    classifyingModel C ≅ classifyingSpace.obj (Cat.of C) :=
  realizationIso (nerve C)

/-- Realizing a natural transformation and using the compactly generated
classifying models gives a homotopy of the induced maps. -/
theorem classifyingModelHomotopy {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (η : F ⟶ G) :
    (classifyingModelMap F).hom.Homotopic (classifyingModelMap G).hom := by
  obtain ⟨H⟩ := Topology.classifyingNatTrans η
  let e := (classifyingModelIso C).hom.hom
  let r := (classifyingModelIso D).inv.hom
  exact ⟨⟨r.comp (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap e)),
    fun x ↦ congrArg r (H.apply_zero x),
    fun x ↦ congrArg r (H.apply_one x)⟩⟩

private theorem classifyingModelMap_comp {C D E : Type u}
    [SmallCategory C] [SmallCategory D] [SmallCategory E] (F : C ⥤ D) (G : D ⥤ E) :
    (classifyingModelMap (F ⋙ G)).hom =
      (classifyingModelMap G).hom.comp (classifyingModelMap F).hom := by
  change (((classifyingSpace ⋙ kifyFunctor).map (F.toCatHom ≫ G.toCatHom))).hom = _
  rw [Functor.map_comp]
  rfl

/-- The canonical edge map on classifying spaces is natural up to the
homotopy induced by the first-row lift comparison. -/
theorem monoidalClassifyingUnit_natural {C D : Type u} [SmallCategory C] [SmallCategory D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    ((completionMap (monoidalCategorySpaceMap F)).map.comp
      (monoidalClassifyingUnit C)).Homotopic
        ((monoidalClassifyingUnit D).comp (classifyingModelMap F).hom) := by
  have H := classifyingModelHomotopy (MonoidalString.firstRowLiftMapIso F).hom
  rw [classifyingModelMap_comp, classifyingModelMap_comp] at H
  have He := (ContinuousMap.Homotopic.refl (monoidalCategoryUnit D)).comp H
  let : CompactlyGeneratedSpace ((monoidalCategorySpace C).space.obj (op ⦋1⦌)) :=
    kification_cg (realization.obj (nerve (MonoidalString C ⦋1⦌)))
  let : CompactlyGeneratedSpace ((monoidalCategorySpace D).space.obj (op ⦋1⦌)) :=
    kification_cg (realization.obj (nerve (MonoidalString D ⦋1⦌)))
  have hleft : (completionMap (monoidalCategorySpaceMap F)).map.comp (monoidalClassifyingUnit C) =
      (monoidalCategoryUnit D).comp
        ((classifyingModelMap (MonoidalString.mapCategory F (n := ⦋1⦌))).hom.comp
          (classifyingModelMap (MonoidalString.firstRowLift C)).hom) := by
    ext x : 1
    exact Topology.groupCompletionUnit_natural
      (monoidalCategorySpaceMap F) (monoidalFirstRowComparison C x)
  rw [hleft]
  exact He

/-- Given the weak-equivalence comparison on the two bar loop spaces, the
inverse delooping supplies the comparison with the target classifying
space and both unit homotopies. -/
theorem compareMonoidalClassifyingSpaces {C D : Type u} [SmallCategory C] [SmallCategory D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (hD : BarDeloopingSpec.IsGrouplike (monoidalCategoryBar D))
    (hF : IsWeakEquivalence (completionMap (monoidalCategorySpaceMap F)).map) :
    HasHomotopyInverse (monoidalClassifyingUnit D) ∧
    ∃ q : C(groupCompletion (monoidalCategorySpace C), classifyingModel D),
      HasHomotopyInverse q ∧
      ((monoidalClassifyingUnit D).comp q).Homotopic
        (completionMap (monoidalCategorySpaceMap F)).map ∧
      (q.comp (monoidalClassifyingUnit C)).Homotopic (classifyingModelMap F).hom := by
  let d := monoidalClassifyingUnit D
  let f := (completionMap (monoidalCategorySpaceMap F)).map
  let i := (classifyingModelMap F).hom
  let c := monoidalClassifyingUnit C
  have hd : HasHomotopyInverse d := monoidalClassifyingUnit_hasHomotopyInverse D hD
  have hf : HasHomotopyInverse f := barLoopMap_hasHomotopyInverse f hF
  obtain ⟨g, hgd, hdg⟩ := hd
  refine ⟨⟨g, hgd, hdg⟩, g.comp f,
    P202.Topology.homotopyInverse_comp _ _ hf ⟨d, hdg, hgd⟩, ?_, ?_⟩
  · simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hdg.comp (ContinuousMap.Homotopic.refl f)
  · have H₁ : ((g.comp f).comp c).Homotopic (g.comp (d.comp i)) := by
      simpa only [ContinuousMap.comp_assoc] using
        (ContinuousMap.Homotopic.refl g).comp (monoidalClassifyingUnit_natural F)
    have H₂ : (g.comp (d.comp i)).Homotopic i := by
      simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
        hgd.comp (ContinuousMap.Homotopic.refl i)
    exact H₁.trans H₂

open CartesianMonoidalCategory
open DerivedBarSegalComparisonSpec (kRealization topologicalPower powerProjection)
open private kRealizationProduct from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison

abbrev nervePowerIso := @ReducedBarRealizationComparisonSpec.nervePowerIso
abbrev nerveProductIso := @ReducedBarRealizationComparisonSpec.nerveProductIso

theorem nervePowerIso_projection (C : Type u) [SmallCategory C] (n : ℕ) (i : Fin n) :
    (nervePowerIso C n).hom ≫ powerProjection (nerve C) i =
      nerveMap (Pi.eval (fun _ : Fin n ↦ C) i) := rfl

/-- Realization of the nerve of a finite power uses the coordinate
projections of the category. -/
theorem classifyingPowerComparison (C : Type u) [SmallCategory C] (n : ℕ) :
    ∃ e : classifyingModel (Fin n → C) ≅ topologicalPower (classifyingModel C) n,
      ∀ x i, e.hom x i = classifyingModelMap (Pi.eval (fun _ : Fin n ↦ C) i) x := by
  obtain ⟨j, hj⟩ := Topology.DerivedBarSegalComparison.realizationPower (nerve C) n
  refine ⟨kRealization.mapIso (nervePowerIso C n) ≪≫ j, ?_⟩
  intro x i
  change j.hom (kRealization.map (nervePowerIso C n).hom x) i = _
  rw [hj, ← TopCat.comp_app, ← Functor.map_comp, nervePowerIso_projection]
  rfl

/-- Realization of the nerve of a product is the compactly generated
product of the classifying models with the indicated projections. -/
theorem classifyingProductComparison (C D : Type u) [SmallCategory C] [SmallCategory D] :
    ∃ e : classifyingModel (C × D) ≅ kProd (classifyingModel C) (classifyingModel D),
      ∀ x, e.hom x = (classifyingModelMap (CategoryTheory.Prod.fst C D) x,
        classifyingModelMap (CategoryTheory.Prod.snd C D) x) := by
  obtain ⟨j, hj⟩ := kRealizationProduct (nerve C) (nerve D)
  refine ⟨kRealization.mapIso (nerveProductIso C D) ≪≫ j, ?_⟩
  intro x
  change j.hom (kRealization.map (nerveProductIso C D).hom x) = _
  rw [hj]
  apply Prod.ext
  · change kRealization.map (fst (nerve C) (nerve D))
      (kRealization.map (nerveProductIso C D).hom x) = _
    rw [← TopCat.comp_app, ← Functor.map_comp]
    rfl
  · change kRealization.map (snd (nerve C) (nerve D))
      (kRealization.map (nerveProductIso C D).hom x) = _
    rw [← TopCat.comp_app, ← Functor.map_comp]
    rfl

end KTheoryFoundations.Topology.ReducedBarRealizationComparison
