import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SmallModuleModels
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ModuleSize
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.CodiscreteCategory

/-! Independence of the based Quillen K-space from the choice of small exact model. -/

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped unitInterval Simplicial Topology

noncomputable section

namespace KTheoryFoundations.ModuleSize

open Specs.C02Size
open P202Specs.Topology (PointedMap)

open private realizationLift realizationLift_chart realizationChart realizationChart_map
  realizationChart_zero from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

open private intervalDistribution nervePoint_classifyingEdge zeroHomSubsingleton
  loopHomotopy loopMap_id from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

open private exact_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory

universe u v u' v' w z

section RealizedMaps

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

private theorem realizationFormula_compatible (F : C ⥤ D)
    {n m : SimplexCategory} (α : m ⟶ n) (a : (nerve C).obj (op n))
    (t : StdSimplex ℝ (Fin (m.len + 1))) :
    realizationChart (X := nerve D) ((nerve C).map α.op a ⋙ F) t =
      realizationChart (X := nerve D) (a ⋙ F) (t.map α) := by
  let b : (nerve D).obj (op n) := a ⋙ F
  have h : (nerve C).map α.op a ⋙ F = (nerve D).map α.op b := rfl
  exact (congrArg (fun s : (nerve D).obj (op m) => realizationChart s t) h).trans
    (realizationChart_map α b t)

private def classifyingFunction (F : C ⥤ D) : Classifying C → Classifying D :=
  realizationLift (nerve C) (fun a t => realizationChart (X := nerve D) (a ⋙ F) t)
    (realizationFormula_compatible F)

private theorem classifyingFunction_simplex (F : C ⥤ D) (n : SimplexCategory)
    (a : (nerve C).obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    classifyingFunction F (realizationChart a t) = realizationChart (X := nerve D) (a ⋙ F) t :=
  realizationLift_chart _ _ a t

/-- Realization of a functor, also when its source and target lie in
different universes. The map descends from the maps on labelled simplices. -/
def classifyingMap (F : C ⥤ D) : C(Classifying C, Classifying D) where
  toFun := classifyingFunction F
  continuous_toFun := by
    apply (Topology.realization_continuous_iff (nerve C) (classifyingFunction F)).mpr
    intro n a
    let lift : C(SimplexCategory.toTop.{max u v}.obj n,
        SimplexCategory.toTop.{max u' v'}.obj n) :=
      ⟨fun t => ULift.up t.down, continuous_uliftUp.comp continuous_uliftDown⟩
    let g := (Topology.simplexMap (X := nerve D) (a ⋙ F)).hom.comp lift
    have h : classifyingFunction F ∘ Topology.simplexMap a = ⇑g :=
      funext fun t => classifyingFunction_simplex F n a t.down
    exact h.symm ▸ g.continuous

theorem classifyingMap_realizes (F : C ⥤ D) : Realizes F (classifyingMap F) :=
  classifyingFunction_simplex F

private theorem realizedMap_ext {F : C ⥤ D} {f g : C(Classifying C, Classifying D)}
    (hf : Realizes F f) (hg : Realizes F g) : f = g := by
  ext x
  obtain ⟨n, a, ⟨t⟩, rfl⟩ := Topology.exists_simplexMap_eq (nerve C) x
  exact (hf n a t).trans (hg n a t).symm

private theorem classifyingMap_comp {E : Type w} [Category.{z} E]
    (F : C ⥤ D) (G : D ⥤ E) :
    classifyingMap (F ⋙ G) = (classifyingMap G).comp (classifyingMap F) := by
  apply realizedMap_ext (classifyingMap_realizes _)
  intro n a t
  exact (congrArg (classifyingMap G) (classifyingMap_realizes F n a t)).trans
    (classifyingMap_realizes G n (a ⋙ F) t)

private theorem classifyingMap_id (C : Type u) [Category.{v} C] :
    classifyingMap (𝟭 C) = ContinuousMap.id (Classifying C) :=
  realizedMap_ext (classifyingMap_realizes _) (fun _ _ _ => rfl)

private theorem classifyingMap_eq {E : Type u} [Category.{v} E] (F : C ⥤ E) :
    classifyingMap F = (Topology.realization.map (nerveMap F)).hom := by
  apply realizedMap_ext (classifyingMap_realizes _)
  intro n a t
  exact ConcreteCategory.congr_hom (Topology.simplexMapNaturality (nerveMap F) a) (ULift.up t)

private theorem classifyingMap_vertex (F : C ⥤ D) (c : C) :
    classifyingMap F (Topology.classifyingVertex c) = Topology.classifyingVertex (F.obj c) := by
  let a : (nerve C).obj (op ⦋0⦌) := ComposableArrows.mk₀ c
  let t : StdSimplex ℝ (Fin 1) := default
  have h : a ⋙ F = ComposableArrows.mk₀ (F.obj c) := ComposableArrows.ext₀ rfl
  exact (congrArg (classifyingMap F) (realizationChart_zero a t).symm).trans
    ((classifyingMap_realizes F ⦋0⦌ a t).trans
      ((congrArg (fun s : (nerve D).obj (op ⦋0⦌) => realizationChart s t) h).trans
        (realizationChart_zero _ t)))

private theorem classifyingMap_edge (F : C ⥤ D) {x y : C} (f : x ⟶ y) (t : I) :
    classifyingMap F (Topology.classifyingEdge f t) = Topology.classifyingEdge (F.map f) t := by
  rw [← nervePoint_classifyingEdge f t, ← nervePoint_classifyingEdge (F.map f) t]
  rw [classifyingMap_realizes F ⦋1⦌ (ComposableArrows.mk₁ f) (intervalDistribution t)]
  have h : ComposableArrows.mk₁ f ⋙ F = ComposableArrows.mk₁ (F.map f) :=
    ComposableArrows.ext₁ rfl rfl (by simp)
  rw [h]
  rfl

end RealizedMaps

section RealizedIsomorphisms

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F G : C ⥤ D}

private abbrev Cylinder (C : Type u) := C × Codiscrete Bool

private def cylinderEnd (b : Bool) : C ⥤ Cylinder C :=
  (𝟭 C).prod' (Codiscrete.functor (fun _ : C => b))

private def cylinderIso : cylinderEnd (C := C) false ≅ cylinderEnd true where
  hom := NatTrans.prod' (𝟙 (𝟭 C)) Codiscrete.natTrans
  inv := NatTrans.prod' (𝟙 (𝟭 C)) Codiscrete.natTrans
  hom_inv_id := by
    ext c
    · change 𝟙 c ≫ 𝟙 c = 𝟙 c
      simp
    · rfl
  inv_hom_id := by
    ext c
    · change 𝟙 c ≫ 𝟙 c = 𝟙 c
      simp
    · rfl

private def cylinderObject (F G : C ⥤ D) (X : Cylinder C) : D :=
  Bool.rec (F.obj X.1) (G.obj X.1) X.2.as

private def cylinderObjectIso (e : F ≅ G) (X : Cylinder C) :
    F.obj X.1 ≅ cylinderObject F G X :=
  Bool.rec (motive := fun b => F.obj X.1 ≅ cylinderObject F G (X.1, ⟨b⟩))
    (Iso.refl _) (e.app X.1) X.2.as

private def cylinderFunctor (e : F ≅ G) : Cylinder C ⥤ D where
  obj := cylinderObject F G
  map {X Y} f := (cylinderObjectIso e X).inv ≫ F.map f.1 ≫ (cylinderObjectIso e Y).hom
  map_id X := by simp
  map_comp f g := by simp

private theorem cylinderFunctor_zero (e : F ≅ G) :
    cylinderEnd false ⋙ cylinderFunctor e = F := by
  apply Functor.hext (F := cylinderEnd false ⋙ cylinderFunctor e) (G := F) (fun _ => rfl)
  intro X Y f
  change HEq (𝟙 _ ≫ F.map f ≫ 𝟙 _) (F.map f)
  simp

private theorem cylinderFunctor_one (e : F ≅ G) :
    cylinderEnd true ⋙ cylinderFunctor e = G := by
  apply Functor.hext (F := cylinderEnd true ⋙ cylinderFunctor e) (G := G) (fun _ => rfl)
  intro X Y f
  change HEq (e.inv.app X ≫ F.map f ≫ e.hom.app Y) (G.map f)
  exact heq_of_eq ((congrArg (fun g => e.inv.app X ≫ g) (e.hom.naturality f)).trans (by simp))

private theorem cylinderFunctor_iso (e : F ≅ G) (c : C) :
    (cylinderFunctor e).map ((cylinderIso (C := C)).hom.app c) = e.hom.app c := by
  change 𝟙 _ ≫ F.map (𝟙 c) ≫ e.hom.app c = _
  simp

private def classifyingIsoHomotopy (e : F ≅ G) :
    (classifyingMap F).Homotopy (classifyingMap G) :=
  let H := QuillenKSpace.classifyingIsoHomotopy (cylinderIso (C := C))
  ((ContinuousMap.Homotopy.refl (classifyingMap (cylinderFunctor e))).comp H).cast
    (by
      erw [← classifyingMap_eq (cylinderEnd false),
        ← classifyingMap_comp (cylinderEnd false) (cylinderFunctor e), cylinderFunctor_zero])
    (by
      erw [← classifyingMap_eq (cylinderEnd true),
        ← classifyingMap_comp (cylinderEnd true) (cylinderFunctor e), cylinderFunctor_one])

private theorem classifyingIsoHomotopy_trace (e : F ≅ G) (c : C) (t : I) :
    classifyingIsoHomotopy e (t, Topology.classifyingVertex c) =
      Topology.classifyingEdge (e.hom.app c) t := by
  change classifyingMap (cylinderFunctor e)
    (QuillenKSpace.classifyingIsoHomotopy (cylinderIso (C := C)) (t, Topology.classifyingVertex c)) = _
  rw [QuillenKSpace.classifyingIsoHomotopy_trace, classifyingMap_edge, cylinderFunctor_iso]
  rfl

end RealizedIsomorphisms

section PointedCorrection

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructure C} {B : ExactStructure D} {F : C ⥤ D}

private def zeroIso (hF : A.IsExactFunctor B F) :
    F.obj A.zeroObject ≅ B.zeroObject :=
  letI := hF.additive
  (F.map_isZero A.isZero_zeroObject).iso B.isZero_zeroObject

open scoped Classical in
private def correctedObject (A : ExactStructure C) (B : ExactStructure D) (F : C ⥤ D)
    (X : QuillenCategory A) : QuillenCategory B :=
  if X = qZero A then qZero B else (⟨F.obj X.obj⟩ : QuillenCategory B)

private theorem correctedObject_at_zero : correctedObject A B F (qZero A) = qZero B := by
  simp [correctedObject]

open scoped Classical in
private def correctionComponent (hF : A.IsExactFunctor B F) (X : QuillenCategory A) :
    (QuillenCategory.map hF).obj X ≅ correctedObject A B F X :=
  if h : X = qZero A then
    eqToIso (congrArg (QuillenCategory.map hF).obj h) ≪≫
      QuillenCategory.ofIso (X := (QuillenCategory.map hF).obj (qZero A))
        (Y := qZero B) (zeroIso hF) ≪≫
      eqToIso ((congrArg (correctedObject A B F) h).trans correctedObject_at_zero).symm
  else eqToIso (by simp [correctedObject, h]; rfl)

private def correctedFunctor (hF : A.IsExactFunctor B F) :
    QuillenCategory A ⥤ QuillenCategory B where
  obj := correctedObject A B F
  map {X Y} f := (correctionComponent hF X).inv ≫ (QuillenCategory.map hF).map f ≫
    (correctionComponent hF Y).hom
  map_id X := by simp
  map_comp f g := by simp

private def correctionIso (hF : A.IsExactFunctor B F) :
    QuillenCategory.map hF ≅ correctedFunctor hF :=
  NatIso.ofComponents (correctionComponent hF) (by intro X Y f; simp [correctedFunctor])

private def pointedComparison (hF : A.IsExactFunctor B F) :
    PointedComparison F (QuillenCategory.map hF) where
  pointed := correctedFunctor hF
  point_eq := correctedObject_at_zero
  correction := correctionIso hF
  zeroIso := zeroIso hF
  zero_unique e := Iso.ext (B.isZero_zeroObject.eq_of_tgt _ _)
  correction_at_zero := by
    change HEq (correctionComponent hF (qZero A)).hom _
    simp only [correctionComponent, dite_eq_left rfl, eqToIso_refl, Iso.refl_trans,
      Iso.trans_hom, eqToIso.hom]
    exact comp_eqToHom_heq _ _
  map := ⟨classifyingMap (correctedFunctor hF),
    (classifyingMap_vertex _ _).trans
      (congrArg Topology.classifyingVertex correctedObject_at_zero)⟩
  realizes := classifyingMap_realizes _
  pointing := ⟨classifyingMap (QuillenCategory.map hF), classifyingMap_realizes _,
    classifyingIsoHomotopy (correctionIso hF),
    classifyingIsoHomotopy_trace (correctionIso hF) (qZero A)⟩

end PointedCorrection

section HomotopyEquivalences

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructure C} {B : ExactStructure D}

private def inverseHomotopy {L : QuillenCategory A ⥤ QuillenCategory A}
    (hL : L.obj (qZero A) = qZero A) (η : L ≅ 𝟭 (QuillenCategory A)) :
    (classifyingMap L).HomotopyRel (ContinuousMap.id _) {QuillenKSpace.zeroVertex A} := by
  haveI := zeroHomSubsingleton (A := A) (X := qZero A) (Y := qZero A)
    A.isZero_zeroObject A.isZero_zeroObject
  have h : eqToHom hL.symm ≫ η.hom.app (qZero A) = 𝟙 (qZero A) :=
    Subsingleton.elim _ _
  have hη : HEq (η.hom.app (qZero A)) (𝟙 (qZero A)) :=
    (eqToHom_comp_heq _ _).symm.trans (heq_of_eq h)
  refine
    { toHomotopy := (QuillenKSpace.classifyingIsoHomotopy η).cast
        (classifyingMap_eq L).symm (by rw [← classifyingMap_eq, classifyingMap_id])
      prop' := ?_ }
  intro t x hx
  obtain rfl : x = QuillenKSpace.zeroVertex A := hx
  exact (QuillenKSpace.classifyingIsoHomotopy_fixed η (qZero A) (qZero A) hL rfl hη t).trans
    ((classifyingMap_vertex L (qZero A)).trans (congrArg Topology.classifyingVertex hL)).symm

private def bqEquivalence (q : QuillenCategory A ≌ QuillenCategory B)
    {F : C ⥤ D} {G : D ⥤ C} (a : PointedComparison F q.functor)
    (b : PointedComparison G q.inverse) :
    Topology.BasedHomotopyEquiv (QuillenKSpace.zeroVertex A) (QuillenKSpace.zeroVertex B) := by
  have ha : classifyingMap a.pointed = a.map.map :=
    realizedMap_ext (classifyingMap_realizes _) a.realizes
  have hb : classifyingMap b.pointed = b.map.map :=
    realizedMap_ext (classifyingMap_realizes _) b.realizes
  refine ⟨a.map, b.map, ?_, ?_⟩
  · let η := Functor.isoWhiskerRight a.correction.symm b.pointed ≪≫
      Functor.isoWhiskerLeft q.functor b.correction.symm ≪≫ q.unitIso.symm
    have hz : (a.pointed ⋙ b.pointed).obj (qZero A) = qZero A :=
      (congrArg b.pointed.obj a.point_eq).trans b.point_eq
    exact (inverseHomotopy hz η).cast (by rw [classifyingMap_comp, ha, hb]; rfl) rfl
  · let η := Functor.isoWhiskerRight b.correction.symm a.pointed ≪≫
      Functor.isoWhiskerLeft q.inverse a.correction.symm ≪≫ q.counitIso
    have hz : (b.pointed ⋙ a.pointed).obj (qZero B) = qZero B :=
      (congrArg a.pointed.obj b.point_eq).trans a.point_eq
    exact (inverseHomotopy hz η).cast (by rw [classifyingMap_comp, hb, ha]; rfl) rfl

private def loopEquivalence {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (e : Topology.BasedHomotopyEquiv x y) :
    Topology.BasedHomotopyEquiv (Topology.loopBasepoint x) (Topology.loopBasepoint y) where
  forward := Topology.loopMap e.forward
  backward := Topology.loopMap e.backward
  left := (loopHomotopy e.left).cast (by ext p t; rfl) (loopMap_id x)
  right := (loopHomotopy e.right).cast (by ext p t; rfl) (loopMap_id y)

/-- An exact equivalence induces mutually inverse maps up to pointed homotopy
on both the classifying spaces and the actual loop spaces. -/
def exactEquivalenceComparison (e : C ≌ D) (hF : A.IsExactFunctor B e.functor)
    (hG : B.IsExactFunctor A e.inverse) : Comparison e hF hG := by
  let q := QuillenCategory.mapEquivalence e hF hG
  let a := pointedComparison hF
  let b := pointedComparison hG
  let eB := bqEquivalence q a b
  exact ⟨q, QuillenCategory.induced_map hF, QuillenCategory.induced_map hG, a, b,
    eB, rfl, rfl, loopEquivalence eB, rfl, rfl⟩

end HomotopyEquivalences

theorem exactEquivalenceInvariance : ExactEquivalenceInvariance.{u,v,u',v'} := by
  intro C _ _ _ D _ _ _ A B e hF hG
  exact ⟨exactEquivalenceComparison e hF hG⟩

theorem smallModelIndependence : SmallModelIndependence.{u,v,u',v',w,z} := by
  intro C _ _ _ D _ _ _ E _ _ _ A B T e e' hF hG hF' hG'
  exact ⟨exact_comp hF hG', exact_comp hF' hG,
    exactEquivalenceInvariance (e.trans e'.symm) _ _⟩

theorem projectiveModels : ProjectiveModels.{u,v,u',v'} := by
  refine ⟨fun R _ => inferInstance, ?_⟩
  intro R _
  obtain ⟨e, h, k, A, B, hA, hB, hF, hG⟩ := SmallFiniteProjective.exactModel.{u,v} R
  let := e
  let := h
  let := k
  refine ⟨e, h, k, A, B, hA, hB, hF, hG, ?_⟩
  intro D _ _ _ T e' hF' hG'
  exact smallModelIndependence A T B _ e' hF hG hF' hG'

theorem moduleModels : ModuleModels.{u,v,u',v'} := by
  refine ⟨fun R _ => inferInstance, ?_⟩
  intro R _ _
  obtain ⟨e, a, b, A, B, hA, hB, hF, hG⟩ := SmallFiniteModule.exactModel.{u,v} R
  let := e
  let := a
  let := b
  refine ⟨e, a, b, A, B, hA, hB, hF, hG, ?_⟩
  intro D _ _ _ T e' hF' hG'
  exact smallModelIndependence A T B _ e' hF hG hF' hG'

end KTheoryFoundations.ModuleSize
