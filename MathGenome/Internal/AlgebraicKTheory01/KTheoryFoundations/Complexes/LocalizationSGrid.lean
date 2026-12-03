import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.LocalizationSGrid
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.LocalizationCylinderNerves
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology ZeroObject

universe u v u' v'

namespace KTheoryFoundations.Complexes.LocalizationSGrid

open Specs.LocalizationSGrid Specs.RelativeFlagFibers Specs.LocalizationCylinderNerves
open Specs.RelativeFlags Specs.ComplexCylinder TopologyModelSpec
open TopologyBisimplicialSpec (simplicialSpaceRealization)
open Waldhausen (WaldhausenStructure)
open Waldhausen.SConstructionSpec
open private exactDiagram_of_iso normalizationNaturalIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags
open private weakEquivalence_of_homotopyInverse weak_iso weak_comp weak_cancel_left weakTop_iso weakTop_comp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem congrArgHEq {A : Sort*} {B : A → Sort*} (f : (a : A) → B a)
    {a b : A} (h : a = b) : HEq (f a) (f b) := by cases h; rfl

private def changeWide {C : Type*} [Category* C] {P Q : MorphismProperty C}
    [P.IsMultiplicative] [Q.IsMultiplicative] (h : P = Q) :
    WideSubcategory P ⥤ WideSubcategory Q where
  obj X := ⟨X.obj⟩
  map f := ⟨f.hom, (congrArg (fun R : MorphismProperty C => R f.hom) h).mp f.property⟩

private theorem changeWideEquivalence {C : Type*} [Category* C] {P Q : MorphismProperty C}
    [P.IsMultiplicative] [Q.IsMultiplicative] (h : P = Q) : (changeWide h).IsEquivalence :=
  Functor.IsEquivalence.mk' (changeWide h.symm) (Iso.refl _) (Iso.refl _)

private abbrev Index (n : ℕ) := GridIndex (verticalDegree n) 0

private def gridInterval (n : ℕ) : Index n →o Ar n :=
  ⟨fun p => p.snd 0, fun _ _ h => h.2 0⟩

private def intervalGrid (n : ℕ) : Ar n →o Index n :=
  ⟨fun a => ⟨0, fun _ => a⟩, fun _ _ h => ⟨le_rfl, fun _ => h⟩⟩

private theorem intervalGrid_gridInterval {n : ℕ} (p : Index n) :
    intervalGrid n (gridInterval n p) = p := by
  cases p with
  | mk i f =>
    have hi : i = 0 := Fin.eq_zero i
    have hf : (fun _ => f 0) = f := funext fun k => by rw [Fin.eq_zero k]
    subst i
    exact congrArg (GridIndex.mk 0) hf

private theorem gridIndex_inverse (n : ℕ) :
    (gridInterval n).toFunctor ⋙ (intervalGrid n).toFunctor = 𝟭 _ :=
  CategoryTheory.Functor.ext (intervalGrid_gridInterval) (by intros; apply Subsingleton.elim)

private theorem gridLine (n : ℕ) (p : Index n) (k : Fin 1) :
    (gridInterval n).comp (line p k) = OrderHom.id := by
  apply OrderHom.ext
  funext x
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  change Function.update p.snd (0 : Fin 1) x 0 = x
  simp

private theorem line_eq_intervalGrid (n : ℕ) (p : Index n) (k : Fin 1) :
    line p k = intervalGrid n := by
  apply OrderHom.ext
  funext x
  rw [← intervalGrid_gridInterval (line p k x)]
  exact congrArg (intervalGrid n) (DFunLike.congr_fun (gridLine n p k) x)

section ExactDiagrams

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (B : ExactStructureData C)

private def gridOfDiagram {n : ℕ} (X : Ar n ⥤ C) (h : IsExactDiagram B X) :
    VerticalGrid B (verticalDegree n) 0 :=
  ⟨(gridInterval n).toFunctor ⋙ X, by
    refine ⟨fun p k => ?_, fun p a b hab => ?_⟩
    · change IsExactDiagram B (((gridInterval n).comp (line p k)).toFunctor ⋙ X)
      rw [gridLine]
      exact h
    · have hab' : a = b := (Fin.eq_zero a).trans (Fin.eq_zero b).symm
      subst b
      simp only [show homOfLE hab = 𝟙 a from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      infer_instance⟩

private theorem exactDiagram_sample {n : ℕ} (X : VerticalGrid B (verticalDegree n) 0) :
    IsExactDiagram B ((intervalGrid n).toFunctor ⋙ X.obj) := by
  have h := X.property.1 (intervalGrid n (diagonal 0)) 0
  rwa [line_eq_intervalGrid] at h

variable (W : WaldhausenStructure C)
  (hc : W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg B.IsConflation f))

private def chosenDiagram {n : ℕ} (X : Ar n ⥤ C) (hX : IsExactDiagram B X) : S W n :=
  let e := Functor.isoWhiskerLeft X (normalizationNaturalIso W)
  have hd : ∀ j, (X ⋙ normalizeZeros W).obj (diagonal j) = W.zero :=
    fun j => ite_eq_left (hX.1 j)
  ⟨X ⋙ normalizeZeros W, (KTheoryFoundations.RelativeFlags.chosen_zero_flags B W n hc _ hd).1
    (exactDiagram_of_iso B e hX)⟩

end ExactDiagrams

section Ambient

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  (B : ExactStructureData V) (W : WaldhausenStructure V)
  (hc : W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg B.IsConflation f))
  {w₀ : MorphismProperty V} [w₀.IsMultiplicative] (hw : W.weakEquivalences = w₀)

private def ambientGrid (n : ℕ) :
    wS W n ⥤ Horizontal B w₀ false (verticalDegree n) 0 where
  obj X := ⟨gridOfDiagram B X.obj.obj
    ((KTheoryFoundations.RelativeFlags.chosen_zero_flags B W n hc _ X.obj.property.1).2
      X.obj.property)⟩
  map f := ⟨⟨Functor.whiskerLeft (gridInterval n).toFunctor f.hom.hom⟩,
    fun p => ⟨(congrArg (fun R : MorphismProperty V => R (f.hom.hom.app (gridInterval n p))) hw).mp
      (f.property (gridInterval n p)), by simp⟩⟩

private def ambientGridFullyFaithful (n : ℕ) : (ambientGrid B W hc hw n).FullyFaithful where
  preimage f := ⟨⟨Functor.whiskerLeft (intervalGrid n).toFunctor f.hom.hom⟩,
    fun a => (congrArg (fun R : MorphismProperty V => R (f.hom.hom.app (intervalGrid n a))) hw).mpr
      (f.property (intervalGrid n a)).1⟩
  preimage_map _ := rfl
  map_preimage {X Y} f := by
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    exact eq_of_heq (by
      change HEq (f.hom.hom.app (intervalGrid n (gridInterval n p))) (f.hom.hom.app p)
      exact congrArgHEq f.hom.hom.app (intervalGrid_gridInterval p))

omit [Preadditive V] [HasFiniteBiproducts V] [w₀.IsMultiplicative] in
include hw in
private theorem iso_mem_of_eq {X Y : V} (f : X ⟶ Y) [IsIso f] : w₀ f :=
  (congrArg (fun R : MorphismProperty V => R f) hw).mp
    (W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property f))

private theorem ambientGridEssSurj (n : ℕ) : (ambientGrid B W hc hw n).EssSurj := by
  constructor
  intro Y
  let X := (intervalGrid n).toFunctor ⋙ Y.obj.obj
  have hX : IsExactDiagram B X := exactDiagram_sample B Y.obj
  let Z : wS W n := ⟨chosenDiagram B W hc X hX⟩
  let e : Y.obj.obj ≅ ((ambientGrid B W hc hw n).obj Z).obj.obj :=
    (eqToIso (show (gridInterval n).toFunctor ⋙ X = Y.obj.obj by
      change ((gridInterval n).toFunctor ⋙ (intervalGrid n).toFunctor) ⋙ _ = _
      rw [gridIndex_inverse]
      rfl)).symm ≪≫ Functor.isoWhiskerLeft ((gridInterval n).toFunctor ⋙ X)
        (normalizationNaturalIso W)
  let i := (IsVerticalGrid B (verticalDegree n) 0).fullyFaithfulι.preimageIso (X := Y.obj) (Y := ((ambientGrid B W hc hw n).obj Z).obj) e
  exact ⟨Z, ⟨(WideSubcategory.isoMk i
    (fun p => ⟨iso_mem_of_eq W hw (i.hom.hom.app p), by simp⟩)
    (fun p => ⟨iso_mem_of_eq W hw (i.inv.hom.app p), by simp⟩)).symm⟩⟩

private theorem ambientGridEquivalence (n : ℕ) : (ambientGrid B W hc hw n).IsEquivalence := by
  let ff := ambientGridFullyFaithful B W hc hw n
  exact ⟨ff.faithful, ff.full, ambientGridEssSurj B W hc hw n⟩

private def stageToWeak (L : VerticalConstruction.{u}) (X : WaldhausenCat.{u}) :
    (verticalStages L).obj X ⟶ simplicialWeakS X.structureData where
  app n := (changeWide (L.relative X n.unop.len).2.2).toCatHom
  naturality _ _ _ := rfl

private def ambientRows (L : VerticalConstruction.{u}) :
    (verticalStages L).obj (WaldhausenCat.of W) ⟶ noStringsDiagram B w₀ 1 :=
  stageToWeak L (WaldhausenCat.of W) ≫
  { app := fun n => (ambientGrid B W hc hw n.unop.len).toCatHom
    naturality := fun _ _ _ => rfl }

private theorem ambientRowsEquivalence (L : VerticalConstruction.{u}) (n : SimplexCategoryᵒᵖ) :
    ((ambientRows B W hc hw L).app n).toFunctor.IsEquivalence := by
  change (changeWide (L.relative (WaldhausenCat.of W) n.unop.len).2.2 ⋙
    ambientGrid B W hc hw n.unop.len).IsEquivalence
  let := changeWideEquivalence (L.relative (WaldhausenCat.of W) n.unop.len).2.2
  let := ambientGridEquivalence B W hc hw n.unop.len
  infer_instance

end Ambient

section Relative

open KTheoryFoundations.RelativeFlags (relativeBiproducts relativeExact)
open private pointwise_iff from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  {B : ExactStructureData V} {U : ObjectProperty V}
  (hU : ExtensionClosed B U) (h0 : U (0 : V))

private abbrev Rel (B : ExactStructureData V) (U : ObjectProperty V) (j : ℕ) :
    ObjectProperty (Ar (j + 1) ⥤ V) := IsRelativeDiagram B U

private abbrev relEval {j : ℕ} (a : Ar (j + 1)) : Relative B U j ⥤ V :=
  (Rel B U j).ι ⋙ (evaluation _ V).obj a

private theorem exactDiagram_relative_iff {n j : ℕ} (X : Ar n ⥤ Relative B U j) :
    letI := relativeBiproducts B U j hU h0
    IsExactDiagram (relativeExact B U j hU h0) X ↔
      ∀ a, IsExactDiagram B (X ⋙ relEval a) := by
  let := relativeBiproducts B U j hU h0
  constructor
  · intro h a
    refine ⟨fun t => (relEval a).map_isZero (h.1 t), fun i j k hij hjk => ?_⟩
    obtain ⟨z, hz⟩ := h.2 i j k hij hjk
    exact (pointwise_iff B (Rel B U _) _).1 hz a
  · intro h
    refine ⟨fun t => ?_, fun i j k hij hjk => ?_⟩
    · apply IsZero.of_full_of_faithful_of_isZero (Rel B U j).ι
      exact Functor.isZero _ (fun a => (h a).1 t)
    · have z : X.map (across hij hjk) ≫ X.map (down hij hjk) = 0 := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext a
        exact ((h a).2 i j k hij hjk).choose
      exact ⟨z, (pointwise_iff B (Rel B U _) _).2 (fun a => (h a).2 i j k hij hjk)⟩

private def gridEval {n : ℕ} (t : Index n) : VerticalGrid B (verticalDegree n) 0 ⥤ V :=
  (IsVerticalGrid B (verticalDegree n) 0).ι ⋙ (evaluation _ V).obj t

private def transposeRelative {n j : ℕ} (X : Ar n ⥤ Relative B U j)
    (hX : ∀ a, IsExactDiagram B (X ⋙ relEval a)) :
    RelativeArray B U (verticalDegree n) 0 j where
  obj :=
    { obj := fun a => gridOfDiagram B (X ⋙ relEval a) (hX a)
      map := fun {a b} f => ⟨
        { app := fun p => (X.obj (gridInterval n p)).obj.map f
          naturality := fun _ _ g => ((X.map ((gridInterval n).toFunctor.map g)).hom.naturality f).symm }⟩
      map_id := by intros; apply ObjectProperty.hom_ext; ext p; exact CategoryTheory.Functor.map_id _ _
      map_comp := by intros; apply ObjectProperty.hom_ext; ext p; exact CategoryTheory.Functor.map_comp _ _ _ }
  property p := (X.obj (gridInterval n p)).property

private def untransposeRelative {n j : ℕ} (Y : RelativeArray B U (verticalDegree n) 0 j) :
    Ar n ⥤ Relative B U j where
  obj t := ⟨Y.obj ⋙ gridEval (intervalGrid n t), Y.property _⟩
  map {t s} f := ⟨
    { app := fun a => (Y.obj.obj a).obj.map ((intervalGrid n).toFunctor.map f)
      naturality := fun _ _ g => ((Y.obj.map g).hom.naturality
        ((intervalGrid n).toFunctor.map f)).symm }⟩
  map_id := by intros; apply ObjectProperty.hom_ext; ext a; simp [gridEval]
  map_comp := by intros; apply ObjectProperty.hom_ext; ext a; simp [gridEval]

private theorem untransposeRelative_exact {n j : ℕ}
    (Y : RelativeArray B U (verticalDegree n) 0 j) :
    letI := relativeBiproducts B U j hU h0
    IsExactDiagram (relativeExact B U j hU h0) (untransposeRelative Y) :=
  (exactDiagram_relative_iff hU h0 _).2 (fun a => exactDiagram_sample B (Y.obj.obj a))

private def transposeRelativeMap {n j : ℕ} {X Y : Ar n ⥤ Relative B U j}
    {hX : ∀ a, IsExactDiagram B (X ⋙ relEval a)}
    {hY : ∀ a, IsExactDiagram B (Y ⋙ relEval a)}
    (f : X ⟶ Y) : transposeRelative X hX ⟶ transposeRelative Y hY :=
  ⟨{
    app := fun a => ⟨{
      app := fun p => (f.app (gridInterval n p)).hom.app a
      naturality := fun _ _ g => congrArg ((relEval a).map)
        (f.naturality ((gridInterval n).toFunctor.map g)) }⟩
    naturality := fun _ _ g => ObjectProperty.hom_ext _
      (NatTrans.ext (funext fun p => (f.app (gridInterval n p)).hom.naturality g)) }⟩

private def untransposeRelativeMap {n j : ℕ}
    {X Y : RelativeArray B U (verticalDegree n) 0 j} (f : X ⟶ Y) :
    untransposeRelative X ⟶ untransposeRelative Y where
  app t := ⟨
    { app := fun a => (f.hom.app a).hom.app (intervalGrid n t)
      naturality := fun _ _ g => congrArg ((gridEval (intervalGrid n t)).map)
        (f.hom.naturality g) }⟩
  naturality _ _ g := ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun a => (f.hom.app a).hom.naturality ((intervalGrid n).toFunctor.map g)))

private def transpose_untranspose_iso {n j : ℕ} (Y : RelativeArray B U (verticalDegree n) 0 j)
    (hY : ∀ a, IsExactDiagram B (untransposeRelative Y ⋙ relEval a)) :
    Y ≅ transposeRelative (untransposeRelative Y) hY := by
  let e (a : Ar (j + 1)) : Y.obj.obj a ≅ (transposeRelative (untransposeRelative Y) hY).obj.obj a :=
    (IsVerticalGrid B (verticalDegree n) 0).fullyFaithfulι.preimageIso
      (NatIso.ofComponents
        (fun p => (Y.obj.obj a).obj.mapIso (eqToIso (intervalGrid_gridInterval p).symm))
        (by
          intro p q f
          change (Y.obj.obj a).obj.map f ≫ (Y.obj.obj a).obj.map _ =
            (Y.obj.obj a).obj.map _ ≫ (Y.obj.obj a).obj.map _
          simp only [← CategoryTheory.Functor.map_comp]
          congr 1))
  apply (IsRelativeArray B U (verticalDegree n) 0 j).fullyFaithfulι.preimageIso
  refine NatIso.ofComponents e (fun {a b} f => ?_)
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  change (Y.obj.map f).hom.app p ≫ (Y.obj.obj b).obj.map (eqToHom (intervalGrid_gridInterval p).symm) =
    (Y.obj.obj a).obj.map (eqToHom (intervalGrid_gridInterval p).symm) ≫
      (Y.obj.map f).hom.app (intervalGrid n (gridInterval n p))
  exact ((Y.obj.map f).hom.naturality (eqToHom (intervalGrid_gridInterval p).symm)).symm

variable (M : RelativeModels B U)

private lemma relative_cof (j : ℕ) :
    letI := relativeBiproducts B U j hU h0
    (M.source j).cofibrations =
      (fun _ _ f => ExactStructureData.IsFirstLeg (relativeExact B U j hU h0).IsConflation f) := by
  rw [(M.source_model j).2.1]
  funext X Y f
  apply propext
  constructor <;> rintro ⟨Z, g, z, h⟩
  · exact ⟨Z, g, z, (pointwise_iff B (Rel B U _) _).2 h⟩
  · exact ⟨Z, g, z, (pointwise_iff B (Rel B U _) _).1 h⟩

private def relativeToArray (n j : ℕ) :
    S (M.source j) n ⥤ RelativeArray B U (verticalDegree n) 0 j where
  obj X :=
    letI := relativeBiproducts B U j hU h0
    transposeRelative X.obj ((exactDiagram_relative_iff hU h0 _).1
      ((KTheoryFoundations.RelativeFlags.chosen_zero_flags (relativeExact B U j hU h0)
        (M.source j) n (relative_cof hU h0 M j) _ X.property.1).2 X.property))
  map f := transposeRelativeMap f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

private def relativeToArrayFullyFaithful (n j : ℕ) :
    (relativeToArray hU h0 M n j).FullyFaithful where
  preimage {X Y} f := ⟨untransposeRelativeMap f⟩
  preimage_map _ := rfl
  map_preimage f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext a
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    exact eq_of_heq (by
      change HEq ((f.hom.app a).hom.app (intervalGrid n (gridInterval n p)))
        ((f.hom.app a).hom.app p)
      exact congrArgHEq (f.hom.app a).hom.app (intervalGrid_gridInterval p))

private theorem relativeToArrayEssSurj (n j : ℕ) :
    (relativeToArray hU h0 M n j).EssSurj := by
  constructor
  intro Y
  let := relativeBiproducts B U j hU h0
  let X := untransposeRelative Y
  have hX := untransposeRelative_exact hU h0 Y
  let Z := chosenDiagram (relativeExact B U j hU h0) (M.source j)
    (relative_cof hU h0 M j) X hX
  let e := Functor.isoWhiskerLeft X (normalizationNaturalIso (M.source j))
  let Y₀ := transposeRelative X ((exactDiagram_relative_iff hU h0 _).1 hX)
  let f : Y₀ ≅ (relativeToArray hU h0 M n j).obj Z :=
    { hom := transposeRelativeMap e.hom
      inv := transposeRelativeMap e.inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext
        ext a p
        exact congrArg ((relEval a).map) (e.hom_inv_id_app (gridInterval n p))
      inv_hom_id := by
        apply ObjectProperty.hom_ext
        ext a p
        exact congrArg ((relEval a).map) (e.inv_hom_id_app (gridInterval n p)) }
  exact ⟨Z, ⟨(transpose_untranspose_iso Y _ ≪≫ f).symm⟩⟩

private theorem relativeToArrayEquivalence (n j : ℕ) :
    (relativeToArray hU h0 M n j).IsEquivalence :=
  let ff := relativeToArrayFullyFaithful hU h0 M n j
  ⟨ff.faithful, ff.full, relativeToArrayEssSurj hU h0 M n j⟩

end Relative

section RowsAndRealization

private def isoFunctor {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    WideSubcategory (MorphismProperty.isomorphisms C) ⥤
      WideSubcategory (MorphismProperty.isomorphisms D) where
  obj X := ⟨F.obj X.obj⟩
  map f := ⟨F.map f.hom, by let := f.property; exact F.map_isIso f.hom⟩

private theorem isoFunctorEquivalence {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.IsEquivalence] : (isoFunctor F).IsEquivalence := by
  let g := CategoryTheory.Functor.FullyFaithful.ofFullyFaithful F
  let ff : (isoFunctor F).FullyFaithful :=
    { preimage := fun f => ⟨g.preimage f.hom, by
        have : IsIso f.hom := f.property
        have : IsIso (F.map (g.preimage f.hom)) := (g.map_preimage f.hom).symm ▸ inferInstance
        exact g.isIso_of_isIso_map _⟩
      map_preimage := fun f => WideSubcategory.hom_ext _ (g.map_preimage f.hom)
      preimage_map := fun f => WideSubcategory.hom_ext _ (g.preimage_map f.hom) }
  refine ⟨ff.faithful, ff.full, ⟨fun Y => ?_⟩⟩
  let e := F.objObjPreimageIso Y.obj
  exact ⟨⟨F.objPreimage Y.obj⟩, ⟨WideSubcategory.isoMk e e.isIso_hom e.isIso_inv⟩⟩

private theorem pointwiseIso {C : Type*} [Category* C] (W : WaldhausenStructure C)
    (hw : W.weakEquivalences = MorphismProperty.isomorphisms C) (n : ℕ) :
    isWeak (n := n) W = MorphismProperty.isomorphisms (S W n) := by
  funext X Y f
  apply propext
  change (∀ a, W.weakEquivalences (f.hom.app a)) ↔ IsIso f
  have he (a : Ar n) : W.weakEquivalences (f.hom.app a) ↔ IsIso (f.hom.app a) :=
    Iff.of_eq (congrArg (fun P : MorphismProperty C => P (f.hom.app a)) hw)
  exact (forall_congr' he).trans ((NatTrans.isIso_iff_isIso_app f.hom).symm.trans
    (isIso_iff_of_reflects_iso f (show ObjectProperty (Ar n ⥤ C) from IsSObject W).ι))

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  {B : ExactStructureData V} {U : ObjectProperty V}
  (hU : ExtensionClosed B U) (h0 : U (0 : V)) (L : VerticalConstruction.{u})
  (M : RelativeModels B U)

private theorem relativeStageIsos (n j : ℕ) :
    (L.stage (WaldhausenCat.of (M.source j)) n).weakEquivalences =
      MorphismProperty.isomorphisms (S (M.source j) n) :=
  (L.relative (WaldhausenCat.of (M.source j)) n).2.2.trans
    (pointwiseIso (M.source j) (M.source_model j).2.2 n)

private def relativeRowsComparison : actualRelativeRows L M ⟶ relativeRows B U where
  app p :=
    (changeWide (relativeStageIsos L M p.2.unop.len p.1.unop.len) ⋙
      isoFunctor (relativeToArray hU h0 M p.2.unop.len p.1.unop.len)).toCatHom
  naturality _ _ f := by
    rw [relativeRows_map]
    rfl

private theorem relativeRowsEquivalence (p : Degrees) :
    ((relativeRowsComparison hU h0 L M).app p).toFunctor.IsEquivalence := by
  change (changeWide (relativeStageIsos L M p.2.unop.len p.1.unop.len) ⋙
    isoFunctor (relativeToArray hU h0 M p.2.unop.len p.1.unop.len)).IsEquivalence
  let := changeWideEquivalence (relativeStageIsos L M p.2.unop.len p.1.unop.len)
  let := relativeToArrayEquivalence hU h0 M p.2.unop.len p.1.unop.len
  let := isoFunctorEquivalence (relativeToArray hU h0 M p.2.unop.len p.1.unop.len)
  infer_instance

private theorem nerveMapWeak {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) [F.IsEquivalence] :
    IsWeakEquivalence (realization.map (nerveFunctor.map F.toCatHom)).hom :=
  weakEquivalence_of_homotopyInverse _ (Topology.classifyingEquivalence F.asEquivalence)

private theorem stageNerveWeak {G H : SimplexCategoryᵒᵖ ⥤ Cat.{u,u}} (f : G ⟶ H)
    (hf : ∀ n, (f.app n).toFunctor.IsEquivalence) :
    IsWeakEquivalence (realization.map (stageNerveMap f)).hom := by
  apply Topology.bisimplicialWeakEquivalence
  left
  intro n
  let := hf n
  let e := (CategoryTheory.Functor.currying (C := SimplexCategoryᵒᵖ)
    (D := SimplexCategoryᵒᵖ) (E := Type u)).unitIso
  have h := congrArg (fun t => t.app n) (e.hom.naturality (Functor.whiskerRight f nerveFunctor))
  change (nerveFunctor.map (f.app n)) ≫ (e.app (H ⋙ nerveFunctor)).hom.app n =
    (e.app (G ⋙ nerveFunctor)).hom.app n ≫ _ at h
  exact weak_cancel_left (weak_iso ((e.app (G ⋙ nerveFunctor)).app n))
    (h ▸ weak_comp (nerveMapWeak (f.app n).toFunctor) (weak_iso ((e.app (H ⋙ nerveFunctor)).app n)))

/-- A comparison that is an equivalence in each categorical degree gives
a weak equivalence after realizing each vertical row. -/
theorem realizedRowsWeak {R T : Degrees ⥤ Cat.{u,u}} (f : R ⟶ T)
    (hf : ∀ p, (f.app p).toFunctor.IsEquivalence) (j : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((TopologyBisimplicialSpec.realizedRows.map (nerveOfRowsMap f)).app j).hom := by
  let ins : SimplexCategoryᵒᵖ ⥤ Degrees := ((Functor.const _).obj j).prod' (𝟭 _)
  let g := Functor.whiskerLeft ins f
  change IsWeakEquivalence (realization.map (stageNerveMap g)).hom
  exact stageNerveWeak g (fun n => hf (j, n))

private theorem relativeNerveWeak {R T : Degrees ⥤ Cat.{u,u}} (f : R ⟶ T)
    (hf : ∀ p, (f.app p).toFunctor.IsEquivalence) :
    IsWeakEquivalence (bisimplicialRealization.map (nerveOfRowsMap f)).hom :=
  Topology.bisimplicialWeakEquivalence _ (Or.inl (realizedRowsWeak f hf))

private theorem iteratedNerveWeak {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    (hf : IsWeakEquivalence (bisimplicialRealization.map f).hom) :
    IsWeakEquivalence (TopologyBisimplicialSpec.iteratedRealization.map f).hom := by
  obtain ⟨e, _⟩ := Topology.diagonalIteratedComparison.{u}
  have h := e.hom.naturality f
  have hh : TopologyBisimplicialSpec.iteratedRealization.map f =
      e.inv.app X ≫ bisimplicialRealization.map f ≫ e.hom.app Y := by
    rw [h, Iso.inv_hom_id_app_assoc]
  rw [hh]
  exact weakTop_comp (weakTop_iso (e.app X).symm) (weakTop_comp hf (weakTop_iso (e.app Y)))

private def makeComparison (W : WaldhausenStructure V)
    (hc : W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg B.IsConflation f)) :
    GridComparison L M W where
  relative := relativeRowsComparison hU h0 L M
  iso := ambientRows B M.ambient M.ambient_model.2.1 M.ambient_model.2.2 L
  weak := ambientRows B W hc rfl L
  relative_entries _ _ _ _ := rfl
  iso_entries _ _ _ := rfl
  weak_entries _ _ _ := rfl
  relative_equivalence := relativeRowsEquivalence hU h0 L M
  iso_equivalence := ambientRowsEquivalence B M.ambient M.ambient_model.2.1 M.ambient_model.2.2 L
  weak_equivalence := ambientRowsEquivalence B W hc rfl L
  relative_diagonal := relativeNerveWeak _ (relativeRowsEquivalence hU h0 L M)
  relative_realized := by
    let e := ((Functor.whiskeringRight _ _ _).obj realization).mapIso
      (actualRelativeRowsIso L M).symm
    exact weakTop_comp (weakTop_iso (simplicialSpaceRealization.mapIso e))
      (iteratedNerveWeak _ (relativeNerveWeak _ (relativeRowsEquivalence hU h0 L M)))
  iso_realized := stageNerveWeak _
    (ambientRowsEquivalence B M.ambient M.ambient_model.2.1 M.ambient_model.2.2 L)
  weak_realized := stageNerveWeak _ (ambientRowsEquivalence B W hc rfl L)

end RowsAndRealization

section Naturality

private theorem eqOfFaithfulPostcomp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D} (K : D ⥤ E) [K.Faithful] (hK : Function.Injective K.obj)
    (h : F ⋙ K = G ⋙ K) : F = G := by
  have ho (X : C) : F.obj X = G.obj X := hK (congrArg (fun H : C ⥤ E => H.obj X) h)
  have pull {X Y X' Y' : D} (hx : X = X') (hy : Y = Y')
      {f : X ⟶ Y} {g : X' ⟶ Y'} (hm : HEq (K.map f) (K.map g)) : HEq f g := by
    subst X'
    subst Y'
    exact heq_of_eq (K.map_injective (eq_of_heq hm))
  exact CategoryTheory.Functor.hext ho
    (fun X Y f => pull (ho X) (ho Y) (CategoryTheory.Functor.hcongr_hom h f))

private theorem fullSubcategoryObjInjective {C : Type*} [Category* C] (P : ObjectProperty C) :
    Function.Injective P.ι.obj := by
  intro ⟨X, hX⟩ ⟨Y, hY⟩ h
  cases h
  rfl

private theorem wideObjInjective {C : Type*} [Category* C] (P : MorphismProperty C)
    [P.IsMultiplicative] : Function.Injective (wideSubcategoryInclusion P).obj := by
  intro ⟨X⟩ ⟨Y⟩ h
  cases h
  rfl

variable {V V' : Type u} [Category.{u} V] [Category.{u} V'] [Preadditive V] [Preadditive V']
  [HasFiniteBiproducts V] [HasFiniteBiproducts V']
  {B : ExactStructureData V} {B' : ExactStructureData V'}
  {U : ObjectProperty V} {U' : ObjectProperty V'}
  {L : VerticalConstruction.{u}} {M : RelativeModels B U} {M' : RelativeModels B' U'}
  (hU : ExtensionClosed B U) (h0 : U (0 : V)) (hU' : ExtensionClosed B' U') (h0' : U' (0 : V'))
  {W : WaldhausenStructure V} {W' : WaldhausenStructure V'}
  (hc : W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg B.IsConflation f))
  (hc' : W'.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg B'.IsConflation f))

private def relativePostcompose (F : Entrywise B U W B' U' W') (j : ℕ) :
    Relative B U j ⥤ Relative B' U' j where
  obj X := ⟨X.obj ⋙ F.functor, F.exactDiagram X.property.1,
    fun a ha => F.quotient (X.property.2 a ha)⟩
  map f := ⟨Functor.whiskerRight f.hom F.functor⟩

private abbrev mapStage {X Y : WaldhausenCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    WideSubcategory (L.stage X n).weakEquivalences ⥤
      WideSubcategory (L.stage Y n).weakEquivalences :=
  (weakCategory.map ((L.simplicial.map f).app (op (SimplexCategory.mk n)))).toFunctor

private theorem relativeNatural (F : Entrywise B U W B' U' W')
    (fr : M.relative ⟶ M'.relative)
    (hr : ∀ n, (fr.app n).val ⋙ (Rel B' U' n.unop.len).ι =
      (Rel B U n.unop.len).ι ⋙ (Functor.whiskeringRight _ _ _).obj F.functor) :
    relativeRowsComparison hU h0 L M ≫ F.relativeRows =
      Functor.uncurry.map (Functor.whiskerRight fr (verticalStages L)) ≫
        relativeRowsComparison hU' h0' L M' := by
  apply NatTrans.ext
  funext p
  apply Cat.Hom.ext
  let K := (Rel B' U' p.1.unop.len).ι
  have : K.Faithful := (Rel B' U' p.1.unop.len).fullyFaithfulι.faithful
  have he : (fr.app p.1).val = relativePostcompose F p.1.unop.len :=
    eqOfFaithfulPostcomp K (fullSubcategoryObjInjective _) (hr p.1)
  have hStrict : Strict (WaldhausenCat.of (M.source p.1.unop.len))
      (WaldhausenCat.of (M'.source p.1.unop.len)) (relativePostcompose F p.1.unop.len) :=
    he ▸ (fr.app p.1).property
  have he' : fr.app p.1 = ⟨relativePostcompose F p.1.unop.len, hStrict⟩ := Subtype.ext he
  change _ = mapStage (L := L) (fr.app p.1) p.2.unop.len ⋙ _
  rw [he']
  rfl

private theorem comparisonNatural (F : Entrywise B U W B' U' W') :
    (makeComparison hU h0 L M W hc).Natural (makeComparison hU' h0' L M' W' hc') F := by
  intro fv fw fr hv hw hr
  refine ⟨relativeNatural hU h0 hU' h0' F fr hr, ?_, ?_⟩
  · cases F with
    | mk F hF hE hQ hW hZ =>
      obtain ⟨fv, hp⟩ := fv
      change fv = F at hv
      subst fv
      rfl
  · cases F with
    | mk F hF hE hQ hW hZ =>
      obtain ⟨fw, hp⟩ := fw
      change fw = F at hw
      subst fw
      rfl

private def weaken (hz : W.zero = M.ambient.zero) :
    WaldhausenCat.of M.ambient ⟶ WaldhausenCat.of W := by
  have hcof := M.ambient_model.2.1.trans hc.symm
  refine ⟨𝟭 V, ⟨?_, ?_, ?_, ?_⟩, hz.symm⟩
  · exact M.ambient.zeroIsZero
  · intro X Y f hf
    exact (congrArg (fun P : MorphismProperty V => P f) hcof).mp hf
  · intro X Y f hf
    exact W.isomorphisms_le_weakEquivalences f
      ((congrArg (fun P : MorphismProperty V => P f) M.ambient_model.2.2).mp hf)
  · intros
    assumption

private theorem comparisonChange (hz : W.zero = M.ambient.zero) :
    (makeComparison hU h0 L M W hc).Change := by
  refine ⟨weaken hc hz, rfl, ?_⟩
  unfold enlarge
  rw [show eqToHom (isoNerve_diagonal B) = 𝟙 _ from rfl, Category.id_comp]
  rfl

end Naturality

section Constants

private theorem zeroHEq {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X Y X' Y' : C} (hx : X = X') (hy : Y = Y') :
    HEq (0 : X ⟶ Y) (0 : X' ⟶ Y') := by cases hx; cases hy; rfl

private theorem natTransHEq {C D : Type*} [Category* C] [Category* D]
    {F G F' G' : C ⥤ D} (hF : F = F') (hG : G = G') {f : F ⟶ G} {g : F' ⟶ G'}
    (h : ∀ a, HEq (f.app a) (g.app a)) : HEq f g := by
  subst F'
  subst G'
  exact heq_of_eq (NatTrans.ext (funext fun a => eq_of_heq (h a)))

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  {B : ExactStructureData V} {U : ObjectProperty V}
  {L : VerticalConstruction.{u}} {M : RelativeModels B U}
  (hU : ExtensionClosed B U) (h0 : U (0 : V))
  {W : WaldhausenStructure V}
  (hc : W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg B.IsConflation f))
  (hz : W.zero = M.ambient.zero)

private abbrev forgetGrid {n : ℕ} :
    VerticalGrid B (verticalDegree n) 0 ⥤ (Index n ⥤ V) :=
  (IsVerticalGrid B (verticalDegree n) 0).ι

private def rectangle (n j : ℕ) :
    relativeRowCategory B U n j ⥤ (Ar (j + 1) × Index n ⥤ V) :=
  wideSubcategoryInclusion (arrayIsos B U (verticalDegree n) 0 j) ⋙
    (IsRelativeArray B U (verticalDegree n) 0 j).ι ⋙
    (Functor.whiskeringRight _ _ _).obj (forgetGrid (B := B)) ⋙ Functor.uncurry

private instance rectangleFaithful (n j : ℕ) : (rectangle (B := B) (U := U) n j).Faithful := by
  unfold rectangle
  infer_instance

private theorem rectangleObjInjective (n j : ℕ) :
    Function.Injective (rectangle (B := B) (U := U) n j).obj := by
  intro X Y h
  apply wideObjInjective _
  apply fullSubcategoryObjInjective _
  exact eqOfFaithfulPostcomp _ (fullSubcategoryObjInjective _)
    (CategoryTheory.Functor.uncurry_obj_injective h)

private def constantRectangles (n j : ℕ) (K : V ⥤ (Ar (j + 1) ⥤ V)) :
    WideSubcategory (L.stage (WaldhausenCat.of M.ambient) n).weakEquivalences ⥤
      (Ar (j + 1) × Index n ⥤ V) :=
  wideSubcategoryInclusion _ ⋙ (show ObjectProperty (Ar n ⥤ V) from IsSObject M.ambient).ι ⋙
    (Functor.whiskeringLeft _ _ _).obj (gridInterval n).toFunctor ⋙
    (Functor.whiskeringRight _ _ _).obj K ⋙ CategoryTheory.flipFunctor _ _ _ ⋙ Functor.uncurry

include hz in
private theorem comparisonConstants (P : Comparison B U W) :
    (makeComparison hU h0 L M W hc).Constants P := by
  apply NatTrans.ext
  funext p
  apply Cat.Hom.ext
  apply eqOfFaithfulPostcomp (rectangle p.2.unop.len p.1.unop.len)
    (rectangleObjInjective p.2.unop.len p.1.unop.len)
  change constantRectangles (L := L) (M := M) p.2.unop.len p.1.unop.len
      ((M.constantFlag p.1.unop.len).val ⋙ (Rel B U p.1.unop.len).ι) =
    ((ambientRows B M.ambient M.ambient_model.2.1 M.ambient_model.2.2 L).app p.2).toFunctor ⋙
      (P.constantRows.app p).toFunctor ⋙ rectangle _ _
  rw [M.constant_diagram]
  have hzero : W.zero = (0 : V) := hz.trans M.ambient_model.1
  let F := ((ambientRows B M.ambient M.ambient_model.2.1 M.ambient_model.2.2 L).app p.2).toFunctor
  have objEq (X : _) : (constantRectangles (L := L) (M := M) p.2.unop.len p.1.unop.len
      (constantDiagram p.1.unop.len)).obj X =
      (F ⋙ (P.constantRows.app p).toFunctor ⋙ rectangle _ _).obj X := by
    let Y := F.obj X
    obtain ⟨ho, hm, _⟩ := P.constantRows_spec p Y
    apply CategoryTheory.Functor.hext
    · rintro ⟨a, t⟩
      have e := ho a t
      change _ = ite (constantActive a = true) (X.obj.obj.obj (gridInterval _ t)) W.zero at e
      change stageObject (X.obj.obj.obj (gridInterval _ t)) (constantActive a) =
        (((P.constantRows.app p).toFunctor.obj Y).obj.obj.obj a).obj.obj t
      rw [e, hzero]
      cases constantActive a <;> rfl
    · rintro ⟨a, s⟩ ⟨b, t⟩ ⟨f, g⟩
      have e := hm a b f s t g
      change HEq (stageMap (𝟙 (X.obj.obj.obj (gridInterval _ s)))
          (constantActive a) (constantActive b) ≫
        stageMap (X.obj.obj.map ((gridInterval _).toFunctor.map g))
          (constantActive b) (constantActive b))
        ((((P.constantRows.app p).toFunctor.obj Y).obj.obj.map f).hom.app s ≫
          (((P.constantRows.app p).toFunctor.obj Y).obj.obj.obj b).obj.map g)
      cases ha : constantActive a <;> cases hb : constantActive b
      · refine HEq.trans ?_ (e.2 (Or.inl ha)).symm
        simp only [stageMap, zero_comp]
        apply zeroHEq <;> simp [ha, hb, hzero, stageObject]
      · refine HEq.trans ?_ (e.2 (Or.inl ha)).symm
        simp only [stageMap, zero_comp]
        apply zeroHEq <;> simp [ha, hb, hzero, stageObject]
        rfl
      · refine HEq.trans ?_ (e.2 (Or.inr hb)).symm
        simp only [stageMap, zero_comp]
        apply zeroHEq <;> simp [ha, hb, hzero, stageObject]
        rfl
      · simp only [stageMap]
        exact (heq_of_eq (Category.id_comp (X.obj.obj.map ((gridInterval _).toFunctor.map g)))).trans
          (e.1 ha hb).symm
  apply CategoryTheory.Functor.hext objEq
  intro X X' f
  obtain ⟨_, _, hf⟩ := P.constantRows_spec p (F.obj X)
  apply natTransHEq (objEq X) (objEq X')
  rintro ⟨a,t⟩
  have e := hf (F.obj X') (F.map f) a t
  change HEq (stageMap (f.hom.hom.app (gridInterval _ t)) (constantActive a) (constantActive a))
    ((((P.constantRows.app p).toFunctor.map (F.map f)).hom.hom.app a).hom.app t)
  cases ha : constantActive a
  · refine HEq.trans ?_ (e.2 ha).symm
    simp only [stageMap]
    exact zeroHEq hzero.symm hzero.symm
  · simp only [stageMap]
    exact (e.1 ha).symm

end Constants

section Bounded

open KTheoryFoundations.BoundedComplexes

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructureData E} {i : E ⥤ A}
  [i.Additive] {a : Bool} [HasFiniteBiproducts (Complexes i none a)]

private theorem acyclicExtension (h : Embedding D i) (B : ExactStructureData (Complexes i none a))
    (hB : B.IsConflation = conflations D) : ExtensionClosed B (acyclicObjects i a) := by
  intro S hS h₁ h₃
  exact KTheoryFoundations.BoundedComplexes.acyclic_of_conflation h S
    ((congrArg (fun P => P S) hB).mp hS) h₁ h₃

omit [HasFiniteBiproducts (Complexes i none a)] in
private theorem acyclicZero : acyclicObjects i a (0 : Complexes i none a) :=
  HomologicalComplex.acyclic_of_isZero _ ((inclusion i none a).map_isZero (isZero_zero _))

end Bounded

/-- Conditional comparison for the actual first S-realizations. The supplied
cylinder family determines the constant-flag map in the target grids. -/
theorem comparison_conditional
    (cylinder : NaturalBoundedComparison.{u,u,u',v'}) : Specs.LocalizationSGrid.Statement.{u,u',v'} := by
  obtain ⟨P, hP⟩ := cylinder
  intro L
  refine ⟨?_, ?_⟩
  · intro E _ _ _ A _ _ D i h a
    letI := h.additive
    intro _ B hB M W hW hc hz
    exact makeComparison (acyclicExtension h B hB) acyclicZero L M W hc
  · intro E E' _ _ _ _ _ _ A A' _ _ _ _ D D' i i' h h' a a'
    let := h.additive
    let := h'.additive
    intro _ _ B B' hB hB' M M' W W' hW hW' hc hc' hz hz'
    dsimp only
    refine ⟨⟨P h a B hB W hW⟩, ?_, comparisonChange _ _ hc hz, ?_⟩
    · intro C
      exact comparisonConstants _ _ hc hz C
    · intro F
      exact comparisonNatural _ _ _ _ hc hc' F



end KTheoryFoundations.Complexes.LocalizationSGrid

universe v8_closure_49e7b38ccf9baca0_u0 v8_closure_49e7b38ccf9baca0_u1 v8_closure_49e7b38ccf9baca0_u2
theorem _root_.«KTheoryFoundations».«Complexes».«LocalizationSGrid».«comparison» : _root_.«KTheoryFoundations».«Specs».«LocalizationSGrid».«Statement».{v8_closure_49e7b38ccf9baca0_u0, v8_closure_49e7b38ccf9baca0_u1, v8_closure_49e7b38ccf9baca0_u2} :=
  @_root_.«KTheoryFoundations».«Complexes».«LocalizationSGrid».«comparison_conditional».{v8_closure_49e7b38ccf9baca0_u0, v8_closure_49e7b38ccf9baca0_u1, v8_closure_49e7b38ccf9baca0_u2} (@_root_.«KTheoryFoundations».«Complexes».«LocalizationCylinderNerves».«naturalBoundedComparison».{v8_closure_49e7b38ccf9baca0_u0, v8_closure_49e7b38ccf9baca0_u0, v8_closure_49e7b38ccf9baca0_u1, v8_closure_49e7b38ccf9baca0_u2})
