import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaMiddleNerve
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCechCup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsorCoh


open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.CechCup GeoVolumeTwo.Etale.Torsors
open AlgebraicTopology SimplexCategory Preadditive
open scoped Simplicial
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory Cech.coproducts
namespace GeoVolumeTwo.Etale.MiddleNerve

section
variable {X : Scheme.{u}} (R : Type u) [Field R] {A B : ModSheaf X R}

def onGenerator (W : X.Etale) (A : ModSheaf X R) :
    ((lin R X).obj (yoneda.obj W) ⟶ A) ≃ A.obj.obj (op W) :=
  ((EtaCech.freeAdj (ModuleCat.adj R) X).homEquiv (yoneda.obj W) A).trans yonedaEquiv

lemma onGenerator_apply (W : X.Etale) (x : (lin R X).obj (yoneda.obj W) ⟶ A) :
    onGenerator R W A x = x.hom.app (op W)
      ((toSheafify X.smallEtaleTopology (yoneda.obj W ⋙ ModuleCat.free R)).app (op W)
        (ModuleCat.freeMk (X := W ⟶ W) (𝟙 W))) := by
  rfl

lemma onGenerator_map {W Z : X.Etale} (f : W ⟶ Z) (x : (lin R X).obj (yoneda.obj Z) ⟶ A) :
    onGenerator R W A ((lin R X).map (yoneda.map f) ≫ x) =
      A.obj.map f.op (onGenerator R Z A x) := by
  let adj := EtaCech.freeAdj (ModuleCat.adj R) X
  change yonedaEquiv (adj.homEquiv _ _ ((lin R X).map (yoneda.map f) ≫ x)) = _
  rw [adj.homEquiv_naturality_left, ← yonedaEquiv_naturality]
  rfl

variable {W : X.Etale} {ι : Type u} (V : ι → Over W)

lemma values_eq {n : ℕ} (x : (P R V).X n ⟶ A) (z : Fin (n+1) → ι) :
    values R V x z = onGenerator R _ A (incl R V n z ≫ x) := rfl

lemma cochain_ext {n : ℕ} {x y : (P R V).X n ⟶ A}
    (h : ∀ z, values R V x z = values R V y z) : x = y := by
  apply Sigma.hom_ext
  intro z
  exact (onGenerator R _ A).injective (h z)

lemma cochain_of_values (n : ℕ)
    (v : ∀ z : Fin (n+1) → ι, A.obj.obj (op (Cech.intersection V n z))) :
    ∃ x : (P R V).X n ⟶ A, ∀ z, values R V x z = v z := by
  refine ⟨Sigma.desc (fun z => (onGenerator R _ A).symm (v z)), fun z => ?_⟩
  rw [values_eq]
  unfold incl
  erw [Sigma.ι_comp_desc, Equiv.apply_symm_apply]

end

open AlgebraicTopology SimplexCategory Preadditive
open scoped Simplicial
section
variable {X : Scheme.{u}} (R : Type u) [Field R] {A B : ModSheaf X R}
  {W : X.Etale} {ι : Type u} (V : ι → Over W)

lemma values_map {n : ℕ} (x : (P R V).X n ⟶ A) (g : A ⟶ B) (z : Fin (n+1) → ι) :
    values R V (x ≫ g) z = g.hom.app _ (values R V x z) := by
  simp only [values_eq]
  rw [← Category.assoc, onGenerator_apply, onGenerator_apply]
  rfl

lemma values_face {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (P R V).X m ⟶ A) (z : Fin (n+1) → ι) :
    values R V (n := n) ((N R V).left.map f.op ≫ x) z =
      A.obj.map (EtaCech.face V f.op z).left.op (values R V x (z ∘ f.toOrderHom)) := by
  have : (ModuleCat.free R).IsLeftAdjoint := (ModuleCat.adj R).isLeftAdjoint
  have hj : incl R V n z ≫ (N R V).left.map f.op =
      (lin R X).map (yoneda.map (EtaCech.face V f.op z).left) ≫ incl R V m (z ∘ f.toOrderHom) :=
    EtaCech.chain_ι V (ModuleCat.free R) f.op z
  simp only [values_eq]
  rw [← Category.assoc,hj,Category.assoc,onGenerator_map]
  rfl

lemma diff_one (x : (P R V).X 1 ⟶ A) :
    (P R V).d 2 1 ≫ x =
      ((N R V).left.map (δ (0 : Fin 3)).op ≫ x) -
      ((N R V).left.map (δ (1 : Fin 3)).op ≫ x) +
      ((N R V).left.map (δ (2 : Fin 3)).op ≫ x) := by
  have h : (P R V).d 2 1 =
      ∑ i : Fin 3, (-1:ℤ)^i.val • (N R V).left.map (δ i).op := by
    rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
    rfl
  rw [h, Fin.sum_univ_three]
  simp [sub_eq_add_neg,add_comp,neg_comp]

end
section
variable {X : Scheme.{u}} (R : Type u) [Field R] {A : ModSheaf X R}
  {W : X.Etale} {ι : Type u} (V : ι → Over W)

def edgeValues {n : ℕ} (z : Fin (n+1) → ι) :
    ((P R V).X n ⟶ A) →+ A.obj.obj (op (Cech.intersection V n z)) where
  toFun x := values R V x z
  map_zero' := by
    simp only [values_eq]
    rw [comp_zero,onGenerator_apply]
    rfl
  map_add' x y := by
    simp only [values_eq]
    rw [comp_add,onGenerator_apply,onGenerator_apply,onGenerator_apply]
    rfl

lemma faceProj {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (z : Fin (n+1) → ι) (j : Fin (m+1)) :
    (EtaCech.face V f.op z).left ≫ (Pi.π (V ∘ (z ∘ f.toOrderHom)) j).left =
      (Pi.π (V ∘ z) (f.toOrderHom j)).left := by
  exact congrArg Over.Hom.left (Pi.lift_comp_π
    (f := V ∘ (z ∘ f.toOrderHom)) (fun i => Pi.π (V ∘ z) (f.toOrderHom i)) j)

lemma values_d {x : (P R V).X 1 ⟶ A} (z : Fin 3 → ι) :
    values R V (n := 2) ((P R V).d 2 1 ≫ x) z =
    let e := fun i : Fin 3 => values R V (n := 2) ((N R V).left.map (δ i).op ≫ x) z
    e 0 - e 1 + e 2 := by
  rw [diff_one]
  change edgeValues R V (A := A) (n := 2) z (_ - _ + _) = _
  rw [map_add, map_sub]
  rfl
end


theorem commonCover : Specs.GeoVolumeTwo.EtaMiddleNerve.commonCover.{u} := by
  intro X B D T S
  let C : X.smallEtaleTopology.Cover (topObj X) := ⟨_, X.smallEtaleTopology.intersection_covering
    (T.localSections _) (S.localSections _)⟩
  have hc : Sieve.ofArrows (fun j : C.Arrow => j.Y) (fun j => j.f) ∈
      X.smallEtaleTopology (topObj X) := by
    apply X.smallEtaleTopology.superset_covering _ C.condition
    intro Y f hf
    exact Sieve.ofArrows_mk _ _ (⟨Y,f,hf⟩ : C.Arrow)
  have hu := (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mp hc
  have h (x : (topObj X).left) : ∃ j : C.Arrow, x ∈ Set.range j.f.left :=
    Set.mem_iUnion.mp (hu.ge (Set.mem_univ x))
  choose j hj using h
  refine ⟨_, fun x => Over.mk (j x).f, ?_, ⟨fun x => Classical.choice (j x).hf.1⟩,
    ⟨fun x => Classical.choice (j x).hf.2⟩⟩
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hj x⟩

section
variable {X : Scheme.{u}} {B : AbSheaf X} {ι : Type u}
  (V : ι → Over (topObj X)) (T : Torsor B) (s : ∀ j, Pts T (V j).left)

lemma restrict_difference (j k : ι) {Y Z : X.Etale} (f : Y ⟶ (V j).left)
    (g : Y ⟶ (V k).left) (p : Z ⟶ Y) :
    B.obj.map p.op (difference T V s j k Y f g) =
      difference T V s j k Z (p ≫ f) (p ≫ g) := by
  apply (T.principal (res T (p ≫ f) (s j))).injective
  dsimp only
  rw [EtaTorsorCoh.difference_act]
  simp only [res, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  rw [← T.restrict, EtaTorsorCoh.difference_act]

end

section
variable {X : Scheme.{u}} (R : Type u) [Field R] {ι : Type u}
  (V : ι → Over (topObj X)) {A : ModSheaf X R} {B : AbSheaf X}
  (i : (Coefficients.drop R X).obj A ≅ B) (T : Torsor B) (s : ∀ j, Pts T (V j).left)

abbrev sectionIso (Y : X.Etale) :=
  (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op Y)).mapIso i

lemma differences_exist :
    ∃ x : (P R V).X 1 ⟶ A, Differences R V i T s x := by
  let v (z : Fin 2 → ι) := difference T V s (z 0) (z 1) (Cech.intersection V 1 z)
    (Pi.π (V ∘ z) 0).left (Pi.π (V ∘ z) 1).left
  obtain ⟨x,h⟩ := cochain_of_values R V (A := A) 1
    (fun z => (sectionIso R i _).inv (v z))
  refine ⟨x,fun z => ?_⟩
  rw [h]
  let e := sectionIso R i (Cech.intersection V 1 z)
  change e.hom (e.inv (v z)) = v z
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]
  rfl

lemma differences_face {x : (P R V).X 1 ⟶ A} (h : Differences R V i T s x)
    (z : Fin 3 → ι) (f : ⦋1⦌ ⟶ ⦋2⦌) :
    i.hom.hom.app (op (Cech.intersection V 2 z))
      (values R V (n := 2) ((N R V).left.map f.op ≫ x) z) =
    difference T V s (z (f.toOrderHom 0)) (z (f.toOrderHom 1)) (Cech.intersection V 2 z)
      (Pi.π (V ∘ z) (f.toOrderHom 0)).left (Pi.π (V ∘ z) (f.toOrderHom 1)).left := by
  rw [values_face]
  let p := (EtaCech.face V f.op z).left
  change i.hom.hom.app _ (((Coefficients.drop R X).obj A).obj.map p.op
    (values R V x (z ∘ f.toOrderHom))) = _
  rw [← ConcreteCategory.comp_apply, i.hom.hom.naturality, ConcreteCategory.comp_apply]
  erw [h (z ∘ f.toOrderHom), restrict_difference]
  unfold p
  erw [faceProj V f z 0, faceProj V f z 1]
  rfl

lemma differences_closed {x : (P R V).X 1 ⟶ A} (h : Differences R V i T s x) :
    Closed (P R V) 1 x := by
  apply cochain_ext R V
  intro z
  have hz : values R V (A := A) (n := 2) 0 z = 0 := (edgeValues R V (A := A) (n := 2) z).map_zero
  rw [values_d, hz]
  let Y := Cech.intersection V 2 z
  let e := sectionIso R i Y
  apply (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
  dsimp only
  rw [map_add, map_sub, map_zero]
  change i.hom.hom.app (op Y) _ - i.hom.hom.app (op Y) _ + i.hom.hom.app (op Y) _ = 0
  rw [differences_face R V i T s h, differences_face R V i T s h, differences_face R V i T s h]
  have hc := EtaTorsorCoh.cocycle T (V := V) s (z 0) (z 1) (z 2) Y
    (Pi.π (V ∘ z) 0).left (Pi.π (V ∘ z) 1).left (Pi.π (V ∘ z) 2).left
  exact (show ∀ a b c : Sec B Y, a + b = c → b - c + a = 0 from by
    intro a b c hab
    rw [← hab]
    abel) _ _ _ hc
end

theorem represent : Specs.GeoVolumeTwo.EtaMiddleNerve.represent.{u} := by
  intro X R _ _ ι V hv A B i T s
  obtain ⟨x,h⟩ := differences_exist R V i T s
  have hx := differences_closed R V i T s h
  obtain ⟨a,ha⟩ := ((EtaCechCup.roofs X R (EtaCup.topTerminal X) V hv).1.2.2 1 A x hx).1.exists
  exact ⟨x,hx,a,h,ha⟩

end GeoVolumeTwo.Etale.MiddleNerve
