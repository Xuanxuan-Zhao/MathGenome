import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTensorInducedSquare
open CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale.Cup
open DerivedCategory.Plus Functor.LaxMonoidal Category HomologicalComplex
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaTensorInducedSquare
namespace Coherence
open Category
section
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {S : A × A ⥤ A} {T : B × B ⥤ B} {U : C × C ⥤ C} {V : D × D ⥤ D}
    {F : A ⥤ B} {G : B ⥤ D} {H : A ⥤ C} {K : C ⥤ D}
    (a : F.prod F ⋙ T ≅ S ⋙ F) (b : G.prod G ⋙ V ≅ T ⋙ G)
    (c : H.prod H ⋙ U ≅ S ⋙ H) (d : K.prod K ⋙ V ≅ U ⋙ K)
    (t : F ⋙ G ⟶ H ⋙ K)

def MulAt (X Y : A) : Prop :=
  b.hom.app (F.obj X,F.obj Y) ≫ G.map (a.hom.app (X,Y)) ≫ t.app (S.obj (X,Y)) =
    V.map (X := (G.obj (F.obj X),G.obj (F.obj Y)))
      (Y := (K.obj (H.obj X),K.obj (H.obj Y))) (t.app X,t.app Y) ≫
    d.hom.app (H.obj X,H.obj Y) ≫ K.map (c.hom.app (X,Y))

lemma mulOfIso {X Y X' Y' : A} (h : MulAt a b c d t X Y) (i : X ≅ X') (j : Y ≅ Y') :
    MulAt a b c d t X' Y' := by
  let g : (X,Y) ⟶ (X',Y') := (i.hom,j.hom)
  have n := a.hom.naturality g
  have m := b.hom.naturality ((F.prod F).map g)
  have p := c.hom.naturality g
  have q := d.hom.naturality ((H.prod H).map g)
  have r := t.naturality (S.map g)
  simp only [Functor.comp_map] at n m p q r
  have : IsIso g := ⟨(i.inv,j.inv),Prod.ext i.hom_inv_id j.hom_inv_id,Prod.ext i.inv_hom_id j.inv_hom_id⟩
  unfold MulAt at *
  apply (cancel_epi (V.map ((G.prod G).map ((F.prod F).map g)))).mp
  erw [reassoc_of% m, ← G.map_comp_assoc,n,G.map_comp_assoc,r,reassoc_of% h,
    ← K.map_comp,← p,K.map_comp,← reassoc_of% q,← V.map_comp_assoc,← V.map_comp_assoc]
  apply congrArg (fun k => V.map k ≫ _)
  exact Prod.ext (t.naturality i.hom).symm (t.naturality j.hom).symm
end
end Coherence
open private ι_tensorAll from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation

section
variable {A : Type*} [Category* A]
def pairMap (V : A × A ⥤ A) {X Y Z W : A} (f : X ⟶ Z) (g : Y ⟶ W) :=
  V.map (X := (X,Y)) (Y := (Z,W)) (f,g)

@[reassoc]
lemma pair_comp (V : A × A ⥤ A) {X Y Z W M N : A}
    (f : X ⟶ Z) (g : Y ⟶ W) (h : Z ⟶ M) (k : W ⟶ N) :
    pairMap V f g ≫ pairMap V h k = pairMap V (f ≫ h) (g ≫ k) :=
  (V.map_comp (X := (X,Y)) (Y := (Z,W)) (Z := (M,N)) (f,g) (h,k)).symm

lemma pairIso (V : A × A ⥤ A) {X Y Z W : A} (f : X ⟶ Z) (g : Y ⟶ W)
    [IsIso f] [IsIso g] : IsIso (pairMap V f g) := by
  unfold pairMap
  have : IsIso (show (X,Y) ⟶ (Z,W) from (f,g)) :=
    ⟨(inv f,inv g),Prod.ext (IsIso.hom_inv_id f) (IsIso.hom_inv_id g),
      Prod.ext (IsIso.inv_hom_id f) (IsIso.inv_hom_id g)⟩
  infer_instance

variable [Abelian A] [MonoidalCategory A] [MonoidalPreadditive A] [HasCoproducts.{0} A]
    (T : Descent A) (X Y : CochainComplex.Plus A)

def inc (i j n : ℤ) (h : i+j=n) :
    X.obj.X i ⊗ Y.obj.X j ⟶ (T.bounded.obj (X,Y)).obj.X n :=
  ιTensorObj X.obj Y.obj i j n h ≫ (T.total.inv.app (X,Y)).f n

lemma inc_ext {Z : CochainComplex.Plus A} {f g : T.bounded.obj (X,Y) ⟶ Z}
    (h : ∀ i j n hij, inc T X Y i j n hij ≫ f.hom.f n =
      inc T X Y i j n hij ≫ g.hom.f n) : f = g := by
  apply ObjectProperty.hom_ext
  apply (cancel_epi (T.total.inv.app (X,Y))).mp
  ext n : 1
  apply mapBifunctor.hom_ext
  intro i j hij
  have p := h i j n hij
  simp only [inc, assoc, comp_f] at p ⊢
  exact p

@[reassoc]
lemma inc_map {Z W : CochainComplex.Plus A} (f : X ⟶ Z) (g : Y ⟶ W)
    (i j n : ℤ) (h : i+j=n) :
    inc T X Y i j n h ≫ (pairMap T.bounded f g).hom.f n =
      (f.hom.f i ⊗ₘ g.hom.f j) ≫ inc T Z W i j n h := by
  have p := T.total.inv.naturality (X := (X,Y)) (Y := (Z,W)) (f,g)
  unfold inc pairMap
  erw [assoc, ← comp_f, ← p, comp_f, ← assoc, ι_tensorAll, assoc]
  rfl

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] (S : Descent C)
    (Fy : A ⥤ C) [Fy.Additive] [Fy.Monoidal]
    (Ly : DerivedCategory.Plus A ⥤ DerivedCategory.Plus C)
    (ey : Q ⋙ Ly ≅ Fy.mapCochainComplexPlus ⋙ Q)
    (my : Ly.prod Ly ⋙ S.derived ≅ T.derived ⋙ Ly)
local notation "Ay" => Fy.mapCochainComplexPlus
/-- Express an induced comparison using the summands of the chosen bounded tensor. -/
lemma inducedAt (hy : Induced Fy T S (μ Fy) ey my) :
    ∃ w : S.bounded.obj ((Ay).obj X,(Ay).obj Y) ⟶ (Ay).obj (T.bounded.obj (X,Y)),
    (∀ i j n h, inc S ((Ay).obj X) ((Ay).obj Y) i j n h ≫ w.hom.f n =
      μ Fy (X.obj.X i) (Y.obj.X j) ≫ Fy.map (inc T X Y i j n h)) ∧
    pairMap S.derived (ey.inv.app X) (ey.inv.app Y) ≫ my.hom.app (Q.obj X,Q.obj Y) =
      S.comparison.hom.app ((Ay).obj X,(Ay).obj Y) ≫ Q.map w ≫
      ey.inv.app (T.bounded.obj (X,Y)) ≫ Ly.map (T.comparison.inv.app (X,Y)) := by
  obtain ⟨v,w,hv,hw,hm⟩ := hy X Y
  refine ⟨w.hom,?_,?_⟩
  · intro i j n h
    unfold inc
    erw [hw, assoc, ← comp_f, Iso.inv_hom_id_app_assoc, comp_f, ← assoc, hv,
      assoc, Fy.map_comp]
    rfl
  · erw [hm, ← S.derived.map_comp_assoc]
    have p : (show (Q.obj ((Ay).obj X),Q.obj ((Ay).obj Y)) ⟶
        (Ly.obj (Q.obj X),Ly.obj (Q.obj Y)) from (ey.inv.app X,ey.inv.app Y)) ≫
        (show (Ly.obj (Q.obj X),Ly.obj (Q.obj Y)) ⟶
          (Q.obj ((Ay).obj X),Q.obj ((Ay).obj Y)) from (ey.hom.app X,ey.hom.app Y)) =
        𝟙 (Q.obj ((Ay).obj X),Q.obj ((Ay).obj Y)) :=
      Prod.ext (ey.inv_hom_id_app X) (ey.inv_hom_id_app Y)
    erw [p, S.derived.map_id, id_comp]

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
    [MonoidalPreadditive D] [HasCoproducts.{0} D] (E : Descent D)
    (Ff : C ⥤ D) [Ff.Additive] [Ff.Monoidal]
    (Lf : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (ef : Q ⋙ Lf ≅ Ff.mapCochainComplexPlus ⋙ Q)
    (mf : Lf.prod Lf ⋙ E.derived ≅ S.derived ⋙ Lf)
local notation "Af" => Ff.mapCochainComplexPlus
local notation "P" => Fy.mapCochainComplexPlus ⋙ Ff.mapCochainComplexPlus

def comparisonInv (Z : CochainComplex.Plus A) :
    Q.obj ((P).obj Z) ⟶ Lf.obj (Ly.obj (Q.obj Z)) :=
  ef.inv.app ((Ay).obj Z) ≫ Lf.map (ey.inv.app Z)

/-- Combine the summand and localization formulas for two successive functors. -/
lemma compositeAt (hy : Induced Fy T S (μ Fy) ey my) (hf : Induced Ff S E (μ Ff) ef mf) :
    ∃ w : E.bounded.obj ((P).obj X,(P).obj Y) ⟶ (P).obj (T.bounded.obj (X,Y)),
    (∀ i j n h, inc E ((P).obj X) ((P).obj Y) i j n h ≫ w.hom.f n =
      μ Ff (Fy.obj (X.obj.X i)) (Fy.obj (Y.obj.X j)) ≫
      Ff.map (μ Fy (X.obj.X i) (Y.obj.X j)) ≫ Ff.map (Fy.map (inc T X Y i j n h))) ∧
    pairMap E.derived (comparisonInv Fy Ly ey Ff Lf ef X) (comparisonInv Fy Ly ey Ff Lf ef Y) ≫
      mf.hom.app (Ly.obj (Q.obj X),Ly.obj (Q.obj Y)) ≫
      Lf.map (my.hom.app (Q.obj X,Q.obj Y)) =
      E.comparison.hom.app ((P).obj X,(P).obj Y) ≫ Q.map w ≫
      comparisonInv Fy Ly ey Ff Lf ef (T.bounded.obj (X,Y)) ≫
      Lf.map (Ly.map (T.comparison.inv.app (X,Y))) := by
  obtain ⟨a,ha,da⟩ := inducedAt T X Y S Fy Ly ey my hy
  obtain ⟨b,hb,db⟩ := inducedAt S ((Ay).obj X) ((Ay).obj Y) E Ff Lf ef mf hf
  refine ⟨b ≫ (Af).map a,?_,?_⟩
  · intro i j n h
    change inc E ((Af).obj ((Ay).obj X)) ((Af).obj ((Ay).obj Y)) i j n h ≫
      (b.hom.f n ≫ Ff.map (a.hom.f n)) = _
    rw [← assoc, hb, assoc, ← Ff.map_comp, ha, Ff.map_comp]
    rfl
  · have p := mf.hom.naturality (X := (Q.obj ((Ay).obj X),Q.obj ((Ay).obj Y)))
      (Y := (Ly.obj (Q.obj X),Ly.obj (Q.obj Y))) (ey.inv.app X,ey.inv.app Y)
    have q := ef.inv.naturality a
    simp only [Functor.comp_map] at p q
    unfold comparisonInv
    erw [← pair_comp, assoc, reassoc_of% p, ← Lf.map_comp, da, ← assoc, db]
    simp only [assoc, Functor.map_comp]
    erw [← Lf.map_comp_assoc, Iso.inv_hom_id_app, Lf.map_id, id_comp,
      ← reassoc_of% q]
    rfl
end
/-- Tensor compatibility passes from the original square to its derived square. -/
theorem square
    {A B C D : Type*}
    [Category* A] [Abelian A] [MonoidalCategory A]
    [MonoidalPreadditive A] [HasCoproducts.{0} A]
    [Category* B] [Abelian B] [MonoidalCategory B]
    [MonoidalPreadditive B] [HasCoproducts.{0} B]
    [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C]
    [Category* D] [Abelian D] [MonoidalCategory D]
    [MonoidalPreadditive D] [HasCoproducts.{0} D]
    (T : Descent A) (U : Descent B) (S : Descent C) (E : Descent D)
    (Fy : A ⥤ C) [Fy.Additive] [Fy.Monoidal]
    (Ly : DerivedCategory.Plus A ⥤ DerivedCategory.Plus C)
    (ey : Q ⋙ Ly ≅ Fy.mapCochainComplexPlus ⋙ Q)
    (my : Ly.prod Ly ⋙ S.derived ≅ T.derived ⋙ Ly)
    (hy : Induced Fy T S (μ Fy) ey my)
    (Ff : C ⥤ D) [Ff.Additive] [Ff.Monoidal]
    (Lf : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (ef : Q ⋙ Lf ≅ Ff.mapCochainComplexPlus ⋙ Q)
    (mf : Lf.prod Lf ⋙ E.derived ≅ S.derived ⋙ Lf)
    (hf : Induced Ff S E (μ Ff) ef mf)
    (Fq : A ⥤ B) [Fq.Additive] [Fq.Monoidal]
    (Lq : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
    (eq : Q ⋙ Lq ≅ Fq.mapCochainComplexPlus ⋙ Q)
    (mq : Lq.prod Lq ⋙ U.derived ≅ T.derived ⋙ Lq)
    (hq : Induced Fq T U (μ Fq) eq mq)
    (Fr : B ⥤ D) [Fr.Additive] [Fr.Monoidal]
    (Lr : DerivedCategory.Plus B ⥤ DerivedCategory.Plus D)
    (er : Q ⋙ Lr ≅ Fr.mapCochainComplexPlus ⋙ Q)
    (mr : Lr.prod Lr ⋙ E.derived ≅ U.derived ⋙ Lr)
    (hr : Induced Fr U E (μ Fr) er mr)
    (t : Fy ⋙ Ff ⟶ Fq ⋙ Fr)
    (ht : ∀ X Y, μ Ff (Fy.obj X) (Fy.obj Y) ≫ Ff.map (μ Fy X Y) ≫ t.app (X ⊗ Y) =
      (t.app X ⊗ₘ t.app Y) ≫ μ Fr (Fq.obj X) (Fq.obj Y) ≫ Fr.map (μ Fq X Y))
    (τ : Ly ⋙ Lf ⟶ Lq ⋙ Lr)
    (hτ : ∀ X : CochainComplex.Plus A,
      ∃ tX : Ff.mapCochainComplexPlus.obj (Fy.mapCochainComplexPlus.obj X) ⟶
          Fr.mapCochainComplexPlus.obj (Fq.mapCochainComplexPlus.obj X),
        (∀ n, tX.hom.f n = t.app (X.obj.X n)) ∧
        ef.inv.app (Fy.mapCochainComplexPlus.obj X) ≫ Lf.map (ey.inv.app X) ≫ τ.app (Q.obj X) =
        Q.map tX ≫ er.inv.app (Fq.mapCochainComplexPlus.obj X) ≫ Lr.map (eq.inv.app X))
    (N G : DerivedCategory.Plus A) :
    mf.hom.app (Ly.obj N,Ly.obj G) ≫ Lf.map (my.hom.app (N,G)) ≫ τ.app (T.derived.obj (N,G)) =
      E.derived.map (X := (Lf.obj (Ly.obj N),Lf.obj (Ly.obj G)))
        (Y := (Lr.obj (Lq.obj N),Lr.obj (Lq.obj G))) (τ.app N,τ.app G) ≫
      mr.hom.app (Lq.obj N,Lq.obj G) ≫ Lr.map (mq.hom.app (N,G)) := by
  have := Localization.essSurj (Q (C := A)) (CochainComplex.Plus.quasiIso A)
  let X := Q.objPreimage N
  let Y := Q.objPreimage G
  refine Coherence.mulOfIso my mf mq mr τ (X := Q.obj X) (Y := Q.obj Y) ?_
    (Q.objObjPreimageIso N) (Q.objObjPreimageIso G)
  obtain ⟨a,ha,da⟩ := compositeAt T X Y S Fy Ly ey my E Ff Lf ef mf hy hf
  obtain ⟨b,hb,db⟩ := compositeAt T X Y U Fq Lq eq mq E Fr Lr er mr hq hr
  obtain ⟨x,hx,dx⟩ := hτ X
  obtain ⟨y,hy',dy⟩ := hτ Y
  obtain ⟨z,hz,dz⟩ := hτ (T.bounded.obj (X,Y))
  have hw : a ≫ z = pairMap E.bounded x y ≫ b := by
    apply inc_ext
    intro i j n h
    erw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      comp_f, comp_f, ← assoc, ha, hz, ← assoc (inc ..), inc_map, hx, hy', assoc, assoc, assoc, hb]
    have p := t.naturality (inc T X Y i j n h)
    simp only [Functor.comp_map] at p
    erw [p, reassoc_of% ht]
  let u := comparisonInv Fy Ly ey Ff Lf ef X
  let v := comparisonInv Fy Ly ey Ff Lf ef Y
  have iu : IsIso u := by unfold u comparisonInv; infer_instance
  have iv : IsIso v := by unfold v comparisonInv; infer_instance
  have p := τ.naturality (T.comparison.inv.app (X,Y))
  simp only [Functor.comp_map] at p
  have q := E.comparison.hom.naturality
    (X := (_, _)) (Y := (_, _)) (show (_,_) ⟶ (_,_) from (x,y))
  simp only [Functor.comp_map] at q
  unfold Coherence.MulAt
  have ip := pairIso E.derived u v
  apply (cancel_epi (pairMap E.derived u v)).mp
  unfold u v
  erw [reassoc_of% da, p, pair_comp_assoc]
  unfold comparisonInv
  simp only [assoc]
  erw [dx, dy, reassoc_of% dz, ← pair_comp_assoc, db, reassoc_of% q,
    ← Q.map_comp_assoc, hw, Q.map_comp_assoc]
  unfold comparisonInv
  erw [assoc]
  rfl

end GeoVolumeTwo.EtaTensorInducedSquare
