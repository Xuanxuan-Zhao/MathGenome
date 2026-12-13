import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCup
open CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale.Cup
open DerivedCategory.Plus Functor.LaxMonoidal Category HomologicalComplex
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace Specs.GeoVolumeTwo.EtaTensorInducedSquare
def square : Prop := ∀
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
    (N G : DerivedCategory.Plus A),
    mf.hom.app (Ly.obj N,Ly.obj G) ≫ Lf.map (my.hom.app (N,G)) ≫ τ.app (T.derived.obj (N,G)) =
      E.derived.map (X := (Lf.obj (Ly.obj N),Lf.obj (Ly.obj G)))
        (Y := (Lr.obj (Lq.obj N),Lr.obj (Lq.obj G))) (τ.app N,τ.app G) ≫
      mr.hom.app (Lq.obj N,Lq.obj G) ≫ Lr.map (mq.hom.app (N,G))
