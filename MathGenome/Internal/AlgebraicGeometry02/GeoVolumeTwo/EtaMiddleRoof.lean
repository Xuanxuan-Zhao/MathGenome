import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaMiddleRoof
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCechCup
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup HomologicalComplex AlgebraicTopology SimplexCategory
open scoped Simplicial
open Functor.OplaxMonoidal Opposite
universe u
noncomputable section
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.EtaMiddleRoof
open _root_.GeoVolumeTwo.Etale.CechCup
open DerivedCategory.Plus
attribute [local instance] Cech.coproducts


section
variable (X : Scheme.{u}) (R : Type u) [Field R]
  {W : X.Etale} {ι : Type u} (V : ι → Over W)
local notation "D" => ModSheaf X R

/-- From the cochain identity on one nerve, compare the two roofs by
uniqueness after precomposition with the augmentation. -/
lemma liftRoof (hc : Specs.GeoVolumeTwo.EtaCechCup.comparison X R V) (hd : Specs.GeoVolumeTwo.EtaCechCup.connecting X R V)
    [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [(constantMod X R).Additive]
    (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
    (s : ∀ i, gen D i ≅ (Derived.derive (constantMod X R)).obj (generator R i))
    (hnat : Specs.GeoVolumeTwo.EtaCechCup.globalNatural X R b s)
    (hcon : Specs.GeoVolumeTwo.EtaCechCup.globalConnecting X R b s)
    (E : ShortComplex D) (h : E.ShortExact)
    (n : ℕ) {x : (P R V).X n ⟶ E.X₃} {hx : Closed (P R V) n x}
    {a : Class R E.X₃ n} (ha : CechCup.Represents R V n x hx a)
    {y : (P R V).X n ⟶ E.X₂} (hy : y ≫ E.g = x)
    {Z : D} (k : Z ⟶ E.X₁) {z : (P R V).X (n+1) ⟶ Z} {hz : Closed (P R V) (n+1) z}
    {c : Class R Z (n+1)} (hrep : CechCup.Represents R V (n+1) z hz c)
    (eq : (z ≫ k) ≫ E.f = (P R V).d (n+1) n ≫ y) :
    ((Derived.H (ModuleCat.{u} R) X (n+1)).map k).hom (globalClass R b s c) =
      ((H R 0).homologySequenceδ
        ((Derived.RGamma (ModuleCat.{u} R) X).mapTriangle.obj (Derived.triangle h))
        n (n+1 : ℤ) rfl).hom (globalClass R b s a) := by
  have mf : Mono E.f := h.mono_f
  obtain ⟨d,hd'⟩ := (hd _ h n).1.exists
  obtain ⟨z',hz',he,hr⟩ := (hd _ h n).2 d hd' x hx a ha y hy
  have : z' = z ≫ k := (cancel_mono E.f).mp (he.trans eq.symm)
  subst z'
  obtain ⟨hzk,hc'⟩ := (hc.2.2 (n+1) Z z hz).2 c hrep E.X₁ k
  have heq := (hc.2.2 (n+1) E.X₁ (z ≫ k) hzk).1.unique hc' hr
  exact (hnat (n+1) Z E.X₁ k c).trans
    ((congrArg (globalClass R b s (A := E.X₁) (n := n+1)) heq).trans
      (hcon E h n d hd' a).symm)
end


private lemma cancelMap {R : Type u} [Field R] {C : Type*} [Category* C]
    (F : C ⥤ ModuleCat.{u} R) {A B : C} (f : A ⟶ B) (hf : IsIso f)
    {x y : F.obj A} (h : (F.map f).hom x = (F.map f).hom y) : x = y :=
  (ModuleCat.mono_iff_injective (F.map f)).mp inferInstance h

section
variable (X : Scheme.{u}) (R : Type u) [Field R]
local notation "D" => ModSheaf X R
variable [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
  [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
  (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)) [(constantMod X R).Additive]
  (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
  (e : (Derived.derive (constantMod X R)).prod (Derived.derive (constantMod X R)) ⋙
    T.derived ≅ S.derived ⋙ Derived.derive (constantMod X R))
  (s : ∀ i, gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (generator R i))

lemma productUnique (hp : Specs.GeoVolumeTwo.EtaCechCup.globalProduct X R S T b e s)
    (A B : D) (p q : ℕ) (a : Class R A p) (a' : Class R B q) (c : Class R (A ⊗ B) (p+q))
    (hm : c ≫ targetMap T A B p q (p+q) rfl = Classes.multiply T a a')
    (z : (Derived.H (ModuleCat.{u} R) X (p+q)).obj (A ⊗ B))
    (hz : ((H R (↑(p+q) : ℤ)).map
        ((Derived.RGamma (ModuleCat.{u} R) X).map (targetMap T A B 0 0 0 rfl))).hom
          z =
        Classes.recast R (Nat.cast_add (R := ℤ) p q)
          (K := (Derived.RGamma (ModuleCat.{u} R) X).obj
            (T.derived.obj ((singleFunctor D 0).obj A, (singleFunctor D 0).obj B)))
          (evalPlus R (p+q : ℤ) (cupHom R S (pair b e b.counit b.counit) p q
            (globalHom R b s a) (globalHom R b s a')))) :
    z = globalClass R b s c :=
  cancelMap (Derived.RGamma (ModuleCat.{u} R) X ⋙ H R (↑(p+q) : ℤ))
    (targetMap T A B 0 0 0 rfl) (hp A B).1
    (hz.trans ((hp A B).2 p q a a' c hm).symm)
end

theorem assemble (cc : Specs.GeoVolumeTwo.EtaCechCup.cechCup.{u}) :
    Specs.GeoVolumeTwo.EtaMiddleRoof.result.{u} := by
  intro X R _ _ _ _ _ _ S T _ b e s w hn hw laws U ht ι V hv
    A L f g zero h x y hx hy a a' ha ha' v hvy heq z hz
  have roofs := cc.1 X R ht V hv
  have gl := cc.2 X R S T b e s w hn hw laws
  have hp := roofs.2.2 T 1 1 2 rfl _ A x y hx hy a a' ha ha'
  let c := hp.choose_spec.choose
  have hrep := hp.choose_spec.choose_spec.1
  have hmul := hp.choose_spec.choose_spec.2
  have hz' := productUnique X R S T b e s gl.2.2 _ A 1 1 a a' c hmul z hz
  have hr := liftRoof X R V roofs.1 roofs.2.1 b s gl.1 gl.2.1
    (ShortComplex.mk f g zero) h 1 ha' hvy (λ_ A).hom hrep heq.symm
  exact (congrArg (((Derived.H (ModuleCat.{u} R) X 2).map (λ_ A).hom).hom) hz').trans hr

/-- The lift coboundary computes the cup for every class satisfying the tensor comparison. -/
theorem result : Specs.GeoVolumeTwo.EtaMiddleRoof.result.{u} :=
  assemble GeoVolumeTwo.EtaCechCup.cechCup

end GeoVolumeTwo.EtaMiddleRoof
