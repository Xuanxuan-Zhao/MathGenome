import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPullTensorExchange
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory MonoidalCategory GeoVolumeTwo.Etale
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Category
open Specs.GeoVolumeTwo.EtaCup.Exchange
universe u
noncomputable section
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] GeoVolumeTwo.Etale.tensorW Sheaf.monoidalCategory Sheaf.symmetricCategory
namespace GeoVolumeTwo.EtaCup.Exchange

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F H : C ⥤ D} {G J : D ⥤ C} [F.Monoidal] [H.Monoidal] [G.LaxMonoidal] [J.LaxMonoidal]
  (a : F ⊣ G) (b : H ⊣ J) [a.IsMonoidal] [b.IsMonoidal]

private lemma mateTensor (e : G ≅ J)
    (h : ∀ U V, μ G U V ≫ e.hom.app (U ⊗ V) =
      (e.hom.app U ⊗ₘ e.hom.app V) ≫ μ J U V) (X Y : C) :
    let t := ((conjugateIsoEquiv a b).symm e).hom
    μ H X Y ≫ t.app (X ⊗ Y) = (t.app X ⊗ₘ t.app Y) ≫ μ F X Y := by
  let t := (conjugateEquiv a b).symm e.hom
  change μ H X Y ≫ t.app (X ⊗ Y) = (t.app X ⊗ₘ t.app Y) ≫ μ F X Y
  have ht (U : C) : b.unit.app U ≫ J.map (t.app U) =
      a.unit.app U ≫ e.hom.app (F.obj U) := (unit_conjugateEquiv_symm a b e.hom U).symm
  rw [← cancel_epi (δ H X Y), ← cancel_mono (δ F X Y), δ_μ_assoc,
    assoc, assoc, μ_δ, comp_id]
  apply (b.homEquiv _ _).injective
  rw [b.homEquiv_unit, b.homEquiv_unit, J.map_comp, J.map_comp, ← assoc, ht,
    assoc, ← e.hom.naturality, ← assoc, a.unit_app_tensor_comp_map_δ, assoc, h,
    b.unit_app_tensor_comp_map_δ_assoc, ← μ_natural,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ht, ht]

include a in
private lemma tensorExt [G.Full] [G.Faithful] {X Y Z : D} {f g : X ⊗ Y ⟶ Z}
    (h : μ G X Y ≫ G.map f = μ G X Y ≫ G.map g) : f = g := by
  have he := congrArg (a.homEquiv _ _).symm h
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, assoc,
    a.counit_naturality, a.map_μ_comp_counit_app_tensor_assoc] at he
  exact (cancel_epi _).mp ((cancel_epi _).mp he)
end

open private presheafPullMonoidal from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
variable (R : Type u) [Field R] [Finite R] [∀ U : Scheme.{u}, EnoughInjectives (ModSheaf U R)]
  (c : continuousChange.{u}) (s : Derived.System (ModuleCat.{u} R) c)

theorem descends : Descends R c s (fun g => Pull.inverseMonoidal R c g (s.adj g)) := by
  intro X Y g
  let L := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} R)
  let F := inverseImage (ModuleCat.{u} R) g
  let a := (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} R)).comp (s.adj g)
  let M := presheafPullMonoidal R g (L ⋙ F) a
  let : Localization.Lifting L Y.smallEtaleTopology.W (L ⋙ F) F := ⟨Iso.refl _⟩
  let N : F.Monoidal := Pull.inverseMonoidal R c g (s.adj g)
  let : (L ⋙ F).LaxMonoidal := M.toLaxMonoidal
  let : (L ⋙ F).OplaxMonoidal := M.toOplaxMonoidal
  dsimp only
  intro U V
  have eq := Localization.Monoidal.functorMonoidalOfComp_μ L Y.smallEtaleTopology.W F (L ⋙ F) U V
  change μ F (L.obj U) (L.obj V) =
    (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (L ⋙ F) U V ≫ 𝟙 _ ≫ F.map (δ L U V) at eq
  rw [tensorHom_id, id_whiskerRight, id_comp, id_comp] at eq
  change F.map (δ L U V) ≫ δ F (L.obj U) (L.obj V) = δ (L ⋙ F) U V
  rw [← cancel_epi (μ (L ⋙ F) U V), ← assoc, ← eq, μ_δ, μ_δ]
  rfl

variable (m : Choices R) (hm : Descends R c s m)
private lemma viaUnit {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} {G : D ⥤ C}
    [G.LaxMonoidal] (b : F ⊣ G) (U V : D) :
    μ G U V = b.unit.app _ ≫ G.map
      ((b.homEquiv _ _).symm ((b.unit.app (G.obj U) ⊗ₘ b.unit.app (G.obj V)) ≫
        μ G _ _) ≫ (b.counit.app U ⊗ₘ b.counit.app V)) := by
  let := b.leftAdjointOplaxMonoidal
  exact Adjunction.IsMonoidal.leftAdjoint_μ (adj := b) U V

private abbrev inc (X : Scheme.{u}) := sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} R)
private abbrev res {X Y : Scheme.{u}} (g : X ⟶ Y) :=
  (Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj (change g).op

local instance incLax (X : Scheme.{u}) : (inc R X).LaxMonoidal :=
  (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} R)).rightAdjointLaxMonoidal

private abbrev pushLax {X Y : Scheme.{u}} (g : X ⟶ Y) : (direct (ModuleCat.{u} R) c g).LaxMonoidal :=
  let := m g
  (s.adj g).rightAdjointLaxMonoidal

include hm in
private lemma pushFormula {X Y : Scheme.{u}} (g : X ⟶ Y) (U V : ModSheaf X R) :
    letI := pushLax R c s m g
    μ (direct (ModuleCat.{u} R) c g ⋙ inc R Y) U V = μ (inc R X ⋙ res R g) U V := by
  let := m g
  let := pushLax R c s m g
  let L := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} R)
  let F := inverseImage (ModuleCat.{u} R) g
  let a := (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} R)).comp (s.adj g)
  let b : L ⋙ F ⊣ inc R X ⋙ res R g := a
  have h₁ := Adjunction.IsMonoidal.leftAdjoint_μ (adj := a) U V
  have h₂ : μ (inc R X ⋙ res R g) U V =
      b.unit.app _ ≫ (inc R X ⋙ res R g).map
        (δ (L ⋙ F) _ _ ≫ (b.counit.app U ⊗ₘ b.counit.app V)) := by
    rw [hm g]
    exact viaUnit b U V
  exact h₁.trans h₂.symm

include hm in
private lemma pushOne {X Y : Scheme.{u}} (g : X ⟶ Y) (U V : ModSheaf X R) :
    letI := pushLax R c s m g
    let G := direct (ModuleCat.{u} R) c g
    μ (inc R Y) (G.obj U) (G.obj V) ≫ (inc R Y).map (μ G U V) =
      (res R g).map (μ (inc R X) U V) := by
  have h := pushFormula R c s m hm g U V
  rw [comp_μ, comp_μ] at h
  exact h.trans (id_comp _)

include hm in
private lemma pushTwo {B Z Y : Scheme.{u}} (r : B ⟶ Z) (q : Z ⟶ Y) (U V : ModSheaf B R) :
    letI := pushLax R c s m r
    letI := pushLax R c s m q
    let G := direct (ModuleCat.{u} R) c r ⋙ direct (ModuleCat.{u} R) c q
    μ (inc R Y) (G.obj U) (G.obj V) ≫ (inc R Y).map (μ G U V) =
      (res R q).map ((res R r).map (μ (inc R B) U V)) := by
  let := pushLax R c s m r
  let := pushLax R c s m q
  dsimp only [Functor.comp_obj]
  rw [comp_μ, Functor.map_comp, ← assoc, pushOne R c s m hm q,
    ← pushOne R c s m hm r, Functor.map_comp]
  rfl

private lemma component {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
    {U V W : C ⥤ D} (k : U ⊗ V ⟶ W) {x y z : C} (i : x ⟶ y) (j : y ⟶ z) :
    k.app x ≫ (𝟙 _ ≫ W.map i) ≫ (W.map j ≫ 𝟙 _) =
      (((𝟙 _ ≫ U.map i) ≫ (U.map j ≫ 𝟙 _)) ⊗ₘ
       ((𝟙 _ ≫ V.map i) ≫ (V.map j ≫ 𝟙 _))) ≫ k.app z := by
  simp only [id_comp, comp_id, ← Functor.map_comp]
  exact (k.naturality (i ≫ j)).symm

include hm in
private lemma square {B Z S Y : Scheme.{u}} (r : B ⟶ Z) (q : Z ⟶ Y) (f : B ⟶ S) (y : S ⟶ Y)
    (w : r ≫ q = f ≫ y) (U V : ModSheaf B R) :
    let A := ModuleCat.{u} R
    letI := pushLax R c s m r
    letI := pushLax R c s m q
    letI := pushLax R c s m f
    letI := pushLax R c s m y
    let e := directComp A c r q _ rfl ≪≫ (directComp A c f y _ w).symm
    μ (direct A c r ⋙ direct A c q) U V ≫ e.hom.app (U ⊗ V) =
      (e.hom.app U ⊗ₘ e.hom.app V) ≫ μ (direct A c f ⋙ direct A c y) U V := by
  let := pushLax R c s m r
  let := pushLax R c s m q
  let := pushLax R c s m f
  let := pushLax R c s m y
  dsimp only
  apply tensorExt (G := inc R Y) (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} R))
  rw [Functor.map_comp, Functor.map_comp, ← assoc, pushTwo R c s m hm r q,
    ← μ_natural_assoc, pushTwo R c s m hm f y]
  apply NatTrans.ext
  funext T
  let i := (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) r q _ rfl).hom.app T.unop
  let j := (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f y _ w).inv.app T.unop
  exact component (U := U.obj) (V := V.obj) (μ (inc R B) U V) i.op j.op

include hm in
theorem tensorOfDescent : Tensor R c s m := by
  intro B Z S Y r q f y w X T
  let := m r
  let := m q
  let := m f
  let := m y
  let := pushLax R c s m r
  let := pushLax R c s m q
  let := pushLax R c s m f
  let := pushLax R c s m y
  exact mateTensor ((s.adj q).comp (s.adj r)) ((s.adj y).comp (s.adj f))
    (directComp (ModuleCat.{u} R) c r q _ rfl ≪≫ (directComp (ModuleCat.{u} R) c f y _ w).symm)
    (square R c s m hm r q f y w) X T

theorem pullTensorExchange :
    Tensor R c s (fun g => Pull.inverseMonoidal R c g (s.adj g)) :=
  tensorOfDescent R c s _ (descends R c s)

theorem exchange : Specs.GeoVolumeTwo.EtaCup.Exchange.exchange.{u} := by
  intro K _ _ _ d a
  exact ⟨⟨_, descends K d a⟩, tensorOfDescent K d a⟩

end GeoVolumeTwo.EtaCup.Exchange
