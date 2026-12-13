import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA08
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaRelativePull
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice
open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus GeoVolumeTwo.Etale.Derived.Low
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaRelativePull
section Raw
open EtaSlice
variable {C D E : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D] [Category.{u+1} E]
    [Abelian C] [Abelian D] [Abelian E]
    [EnoughInjectives C] [EnoughInjectives D]
    {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]

def raw (F : C ⥤ D) [F.Additive] (X : C) :
    one (F.obj X) ⟶ (derive F).obj (one X) :=
  Q.map (singleMove F X).inv ≫ F.rightDerivedFunctorPlusUnit.app (stalkComplex X)

lemma row_raw {L : D ⥤ C} [L.Additive] (a : L ⊣ F) (b : derive L ⊣ derive F)
    (hc : compatible a b) (X : C) :
    b.homEquiv _ _ ((onSingle L hc.1 _).hom ≫
      (singleFunctor _ 0).map (a.counit.app X)) = raw F X := by
  let m : stalkComplex (L.obj (F.obj X)) ⟶ stalkComplex X :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map (a.counit.app X))
  have := hc.1
  have hm : (EtaDerived.complexAdj a).homEquiv _ _
      ((singleMove L (F.obj X)).hom ≫ m) = (singleMove F X).inv := by
    apply ((EtaDerived.complexAdj a).homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
    apply (CochainComplex.plus C).ι.map_injective
    ext i
    by_cases hi : i = 0
    · subst i
      change (((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app (F.obj X)).f 0) ≫
          ((HomologicalComplex.single C (.up ℤ) 0).map (a.counit.app X)).f 0 =
        L.map (((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X).f 0) ≫ a.counit.app _
      simp [HomologicalComplex.single_map_f_self, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self, HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
      erw [Category.id_comp]
    · exact (L.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)).eq_of_src _ _
  change b.homEquiv _ _ ((_ ≫ Q.map (singleMove L (F.obj X)).hom) ≫ Q.map m) = _
  rw [Category.assoc, ← Q.map_comp]
  erw [adjOnComplex a b hc ((singleMove L (F.obj X)).hom ≫ m), hm]
  rfl

lemma raw_comp (e : F ⋙ G ≅ J) (X : C) :
    raw J X ≫ (comparison e).app (one X) =
    (singleFunctor _ 0).map (e.inv.app X) ≫ raw G (F.obj X) ≫
      (derive G).map (raw F X) := by
  let m : stalkComplex (J.obj X) ⟶ stalkComplex (G.obj (F.obj X)) :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor E 0).map (e.inv.app X))
  have hm : (singleMove J X).inv ≫ e.inv.mapCochainComplexPlus.app (stalkComplex X) =
      m ≫ (singleMove G (F.obj X)).inv ≫ G.mapCochainComplexPlus.map (singleMove F X).inv := by
    apply (CochainComplex.plus E).ι.map_injective
    ext i
    by_cases hi : i = 0
    · subst i
      change (((HomologicalComplex.singleMapHomologicalComplex J (.up ℤ) 0).inv.app X).f 0) ≫
          e.inv.app _ =
        ((HomologicalComplex.single E (.up ℤ) 0).map (e.inv.app X)).f 0 ≫
          (((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app (F.obj X)).f 0) ≫
            G.map (((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X).f 0)
      simp [HomologicalComplex.single_map_f_self, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
        HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
      erw [Category.id_comp, G.map_id, Category.id_comp]
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _
  unfold raw
  change (_ ≫ _) ≫ (comparison e).app (Q.obj (stalkComplex X)) = Q.map m ≫ _
  rw [Category.assoc, EtaDerived.comparison_app, ← Category.assoc, ← Q.map_comp, hm]
  simp only [Functor.map_comp, Category.assoc]
  erw [← G.rightDerivedFunctorPlusUnit.naturality_assoc (singleMove F X).inv]
  rfl
end Raw

open Etale.RelativePull Pretriangulated
variable {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
  {S X Y Z : Scheme.{u}}

lemma row_eq (r : Y ⟶ X) (G : AbSheaf Y) :
    row s r G = raw (direct AddCommGrpCat.{u} c r) G := by
  have := s.add r
  exact row_raw (s.adj r) (s.derivedAdj r) (s.law r) G

lemma row_comp (r : Y ⟶ X) (t : Z ⟶ Y) (l : Z ⟶ X) (h : l = t ≫ r)
    (H : AbSheaf Z) :
    (singleFunctor _ 0).map ((directComp AddCommGrpCat.{u} c t r l h).hom.app H) ≫ row s l H =
    row s r _ ≫ (push AddCommGrpCat.{u} c r).map (row s t H) ≫ (s.comp t r l h).hom.app (one H) := by
  apply (cancel_mono ((s.comp t r l h).inv.app (one H))).mp
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]
  rw [ row_eq, row_eq, row_eq]
  erw [raw_comp (directComp AddCommGrpCat.{u} c t r l h) H, ← Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

lemma leg_comp (r : Y ⟶ X) (t : Z ⟶ Y) (l : Z ⟶ X) (h : l = t ≫ r)
    {F : AbSheaf X} {G : AbSheaf Y} {H : AbSheaf Z}
    (φ : F ⟶ (direct AddCommGrpCat.{u} c r).obj G)
    (ψ : G ⟶ (direct AddCommGrpCat.{u} c t).obj H) :
    derivedLeg s l (φ ≫ (direct AddCommGrpCat.{u} c r).map ψ ≫ (directComp AddCommGrpCat.{u} c t r l h).hom.app H) =
      derivedLeg s r φ ≫ (push AddCommGrpCat.{u} c r).map (derivedLeg s t ψ) ≫
        (s.comp t r l h).hom.app (one H) := by
  unfold derivedLeg
  simp only [Functor.map_comp, Category.assoc, row_comp, reassoc_of% EtaLowEdge.rowNat s r ψ]

attribute [local instance] EtaLowEdge.fullOne EtaLowEdge.faithfulOne

lemma leg_square (r : Y ⟶ X) {F F' : AbSheaf X} {G G' : AbSheaf Y}
    (a : F ⟶ (direct AddCommGrpCat.{u} c r).obj G)
    (b : F' ⟶ (direct AddCommGrpCat.{u} c r).obj G')
    (i : F ⟶ F') (j : G ⟶ G') (w : a ≫ (direct AddCommGrpCat.{u} c r).map j = i ≫ b) :
    (singleFunctor _ 0).map i ≫ derivedLeg s r b =
      derivedLeg s r a ≫ (push AddCommGrpCat.{u} c r).map ((singleFunctor _ 0).map j) := by
  unfold derivedLeg
  rw [← Category.assoc, ← Functor.map_comp, ← w, Functor.map_comp, Category.assoc,
    EtaLowEdge.rowNat, Category.assoc]

lemma leg_triangle (r : Y ⟶ X) {B : ShortComplex (AbSheaf X)} {D : ShortComplex (AbSheaf Y)}
    (b : B.ShortExact) (d : D.ShortExact) (a : B ⟶ D.map (direct AddCommGrpCat.{u} c r)) :
    ∃ m : triangle b ⟶ (push AddCommGrpCat.{u} c r).mapTriangle.obj (triangle d),
      m.hom₁ = derivedLeg s r a.τ₁ ∧ m.hom₃ = derivedLeg s r a.τ₃ := by
  obtain ⟨v,hv,hw⟩ := complete_distinguished_triangle_morphism (triangle b)
    ((push AddCommGrpCat.{u} c r).mapTriangle.obj (triangle d))
    ((EtaDerived.exactness.{u,u+1} _).1 b)
    ((push AddCommGrpCat.{u} c r).map_distinguished _ ((EtaDerived.exactness.{u,u+1} _).1 d))
    (derivedLeg s r a.τ₁) (derivedLeg s r a.τ₂) (leg_square s r _ _ B.f D.f a.comm₁₂)
  refine ⟨⟨_,_,v,leg_square s r _ _ B.f D.f a.comm₁₂,hv,hw⟩,rfl,?_⟩
  change v = _
  obtain ⟨w,hw'⟩ := (EtaLowEdge.rowBij s r D.X₃ B.X₃).surjective v
  obtain ⟨z,hz⟩ := (singleFunctor _ 0).map_surjective w
  have eq : (singleFunctor _ 0).map B.g ≫ v =
      (singleFunctor _ 0).map B.g ≫ derivedLeg s r a.τ₃ :=
    hv.trans (leg_square s r _ _ B.g D.g a.comm₂₃).symm
  rw [← hw', ← hz] at eq ⊢
  unfold derivedLeg at eq ⊢
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp] at eq
  have := b.epi_g
  have e := (singleFunctor _ 0).map_injective ((EtaLowEdge.rowBij s r D.X₃ B.X₂).injective eq)
  rw [(cancel_epi B.g).mp e]

def conn (f : X ⟶ S) {B : ShortComplex (AbSheaf X)} (b : B.ShortExact) (n : ℕ) :
    (Rq (A := AddCommGrpCat.{u}) c f n).obj B.X₃ ⟶
    (Rq (A := AddCommGrpCat.{u}) c f (n+1)).obj B.X₁ :=
  (homologyFunctor _ 0).homologySequenceδ
    ((push AddCommGrpCat.{u} c f).mapTriangle.obj (triangle b)) n (n+1 : ℤ) rfl

lemma derived_delta (f : X ⟶ S) (r : Y ⟶ X) (k : Y ⟶ S) (h : k = r ≫ f)
    {B : ShortComplex (AbSheaf X)} {D : ShortComplex (AbSheaf Y)}
    (b : B.ShortExact) (d : D.ShortExact) (a : B ⟶ D.map (direct AddCommGrpCat.{u} c r))
    (n : ℕ) :
    conn f b n ≫ derivedTransition s f r k h a.τ₁ (n+1) =
      derivedTransition s f r k h a.τ₃ n ≫ conn k d n := by
  obtain ⟨m,h₁,h₃⟩ := leg_triangle s r b d a
  have := s.inj r
  have : NatTrans.CommShift (s.comp r f k h).symm.hom ℤ :=
    (EtaDerived.compIso (directComp AddCommGrpCat.{u} c r f k h)).2
  have := NatTrans.CommShift.of_iso_inv (s.comp r f k h).symm ℤ
  haveI : NatTrans.CommShift (s.comp r f k h).hom ℤ := this
  let p := (push AddCommGrpCat.{u} c f).mapTriangle.map m ≫
    (Functor.mapTriangleCompIso (push AddCommGrpCat.{u} c r) (push AddCommGrpCat.{u} c f)).inv.app (triangle d) ≫
    (Functor.mapTriangleIso (s.comp r f k h)).hom.app (triangle d)
  have e := (homologyFunctor _ 0).homologySequenceδ_naturality p (n : ℤ) _ rfl
  simp only [p, comp_hom₁, comp_hom₃, Functor.mapTriangle_map_hom₁,
    Functor.mapTriangle_map_hom₃, Functor.mapTriangleCompIso_inv_app_hom₁,
    Functor.mapTriangleCompIso_inv_app_hom₃, h₁, h₃] at e
  erw [Category.id_comp, Category.id_comp] at e
  exact e.symm

open Etale.Slice Continuity ETAA08
section
variable {C : Type*} [Category* C] [Abelian C]
    {B D E B' D' E' : C} {f : B ⟶ D} {g : D ⟶ E} {f' : B' ⟶ D'} {g' : D' ⟶ E'}
    {w : f ≫ g = 0} {w' : f' ≫ g' = 0}

lemma descendIso (h : (ShortComplex.mk f g w).Exact) (h' : (ShortComplex.mk f' g' w').Exact)
    [Epi g] [Epi g'] (i : B ≅ B') (j : D ≅ D') (e : f ≫ j.hom = i.hom ≫ f') :
    ∃ k : E ≅ E', g ≫ k.hom = j.hom ≫ g' := by
  haveI : Epi (ShortComplex.mk f g w).g := ‹Epi g›
  haveI : Epi (ShortComplex.mk f' g' w').g := ‹Epi g'›
  obtain ⟨a,ha⟩ := h.desc' (j.hom ≫ g') (by change f ≫ _ = _; rw [← Category.assoc,e,Category.assoc,w',comp_zero])
  obtain ⟨b,hb⟩ := h'.desc' (j.inv ≫ g) (by
    change f' ≫ _ = _
    rw [← Category.assoc, show f' ≫ j.inv = i.inv ≫ f by rw [Iso.eq_inv_comp, ← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id], Category.assoc,w,comp_zero])
  change g ≫ a = _ at ha
  change g' ≫ b = _ at hb
  refine ⟨⟨a,b,?_,?_⟩,ha⟩
  · rw [← cancel_epi g, ← Category.assoc, ha, Category.assoc, hb, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi g', ← Category.assoc, hb, Category.assoc, ha, Iso.inv_hom_id_assoc, Category.comp_id]
end

abbrev out (f : X ⟶ S) := EtaSlice.pre AddCommGrpCat.{u} f ⋙ EtaSlice.sh AddCommGrpCat.{u} S
abbrev left (f : X ⟶ S) (n : ℕ) := relative AddCommGrpCat.{u} f n ⋙ EtaSlice.sh AddCommGrpCat.{u} S
abbrev right (c : continuousChange.{u}) (f : X ⟶ S) (n : ℕ) :=
  Rq (A := AddCommGrpCat.{u}) c f n

def lc (f : X ⟶ S) {B : ShortComplex (AbSheaf X)} (b : B.ShortExact) (n : ℕ) :
    (left f n).obj B.X₃ ⟶ (left f (n+1)).obj B.X₁ :=
  (out f).map (boundary b n)

lemma lc_epi (f : X ⟶ S) (M : AbSheaf X) (n : ℕ) : Epi (lc f (ses M) n) := by
  have := boundary_epi (ses M) n (positive (inclusion AddCommGrpCat.{u} X) (Injective.under M) n)
  unfold lc
  exact (out f).map_epi _

lemma rc_epi (c : continuousChange.{u}) (f : X ⟶ S) (M : AbSheaf X) (n : ℕ) :
    Epi (conn (c := c) f (ses M) n) := by
  obtain ⟨w,e⟩ := ((EtaDerived.exactness.{u,u+1} (AbSheaf X)).2.2 _
    (push AddCommGrpCat.{u} c f) _ ((EtaDerived.exactness.{u,u+1} _).1 (ses M)) n).2.2
  exact e.epi_f ((positive (direct AddCommGrpCat.{u} c f) (Injective.under M) n).eq_of_tgt _ _)

lemma successor_app (f : X ⟶ S) (n : ℕ) (e : left f n ≅ right c f n) (M : AbSheaf X) :
    ∃ i : (left f (n+1)).obj M ≅ (right c f (n+1)).obj M,
      lc f (ses M) n ≫ i.hom = e.hom.app (resolution M).X₃ ≫ conn f (ses M) n := by
  obtain ⟨w,h⟩ := boundary_exact (ses M) n
  obtain ⟨v,k⟩ := ((EtaDerived.exactness.{u,u+1} (AbSheaf X)).2.2 _
    (push AddCommGrpCat.{u} c f) _ ((EtaDerived.exactness.{u,u+1} _).1 (ses M)) n).2.1
  have := lc_epi f M n
  have := rc_epi c f M n
  have := EtaDerived.additiveLex (EtaSlice.sh AddCommGrpCat.{u} S)
  exact descendIso (f := (left f n).map (resolution M).g) (g := lc f (ses M) n)
    (f' := (right c f n).map (resolution M).g) (g' := conn f (ses M) n)
    (w := by exact (ShortComplex.map (ShortComplex.mk _ _ w) (out f)).zero)
    (w' := v) (h.map (out f)) k (e.app _) (e.app _) (e.hom.naturality _)

lemma lc_nat (f : X ⟶ S) {B D : ShortComplex (AbSheaf X)} (b : B.ShortExact)
    (d : D.ShortExact) (a : B ⟶ D) (n : ℕ) :
    lc f b n ≫ (left f (n+1)).map a.τ₁ = (left f n).map a.τ₃ ≫ lc f d n := by
  exact (show (out f).map _ ≫ (out f).map _ = (out f).map _ ≫ (out f).map _ from
    by rw [← Functor.map_comp, ← Functor.map_comp, boundary_natural b d n a])

lemma rc_nat (f : X ⟶ S) {B D : ShortComplex (AbSheaf X)} (b : B.ShortExact)
    (d : D.ShortExact) (a : B ⟶ D) (n : ℕ) :
    conn f b n ≫ (right c f (n+1)).map a.τ₁ = (right c f n).map a.τ₃ ≫ conn f d n := by
  obtain ⟨m,h₁,_,h₃⟩ := (EtaDerived.exactness.{u,u+1} (AbSheaf X)).2.1 b d a
  have e := (homologyFunctor _ 0).homologySequenceδ_naturality
    ((push AddCommGrpCat.{u} c f).mapTriangle.map m) (n : ℤ) _ rfl
  simp only [Functor.mapTriangle_map_hom₃, Functor.mapTriangle_map_hom₁, h₁,h₃] at e
  exact e.symm

lemma successor_iso (f : X ⟶ S) (n : ℕ) (e : left f n ≅ right c f n) :
    ∃ i : left f (n+1) ≅ right c f (n+1), ∀ M,
      lc f (ses M) n ≫ i.hom.app M = e.hom.app (resolution M).X₃ ≫ conn f (ses M) n := by
  choose i hi using successor_app f n e
  suffices nat : ∀ {M N : AbSheaf X} (a : M ⟶ N),
      (left f (n+1)).map a ≫ (i N).hom = (i M).hom ≫ (right c f (n+1)).map a from
    ⟨NatIso.ofComponents i nat, hi⟩
  intro M N a
  have : Injective (resolution N).X₂ := inferInstanceAs (Injective (Injective.under N))
  obtain ⟨m,hm⟩ := extendMap (T := resolution N) (ses M) a
  have := lc_epi f M n
  rw [← hm, ← cancel_epi (lc f (ses M) n), ← Category.assoc, lc_nat f (ses M) (ses N) m,
    Category.assoc, hi, ← Category.assoc, e.hom.naturality, Category.assoc,
    ← Category.assoc (lc f (ses M) n), hi, Category.assoc, rc_nat f (ses M) (ses N) m]

variable (P : Pull AddCommGrpCat.{u} c)
open Opposite
lemma transition_app (f : X ⟶ S) (r : Y ⟶ X) (k : Y ⟶ S) (h : k = r ≫ f)
    {F : AbSheaf X} {G : AbSheaf Y} (a : F ⟶ (direct AddCommGrpCat.{u} c r).obj G)
    (n : ℕ) (U : S.Etale) :
    (classTransition P f r k h a n).app (op U) = along P a ((change f).obj U)
      ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
        r f k h).hom.app U) n := by
  change _ ≫ 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

abbrev norm (f : X ⟶ S) :=
  Functor.isoWhiskerRight (P.zero X) (EtaSlice.pre AddCommGrpCat.{u} f)

lemma cls_zero (f : X ⟶ S) (r : Y ⟶ X) (k : Y ⟶ S) (h : k = r ≫ f)
    {F : AbSheaf X} {G : AbSheaf Y} (a : F ⟶ (direct AddCommGrpCat.{u} c r).obj G) :
    classTransition P f r k h a 0 ≫ (norm P k).hom.app G =
      (norm P f).hom.app F ≫ ((direct AddCommGrpCat.{u} c f).map a ≫
        (directComp AddCommGrpCat.{u} c r f k h).hom.app G).hom := by
  apply NatTrans.ext
  funext U
  induction U using Opposite.rec with | op U =>
  let t := (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
    r f k h).hom.app U
  rw [NatTrans.comp_app, transition_app]
  unfold along
  have e := congrArg (fun v => v.app (op ((change f).obj U))) (P.base a)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at e
  change (_ ≫ ((classes AddCommGrpCat.{u} Y 0).obj G).map t.op) ≫ ((P.zero Y).hom.app G).app (op _) = _
  rw [Category.assoc, NatTrans.naturality, ← Category.assoc]
  erw [e, Category.assoc]
  simp only [directComp, Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousComp,
    Iso.trans_hom, Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app, Category.id_comp]
  rfl

lemma cls_delta (f : X ⟶ S) (r : Y ⟶ X) (k : Y ⟶ S) (h : k = r ≫ f)
    {B : ShortComplex (AbSheaf X)} {D : ShortComplex (AbSheaf Y)}
    (b : B.ShortExact) (d : D.ShortExact) (a : B ⟶ D.map (direct AddCommGrpCat.{u} c r))
    (n : ℕ) :
    (EtaSlice.pre AddCommGrpCat.{u} f).map (boundary b n) ≫ classTransition P f r k h a.τ₁ (n+1) =
      classTransition P f r k h a.τ₃ n ≫ (EtaSlice.pre AddCommGrpCat.{u} k).map (boundary d n) := by
  apply NatTrans.ext
  funext U
  induction U using Opposite.rec with | op U =>
  rw [NatTrans.comp_app, NatTrans.comp_app, transition_app, transition_app]
  have e := congrArg (fun v => v.app (op ((change f).obj U))) (P.delta b d a n)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at e
  simp only [EtaSlice.pre, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
    Functor.op_obj, along, ← Category.assoc]
  rw [e, Category.assoc, Category.assoc]
  exact congrArg ((P.map a.τ₃ n).app (op ((change f).obj U)) ≫ ·)
    ((boundary d n).naturality ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale)
      (Q := ⊤) r f k h).hom.app U).op).symm

lemma single_raw {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (X : C) :
    (ETAA08.singleMap F).app X = raw F X := by
  have h (B : Type (u+1)) [Category.{u+1} B] [Abelian B] (b : B) :
      (EtaSlice.singleIso B).hom.app b = 𝟙 (one b) := by
    apply ι.map_injective
    rw [CategoryTheory.Functor.map_id]
    have e := NatTrans.congr_app (((Functor.whiskeringRight _ _ _).obj ι).map_preimage
      (X := singleFunctor B 0) (Y := EtaSlice.singleC B ⋙ Q)
      (singleFunctorιIso B 0 ≪≫ DerivedCategory.singleFunctorIsoCompQ B 0).hom) b
    exact e.trans (Category.id_comp _)
  have h' : (EtaSlice.singleIso C).inv.app X = 𝟙 (one X) := by
    have e := (EtaSlice.singleIso C).hom_inv_id_app X
    rw [h] at e
    erw [Category.id_comp] at e
    exact e
  simp only [ETAA08.singleMap, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [h, h']
  erw [Category.id_comp, (derive F).map_id, Category.comp_id]
  let t : EtaSlice.singleC C ⋙ F.mapCochainComplexPlus ≅ F ⋙ EtaSlice.singleC D :=
    ((Functor.whiskeringRight _ _ _).obj (CochainComplex.Plus.ι D)).preimageIso
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0)
  have ht : t.inv.app X = (EtaSlice.singleMove F X).inv := by
    apply (CochainComplex.Plus.ι D).map_injective
    exact NatTrans.congr_app (((Functor.whiskeringRight _ _ _).obj (CochainComplex.Plus.ι D)).map_preimage
      (X := F ⋙ EtaSlice.singleC D) (Y := EtaSlice.singleC C ⋙ F.mapCochainComplexPlus)
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv) X
  exact congrArg (fun v => Q.map v ≫ F.rightDerivedFunctorPlusUnit.app (stalkComplex X)) ht

def unitIso (c : continuousChange.{u}) (f : X ⟶ S) :
    direct AddCommGrpCat.{u} c f ≅ right c f 0 := by
  have := ((EtaDerived.systems.2.2.2 c).1.some.adj f).isRightAdjoint
  have : ∀ M, IsIso ((initialMap (direct AddCommGrpCat.{u} c f)).app M) :=
    fun M => initial_all _ M
  have : IsIso (initialMap (direct AddCommGrpCat.{u} c f)) := NatIso.isIso_of_isIso_app _
  exact asIso (initialMap (direct AddCommGrpCat.{u} c f))

lemma unit_eq (f : X ⟶ S) (F : AbSheaf X) :
    (unitIso c f).hom.app F =
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (AbSheaf S) 0).inv.app
        ((direct AddCommGrpCat.{u} c f).obj F) ≫ (homologyFunctor _ 0).map (row s f F) := by
  change (initialMap _).app F = _
  simp only [initialMap, NatTrans.comp_app, Functor.whiskerRight_app, single_raw, row_eq]
  rfl

lemma der_zero (f : X ⟶ S) (r : Y ⟶ X) (k : Y ⟶ S) (h : k = r ≫ f)
    {F : AbSheaf X} {G : AbSheaf Y} (a : F ⟶ (direct AddCommGrpCat.{u} c r).obj G) :
    ((direct AddCommGrpCat.{u} c f).map a ≫ (directComp AddCommGrpCat.{u} c r f k h).hom.app G) ≫
      (unitIso c k).hom.app G = (unitIso c f).hom.app F ≫ derivedTransition s f r k h a 0 := by
  let d := (direct AddCommGrpCat.{u} c f).map a ≫ (directComp AddCommGrpCat.{u} c r f k h).hom.app G
  have e := leg_comp s f r k h (𝟙 ((direct AddCommGrpCat.{u} c f).obj F)) a
  rw [Category.id_comp, derivedLeg, derivedLeg, CategoryTheory.Functor.map_id, Category.id_comp] at e
  have z := (DerivedCategory.singleFunctorCompHomologyFunctorIso (AbSheaf S) 0).inv.naturality d
  change d ≫ _ = _
  rw [unit_eq s, unit_eq s, ← Category.assoc]
  erw [z, Category.assoc]
  unfold derivedTransition
  have m := congrArg (fun v => (homologyFunctor (AbSheaf S) 0).map v) e
  rw [Functor.map_comp, Functor.map_comp _ (row s f F)] at m
  rw [Category.assoc]
  exact congrArg ((DerivedCategory.singleFunctorCompHomologyFunctorIso (AbSheaf S) 0).inv.app
    ((direct AddCommGrpCat.{u} c f).obj F) ≫ ·) m

abbrev sh (S : Scheme.{u}) := EtaSlice.sh AddCommGrpCat.{u} S

def baseIso (f : X ⟶ S) : left f 0 ≅ right c f 0 :=
  Functor.isoWhiskerRight (norm P f) (sh S) ≪≫
    EtaSlice.shCounit AddCommGrpCat.{u} c f ≪≫ unitIso c f

abbrev FamilyIso (c : continuousChange.{u}) (n : ℕ) :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), left f n ≅ right c f n

def agrees {n : ℕ} (e : FamilyIso c n) : Prop :=
  ∀ {S X Y : Scheme.{u}} (f : X ⟶ S) (r : Y ⟶ X) (k : Y ⟶ S) (h : k = r ≫ f)
    {F : AbSheaf X} {G : AbSheaf Y} (a : F ⟶ (direct AddCommGrpCat.{u} c r).obj G),
    (sh S).map (classTransition P f r k h a n) ≫ (e k).hom.app G =
      (e f).hom.app F ≫ derivedTransition s f r k h a n

lemma base_agrees : agrees s P (n := 0) (fun f => baseIso P f) := by
  intro S X Y f r k h F G a
  let v := (direct AddCommGrpCat.{u} c f).map a ≫ (directComp AddCommGrpCat.{u} c r f k h).hom.app G
  have w := (sheafificationAdjunction S.smallEtaleTopology AddCommGrpCat.{u}).counit.naturality v
  simp only [baseIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Category.assoc]
  erw [← Category.assoc, ← Functor.map_comp, cls_zero, Functor.map_comp, Category.assoc,
    ← Category.assoc ((sh S).map v.hom), w, Category.assoc, der_zero s f r k h a]
  rfl

lemma sh_delta (f : X ⟶ S) (r : Y ⟶ X) (k : Y ⟶ S) (h : k = r ≫ f)
    {B : ShortComplex (AbSheaf X)} {D : ShortComplex (AbSheaf Y)}
    (b : B.ShortExact) (d : D.ShortExact) (a : B ⟶ D.map (direct AddCommGrpCat.{u} c r))
    (n : ℕ) :
    lc f b n ≫ (sh S).map (classTransition P f r k h a.τ₁ (n+1)) =
    (sh S).map (classTransition P f r k h a.τ₃ n) ≫ lc k d n := by
  have e := congrArg (fun v => (sh S).map v) (cls_delta P f r k h b d a n)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

lemma all_degrees (n : ℕ) : ∃ e : FamilyIso c n, agrees s P (n := n) e := by
  induction n with
  | zero => exact ⟨_,base_agrees s P⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    let i : FamilyIso c (n+1) := fun f => (successor_iso f n (e f)).choose
    have hi {X S : Scheme.{u}} (f : X ⟶ S) (F : AbSheaf X) :
        lc f (ses F) n ≫ (i f).hom.app F =
        (e f).hom.app (resolution F).X₃ ≫ conn f (ses F) n :=
      (successor_iso f n (e f)).choose_spec F
    refine ⟨i,?_⟩
    intro S X Y f r k h F G a
    obtain ⟨m,hm⟩ := liftTransition s.inj a
    have := lc_epi f F n
    rw [← hm, ← cancel_epi (lc f (ses F) n), ← Category.assoc,
      sh_delta P f r k h (ses F) (ses G) m n, Category.assoc, hi,
      ← Category.assoc, he f r k h m.τ₃, Category.assoc,
      ← Category.assoc (lc f (ses F) n), hi, Category.assoc, derived_delta s f r k h (ses F) (ses G) m n]

theorem result : Specs.GeoVolumeTwo.EtaRelativePull.result.{u} := by
  intro c s
  obtain ⟨P,hP⟩ := ETAA08.groups c
  choose e he using all_degrees s P
  refine ⟨⟨P,fun f n => e n f,?_,?_⟩, ?_⟩
  · intro I _ _ D _ _ _ L h B G l hl n
    exact ((hP D L h B).2 G l hl n).1
  · intro S X Y f r k h F G a n
    exact he n f r k h a
  · intro X Y Z r t l h F G H φ ψ
    exact leg_comp s r t l h φ ψ
end GeoVolumeTwo.EtaRelativePull
