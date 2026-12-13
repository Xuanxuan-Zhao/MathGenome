import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhDiagrams
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhRecollement
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhMonodromy

noncomputable section
open CategoryTheory CochainComplex HomologicalComplex DerivedCategory
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh GeoVolumeTwo.Recollement
open GeoVolumeTwo.Disks
namespace GeoVolumeTwo.RhDiagrams
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

@[simp] lemma mon_sub (A : Diagram) : (mon A).hom - 𝟙 _ = A.c ≫ A.v := by
  change 𝟙 _ + A.c ≫ A.v - 𝟙 _ = _
  abel

theorem strictification : Specs.GeoVolumeTwo.RhDiagrams.strictification := by
  intro A B x
  let w := x.b - x.h ≫ B.c
  have hc : A.c ≫ w = x.u ≫ B.c := by
    unfold w
    rw [Preadditive.comp_sub, x.chain, ← Category.assoc, ← x.first, Preadditive.sub_comp]
    abel
  have hv : A.v ≫ x.u = w ≫ B.v := by
    have e := x.second
    rw [mon_sub] at e
    unfold w
    rw [Preadditive.sub_comp, Category.assoc, ← e]
    abel
  refine ⟨⟨x.u,w,hc,hv⟩, ⟨rfl,x.h,x.first,?_,by simp⟩, ?_⟩
  · change x.b - (x.b - x.h ≫ B.c) = _
    abel
  · rintro y ⟨hy,k,_,hk,he⟩
    simp only [sub_zero, Category.comp_id] at he
    subst k
    exact Arrow.ext hy.symm (by change y.w = x.b - x.h ≫ B.c; rw [← hk]; abel)

theorem specialization : Specs.GeoVolumeTwo.RhDiagrams.specialization := by
  intro A
  let q := A.c.hom.comp (LinearMap.fst ℂ A.near A.van) - LinearMap.snd ℂ A.near A.van
  have h (n : A.near) (w : A.van) : q (n,w) = A.c n - w := rfl
  refine ⟨q,fun w => ⟨(0,-w), by simp [h]⟩,h,?_,fun n => by simp [h],?_,(mon_sub A).symm⟩
  · rintro ⟨n,w⟩
    rw [h, sub_eq_zero]
    exact ⟨fun e => ⟨n,by rw [e]⟩, by rintro ⟨m,e⟩; cases e; rfl⟩
  · rintro ⟨n,w⟩
    rw [h, map_sub, mon_sub]
    rfl

theorem replacement : Specs.GeoVolumeTwo.RhDiagrams.replacement := by
  intro Y Z N _ _ _ T d f g comm inj
  let r := d.hom.prod (-f.hom)
  let R := LinearMap.range r
  let W := ModuleCat.of ℂ ((Z × N) ⧸ R)
  let j : Z ⟶ W := ModuleCat.ofHom (R.mkQ.comp (LinearMap.inl ℂ Z N))
  let c : N ⟶ W := ModuleCat.ofHom (R.mkQ.comp (LinearMap.inr ℂ Z N))
  let D := T.hom - 𝟙 N
  let a := g.hom.coprod D.hom
  have ha : R ≤ LinearMap.ker a := by
    rintro _ ⟨x,rfl⟩
    change g (d x) + D (-f x) = 0
    rw [map_neg, ← sub_eq_add_neg, sub_eq_zero]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom comm) x
  let v : W ⟶ N := ModuleCat.ofHom (R.liftQ a ha)
  have hj (z : Z) (n : N) : j z + c n = R.mkQ (z,n) := by
    change R.mkQ (z,0) + R.mkQ (0,n) = _
    rw [← map_add]; simp
  have hz (z : Z) (n : N) : j z + c n = 0 ↔ ∃ x : Y, d x = z ∧ -f x = n := by
    rw [hj, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨by rintro ⟨x,e⟩; exact ⟨x,congrArg Prod.fst e,congrArg Prod.snd e⟩,
      by rintro ⟨x,e,h⟩; exact ⟨x,Prod.ext e h⟩⟩
  have rel (z : Z) (n : N) : j z = c n ↔ ∃ x : Y, d x = z ∧ f x = n := by
    simpa only [map_neg, ← sub_eq_add_neg, sub_eq_zero, neg_inj] using hz z (-n)
  refine ⟨W, inferInstance, j,c,v,?_,hz,?_,?_,?_,inj,?_,?_⟩
  · intro w
    obtain ⟨⟨z,n⟩,e⟩ := R.mkQ_surjective w
    exact ⟨z,n,(hj z n).trans e⟩
  · ext z
    change g z + D 0 = g z
    simp
  · ext n
    change g 0 + D n = D n
    simp
  · ext x
    exact (rel _ _).mpr ⟨x,rfl,rfl⟩
  · intro n hn
    exact (rel 0 n).mp (by rw [map_zero,hn])
  · intro z
    exact ⟨by rintro ⟨n,e⟩; obtain ⟨x,h,_⟩ := (rel z n).mp e.symm; exact ⟨x,h⟩,
      by rintro ⟨x,e⟩; exact ⟨f x,((rel z _).mpr ⟨x,e,rfl⟩).symm⟩⟩

open RhRecollement Limits

lemma splitProjection {C : Type*} [Category* C] [Abelian C]
    {A B D R K : C} (p : B ⟶ A) (i : A ⟶ B) (q : B ⟶ D) (j : D ⟶ B)
    (pi : i ≫ p = 𝟙 _) (pj : j ≫ p = 0) (dec : p ≫ i + q ≫ j = 𝟙 _)
    (a : K ⟶ B) (g : B ⟶ R) (z : a ≫ g = 0) (ex : (ShortComplex.mk a g z).Exact)
    [Mono a] [IsIso (j ≫ g)] : IsIso (a ≫ p) := by
  let b := i - (i ≫ g) ≫ inv (j ≫ g) ≫ j
  have bg : b ≫ g = 0 := by
    unfold b
    simp only [Preadditive.sub_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id, sub_self]
  have bp : b ≫ p = 𝟙 _ := by simp [b, Preadditive.sub_comp, pj, pi]
  obtain ⟨l,hl⟩ := ex.lift' b bg
  change l ≫ a = b at hl
  have uniq {s t : K ⟶ B} (hp : s ≫ p = t ≫ p) (hg : s ≫ g = t ≫ g) : s = t := by
    have det (x : K ⟶ B) : x = (x ≫ p) ≫ i + (x ≫ q) ≫ j := by
      rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, dec, Category.comp_id]
    have hq : s ≫ q = t ≫ q := by
      apply (cancel_mono (j ≫ g)).mp
      rw [det s,det t,Preadditive.add_comp,Preadditive.add_comp,hp] at hg
      simpa only [Category.assoc] using add_left_cancel hg
    rw [det s,det t,hp,hq]
  refine ⟨⟨l,?_,by rw [← Category.assoc,hl,bp]⟩⟩
  apply (cancel_mono a).mp
  rw [Category.assoc,hl,Category.id_comp]
  exact uniq (by rw [Category.assoc,bp,Category.comp_id]) (by rw [Category.assoc,bg,comp_zero,z])

lemma project {C : Type*} [Category* C] [Abelian C] (F : Sh Line ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A B D R : X} (p : B ⟶ A) (i : A ⟶ B) (q : B ⟶ D) (j : D ⟶ B)
    (pi : i ≫ p = 𝟙 _) (pj : j ≫ p = 0) (dec : p ≫ i + q ≫ j = 𝟙 _)
    (g : B ⟶ R) (hg : ∀ n, IsIso ((hF F n).map (j ≫ g))) (n : ℤ) :
    IsIso ((hF F n).map (mappingCocone.fst g ≫ p)) := by
  let H := hF F n
  have he : Epi ((hF F (n-1)).map g) := epi_of_epi_fac
    ((hF F (n-1)).map_comp j g).symm
  have hm := fiberMono F g n he
  have hi : IsIso (H.map j ≫ H.map g) := by rw [← H.map_comp]; exact hg n
  rw [Functor.map_comp]
  apply splitProjection (H.map p) (H.map i) (H.map q) (H.map j) _ _ _
    _ (H.map g) (fiberZero F g n)
  · exact (homologyMap_exact₂_of_distTriang _ (mappingCocone_triangle_distinguished g) n).map F
  · rw [← H.map_comp, pi,H.map_id]
  · rw [← H.map_comp, pj,H.map_zero]
  · rw [← H.map_comp, ← H.map_comp, ← H.map_add,dec,H.map_id]

lemma projectOpen {A : Diagram} (M : Model A) (n : ℤ) :
    IsIso ((hF openPull n).map (projOpen M)) := by
  apply project openPull biprod.fst biprod.inl biprod.snd biprod.inr
    biprod.inl_fst biprod.inr_fst biprod.total
  intro m
  rw [diff,biprod.inr_desc]
  apply hFiso
  have := resSkyIso (-sky.map M.s)
  infer_instance

lemma projectPoint {A : Diagram} (M : Model A) (n : ℤ) :
    IsIso ((hF S n).map (projPoint M)) := by
  apply project S biprod.snd biprod.inr biprod.fst biprod.inl
    biprod.inr_snd biprod.inl_snd (by rw [add_comm,biprod.total])
  intro m
  rw [diff,biprod.inl_desc]
  have := unitIso (push.obj M.R.I)
  exact hFiso S _ _ (by infer_instance)


lemma fdIso {X Y : Vec} (e : X ≅ Y) (h : FiniteDimensional ℂ Y) :
    FiniteDimensional ℂ X :=
  FiniteDimensional.of_surjective e.inv.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)

lemma fdExact (S : ShortComplex Vec) (ex : S.Exact)
    (a : FiniteDimensional ℂ S.X₁) (b : FiniteDimensional ℂ S.X₃) :
    FiniteDimensional ℂ S.X₂ := by
  apply Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom.rangeRestrict) _
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  rw [LinearMap.exact_iff, ex.moduleCat_range_eq_ker]
  ext x
  simp

lemma fdDouble {Y Z : Vec} (d : Y ⟶ Z) (y : FiniteDimensional ℂ Y)
    (z : FiniteDimensional ℂ Z) (n : ℤ) : FiniteDimensional ℂ (HV (Q.obj (double d step)) n) := by
  let K := double d step
  have hx : FiniteDimensional ℂ (K.X n) := by
    by_cases hn : n = -1
    · subst n; exact fdIso (doubleXIso₀ d step) y
    by_cases hz : n = 0
    · subst n; exact fdIso (doubleXIso₁ d step (by decide)) z
    have : Subsingleton (K.X n) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_double_X _ _ _ hn hz)
    infer_instance
  have hc := FiniteDimensional.of_injective (K.iCycles n).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact fdIso (hIso K n) (FiniteDimensional.of_surjective (K.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance))

lemma monoFirst {Y Z N : Vec} {d : Y ⟶ Z} {e : Y ⟶ N}
    (b : double d step ⟶ double e step) (v : Z ⟶ N) (hb : Components b (𝟙 _) v) :
    Mono ((DerivedCategory.homologyFunctor Vec (-1)).map (Q.map b)) := by
  have h : Mono (b.f (-1)) := by
    have eq := hb.1
    rw [Category.comp_id] at eq
    exact mono_of_mono_fac eq
  have hc : Mono (cyclesMap b (-1)) := mono_of_mono_fac (cyclesMap_i b (-1))
  have hp (W : Vec) (f : Y ⟶ W) : IsIso ((double f step).homologyπ (-1)) :=
    isIso_homologyπ _ _ _ rfl (double_d_eq_zero₀ _ _ _ _ (by simp))
  have := hp N e
  have hm : Mono (homologyMap b (-1)) := by
    have := hp Z d
    have eq := homologyπ_naturality b (-1)
    have h := (IsIso.eq_inv_comp _).mpr eq
    rw [h]
    infer_instance
  exact mono_of_mono_fac (DerivedCategory.homologyFunctorFactors_hom_naturality b (-1))

lemma pointBounds (A : Diagram) (M : Model A) :
    (∀ n, FiniteDimensional ℂ (HV (Q.obj (mappingCocone M.s)) n)) ∧
    ∀ n, n < 0 → IsZero (HV (Q.obj (mappingCocone M.s)) n) := by
  have ht := mappingCocone_triangle_distinguished M.s
  let T := mappingCocone.triangle M.s
  constructor
  · intro n
    apply fdExact _ (HomologySequence.exact₁ _ ht (n-1) n (by omega))
    · exact fdIso ((DerivedCategory.homologyFunctor Vec (n-1)).mapIso M.compare)
        (fdDouble _ A.fn A.fn _)
    · exact fdDouble _ A.fn A.fv _
  intro n hn
  have hm : Mono ((DerivedCategory.homologyFunctor Vec n).map (Q.map M.s)) := by
    by_cases h : n = -1
    · subst n
      obtain ⟨b,hb,e⟩ := M.normalized
      have := monoFirst b A.v hb
      exact mono_of_mono_fac (by rw [← Functor.map_comp,e] :
        (DerivedCategory.homologyFunctor Vec (-1)).map (Q.map M.s) ≫
        (DerivedCategory.homologyFunctor Vec (-1)).map M.compare.hom =
        (DerivedCategory.homologyFunctor Vec (-1)).map (Q.map b))
    exact ((hZero _ n (isZero_double_X A.c step n h (by omega))).of_iso
      (hIso _ _)).mono _
  apply (HomologySequence.exact₁ _ ht (n-1) n (by omega)).isZero_X₂
  · exact ((hZero _ _ (isZero_double_X _ step (n-1) (by omega) (by omega))).of_iso
      (((DerivedCategory.homologyFunctor Vec (n-1)).mapIso M.compare) ≪≫ hIso _ _)).eq_of_src _ _
  · exact (HomologySequence.mono_homologyMap_mor₂_iff _ ht n).mp hm

lemma quasiMap {C : Type*} [Category* C] [Abelian C] (F : Sh Line ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A B : X} (p : A ⟶ B) (h : ∀ n, IsIso ((hF F n).map p)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map p) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let a := (A.sc n).mapHomologyIso F
  let b := (B.sc n).mapHomologyIso F
  have eq : homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map p) n ≫ b.hom =
      a.hom ≫ (hF F n).map p :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor _ _ n).map p) F
  exact IsIso.of_isIso_fac_right eq

def restrictIso (I : U) : res.obj (push.obj I) ≅ I :=
  let c : res.obj (push.obj I) ⟶ I :=
    { f := fun n => oj.counit.app (I.X n)
      comm' := by intro i j _; exact (oj.counit.naturality (I.d i j)).symm }
  have h (n : ℤ) : IsIso (c.f n) := counitIso _
  have : IsIso c := Hom.isIso_of_components _
  asIso c

open scoped Classical
def skyIso (A : V) : atZero.obj (sky.obj A) ≅ A :=
  let c : atZero.obj (sky.obj A) ⟶ A :=
    { f := fun n => pt.counit.app (A.X n)
      comm' := by intro i j _; exact (pt.counit.naturality (A.d i j)).symm }
  have h (n : ℤ) : IsIso (c.f n) :=
    (skyscraperPresheafStalkOfSpecializes origin (A.X n) specializes_rfl).isIso_hom
  have : IsIso c := Hom.isIso_of_components _
  asIso c

def openIso {A : Diagram} (M : Model A) :
    Q.obj (res.obj (total M)) ≅ Q.obj (Rh.single.obj M.L.val) := by
  have : QuasiIso (res.map (projOpen M)) := quasiMap openPull _ (projectOpen M)
  have := M.R.exact
  exact asIso (Q.map (res.map (projOpen M))) ≪≫ Q.mapIso (restrictIso M.R.I) ≪≫
    (asIso (Q.map M.R.aug)).symm

def pointIso {A : Diagram} (M : Model A) :
    Q.obj (atZero.obj (total M)) ≅ Q.obj (double A.c step) := by
  have : QuasiIso (atZero.map (projPoint M)) := quasiMap S _ (projectPoint M)
  exact asIso (Q.map (atZero.map (projPoint M))) ≪≫ Q.mapIso (skyIso _)

def throughH {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (F : Sh Line ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : X) (n : ℤ) : F.obj (H (Q.obj K) n) ≅
      (DerivedCategory.homologyFunctor C n).obj
        (Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
  F.mapIso ((homologyFunctorFactors _ n).app K) ≪≫
    ((K.sc n).mapHomologyIso F).symm ≪≫ ((homologyFunctorFactors C n).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).symm

def onOpen {A : Diagram} (M : Model A) (n : ℤ) :
    openPull.obj (H (Q.obj (total M)) n) ≅ (Rh.single.obj M.L.val).homology n :=
  throughH openPull _ n ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso (openIso M) ≪≫
    (homologyFunctorFactors _ n).app _

def onPoint {A : Diagram} (M : Model A) (n : ℤ) :
    S.obj (H (Q.obj (total M)) n) ≅ HV (Q.obj (double A.c step)) n :=
  throughH S _ n ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso (pointIso M)

lemma away {A : Diagram} (M : Model A) (n : ℤ) (hn : n ≠ -1) :
    IsZero (openPull.obj (H (Q.obj (total M)) n)) := by
  apply IsZero.of_iso _ (onOpen M n)
  apply IsZero.of_epi ((Rh.single.obj M.L.val).homologyπ n)
  apply IsZero.of_mono ((Rh.single.obj M.L.val).iCycles n)
  exact isZero_single_obj_X _ _ _ _ hn

lemma localOpen {A : Diagram} (M : Model A) (n : ℤ) :
    LocalSystem (openPull.obj (H (Q.obj (total M)) n)) := by
  by_cases hn : n = -1
  · subst n
    let e := onOpen M (-1) ≪≫ singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) M.L.val
    intro x
    obtain ⟨U,h,r,⟨a⟩⟩ := M.L.property x
    exact ⟨U,h,r,⟨(TopCat.Sheaf.pullback Vec
      (TopCat.ofHom (X := TopCat.of U) (Y := OpenLine) ⟨Subtype.val,continuous_subtype_val⟩)).mapIso e ≪≫ a⟩⟩
  · have hz := away M n hn
    have hz0 : IsZero (ModuleCat.of ℂ (Fin 0 → ℂ)) := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    apply RhMonodromy.Realize.local_of_frame _ (ModuleCat.of ℂ (Fin 0 → ℂ))
    intro x
    refine ⟨⊤,trivial,0,fun y hy => ?_⟩
    exact ⟨⟨0,hz0.eq_of_src _ _,((stalk y).map_isZero hz).eq_of_src _ _⟩⟩

open TopologicalSpace in
lemma fdAway (F : Sh Line) (h : LocalSystem (openPull.obj F)) (x : OpenLine) :
    FiniteDimensional ℂ ((stalk (RH.j x)).obj F) := by
  have := Functor.initial_of_adjunction (openEmb.adjunctionNhds x)
  let e : (stalk x).obj ((openEmb.sheafPullback Vec).obj F) ≅ (stalk (RH.j x)).obj F :=
    Functor.Final.colimitIso (openEmb.functorNhds x).op
      ((OpenNhds.inclusion (RH.j x)).op ⋙ F.obj)
  apply fdIso (e.symm ≪≫ (stalk x).mapIso ((openEmb.sheafPullbackIso Vec).app F).symm)
  obtain ⟨U,hx,r,a,ha⟩ := RhMonodromy.local_frame ⟨_,h⟩ x
  exact FiniteDimensional.of_surjective
    (a ≫ TopCat.Presheaf.germ (openPull.obj F).obj U x hx).hom
      ((ModuleCat.epi_iff_surjective _).mp (by have := ha x hx; infer_instance))

lemma construct {A : Diagram} (M : Model A) : Constructible (Q.obj (total M)) := by
  constructor
  · refine ⟨-1,0,fun n hn => ?_⟩
    have h := away M n (by omega)
    have k := (hZero _ n (isZero_double_X A.c step n (by omega) (by omega))).of_iso
      (onPoint M n ≪≫ hIso _ _)
    let F := H (Q.obj (total M)) n
    have hi : IsIso (0 : F ⟶ F) := joint _ (by rw [h.eq_of_src (openPull.map (0 : F ⟶ F)) (𝟙 _)]; infer_instance)
      (by rw [k.eq_of_src (S.map (0 : F ⟶ F)) (𝟙 _)]; infer_instance)
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono (0 : F ⟶ F)).mp (by simp)
  · intro n
    refine ⟨localOpen M n,fun x => ?_⟩
    by_cases hx : x = origin
    · subst x; exact fdIso (onPoint M n) (fdDouble A.c A.fn A.fv n)
    exact fdAway _ (localOpen M n) ⟨x,hx⟩

theorem converse : Specs.GeoVolumeTwo.RhDiagrams.converse := by
  intro A M
  refine ⟨construct M,⟨M.L.val,M.L.property,total M,⟨Iso.refl _⟩,⟨openIso M⟩⟩,
    ⟨_,⟨total M,⟨Iso.refl _⟩,⟨pointIso M⟩⟩,fdDouble A.c A.fn A.fv,?_⟩,
    ⟨_,(costalk _ M.R.inj _ M.s).2,pointBounds A M⟩⟩
  intro n hn
  exact (hZero _ n (isZero_double_X _ _ n (by omega) (by omega))).of_iso (hIso _ n)


lemma doubleMap {Y Z Y' Z' : Vec} {d : Y ⟶ Z} {e : Y' ⟶ Z'}
    (f : Y ⟶ Y') (g : Z ⟶ Z') (h : d ≫ g = f ≫ e) :
    ∃ b : double d step ⟶ double e step, Components b f g := by
  refine ⟨mkHomFromDouble step (by decide) (f ≫ (doubleXIso₀ e step).inv)
    (g ≫ (doubleXIso₁ e step (by decide)).inv) ?_ ?_,?_⟩
  · rw [double_d _ step (by decide)]
    simp [h, Category.assoc]
  · intro k _
    rw [double_d_eq_zero₀ _ step _ _ (by decide),comp_zero]
  · simp [Components]

lemma changeBasis {Y Z : Vec} {T : Y ≅ Y} {S : Z ≅ Z}
    (e : Y ≅ Z) (h : T.hom ≫ e.hom = e.hom ≫ S.hom) :
    ∃ u : cell T ≅ cell S, OnCells e.hom u.hom := by
  obtain ⟨b,hb,_⟩ := RhMonodromy.cellularMap _ _ _ _ _ h
  have hi : S.hom ≫ e.inv = e.inv ≫ T.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨a,ha,_⟩ := RhMonodromy.cellularMap _ _ _ _ _ hi
  have iden {U V : Vec} {P : U ≅ U} {R : V ≅ V} {i : U ≅ V}
      {x : cell P ⟶ cell R} {y : cell R ⟶ cell P}
      (hx : OnCells i.hom x) (hy : OnCells i.inv y) : x ≫ y = 𝟙 _ := by
    apply from_double_hom_ext
    · apply (cancel_mono (doubleXIso₀ _ step).hom).mp
      simp only [comp_f,id_f,Category.assoc,hy.1,← Category.assoc _ (doubleXIso₀ _ step).hom,
        hx.1,Category.id_comp]
      simp
    · apply (cancel_mono (doubleXIso₁ _ step (by decide)).hom).mp
      rw [comp_f,id_f,Category.assoc,hy.2,← Category.assoc,hx.2]
      simp
  exact ⟨⟨b,a,iden (i := e) hb ha,iden (i := e.symm) ha hb⟩,hb⟩

section
open RhMonodromy RhMonodromy.Acyclic RhMonodromy.Cech

def canonical (L : LS) (T : Rh.fiber L ≅ Rh.fiber L) (h : Positive L T) (R : Rh.Resolution L) :=
  RhMonodromy.Boundary.changeResolution R (chooseRes L).toResolution ≪≫
    (Cech.iso L T h).symm ≪≫ Circle.reduction T

lemma canonical_nat {L M : LS} {T : Rh.fiber L ≅ Rh.fiber L} {S : Rh.fiber M ≅ Rh.fiber M}
    (h : Positive L T) (k : Positive M S) (R : Rh.Resolution L) (P : Rh.Resolution M)
    (f : L.val ⟶ M.val) (g : R.I ⟶ P.I)
    (hg : Nonempty (Homotopy (R.aug ≫ g) (Rh.single.map f ≫ P.aug)))
    (z : cell T ⟶ cell S) (hz : OnCells (action (L := L) (M := M) f) z) :
    Q.map (Rh.B.map g) ≫ (canonical M S k P).hom = (canonical L T h R).hom ≫ Q.map z := by
  have eq := RhMonodromy.Boundary.induced_eq R P f g (by
    rw [← Q.map_comp,← Q.map_comp]; exact Q_map_eq_of_homotopy _ hg.some)
  let j := RhMonodromy.intertwines _ _ _ _ h k f
  have he : RhMonodromy.Boundary.induced (chooseRes L).toResolution (chooseRes M).toResolution f ≫
      (Cech.iso M S k).inv = (Cech.iso L T h).inv ≫ Q.map (Circle.onCover _ j) := by
    rw [Iso.comp_inv_eq,Category.assoc,Iso.eq_inv_comp]
    have w := Q_map_eq_of_homotopy _ (Cech.natural_homotopy (Cech.model L T h) (Cech.model M S k) f j).some
    rw [Q.map_comp,Q.map_comp] at w
    exact w
  simp only [← eq,canonical,Iso.trans_hom,Iso.symm_hom,RhMonodromy.Boundary.changeResolution,
    Category.assoc]
  rw [← Category.assoc,← Category.assoc _ (Cech.iso L T h).inv]
  simp only [RhMonodromy.Boundary.induced_comp,Category.comp_id]
  have w := congrArg (fun x => RhMonodromy.Boundary.induced R (chooseRes L).toResolution (𝟙 L.val) ≫
      x ≫ (Circle.reduction S).hom) he
  simp only [← Category.assoc,RhMonodromy.Boundary.induced_comp,Category.id_comp] at w
  simp only [Category.assoc,Circle.reduction] at w ⊢
  rw [← Q.map_comp,Circle.natural _ _ z hz,Q.map_comp] at w
  exact w
end


def Marked {A : Diagram} (M : Model A) : Prop :=
  ∃ u : cell M.T ⟶ cell (mon A), OnCells M.e.hom u ∧
    M.compare.hom = (canonical M.L M.T M.pos M.R).hom ≫ Q.map u

theorem model_exists (A : Diagram) : ∃ M : Model A, Marked M := by
  have := A.fn
  obtain ⟨L,T,e,h,he⟩ := RhMonodromy.realizes A.near (mon A)
  have resolutions := RhMonodromy.comparison.1
  obtain ⟨R⟩ := resolutions L
  obtain ⟨u,hu⟩ := changeBasis e he
  let E : Q.obj (atZero.obj (push.obj R.I)) ≅ Q.obj (cell (mon A)) :=
    canonical L T h R ≪≫ Q.mapIso u
  obtain ⟨b,hb⟩ := doubleMap (d := A.c) (e := (mon A).hom - 𝟙 _) (𝟙 _) A.v (by simp)
  have := allVec (atZero.obj (push.obj R.I))
  obtain ⟨s,hs⟩ := represent (Q.map b ≫ E.inv)
  exact ⟨⟨L,T,h,e,he,R,E,s,b,hb,by rw [hs,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩,u.hom,hu,rfl⟩

section
variable {Y Z N W : Vec}
def kerInc (d : Y ⟶ Z) := (double d step).iCycles (-1) ≫ (doubleXIso₀ d step).hom
def cokProj (d : Y ⟶ Z) := (doubleXIso₁ d step (by decide)).inv ≫ (double d step).pOpcycles 0
instance (d : Y ⟶ Z) : Mono (kerInc d) := by unfold kerInc; infer_instance
instance (d : Y ⟶ Z) : Epi (cokProj d) := by unfold cokProj; infer_instance

lemma kerRange (d : Y ⟶ Z) (y : Y) : d y = 0 ↔ ∃ x, kerInc d x = y := by
  let K := double d step
  let a := doubleXIso₀ d step
  let b := doubleXIso₁ d step (by decide)
  have e : K.d (-1) 0 = a.hom ≫ d ≫ b.inv := double_d d step (by decide)
  have ex := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk _ _ (K.iCycles_d (-1) 0)) (K.cyclesIsKernel _ _ (by simp))
  have h : K.d (-1) 0 (a.inv y) = 0 ↔ ∃ x, K.iCycles (-1) x = a.inv y :=
    by change a.inv y ∈ LinearMap.ker (K.d (-1) 0).hom ↔ _; rw [show LinearMap.ker (K.d (-1) 0).hom = LinearMap.range (K.iCycles (-1)).hom from ex.moduleCat_range_eq_ker.symm]; rfl
  rw [e] at h
  have ay : a.hom (a.inv y) = y := by simp
  simp only [ConcreteCategory.comp_apply] at h
  rw [ay] at h
  rw [← ((ModuleCat.mono_iff_injective b.inv).mp inferInstance).eq_iff, map_zero,h]
  apply exists_congr
  intro x
  rw [← ((ModuleCat.mono_iff_injective a.hom).mp inferInstance).eq_iff, ay]
  rfl

lemma cokKer (d : Y ⟶ Z) (z : Z) : cokProj d z = 0 ↔ ∃ y, d y = z := by
  let K := double d step
  let a := doubleXIso₀ d step
  let b := doubleXIso₁ d step (by decide)
  have e : K.d (-1) 0 = a.hom ≫ d ≫ b.inv := double_d d step (by decide)
  have ex := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (K.d_pOpcycles (-1) 0)) (K.opcyclesIsCokernel _ _ (by simp))
  change b.inv z ∈ LinearMap.ker (K.pOpcycles 0).hom ↔ _
  rw [show LinearMap.ker (K.pOpcycles 0).hom = LinearMap.range (K.d (-1) 0).hom from
    ex.moduleCat_range_eq_ker.symm, e, LinearMap.mem_range]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨a.hom x, (ModuleCat.mono_iff_injective b.inv).mp inferInstance h⟩
  · rintro ⟨y,rfl⟩
    exact ⟨a.inv y,by change b.inv (d (a.hom (a.inv y))) = _; simp⟩

lemma quasiDouble {d : Y ⟶ Z} {c : N ⟶ W} {f : Y ⟶ N} {j : Z ⟶ W}
    {b : double d step ⟶ double c step} (hb : Components b f j)
    (surj : ∀ w : W, ∃ (z : Z) (n : N), j z + c n = w)
    (inj : ∀ x : Y, d x = 0 → f x = 0 → x = 0)
    (lift : ∀ n : N, c n = 0 → ∃ x : Y, d x = 0 ∧ f x = n)
    (rel : ∀ z : Z, (∃ n : N, c n = j z) ↔ ∃ x : Y, d x = z) : QuasiIso b := by
  rw [quasiIso_iff]
  intro n
  by_cases hn : n = -1
  · subst n
    have h (x) : kerInc c (cyclesMap b (-1) x) = f (kerInc d x) := by
      refine CategoryTheory.congr_fun (show cyclesMap b (-1) ≫ kerInc c = kerInc d ≫ f from ?_) x
      unfold kerInc
      rw [← Category.assoc,cyclesMap_i,Category.assoc,hb.1,Category.assoc]
    have hi := (ModuleCat.mono_iff_injective (kerInc d)).mp inferInstance
    have hc := (ModuleCat.mono_iff_injective (kerInc c)).mp inferInstance
    have hm : IsIso (cyclesMap b (-1)) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      constructor
      · intro x y e
        apply hi
        rw [← sub_eq_zero]
        apply inj
        · rw [map_sub,(kerRange d _).mpr ⟨x,rfl⟩,(kerRange d _).mpr ⟨y,rfl⟩,sub_zero]
        · rw [map_sub,← h,← h,e,sub_self]
      · intro y
        obtain ⟨x,hx,hf⟩ := lift _ ((kerRange c _).mpr ⟨y,rfl⟩)
        obtain ⟨t,rfl⟩ := (kerRange d x).mp hx
        exact ⟨t,hc ((h t).trans hf)⟩
    have hd := isIso_homologyπ (double d step) _ (-1) rfl (double_d_eq_zero₀ _ _ _ _ (by simp))
    have hc' := isIso_homologyπ (double c step) _ (-1) rfl (double_d_eq_zero₀ _ _ _ _ (by simp))
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact IsIso.of_isIso_fac_left (homologyπ_naturality b (-1))
  by_cases hz : n = 0
  · subst n
    have h (z : Z) : opcyclesMap b 0 (cokProj d z) = cokProj c (j z) := by
      have e : cokProj d ≫ opcyclesMap b 0 = j ≫ cokProj c := by
        unfold cokProj
        have e := hb.2
        rw [← Iso.eq_comp_inv] at e
        rw [Category.assoc,p_opcyclesMap,e]
        simp
      exact CategoryTheory.congr_fun e z
    have hs := (ModuleCat.epi_iff_surjective (cokProj d)).mp inferInstance
    have hc := (ModuleCat.epi_iff_surjective (cokProj c)).mp inferInstance
    have hm : IsIso (opcyclesMap b 0) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      constructor
      · intro x y e
        obtain ⟨u,rfl⟩ := hs x
        obtain ⟨v,rfl⟩ := hs y
        rw [h,h,← sub_eq_zero,← map_sub,← map_sub,cokKer,rel,← cokKer,map_sub,sub_eq_zero] at e
        exact e
      · intro y
        obtain ⟨w,rfl⟩ := hc y
        obtain ⟨z,n,rfl⟩ := surj w
        exact ⟨cokProj d z,by rw [h,map_add,(cokKer c _).mpr ⟨n,rfl⟩,add_zero]⟩
    have hd := isIso_homologyι (double d step) 0 _ rfl (double_d_eq_zero₀ _ _ _ _ (by decide))
    have hc' := isIso_homologyι (double c step) 0 _ rfl (double_d_eq_zero₀ _ _ _ _ (by decide))
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact IsIso.of_isIso_fac_right (homologyι_naturality b 0)
  rw [quasiIsoAt_iff_exactAt _ _ ((exactAt_iff_isZero_homology _ _).mpr
    (hZero _ _ (isZero_double_X _ _ _ hn hz))), exactAt_iff_isZero_homology]
  exact hZero _ _ (isZero_double_X _ _ _ hn hz)
end
lemma skyEq {A B : V} {u v : A ⟶ B} (e : Q.map u = Q.map v) :
    Q.map (sky.map u) = Q.map (sky.map v) := by
  have := allVec B
  apply Q_map_eq_of_homotopy
  apply Zp.mapHomotopy
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ B).injective
  rw [← cancel_mono ((quotientCompQhIso Vec).hom.app B),
    quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality,e]

lemma skyQ {A B : V} (u : A ⟶ B) (h : QuasiIso u) : IsIso (Q.map (sky.map u)) := by
  have := allVec A
  obtain ⟨v,hv⟩ := represent (inv (Q.map u))
  refine ⟨⟨Q.map (sky.map v),?_,?_⟩⟩
  · rw [← Q.map_comp,← sky.map_comp,skyEq (v := 𝟙 A) (by simp [hv]),sky.map_id,Q.map_id]
  · rw [← Q.map_comp,← sky.map_comp,skyEq (v := 𝟙 B) (by simp [hv]),sky.map_id,Q.map_id]

open Pretriangulated
lemma fiberIso {A B C : X} (g : A ⟶ C) (f : B ⟶ C)
    (e : Q.obj A ≅ Q.obj B) (h : Q.map g = e.hom ≫ Q.map f) :
    Nonempty (Q.obj (mappingCocone g) ≅ Q.obj (mappingCocone f)) := by
  have a := (rotate_distinguished_triangle _).mp (mappingCocone_triangle_distinguished g)
  have b := (rotate_distinguished_triangle _).mp (mappingCocone_triangle_distinguished f)
  let t := isoTriangleOfIso₁₂ _ _ a b e (Iso.refl _) (by
    change Q.map g ≫ 𝟙 _ = _
    rw [Category.comp_id]; exact h)
  exact ⟨Triangle.π₁.mapIso ((rotate (D Line)).preimageIso t)⟩


lemma glueIso {I : U} {A B : V} (s : A ⟶ atZero.obj (push.obj I))
    (t : B ⟶ atZero.obj (push.obj I)) (a : A ⟶ B) (ha : QuasiIso a)
    (h : Q.map s = Q.map (a ≫ t)) : Nonempty (Q.obj (glue I A s) ≅ Q.obj (glue I B t)) := by
  have := skyQ a ha
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (Q (C := Sh Line))
  let e := Q.mapBiprod (push.obj I) (sky.obj A) ≪≫
    biprod.mapIso (Iso.refl _) (asIso (Q.map (sky.map a))) ≪≫
    (Q.mapBiprod (push.obj I) (sky.obj B)).symm
  apply fiberIso _ _ e
  unfold e diff
  rw [Iso.trans_hom, Iso.trans_hom,Iso.symm_hom,Category.assoc,Category.assoc,
    biprod.mapBiprod_inv_map_desc,← biprod.mapBiprod_hom_desc]
  congr 1
  have eq := skyEq h
  rw [sky.map_comp,Q.map_comp] at eq
  ext <;> simp [eq]

section
variable {Y Z N W : Vec} {d : Y ⟶ Z} {c : N ⟶ W}

lemma componentsExist (b : double d step ⟶ double c step) :
    ∃ f g, Components b f g ∧ d ≫ g = f ≫ c := by
  let f := (doubleXIso₀ d step).inv ≫ b.f (-1) ≫ (doubleXIso₀ c step).hom
  let g := (doubleXIso₁ d step (by decide)).inv ≫ b.f 0 ≫ (doubleXIso₁ c step (by decide)).hom
  refine ⟨f,g,by simp [Components,f,g],?_⟩
  have e := b.comm (-1) 0
  rw [double_d _ step (by decide),double_d _ step (by decide)] at e
  simpa [f,g] using congrArg (fun k => (doubleXIso₀ d step).inv ≫ k ≫
    (doubleXIso₁ c step (by decide)).hom) e.symm

lemma componentsExt {b b' : double d step ⟶ double c step} {f : Y ⟶ N} {g : Z ⟶ W}
    (h : Components b f g) (k : Components b' f g) : b = b' := by
  apply from_double_hom_ext
  · exact (cancel_mono (doubleXIso₀ _ step).hom).mp (h.1.trans k.1.symm)
  · exact (cancel_mono (doubleXIso₁ _ step (by decide)).hom).mp (h.2.trans k.2.symm)

lemma componentsComp {Y' Z' : Vec} {d' : Y' ⟶ Z'} {b : double d step ⟶ double c step}
    {b' : double c step ⟶ double d' step} {f : Y ⟶ N} {g : Z ⟶ W}
    {f' : N ⟶ Y'} {g' : W ⟶ Z'} (h : Components b f g) (k : Components b' f' g') :
    Components (b ≫ b') (f ≫ f') (g ≫ g') := by
  constructor
  · rw [comp_f,Category.assoc,k.1,← Category.assoc,h.1,Category.assoc]
  · rw [comp_f,Category.assoc,k.2,← Category.assoc,h.2,Category.assoc]
end

lemma normalize (L : LS) (T : Rh.fiber L ≅ Rh.fiber L) (pos : Positive L T)
    (R : Rh.Resolution L)
    (E : Q.obj (atZero.obj (push.obj R.I)) ≅ Q.obj (cell T))
    (hE : E.hom = (canonical L T pos R).hom)
    {Y Z : Vec} [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z]
    (d : Y ⟶ Z) (s : double d step ⟶ atZero.obj (push.obj R.I))
    (b : double d step ⟶ cell T) (e : Q.map s ≫ E.hom = Q.map b)
    (inj : ∀ x : Y, d x = 0 → b.f (-1) ((doubleXIso₀ d step).inv x) = 0 → x = 0) :
    ∃ (A : Diagram) (M : Model A), Marked M ∧ Nonempty (Q.obj (glue R.I _ s) ≅ Q.obj (total M)) := by
  obtain ⟨f,g,hb,comm⟩ := componentsExist b
  have hi (x : Y) (dx : d x = 0) (fx : f x = 0) : x = 0 := by
    apply inj x dx
    have h := CategoryTheory.congr_fun hb.1 ((doubleXIso₀ d step).inv x)
    apply (ModuleCat.mono_iff_injective (doubleXIso₀ (T.hom - 𝟙 _) step).hom).mp inferInstance
    simpa [fx] using h
  have fn := RhMonodromy.finite_fiber L
  obtain ⟨W,fw,j,c,v,surj,_,hj,hc,hd,_,lift,rel⟩ :=
    replacement Y Z _ T d f g comm hi
  have mt : 𝟙 _ + c ≫ v = T.hom := by rw [hc]; abel
  have hinv : IsIso (𝟙 _ + c ≫ v) := by rw [mt]; infer_instance
  let A : Diagram := ⟨_,W,fn,fw,c,v,hinv⟩
  have eq : T = mon A := Iso.ext mt.symm
  subst T
  obtain ⟨a,ha⟩ := doubleMap f j hd
  have qa := quasiDouble ha surj hi lift rel
  obtain ⟨r,hr⟩ := doubleMap (d := c) (e := (mon A).hom - 𝟙 _) (𝟙 _) v
    (by rw [Category.id_comp,hc])
  have br : b = a ≫ r := by
    have h := componentsComp ha hr
    rw [Category.comp_id,hj] at h
    exact componentsExt hb h
  have := allVec (atZero.obj (push.obj R.I))
  obtain ⟨t,ht⟩ := represent (Q.map r ≫ E.inv)
  have he : Q.map t ≫ E.hom = Q.map r := by rw [ht,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  refine ⟨A,⟨L,mon A,pos,Iso.refl _,by simp,R,E,t,r,hr,he⟩, ?_, glueIso s t a qa ?_⟩
  · refine ⟨𝟙 _, by simp [OnCells]; exact ⟨rfl,rfl⟩, ?_⟩
    rw [Q.map_id,Category.comp_id]; exact hE
  apply (cancel_mono E.hom).mp
  rw [e,br,Q.map_comp,Q.map_comp,Category.assoc,he]


theorem perverse_model (P : D Line) (hp : Perverse P) :
    ∃ (A : Diagram) (M : Model A), Marked M ∧ Nonempty (P ≅ Q.obj (total M)) := by
  obtain ⟨F,hF⟩ := hp.2.1
  let L : LS := ⟨F,hF.1⟩
  obtain ⟨T,hT,_⟩ := (RhMonodromy.existsPositive L).2
  have resolutions := RhMonodromy.comparison.1
  obtain ⟨R⟩ := resolutions L
  let E : Q.obj (atZero.obj (push.obj R.I)) ≅ Q.obj (cell T) := canonical L T hT R
  obtain ⟨K,k,u,v,hv,_,p,hp',_⟩ := recovery P L hF R
  obtain ⟨fin,pos,neg⟩ := perverseBounds hp k R.inj u p hp'
  obtain ⟨Y,Z,fy,fz,d,a,b,qa,e,hi⟩ := twoTerm _ _ (atZero.map u) _ T E fin pos neg
  obtain ⟨A,M,hm,⟨m⟩⟩ := normalize L T hT R E rfl d (a ≫ atZero.map u) b e hi
  obtain ⟨w⟩ := glueIso (a ≫ atZero.map u) (atZero.map u) a qa rfl
  exact ⟨A,M,hm,⟨k.symm ≪≫ asIso (Q.map p) ≪≫ w.symm ≪≫ m⟩⟩

section
variable {A B : Diagram} (M : Model A) (N : Model B)

lemma interArrow (a : Disks.Arrow A B) : (mon A).hom ≫ a.u = a.u ≫ (mon B).hom := by
  change (𝟙 _ + A.c ≫ A.v) ≫ _ = _ ≫ (𝟙 _ + B.c ≫ B.v)
  rw [Preadditive.add_comp,Preadditive.comp_add,Category.id_comp,Category.comp_id,
    Category.assoc,a.var,← Category.assoc,a.can,Category.assoc]

lemma openArrow (a : Disks.Arrow A B) :
    ∃! f : M.L.val ⟶ N.L.val, action (L := M.L) (M := N.L) f ≫ N.e.hom = M.e.hom ≫ a.u := by
  let u := M.e.hom ≫ a.u ≫ N.e.inv
  have hu : M.T.hom ≫ u = u ≫ N.T.hom := by
    have h : (mon B).hom ≫ N.e.inv = N.e.inv ≫ N.T.hom := by
      rw [Iso.eq_inv_comp,← Category.assoc,← N.inter,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    unfold u
    rw [← Category.assoc,M.inter,Category.assoc,← Category.assoc (mon A).hom,
      interArrow,Category.assoc,h]
    simp only [Category.assoc]
  obtain ⟨f,hf,un⟩ := RhMonodromy.fullyFaithful _ _ _ _ M.pos N.pos u hu
  refine ⟨f,by dsimp only; rw [hf];simp [u],fun g hg => un g ?_⟩
  dsimp only at hg ⊢
  apply (cancel_mono N.e.hom).mp
  rw [hg]; simp [u]

lemma compareNatural (m : Marked M) (n : Marked N) (a : A.near ⟶ B.near)
    (f : M.L.val ⟶ N.L.val) (g : M.R.I ⟶ N.R.I)
    (hf : action (L := M.L) (M := N.L) f ≫ N.e.hom = M.e.hom ≫ a)
    (hg : Nonempty (Homotopy (M.R.aug ≫ g) (Rh.single.map f ≫ N.R.aug)))
    (u : cell (mon A) ⟶ cell (mon B)) (hu : OnCells a u) :
    Q.map (atZero.map (push.map g)) ≫ N.compare.hom = M.compare.hom ≫ Q.map u := by
  obtain ⟨x,hx,ex⟩ := m
  obtain ⟨y,hy,ey⟩ := n
  obtain ⟨z,hz,_⟩ := RhMonodromy.cellularMap _ _ _ _ _
    (RhMonodromy.intertwines _ _ _ _ M.pos N.pos f)
  have e : z ≫ y = x ≫ u := by
    have h := componentsComp (show Components z _ _ from hz) (show Components y _ _ from hy)
    rw [hf] at h
    exact componentsExt h (componentsComp (show Components x _ _ from hx) hu)
  have h : Q.map (atZero.map (push.map g)) ≫ (canonical N.L N.T N.pos N.R).hom =
      (canonical M.L M.T M.pos M.R).hom ≫ Q.map z :=
    canonical_nat M.pos N.pos M.R N.R f g hg z hz
  rw [ey,ex,← Category.assoc,h,Category.assoc,← Q.map_comp,e,Q.map_comp,Category.assoc]

lemma square (a : Disks.Arrow A B) (g : M.R.I ⟶ N.R.I)
    (t : double A.c step ⟶ double B.c step) (u : cell (mon A) ⟶ cell (mon B))
    (ht : Components t a.u a.w) (hu : OnCells a.u u)
    (h : Q.map (atZero.map (push.map g)) ≫ N.compare.hom = M.compare.hom ≫ Q.map u) :
    Q.map (M.s ≫ atZero.map (push.map g)) = Q.map (t ≫ N.s) := by
  obtain ⟨x,hx,ex⟩ := M.normalized
  obtain ⟨y,hy,ey⟩ := N.normalized
  have e : x ≫ u = t ≫ y := by
    have l := componentsComp hx (show Components u a.u a.u from hu)
    have r := componentsComp ht hy
    rw [Category.id_comp,a.var] at l
    rw [Category.comp_id] at r
    exact componentsExt l r
  apply (cancel_mono N.compare.hom).mp
  rw [Q.map_comp,Q.map_comp,Category.assoc,h,← Category.assoc,ex,Category.assoc,ey,
    ← Q.map_comp,← Q.map_comp,e]

lemma liftPair (g : M.R.I ⟶ N.R.I) (t : double A.c step ⟶ double B.c step)
    (h : Q.map (M.s ≫ atZero.map (push.map g)) = Q.map (t ≫ N.s)) :
    ∃ p : Q.obj (total M) ⟶ Q.obj (total N),
      p ≫ Q.map (projOpen N) = Q.map (projOpen M ≫ push.map g) ∧
      p ≫ Q.map (projPoint N) = Q.map (projPoint M ≫ sky.map t) := by
  let b := biprod.map (push.map g) (sky.map t)
  let c := sky.map (atZero.map (push.map g))
  have nat : unit (push.obj M.R.I) ≫ c = push.map g ≫ unit (push.obj N.R.I) := by
    ext i : 1
    exact (pt.unit.naturality ((push.map g).f i)).symm
  have e : Q.map (diff _ _ M.s) ≫ Q.map c = Q.map b ≫ Q.map (diff _ _ N.s) := by
    have k := skyEq h
    rw [sky.map_comp,sky.map_comp] at k
    rw [← Q.map_comp,← Q.map_comp]
    unfold diff b
    simp only [biprod.desc_eq,Preadditive.add_comp,Preadditive.comp_add,Category.assoc,
      biprod.map_fst_assoc,biprod.map_snd_assoc,nat,Preadditive.neg_comp,Preadditive.comp_neg]
    rw [Q.map_add,Q.map_add,Q.map_neg,Q.map_neg,Q.map_comp biprod.snd,Q.map_comp biprod.snd]
    unfold c
    rw [k]
  obtain ⟨p,hp,_⟩ := complete_distinguished_triangle_morphism₁ _ _
    (mappingCocone_triangle_distinguished (diff _ _ M.s))
    (mappingCocone_triangle_distinguished (diff _ _ N.s)) (Q.map b) (Q.map c) e
  change Q.map (mappingCocone.fst (diff _ _ M.s)) ≫ Q.map b = p ≫ Q.map (mappingCocone.fst (diff _ _ N.s)) at hp
  refine ⟨p,?_,?_⟩
  · unfold projOpen
    rw [Q.map_comp,← Category.assoc,← hp,← Q.map_comp,← Q.map_comp,Category.assoc,Category.assoc]
    simp [b]
  · unfold projPoint
    rw [Q.map_comp,← Category.assoc,← hp,← Q.map_comp,← Q.map_comp,Category.assoc,Category.assoc]
    simp [b]

theorem compatible_exists (m : Marked M) (n : Marked N) (a : Disks.Arrow A B) :
    ∃ p, Compatible M N a p := by
  obtain ⟨f,hf,_⟩ := openArrow M N a
  obtain ⟨g,hg⟩ := (RhMonodromy.comparison.2.choose_spec _ _ _ _ M.pos N.pos M.R N.R f).1
  obtain ⟨t,ht⟩ := doubleMap _ _ a.can
  obtain ⟨u,hu,_⟩ := RhMonodromy.cellularMap _ _ _ _ _ (interArrow a)
  have h := compareNatural M N m n a.u f g hf hg u hu
  obtain ⟨p,l,r⟩ := liftPair M N g t (square M N a g t u ht hu h)
  exact ⟨p,f,g,t,u,hf,hg,ht,hu,h,l,r⟩

end

lemma homologyEq {K L : X} (f g : K ⟶ L) (e : Q.map f = Q.map g) (n : ℤ) :
    homologyMap f n = homologyMap g n := by
  apply (cancel_epi ((homologyFunctorFactors (Sh Line) n).hom.app K)).mp
  rw [← homologyFunctorFactors_hom_naturality, ← homologyFunctorFactors_hom_naturality,e]

lemma restrictedMap {I J : U} (g : I ⟶ J) (hg : IsIso (Q.map g)) :
    QuasiIso (res.map (push.map g)) := by
  have eq : res.map (push.map g) ≫ (restrictIso J).hom = (restrictIso I).hom ≫ g := by
    ext n : 1
    exact oj.counit.naturality (g.f n)
  rw [← isIso_Q_map_iff_quasiIso]
  exact IsIso.of_isIso_fac_right (show Q.map (res.map (push.map g)) ≫ Q.map (restrictIso J).hom =
    Q.map (restrictIso I).hom ≫ Q.map g by rw [← Q.map_comp,eq,Q.map_comp])

lemma detect {C : Type*} [Category* C] [Abelian C] (F : Sh Line ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L Y Z : X} (f : K ⟶ L) (u : K ⟶ Y) (v : L ⟶ Z) (g : Y ⟶ Z)
    (e : Q.map f ≫ Q.map v = Q.map (u ≫ g)) (n : ℤ)
    [IsIso ((hF F n).map u)] [IsIso ((hF F n).map v)] [IsIso ((hF F n).map g)] :
    IsIso (F.map (homologyMap f n)) := by
  rw [← Q.map_comp] at e
  have h : (hF F n).map (f ≫ v) = (hF F n).map (u ≫ g) := congrArg F.map (homologyEq _ _ e n)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact IsIso.of_isIso_fac_right h

variable {A : Diagram}
lemma openIsoId (M N : Model A) (f : M.L.val ⟶ N.L.val)
    (h : action (L := M.L) (M := N.L) f ≫ N.e.hom = M.e.hom) : IsIso f := by
  obtain ⟨g,hg,_⟩ := openArrow N M (𝟙 A)
  change action (L := N.L) (M := M.L) g ≫ M.e.hom = N.e.hom ≫ 𝟙 _ at hg
  rw [Category.comp_id] at hg
  have iden (P : Model A) (l : P.L.val ⟶ P.L.val)
      (hl : action (L := P.L) (M := P.L) l ≫ P.e.hom = P.e.hom) : l = 𝟙 _ := by
    apply (openArrow P P (𝟙 A)).unique
    · exact hl.trans (Category.comp_id _).symm
    · change (stalk Rh.base).map (𝟙 _) ≫ P.e.hom = P.e.hom ≫ 𝟙 _
      simp
  refine ⟨⟨g,iden M _ ?_,iden N _ ?_⟩⟩
  · unfold action at *
    rw [Functor.map_comp,Category.assoc,hg,h]
  · unfold action at *
    rw [Functor.map_comp,Category.assoc,h,hg]

lemma compatibleId (M N : Model A) (p : Q.obj (total M) ⟶ Q.obj (total N))
    (hp : Compatible M N (𝟙 A) p) : IsIso p := by
  obtain ⟨f,g,t,u,hf,hg,ht,_,_,l,r⟩ := hp
  change action (L := M.L) (M := N.L) f ≫ N.e.hom = M.e.hom ≫ 𝟙 _ at hf
  rw [Category.comp_id] at hf
  have := openIsoId M N f hf
  have := M.R.exact
  have := N.R.exact
  have eq := Q_map_eq_of_homotopy _ hg.some
  rw [Q.map_comp,Q.map_comp] at eq
  have hq := restrictedMap g (IsIso.of_isIso_fac_left eq)
  have et : t = 𝟙 _ := componentsExt ht (by change Components (𝟙 _) (𝟙 _) (𝟙 _); simp [Components])
  subst t
  rw [sky.map_id] at r
  have := (costalk _ N.R.inj _ N.s).1
  obtain ⟨a,rfl⟩ := represent p
  rw [isIso_Q_map_iff_quasiIso,quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply joint
  · have := projectOpen M n
    have := projectOpen N n
    have := hFiso openPull _ n hq
    exact detect openPull _ _ _ _ l n
  · have := projectPoint M n
    have := projectPoint N n
    exact detect S _ _ _ _ r n

theorem chosenEssential (M : ∀ A, Model A) (h : ∀ A, Marked (M A)) (P : PerverseCategory) :
    ∃ A, Nonempty (Q.obj (total (M A)) ≅ P.obj) := by
  obtain ⟨A,N,n,⟨e⟩⟩ := perverse_model P.obj P.property
  obtain ⟨p,hp⟩ := compatible_exists (M A) N (h A) n (𝟙 A)
  have := compatibleId _ _ p hp
  exact ⟨A,⟨asIso p ≪≫ e.symm⟩⟩


/-- Once maps of normalized gluing complexes are computed, essential
surjectivity needs no additional choice of an inverse on objects. -/
theorem classification_of_maps (M : ∀ A, Model A) (h : ∀ A, Marked (M A))
    (maps : ∀ A B, (A ⟶ B) ≃ (Q.obj (total (M A)) ⟶ Q.obj (total (M B))))
    (compat : ∀ A B f, Compatible (M A) (M B) f (maps A B f))
    (ident : ∀ A, maps A A (𝟙 A) = 𝟙 _)
    (comp : ∀ A B C (f : A ⟶ B) (g : B ⟶ C), maps A C (f ≫ g) = maps A B f ≫ maps B C g) :
    Specs.GeoVolumeTwo.RhDiagrams.classification := by
  let F : Diagram ⥤ PerverseCategory :=
    { obj := fun A => ⟨_,converse A (M A)⟩
      map := fun {A B} f => ObjectProperty.homMk (maps A B f)
      map_id := fun A => ObjectProperty.hom_ext Perverse (ident A)
      map_comp := fun {A B C} f g => ObjectProperty.hom_ext Perverse (comp A B C f g) }
  have : F.Full := ⟨by
    intro A B f
    exact ⟨(maps A B).symm f.hom,ObjectProperty.hom_ext Perverse ((maps A B).apply_symm_apply f.hom)⟩⟩
  have : F.Faithful := ⟨by
    intro A B f g e
    exact (maps A B).injective (congrArg (fun k : F.obj A ⟶ F.obj B => k.hom) e)⟩
  have : F.EssSurj := ⟨by
    intro P
    obtain ⟨A,⟨e⟩⟩ := chosenEssential M h P
    exact ⟨A,⟨ObjectProperty.isoMk Perverse e⟩⟩⟩
  have : F.IsEquivalence := {}
  refine ⟨F.asEquivalence,M,fun _ => Iso.refl _,fun A B f => ?_⟩
  change Compatible _ _ f (𝟙 _ ≫ maps A B f ≫ 𝟙 _)
  rw [Category.id_comp,Category.comp_id]
  exact compat _ _ _


section
variable {Y Z U W : Vec} {d : Y ⟶ Z} {e : U ⟶ W}
    {p q : double d step ⟶ double e step}
    {a a' : Y ⟶ U} {b b' : Z ⟶ W}

lemma doubleHomotopy (hp : Components p a b) (hq : Components q a' b') :
    Q.map p = Q.map q ↔ ∃ k : Z ⟶ U, a - a' = d ≫ k ∧ b - b' = k ≫ e := by
  let i := doubleXIso₀ d step
  let j := doubleXIso₁ d step (by decide)
  let l := doubleXIso₀ e step
  let m := doubleXIso₁ e step (by decide)
  have hp₁ : p.f (-1) = i.hom ≫ a ≫ l.inv := by rw [← Category.assoc,← hp.1];simp [l]
  have hp₂ : p.f 0 = j.hom ≫ b ≫ m.inv := by rw [← Category.assoc,← hp.2];simp [m]
  have hq₁ : q.f (-1) = i.hom ≫ a' ≫ l.inv := by rw [← Category.assoc,← hq.1];simp [l]
  have hq₂ : q.f 0 = j.hom ≫ b' ≫ m.inv := by rw [← Category.assoc,← hq.2];simp [m]
  constructor
  · intro eq
    have := allVec (double e step)
    let H : Homotopy p q := HomotopyCategory.homotopyOfEq _ _ (by
      apply (CochainComplex.IsKInjective.Qh_map_bijective _ (double e step)).injective
      rw [← cancel_mono ((quotientCompQhIso Vec).hom.app (double e step)),
        quotientCompQhIso_hom_naturality,quotientCompQhIso_hom_naturality,eq])
    refine ⟨j.inv ≫ H.hom 0 (-1) ≫ l.hom,?_,?_⟩
    · have h := H.comm (-1)
      rw [dNext_eq _ step,prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by decide),
        double_d_eq_zero₀ _ _ (-2) (-1) (by decide),comp_zero,add_zero,
        hp₁,hq₁,double_d _ step (by decide)] at h
      rw [sub_eq_iff_eq_add]
      simpa [i,j,l,Preadditive.comp_add,Preadditive.add_comp] using
        congrArg (fun f => i.inv ≫ f ≫ l.hom) h
    · have h := H.comm 0
      rw [prevD_eq _ step,dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide),
        double_d_eq_zero₀ _ _ 0 1 (by decide),zero_comp,zero_add,
        hp₂,hq₂,double_d _ step (by decide)] at h
      rw [sub_eq_iff_eq_add]
      simpa [j,l,m,Preadditive.comp_add,Preadditive.add_comp] using
        congrArg (fun f => j.inv ≫ f ≫ m.hom) h
  · rintro ⟨k,h₁,h₂⟩
    rw [sub_eq_iff_eq_add] at h₁ h₂
    let H (s t : ℤ) : (double d step).X s ⟶ (double e step).X t :=
      if h : s = 0 ∧ t = -1 then
        eqToHom (congrArg (double d step).X h.1) ≫ j.hom ≫ k ≫ l.inv ≫
          eqToHom (congrArg (double e step).X h.2.symm)
      else 0
    apply Q_map_eq_of_homotopy
    refine ⟨H,?_,?_⟩
    · intro s t he
      apply dite_eq_right
      rintro ⟨rfl,rfl⟩
      exact he step
    intro n
    by_cases hn : n = -1
    · subst n
      rw [dNext_eq _ step,prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by decide),
        hp₁,hq₁,h₁,double_d _ step (by decide)]
      simp [H,i,j,l,Preadditive.add_comp,Preadditive.comp_add]
    by_cases hz : n = 0
    · subst n
      rw [prevD_eq _ step,dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide),
        hp₂,hq₂,h₂,double_d _ step (by decide)]
      simp [H,j,l,m,Preadditive.add_comp,Preadditive.comp_add]
    exact (isZero_double_X _ _ n hn hz).eq_of_src _ _
end

lemma strictSquare {A B : Diagram} {u : A.near ⟶ B.near}
    {v : cell (mon A) ⟶ cell (mon B)} (hv : OnCells u v)
    {x : double A.c step ⟶ cell (mon A)} {y : double B.c step ⟶ cell (mon B)}
    (hx : Components x (𝟙 _) A.v) (hy : Components y (𝟙 _) B.v)
    (t : double A.c step ⟶ double B.c step)
    (h : Q.map (t ≫ y) = Q.map (x ≫ v)) :
    ∃ (f : Disks.Arrow A B) (r : double A.c step ⟶ double B.c step),
      f.u = u ∧ Components r f.u f.w ∧ Q.map t = Q.map r := by
  obtain ⟨a,b,ht,hc⟩ := componentsExist t
  have hl := componentsComp ht hy
  have hr := componentsComp hx (show Components v u u from hv)
  rw [Category.comp_id] at hl
  rw [Category.id_comp] at hr
  obtain ⟨k,ha,hb⟩ := (doubleHomotopy hl hr).mp h
  have inter : (mon A).hom ≫ u = u ≫ (mon B).hom := by
    obtain ⟨a',b',h',h''⟩ := componentsExist v
    have ea : a' = u := (cancel_epi (doubleXIso₀ _ step).hom).mp (h'.1.symm.trans hv.1)
    have eb : b' = u := (cancel_epi (doubleXIso₁ _ step (by decide)).hom).mp (h'.2.symm.trans hv.2)
    rw [ea,eb,Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id] at h''
    exact sub_left_inj.mp h''
  let w : Weak A B := ⟨u,inter,a,b,hc,k,ha,hb⟩
  obtain ⟨f,⟨hu,l,hl₁,hl₂,_⟩,_⟩ := strictification A B w
  obtain ⟨r,hr⟩ := doubleMap _ _ f.can
  exact ⟨f,r,hu.symm,hr,(doubleHomotopy ht hr).mpr ⟨l,hl₁,hl₂⟩⟩

open scoped Classical
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

lemma mapEqKI (F : C ⥤ D) [F.Additive] {K L : CochainComplex C ℤ} [L.IsKInjective]
    {a b : K ⟶ L} (h : Q.map a = Q.map b) :
    Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a) =
      Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map b) := by
  apply Q_map_eq_of_homotopy
  apply F.mapHomotopy
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ L).injective
  rw [← cancel_mono ((quotientCompQhIso C).hom.app L),
    quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality,h]

lemma forgetRight {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)
    {K : CochainComplex C ℤ} {L : CochainComplex D ℤ} [L.IsKInjective]
    {a b : K ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L}
    (h : Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a) =
      Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map b)) :
    Q.map a = Q.map b := by
  let P := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let R := G.mapHomologicalComplex (ComplexShape.up ℤ)
  let v : P.obj (R.obj L) ⟶ L :=
    { f := fun n => adj.counit.app (L.X n)
      comm' := by intro i j _; exact (adj.counit.naturality (L.d i j)).symm }
  let u : K ⟶ R.obj (P.obj K) :=
    { f := fun n => adj.unit.app (K.X n)
      comm' := by intro i j _; exact (adj.unit.naturality (K.d i j)).symm }
  have fac (x : K ⟶ R.obj L) : u ≫ R.map (P.map x ≫ v) = x := by
    ext n : 1
    exact (adj.homEquiv _ _).apply_symm_apply (x.f n)
  have e := mapEqKI G (show Q.map (P.map a ≫ v) = Q.map (P.map b ≫ v) by
    rw [Q.map_comp,Q.map_comp,h])
  exact calc
    _ = Q.map u ≫ Q.map (R.map (P.map a ≫ v)) := by rw [← Q.map_comp,fac]
    _ = Q.map u ≫ Q.map (R.map (P.map b ≫ v)) := by rw [e]
    _ = _ := by rw [← Q.map_comp,fac]
end

variable {A B : Diagram} (M : Model A) (N : Model B)

def opRes : res.obj (total M) ⟶ M.R.I :=
  res.map (projOpen M) ≫ (restrictIso _).hom

def atRes : atZero.obj (total M) ⟶ double A.c step :=
  atZero.map (projPoint M) ≫ (skyIso _).hom

instance : IsIso (Q.map (opRes M)) := by
  have : QuasiIso (res.map (projOpen M)) := quasiMap openPull _ (projectOpen M)
  unfold opRes
  rw [Q.map_comp]
  infer_instance

instance : IsIso (Q.map (atRes M)) := by
  have : QuasiIso (atZero.map (projPoint M)) := quasiMap S _ (projectPoint M)
  unfold atRes
  rw [Q.map_comp]
  infer_instance

lemma opNat (a : total M ⟶ total N) :
    ∃ (f : M.L.val ⟶ N.L.val) (g : M.R.I ⟶ N.R.I),
      Nonempty (Homotopy (M.R.aug ≫ g) (Rh.single.map f ≫ N.R.aug)) ∧
      Q.map (a ≫ projOpen N) = Q.map (projOpen M ≫ push.map g) := by
  have := M.R.exact
  have := N.R.exact
  have := N.R.inj
  let u := inv (Q.map (opRes M)) ≫ Q.map (res.map a) ≫ Q.map (opRes N)
  obtain ⟨f,hf⟩ := (DerivedCategory.singleFunctor (Sh OpenLine) (-1)).map_surjective
    (X := M.L.val) (Y := N.L.val) (Q.map M.R.aug ≫ u ≫ inv (Q.map N.R.aug))
  change Q.map (Rh.single.map f) = _ at hf
  obtain ⟨g,hg⟩ := RhMonodromy.lift_resolution M.R N.R f
  have e := Q_map_eq_of_homotopy _ hg.some
  rw [Q.map_comp,Q.map_comp,hf,Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id] at e
  have he := (cancel_epi (Q.map M.R.aug)).mp e
  refine ⟨f,g,hg,forgetRight oj ?_⟩
  have nat : res.map (push.map g) ≫ (restrictIso _).hom = (restrictIso _).hom ≫ g := by
    ext n : 1
    exact oj.counit.naturality (g.f n)
  apply (cancel_mono (Q.map (restrictIso N.R.I).hom)).mp
  change Q.map (res.map _) ≫ _ = Q.map (res.map _) ≫ _
  rw [← Q.map_comp,← Q.map_comp,res.map_comp a,res.map_comp (projOpen M),Category.assoc,Category.assoc,nat,
    ← Category.assoc (res.map (projOpen M))]
  change Q.map (res.map a ≫ opRes N) = Q.map (opRes M ≫ g)
  rw [Q.map_comp,Q.map_comp,he]
  simp [u]

lemma ptNat (a : total M ⟶ total N) :
    ∃ t : double A.c step ⟶ double B.c step,
      Q.map (atZero.map a ≫ atRes N) = Q.map (atRes M ≫ t) ∧
      Q.map (a ≫ projPoint N) = Q.map (projPoint M ≫ sky.map t) := by
  have := allVec (double B.c step)
  obtain ⟨t,ht⟩ := represent (inv (Q.map (atRes M)) ≫ Q.map (atZero.map a ≫ atRes N))
  have he : Q.map (atZero.map a ≫ atRes N) = Q.map (atRes M ≫ t) := by
    rw [Q.map_comp (atRes M),ht,IsIso.hom_inv_id_assoc]
  refine ⟨t,he,forgetRight pt ?_⟩
  have nat : atZero.map (sky.map t) ≫ (skyIso _).hom = (skyIso _).hom ≫ t := by
    apply HomologicalComplex.Hom.ext; funext n
    exact pt.counit.naturality (t.f n)
  apply (cancel_mono (Q.map (skyIso (double B.c step)).hom)).mp
  change Q.map (atZero.map _) ≫ _ = Q.map (atZero.map _) ≫ _
  rw [← Q.map_comp,← Q.map_comp,atZero.map_comp a,atZero.map_comp (projPoint M),
    Category.assoc,Category.assoc,nat,← Category.assoc (atZero.map (projPoint M))]
  exact he

lemma pointCompatibility : Q.map (atZero.map (projOpen M)) = Q.map (atRes M ≫ M.s) := by
  have h := Pretriangulated.comp_distTriang_mor_zero₁₂ _
    (mappingCocone_triangle_distinguished (diff _ _ M.s))
  change Q.map (mappingCocone.fst (diff _ _ M.s)) ≫ Q.map (diff _ _ M.s) = 0 at h
  have decomp (z : total M ⟶ push.obj M.R.I ⊞ sky.obj (double A.c step)) :
      z ≫ diff _ _ M.s = (z ≫ biprod.fst) ≫ unit _ - (z ≫ biprod.snd) ≫ sky.map M.s := by
    rw [diff,biprod.desc_eq,Preadditive.comp_add,Preadditive.comp_neg biprod.snd,
      Preadditive.comp_neg,Category.assoc z,Category.assoc z,sub_eq_add_neg]
  rw [← Q.map_comp,decomp,Q.map_sub,sub_eq_zero] at h
  have := allVec (atZero.obj (push.obj M.R.I))
  have : CochainComplex.IsKInjective (sky.obj (atZero.obj (push.obj M.R.I))) := rightKI pt _
  have e := mapEqKI S h
  have tri : atZero.map (unit (push.obj M.R.I)) ≫ (skyIso _).hom = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext; funext n
    exact pt.left_triangle_components _
  have nat : atZero.map (sky.map M.s) ≫ (skyIso _).hom = (skyIso _).hom ≫ M.s := by
    apply HomologicalComplex.Hom.ext; funext n
    exact pt.counit.naturality _
  change Q.map (atZero.map (projOpen M ≫ unit _)) =
    Q.map (atZero.map (projPoint M ≫ sky.map M.s)) at e
  have eq := congrArg (fun z => z ≫ Q.map (skyIso (atZero.obj (push.obj M.R.I))).hom) e
  rw [← Q.map_comp,← Q.map_comp,atZero.map_comp (projOpen M),atZero.map_comp (projPoint M),
    Category.assoc,tri,Category.comp_id,Category.assoc,nat,← Category.assoc] at eq
  exact eq

lemma inducedSquare (a : total M ⟶ total N) (g : M.R.I ⟶ N.R.I)
    (t : double A.c step ⟶ double B.c step)
    (hg : Q.map (a ≫ projOpen N) = Q.map (projOpen M ≫ push.map g))
    (ht : Q.map (atZero.map a ≫ atRes N) = Q.map (atRes M ≫ t)) :
    Q.map (M.s ≫ atZero.map (push.map g)) = Q.map (t ≫ N.s) := by
  have := N.R.inj
  have : CochainComplex.IsKInjective (push.obj N.R.I) := rightKI oj _
  have h := mapEqKI S hg
  change Q.map (atZero.map (a ≫ projOpen N)) = Q.map (atZero.map (projOpen M ≫ push.map g)) at h
  rw [atZero.map_comp a,atZero.map_comp (projOpen M),Q.map_comp (atZero.map a),
    Q.map_comp (atZero.map (projOpen M)),pointCompatibility,pointCompatibility,
    ← Q.map_comp,← Q.map_comp,← Category.assoc,Category.assoc (atRes M)] at h
  apply (cancel_epi (Q.map (atRes M))).mp
  rw [← Q.map_comp,← Q.map_comp,← h,Q.map_comp (atZero.map a ≫ atRes N),ht,← Q.map_comp,
    Category.assoc]
theorem compatible_surjective (m : Marked M) (n : Marked N)
    (p : Q.obj (total M) ⟶ Q.obj (total N)) : ∃ a, Compatible M N a p := by
  have := (costalk _ N.R.inj _ N.s).1
  obtain ⟨r,rfl⟩ := represent p
  obtain ⟨f,g,hg,og⟩ := opNat M N r
  obtain ⟨t,ht,pt'⟩ := ptNat M N r
  have e := inducedSquare M N r g t og ht
  let l := action (L := M.L) (M := N.L) f
  let a := M.e.inv ≫ l ≫ N.e.hom
  have ha : l ≫ N.e.hom = M.e.hom ≫ a := by simp [a]
  have hi : (mon A).hom ≫ a = a ≫ (mon B).hom := by
    have i : M.T.hom ≫ l = l ≫ N.T.hom := RhMonodromy.intertwines _ _ _ _ M.pos N.pos f
    apply (cancel_epi M.e.hom).mp
    rw [← Category.assoc,← M.inter,Category.assoc,← ha,← Category.assoc,i,
      ← Category.assoc M.e.hom,← ha,Category.assoc,Category.assoc,N.inter]
  obtain ⟨v,hv,_⟩ := RhMonodromy.cellularMap _ _ _ _ _ hi
  have hn := compareNatural M N m n a f g ha hg v hv
  obtain ⟨x,hx,ex⟩ := M.normalized
  obtain ⟨y,hy,ey⟩ := N.normalized
  have he : Q.map (t ≫ y) = Q.map (x ≫ v) := by
    rw [Q.map_comp t,Q.map_comp x,← ex,← ey,← Category.assoc,← Q.map_comp,← e,
      Q.map_comp M.s,Category.assoc,hn,Category.assoc]
  obtain ⟨b,k,hb,hk,ek⟩ := strictSquare hv hx hy t he
  refine ⟨b,f,g,k,v,by rw [hb]; exact ha,hg,hk,by rw [hb]; exact hv,hn,?_,?_⟩
  · rw [← Q.map_comp]; exact og
  · rw [← Q.map_comp,pt',Q.map_comp (projPoint M),Q.map_comp (projPoint M),skyEq ek]

end GeoVolumeTwo.RhDiagrams

end

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex DerivedCategory
namespace GeoVolumeTwo.RhDiagrams
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace DG
variable {C : Type*} [Category* C] [Abelian C]
  {A B D E F : CochainComplex C ℤ} {n m : ℤ}
abbrev pre (f : A ⟶ B) (k : Cochain B D n) := (Cochain.ofHom f).comp k (zero_add _)
abbrev post (k : Cochain A B n) (f : B ⟶ D) := k.comp (Cochain.ofHom f) (add_zero _)
local notation "Z" => Cochain.ofHom

lemma pre_pre (f : A ⟶ B) (g : B ⟶ D) (k : Cochain D E n) :
    pre f (pre g k) = pre (f ≫ g) k := by ext; simp [pre]
lemma post_post (k : Cochain A B n) (f : B ⟶ D) (g : D ⟶ E) :
    post (post k f) g = post k (f ≫ g) := by ext; simp [post]
lemma pre_post (f : A ⟶ B) (k : Cochain B D n) (g : D ⟶ E) :
    pre f (post k g) = post (pre f k) g := by ext; simp [pre,post]
lemma pre_comp (f : A ⟶ B) (g : B ⟶ D) : pre f (Z g) = Z (f ≫ g) := by simp [pre]
lemma post_comp (f : A ⟶ B) (g : B ⟶ D) : post (Z f) g = Z (f ≫ g) := by simp [post]
lemma dpre (f : A ⟶ B) (k : Cochain B D n) : δ n m (pre f k) = pre f (δ n m k) := by simp [pre]
lemma dpost (k : Cochain A B n) (f : B ⟶ D) : δ n m (post k f) = post (δ n m k) f := by simp [post]
lemma pre_add (f : A ⟶ B) (k l : Cochain B D n) : pre f (k+l) = pre f k + pre f l :=
  Cochain.comp_add _ _ _ _
lemma post_add (k l : Cochain A B n) (f : B ⟶ D) : post (k+l) f = post k f + post l f :=
  Cochain.add_comp _ _ _ _
lemma pre_sub (f : A ⟶ B) (k l : Cochain B D n) : pre f (k-l) = pre f k - pre f l :=
  Cochain.comp_sub _ _ _ _
lemma post_sub (k l : Cochain A B n) (f : B ⟶ D) : post (k-l) f = post k f - post l f :=
  Cochain.sub_comp _ _ _ _
lemma post_add_map (k : Cochain A B n) (f g : B ⟶ D) : post k (f+g) = post k f + post k g := by
  simp [post,Cochain.comp_add]
lemma post_sub_map (k : Cochain A B n) (f g : B ⟶ D) : post k (f-g) = post k f - post k g := by
  simp [post,Cochain.comp_sub]
lemma pre_zero (f : A ⟶ B) : pre f (0 : Cochain B D n) = 0 := by simp [pre]
lemma post_zero (f : B ⟶ D) : post (0 : Cochain A B n) f = 0 := by simp [post]
lemma pre_id (k : Cochain A B n) : pre (𝟙 _) k = k := by simp [pre]
lemma post_id (k : Cochain A B n) : post k (𝟙 _) = k := by simp [post]

lemma extC (g : B ⟶ D) {x y : Cochain A (mappingCocone g) n}
    (h : post x (mappingCocone.fst g) = post y (mappingCocone.fst g))
    (k : x.comp (mappingCocone.snd g) (rfl : n + -1 = _) = y.comp (mappingCocone.snd g) rfl) :
    x = y := by
  ext p q hpq
  have e := Cochain.congr_v h p q hpq
  have l := Cochain.congr_v k p (q + -1) (by omega)
  simp only [post,Cochain.comp_zero_cochain_v,Cochain.ofHom_v] at e
  rw [Cochain.comp_v _ _ _ p q _ hpq rfl,Cochain.comp_v _ _ _ p q _ hpq rfl] at l
  rw [← Category.comp_id (x.v _ _ _), ← Category.comp_id (y.v _ _ _),
    ← mappingCocone.id_X g q (q + -1) rfl,Preadditive.comp_add,Preadditive.comp_add,
    ← Category.assoc,← Category.assoc,← Category.assoc,← Category.assoc,e,l]

lemma rebuild (g : B ⟶ D) (x : Cochain A (mappingCocone g) n) :
    mappingCocone.liftCochain g (post x (mappingCocone.fst g))
      (x.comp (mappingCocone.snd g) rfl) (by omega) = x := by
  apply extC g
  · exact mappingCocone.liftCochain_comp_fst _ _ _ _
  · exact mappingCocone.liftCochain_comp_snd _ _ _ _

lemma dCoord (g : B ⟶ D) (x : Cochain A (mappingCocone g) n) (hn : n+1=m) :
    (δ n m x).comp (mappingCocone.snd g) (show m + -1 = n by omega) =
    -(δ (n + -1) n (x.comp (mappingCocone.snd g) rfl) + post (post x (mappingCocone.fst g)) g) := by
  conv_lhs => arg 1; rw [← rebuild g x,mappingCocone.δ_liftCochain _ _ _ _ _ hn]
  ext p q h
  rw [Cochain.comp_v _ _ _ p (q+1) _ (by omega) (by omega)]
  simp only [Cochain.sub_v,Cochain.neg_v,Preadditive.sub_comp]
  rw [Cochain.comp_v _ _ _ p (q+1) _ (by omega) (by omega),
    Cochain.comp_v _ _ _ p q _ h rfl,Category.assoc,Category.assoc,
    mappingCocone.inl_v_snd_v,mappingCocone.inr_v_snd_v,comp_zero,Category.comp_id,zero_sub]

lemma closed (g : B ⟶ D) (f : A ⟶ mappingCocone g) :
    δ (-1) 0 (pre f (mappingCocone.snd g)) = -Z (f ≫ mappingCocone.fst g ≫ g) := by
  have e := dCoord g (Z f) (show (0:ℤ)+1=1 by decide)
  rw [δ_ofHom,Cochain.zero_comp,post_comp,post_comp,Category.assoc,zero_eq_neg] at e
  exact eq_neg_of_add_eq_zero_left e

lemma homBoundary [HasDerivedCategory C] [B.IsKInjective] (f g : A ⟶ B) :
    Q.map f = Q.map g ↔ ∃ k : Cochain A B (-1), δ (-1) 0 k = Z f - Z g := by
  constructor
  · intro e
    let h : Homotopy f g := HomotopyCategory.homotopyOfEq _ _ (by
      apply (CochainComplex.IsKInjective.Qh_map_bijective _ B).injective
      rw [← cancel_mono ((quotientCompQhIso C).hom.app _),
        quotientCompQhIso_hom_naturality,quotientCompQhIso_hom_naturality,e])
    exact ⟨_,δ_ofHomotopy h⟩
  · rintro ⟨k,hk⟩
    exact Q_map_eq_of_homotopy _ ((Cochain.equivHomotopy _ _).symm ⟨k,by rw [hk,sub_add_cancel]⟩)

/-- The homotopy equations for both coordinates of a map to a homotopy fiber. The second equation detects maps invisible to the first projection. -/
lemma fiberBoundary [HasDerivedCategory C] (g : B ⟶ D) [(mappingCocone g).IsKInjective]
    (p q : A ⟶ mappingCocone g) :
    Q.map p = Q.map q ↔ ∃ (k : Cochain A B (-1)) (l : Cochain A D (-2)),
      δ (-1) 0 k = Z (p ≫ mappingCocone.fst g) - Z (q ≫ mappingCocone.fst g) ∧
      pre p (mappingCocone.snd g) - pre q (mappingCocone.snd g) =
        -(δ (-2) (-1) l + post k g) := by
  rw [homBoundary]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨post x (mappingCocone.fst g),x.comp (mappingCocone.snd g) rfl,?_,?_⟩
    · rw [dpost,hx,post_sub,post_comp,post_comp]
    · have e := dCoord g x (show (-1:ℤ)+1=0 by decide)
      rw [hx,Cochain.sub_comp] at e
      exact e
  · rintro ⟨k,l,hk,hl⟩
    let x := mappingCocone.liftCochain g k l (by decide)
    have h : post x (mappingCocone.fst g) = k := mappingCocone.liftCochain_comp_fst _ _ _ _
    refine ⟨x,extC g ?_ ?_⟩
    · rw [← dpost,h,hk,post_sub,post_comp,post_comp]
    · have e := dCoord g x (show (-1:ℤ)+1=0 by decide)
      rw [h,show x.comp (mappingCocone.snd g) rfl = l from
        mappingCocone.liftCochain_comp_snd _ _ _ _] at e
      rw [Cochain.sub_comp]
      exact e.trans hl.symm

lemma lift_ext (g : B ⟶ D) {p q : A ⟶ mappingCocone g}
    (e : p ≫ mappingCocone.fst g = q ≫ mappingCocone.fst g)
    (h : pre p (mappingCocone.snd g) = pre q (mappingCocone.snd g)) : p = q := by
  have k : Z p = Z q := extC g (by rw [post_comp,post_comp,e]) h
  ext n : 1
  simpa only [Cochain.ofHom_v] using Cochain.congr_v k n n (add_zero n)

lemma lift_snd (g : B ⟶ D) (a : A ⟶ B) (b : Cochain A D (-1))
    (h : δ (-1) 0 b + Z (a ≫ g) = 0) :
    pre (mappingCocone.lift g a b h) (mappingCocone.snd g) = b := by
  ext p q hpq
  simp [pre]

lemma dprod (x : Cochain A B (-1)) (y : Cochain B D (-1)) :
    δ (-2) (-1) (x.comp y rfl) =
      x.comp (δ (-1) 0 y) (add_zero _) - (δ (-1) 0 x).comp y (zero_add _) := by
  rw [δ_comp _ _ _ 0 0 _ (by decide) (by decide) (by decide)]
  simp [Int.negOnePow_neg,sub_eq_add_neg]


section
variable {a : A ⟶ B} {b : D ⟶ E} {f : A ⟶ D} {g : B ⟶ E}
/-- The chosen homotopy of the square is retained in the second coordinate. This makes composition calculable before passage to the derived category. -/
structure Tracks (a : A ⟶ B) (b : D ⟶ E) (f : A ⟶ D) (g : B ⟶ E)
    (h : Cochain A E (-1)) (p : mappingCocone a ⟶ mappingCocone b) : Prop where
  fst : p ≫ mappingCocone.fst b = mappingCocone.fst a ≫ f
  snd : pre p (mappingCocone.snd b) =
    post (mappingCocone.snd a) g + pre (mappingCocone.fst a) h

lemma dsnd (a : A ⟶ B) :
    δ (-1) 0 (mappingCocone.snd a) = -Z (mappingCocone.fst a ≫ a) := by
  simpa only [pre_id,Category.id_comp] using closed a (𝟙 _)

lemma tracks_exists {h : Cochain A E (-1)}
    (e : δ (-1) 0 h = Z (a ≫ g) - Z (f ≫ b)) : ∃ p, Tracks a b f g h p := by
  let u := mappingCocone.fst a
  let v := post (mappingCocone.snd a) g + pre u h
  have hv : δ (-1) 0 v + Z ((u ≫ f) ≫ b) = 0 := by
    unfold v u
    rw [δ_add,dpost,dsnd,dpre,e,pre_sub,pre_comp,pre_comp,show post (-Z
      (mappingCocone.fst a ≫ a)) g = -Z ((mappingCocone.fst a ≫ a) ≫ g) by
        simp [post,Cochain.neg_comp],Category.assoc,Category.assoc]
    abel
  exact ⟨_,mappingCocone.lift_fst _ _ _ hv,lift_snd _ _ _ hv⟩

lemma Tracks.comp {h : Cochain A E (-1)} {p : mappingCocone a ⟶ mappingCocone b}
    {G : CochainComplex C ℤ} {c : F ⟶ G} {u : D ⟶ F} {v : E ⟶ G}
    {k : Cochain D G (-1)} {q : mappingCocone b ⟶ mappingCocone c}
    (x : Tracks a b f g h p) (y : Tracks b c u v k q) :
    Tracks a c (f ≫ u) (g ≫ v) (post h v + pre f k) (p ≫ q) := by
  constructor
  · rw [Category.assoc,y.fst,← Category.assoc,x.fst,Category.assoc]
  · rw [← pre_pre,y.snd,pre_add,pre_post,x.snd,post_add,post_post,← pre_post,pre_pre,x.fst,
      pre_add (mappingCocone.fst a),pre_pre,add_assoc]

lemma Tracks.equal [HasDerivedCategory C] [(mappingCocone b).IsKInjective]
    {h : Cochain A E (-1)} {p : mappingCocone a ⟶ mappingCocone b}
    {f' : A ⟶ D} {g' : B ⟶ E} {h' : Cochain A E (-1)}
    {q : mappingCocone a ⟶ mappingCocone b}
    (x : Tracks a b f g h p) (y : Tracks a b f' g' h' q)
    (k : Cochain A D (-1)) (l : Cochain B E (-1))
    (hk : δ (-1) 0 k = Z f - Z f') (hl : δ (-1) 0 l = Z g - Z g')
    (he : h - h' = pre a l - post k b) : Q.map p = Q.map q := by
  rw [fiberBoundary]
  refine ⟨pre (mappingCocone.fst a) k,-((mappingCocone.snd a).comp l rfl),?_,?_⟩
  · rw [dpre,hk,pre_sub,pre_comp,pre_comp,x.fst,y.fst]
  · rw [x.snd,y.snd,δ_neg,dprod,dsnd,hl,Cochain.comp_sub,Cochain.neg_comp]
    change post _ g + pre _ h - (post _ g' + pre _ h') =
      -(-(post _ g - post _ g' - -pre (mappingCocone.fst a ≫ a) l) + post _ b)
    rw [← pre_pre,← pre_post,add_sub_add_comm,← pre_sub,he,pre_sub]
    abel
end
end DG
end GeoVolumeTwo.RhDiagrams

end

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex DerivedCategory
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh GeoVolumeTwo.Recollement
open GeoVolumeTwo.Disks GeoVolumeTwo.RhRecollement
namespace GeoVolumeTwo.RhDiagrams.DG
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open scoped Classical
local notation "Z" => Cochain.ofHom
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {K L P : CochainComplex C ℤ} {n m : ℤ}
local notation "mc" => Functor.mapHomologicalComplex
variable {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)
  {Y : CochainComplex D ℤ}

def coun (Y : CochainComplex D ℤ) : (mc F (.up ℤ)).obj ((mc G (.up ℤ)).obj Y) ⟶ Y where
  f i := adj.counit.app _
  comm' := by intro i j _;exact (adj.counit.naturality (Y.d i j)).symm

def eta (K : CochainComplex C ℤ) : K ⟶ (mc G (.up ℤ)).obj ((mc F (.up ℤ)).obj K) where
  f i := adj.unit.app _
  comm' := by intro i j _;exact (adj.unit.naturality (K.d i j)).symm

def lower (x : Cochain K ((mc G (.up ℤ)).obj Y) n) :=
  post (x.map F) (coun adj Y)
def raise (x : Cochain ((mc F (.up ℤ)).obj K) Y n) :=
  pre (eta adj K) (x.map G)

lemma lower_raise (x : Cochain ((mc F (.up ℤ)).obj K) Y n) :
    lower adj (raise adj x) = x := by
  ext p q h
  simp only [lower,raise,pre,post,Cochain.comp_zero_cochain_v,Cochain.map_v,
    Cochain.zero_cochain_comp_v,Cochain.ofHom_v]
  exact (adj.homEquiv _ _).symm_apply_apply (x.v p q h)

lemma raise_lower (x : Cochain K ((mc G (.up ℤ)).obj Y) n) :
    raise adj (lower adj x) = x := by
  ext p q h
  simp only [lower,raise,pre,post,Cochain.comp_zero_cochain_v,Cochain.map_v,
    Cochain.zero_cochain_comp_v,Cochain.ofHom_v]
  exact (adj.homEquiv _ _).apply_symm_apply (x.v p q h)

lemma dlower (x : Cochain K ((mc G (.up ℤ)).obj Y) n) :
    δ n m (lower adj x) = lower adj (δ n m x) := by unfold lower; rw [dpost,δ_map]
lemma draise (x : Cochain ((mc F (.up ℤ)).obj K) Y n) :
    δ n m (raise adj x) = raise adj (δ n m x) := by unfold raise; rw [dpre,δ_map]

lemma map_pre (Φ : C ⥤ D) [Φ.Additive] (f : K ⟶ L) (k : Cochain L P n) :
    (pre f k).map Φ = pre ((mc Φ (.up ℤ)).map f) (k.map Φ) := by simp [pre]
lemma map_post (Φ : C ⥤ D) [Φ.Additive] (k : Cochain K L n) (g : L ⟶ P) :
    (post k g).map Φ = post (k.map Φ) ((mc Φ (.up ℤ)).map g) := by simp [post]

include adj in
lemma neg_exact [HasDerivedCategory C] [Y.IsKInjective] [HasDerivedCategory D]
    (h : ∀ f : (mc F (.up ℤ)).obj K ⟶ Y⟦(-1 : ℤ)⟧, Q.map f = 0)
    (x : Cochain K ((mc G (.up ℤ)).obj Y) (-1)) (hx : δ (-1) 0 x = 0) :
    ∃ l : Cochain K ((mc G (.up ℤ)).obj Y) (-2), δ (-2) (-1) l = x := by
  let z := Cocycle.mk (lower adj x) 0 (by decide) (by
    rw [dlower,hx]; simp [lower,post])
  obtain ⟨f,hf⟩ := (Cocycle.equivHom ..).surjective (z.rightShift (-1) 0 (by decide))
  have he := (homBoundary f 0).mp (by rw [h,Q.map_zero])
  obtain ⟨k,hk⟩ := he
  rw [Cochain.ofHom_zero,sub_zero] at hk
  have hh : Z f = (lower adj x).rightShift (-1) 0 (by decide) := congrArg Subtype.val hf
  refine ⟨raise adj (-k.rightUnshift (-2) (by decide)),?_⟩
  rw [draise,δ_neg,Cochain.δ_rightUnshift _ _ _ _ 0 (by decide),hk,hh,
    Cochain.rightUnshift_rightShift,Int.negOnePow_neg,Int.negOnePow_one,Units.neg_smul,
    one_smul,neg_neg,raise_lower]

end

variable {A B : Diagram}

/-- Local systems shifted by the same amount have no negative maps. -/
lemma open_exact (M : Model A) (N : Model B) (hn : N.R.I.IsStrictlyGE (-1))
    (x : Cochain (total M) (push.obj N.R.I) (-1)) (hx : δ (-1) 0 x = 0) :
    ∃ l : Cochain (total M) (push.obj N.R.I) (-2), δ (-2) (-1) l = x := by
  have := N.R.inj
  apply neg_exact oj _ x hx
  intro f
  obtain ⟨g,hg⟩ := represent ((openIso M).inv ≫ Q.map f)
  have gz : g = 0 := by
    apply HomologicalComplex.Hom.ext; funext i
    by_cases hi : i = -1
    · subst i
      exact (N.R.I.isZero_of_isStrictlyGE (-1) (-1 + -1)).eq_of_tgt _ _
    exact (isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _
  apply (cancel_epi (openIso M).inv).mp
  rw [← hg,gz,Q.map_zero,comp_zero]

section
variable {K L P R : V}
attribute [local instance] allVec

lemma retract (u : K ⟶ L) [IsIso (Q.map u)] :
    ∃ (v : L ⟶ K) (k : Cochain K K (-1)), δ (-1) 0 k = Z (𝟙 K) - Z (u ≫ v) := by
  obtain ⟨v,hv⟩ := represent (inv (Q.map u))
  exact ⟨v,(homBoundary _ _).mp (by rw [Q.map_id,Q.map_comp,hv,IsIso.hom_inv_id])⟩

lemma res_neg (u : K ⟶ L) [IsIso (Q.map u)] (x : Cochain K P (-1)) (h : δ (-1) 0 x = 0) :
    ∃ (z : Cochain L P (-1)) (k : Cochain K P (-2)),
      δ (-1) 0 z = 0 ∧ x = pre u z + δ (-2) (-1) k := by
  obtain ⟨v,k,hk⟩ := retract u
  refine ⟨pre v x,-k.comp x rfl,by rw [dpre,h,pre_zero],?_⟩
  rw [pre_pre,δ_neg,dprod,h,hk,Cochain.comp_zero,Cochain.sub_comp]
  change x = pre (u ≫ v) x + -(0 - (pre (𝟙 K) x - pre (u ≫ v) x))
  rw [pre_id]; abel

lemma induce_neg (u : P ⟶ R) [IsIso (Q.map u)] (x : Cochain K R (-1)) (h : δ (-1) 0 x = 0) :
    ∃ (z : Cochain K P (-1)) (k : Cochain K R (-2)),
      δ (-1) 0 z = 0 ∧ x = post z u + δ (-2) (-1) k := by
  obtain ⟨v,hv⟩ := represent (inv (Q.map u))
  obtain ⟨k,hk⟩ := (homBoundary (𝟙 _) (v ≫ u)).mp (by rw [Q.map_id,Q.map_comp,hv,IsIso.inv_hom_id])
  refine ⟨post x v,x.comp k rfl,by rw [dpost,h,post_zero],?_⟩
  rw [post_post,dprod,h,hk,Cochain.zero_comp,Cochain.comp_sub]
  change x = post x (v ≫ u) + (post x (𝟙 R) - post x (v ≫ u) - 0)
  rw [post_id]; abel

lemma reflect_neg (u : K ⟶ L) [IsIso (Q.map u)] (x : Cochain L R (-1)) (h : δ (-1) 0 x = 0)
    (k : Cochain K R (-2)) (hk : pre u x = δ (-2) (-1) k) :
    ∃ l : Cochain L R (-2), x = δ (-2) (-1) l := by
  obtain ⟨v,hv⟩ := represent (inv (Q.map u))
  obtain ⟨y,hy⟩ := (homBoundary (𝟙 _) (v ≫ u)).mp (by rw [Q.map_id,Q.map_comp,hv,IsIso.inv_hom_id])
  refine ⟨pre v k - y.comp x (show (-1:ℤ) + -1 = -2 by decide),?_⟩
  rw [δ_sub,dpre,← hk,pre_pre,dprod,h,hy,Cochain.comp_zero,Cochain.sub_comp]
  change x = pre (v ≫ u) x - (0 - (pre (𝟙 L) x - pre (v ≫ u) x))
  rw [pre_id]; abel

end
end GeoVolumeTwo.RhDiagrams.DG

end

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex DerivedCategory
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh GeoVolumeTwo.Recollement
open GeoVolumeTwo.Disks GeoVolumeTwo.RhRecollement
namespace GeoVolumeTwo.RhDiagrams.DG
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open scoped Classical
local notation "Z" => Cochain.ofHom

variable {A B : Diagram} {K L : V} {n : ℤ}
abbrev fromPoint (M : Model A) (x : Cochain (double A.c step) K n) :=
  pre (projPoint M) (x.map Zp)

lemma lower_fromPoint (M : Model A) (x : Cochain (double A.c step) K n) :
    lower pt (fromPoint M x) = pre (atRes M) x := by
  have e : fromPoint M x = raise pt (pre (atRes M) x) := by
    unfold fromPoint raise
    rw [map_pre,pre_pre]
    have eq : eta pt (total M) ≫ sky.map (atRes M) = projPoint M := by
      ext i : 1
      exact (pt.homEquiv _ _).apply_symm_apply ((projPoint M).f i)
    rw [eq]
  rw [e,lower_raise]

lemma lower_post (M : Model A) (x : Cochain (total M) (sky.obj K) n) (v : K ⟶ L) :
    lower pt (post x (sky.map v)) = post (lower pt x) v := by
  have e : atZero.map (sky.map v) ≫ coun pt L = coun pt K ≫ v := by
    apply HomologicalComplex.Hom.ext; funext i
    exact pt.counit.naturality (v.f i)
  unfold lower
  rw [map_post,post_post,post_post,e]

lemma dfromPoint (M : Model A) (x : Cochain (double A.c step) K n) {m : ℤ} :
    δ n m (fromPoint M x) = fromPoint M (δ n m x) := by
  unfold fromPoint
  rw [dpre,δ_map]

lemma fromPoint_post (M : Model A) (x : Cochain (double A.c step) K n) (v : K ⟶ L) :
    fromPoint M (post x v) = post (fromPoint M x) (sky.map v) := by
  unfold fromPoint
  rw [map_post,pre_post]

lemma fromPoint_ofHom (M : Model A) (t : double A.c step ⟶ K) :
    fromPoint M (Z t) = Z (projPoint M ≫ sky.map t) := by
  unfold fromPoint
  rw [Cochain.map_ofHom,pre_comp]

lemma sky_neg (M : Model A) (x : Cochain (total M) (sky.obj K) (-1)) (h : δ (-1) 0 x = 0) :
    ∃ (z : Cochain (double A.c step) K (-1)) (k : Cochain (total M) (sky.obj K) (-2)),
      δ (-1) 0 z = 0 ∧ x = fromPoint M z + δ (-2) (-1) k := by
  obtain ⟨z,k,hz,hk⟩ := res_neg (atRes M) (lower pt x)
    (by rw [dlower,h];simp [lower,post])
  refine ⟨z,raise pt k,hz,?_⟩
  rw [← lower_fromPoint] at hk
  rw [draise,← raise_lower pt x,hk]
  unfold raise
  rw [Cochain.map_add,pre_add]
  exact congrArg (· + raise pt (δ (-2) (-1) k)) (raise_lower pt (fromPoint M z))

lemma post_reflect (u : K ⟶ L) [IsIso (Q.map u)] {P : V} (x : Cochain P K (-1))
    (h : δ (-1) 0 x = 0) (k : Cochain P L (-2)) (hk : post x u = δ (-2) (-1) k) :
    ∃ l : Cochain P K (-2), x = δ (-2) (-1) l := by
  obtain ⟨v,y,hy⟩ := retract u
  refine ⟨post k v + x.comp y (show (-1:ℤ) + -1 = -2 by decide),?_⟩
  rw [δ_add,dpost,← hk,post_post,dprod,h,hy,Cochain.zero_comp,Cochain.comp_sub]
  change x = post x (u ≫ v) + (post x (𝟙 K) - post x (u ≫ v) - 0)
  rw [post_id]; abel

lemma noLower {Y W : Vec} {d : Y ⟶ W} (x : Cochain (double A.c step) (double d step) (-2)) :
    x = 0 := by
  refine Cochain.ext _ _ fun p q h => ?_
  by_cases e : p = -1 ∨ p = 0
  · exact (isZero_double_X d step q (by omega) (by omega)).eq_of_tgt _ _
  exact (isZero_double_X A.c step p (by omega) (by omega)).eq_of_src _ _

lemma monoPost {b : double B.c step ⟶ cell (mon B)} (hb : Components b (𝟙 _) B.v)
    (x : Cochain (double A.c step) (double B.c step) (-1)) (hx : post x b = 0) : x = 0 := by
  have hm : Mono (b.f (-1)) := mono_of_mono_fac (hb.1.trans (Category.comp_id _))
  refine Cochain.ext _ _ fun p q h => ?_
  by_cases e : q = -1
  · subst e
    have l := Cochain.congr_v hx p (-1) h
    simp only [post,Cochain.comp_zero_cochain_v,Cochain.ofHom_v,Cochain.zero_v] at l
    apply (cancel_mono (b.f (-1))).mp
    simpa using l
  by_cases e' : q = 0
  · exact (isZero_double_X A.c step p (by omega) (by omega)).eq_of_src _ _
  exact (isZero_double_X B.c step q e e').eq_of_tgt _ _


lemma liftPost {b : double B.c step ⟶ cell (mon B)} (hb : Components b (𝟙 _) B.v)
    (x : Cochain (double A.c step) (cell (mon B)) (-1)) :
    ∃ k : Cochain (double A.c step) (double B.c step) (-1), post k b = x := by
  have hi : IsIso (b.f (-1)) := IsIso.of_isIso_fac_right hb.1
  let k := Cochain.mk (F := double A.c step) (G := double B.c step) (n := -1)
    fun p q h => if e : q = -1 then x.v p q h ≫
      (by subst e; exact inv (b.f (-1)) : (cell (mon B)).X q ⟶ (double B.c step).X q) else 0
  refine ⟨k,Cochain.ext _ _ fun p q h => ?_⟩
  by_cases e : q = -1
  · subst e
    simp [k,post]
  by_cases e' : q = 0
  · exact (isZero_double_X A.c step p (by omega) (by omega)).eq_of_src _ _
  exact (isZero_double_X _ step q e e').eq_of_tgt _ _

lemma vertical {b : double B.c step ⟶ cell (mon B)} (hb : Components b (𝟙 _) B.v)
    (x : Cochain (double A.c step) (cell (mon B)) (-1)) (hx : δ (-1) 0 x = 0) :
    ∃ (k : Cochain (double A.c step) (double B.c step) (-1))
      (t : double A.c step ⟶ double B.c step) (w : A.van ⟶ B.van),
      post k b = x ∧ δ (-1) 0 k = Z t ∧ Components t 0 w ∧ A.c ≫ w = 0 ∧ w ≫ B.v = 0 := by
  obtain ⟨k,rfl⟩ := liftPost hb x
  obtain ⟨t,ht⟩ : ∃ t, δ (-1) 0 k = Z t := by rw [δ_neg_one_cochain]; exact ⟨_,rfl⟩
  obtain ⟨a,w,hw,comm⟩ := componentsExist t
  rw [dpost,ht,post_comp] at hx
  have tz : t ≫ b = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    simpa only [Cochain.ofHom_v,Cochain.zero_v,zero_f_apply] using Cochain.congr_v hx i i (add_zero _)
  have h := componentsComp hw hb
  rw [tz,Category.comp_id] at h
  have az : a = 0 := by
    apply (cancel_epi (doubleXIso₀ A.c step).hom).mp
    rw [← h.1];simp
  subst a
  refine ⟨k,t,w,rfl,ht,hw,by simpa using comm,?_⟩
  apply (cancel_epi (doubleXIso₁ A.c step (by decide)).hom).mp
  rw [← h.2];simp

end GeoVolumeTwo.RhDiagrams.DG

end

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex DerivedCategory
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh GeoVolumeTwo.Recollement
open GeoVolumeTwo.Disks GeoVolumeTwo.RhRecollement
namespace GeoVolumeTwo.RhDiagrams.DG
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open scoped Classical
local notation "Z" => Cochain.ofHom
variable {A B : Diagram} (M : Model A) (N : Model B)
abbrev tgt := atZero.obj (push.obj N.R.I)
abbrev middle := push.obj N.R.I ⊞ sky.obj (double B.c step)
abbrev φ := diff _ _ N.s
abbrev Snd := mappingCocone.snd (φ N)
abbrev Fst := mappingCocone.fst (φ N)

structure Split : Prop where
  bound : N.R.I.IsStrictlyGE (-1)
  fac : ∃ (b : double B.c step ⟶ cell (mon B)) (r : cell (mon B) ⟶ tgt N),
    Components b (𝟙 _) B.v ∧ IsIso (Q.map r) ∧ N.s = b ≫ r

structure Pure (p : total M ⟶ total N) (t : double A.c step ⟶ double B.c step) : Prop where
  op : p ≫ projOpen N = 0
  pt : p ≫ projPoint N = projPoint M ≫ sky.map t
  snd : pre p (Snd N) = 0

lemma diff_post (k : Cochain (total M) (middle N) (-1)) :
    post k (φ N) = post (post k biprod.fst) (unit _) - post (post k biprod.snd) (sky.map N.s) := by
  unfold φ diff
  rw [biprod.desc_eq,Preadditive.comp_neg,← sub_eq_add_neg,post_sub_map,post_post,post_post]

/-- Once the open map and the comparison homotopy are fixed, a difference of strict lifts is detected faithfully. The first component of the target gluing map kills the remaining ambiguity. -/
lemma pure_injective (s : Split N) (p : total M ⟶ total N) (t : double A.c step ⟶ double B.c step)
    (hp : Pure M N p t) (ht : ∀ b : double B.c step ⟶ cell (mon B), Components b (𝟙 _) B.v → t ≫ b = 0) (e : Q.map p = 0) : t = 0 := by
  obtain ⟨b,r,hb,hr,fac⟩ := s.fac
  have ht' : t ≫ N.s = 0 := by rw [fac,← Category.assoc,ht b hb,zero_comp]
  have := (costalk _ N.R.inj _ N.s).1
  obtain ⟨k,l,hk,hl⟩ := (fiberBoundary (φ N) p 0).mp (by rw [e,Q.map_zero])
  rw [zero_comp,Cochain.ofHom_zero,sub_zero] at hk
  have ho : δ (-1) 0 (post k biprod.fst) = 0 := by
    rw [dpost,hk,post_comp,Category.assoc,hp.op,Cochain.ofHom_zero]
  obtain ⟨z,hz⟩ := open_exact M N s.bound _ ho
  let j := post k (biprod.snd : middle N ⟶ _)
  have hj : δ (-1) 0 j = fromPoint M (Z t) := by
    unfold j
    rw [dpost,hk,post_comp,Category.assoc,hp.pt,fromPoint_ofHom]
  have he : post j (sky.map N.s) = δ (-2) (-1) (l + post z (unit _)) := by
    rw [hp.snd,show pre (0 : total M ⟶ total N) (Snd N) = 0 by simp [pre],
      sub_zero,zero_eq_neg,diff_post,← hz] at hl
    rw [δ_add,dpost]
    exact (sub_eq_zero.mp (by rw [add_sub_assoc];exact hl)).symm
  let i := lower pt j
  have di : δ (-1) 0 i = pre (atRes M) (Z t) := by
    unfold i
    rw [dlower,hj,lower_fromPoint]
  have ei : post i N.s = δ (-2) (-1) (lower pt (l + post z (unit _))) := by
    rw [dlower,← he,lower_post]
  have := allVec (atZero.obj (total M))
  obtain ⟨a,ha⟩ := represent (inv (Q.map (atRes M)))
  have ha' : Q.map (a ≫ atRes M) = 𝟙 _ := by rw [Q.map_comp,ha,IsIso.inv_hom_id]
  have := allVec (double A.c step)
  obtain ⟨u,hu⟩ := (homBoundary (𝟙 _) (a ≫ atRes M)).mp (by rw [Q.map_id,ha'])
  let y := pre a i + post u t
  have dy : δ (-1) 0 y = Z t := by
    unfold y
    rw [δ_add,dpre,dpost,di,hu,pre_pre,pre_comp,post_sub,post_comp,post_comp,Category.id_comp]
    abel
  have ey : post (post y b) r = δ (-2) (-1) (pre a (lower pt (l + post z (unit _)))) := by
    rw [post_post,← fac,dpre,← ei,pre_post]
    unfold y
    rw [post_add,post_post,ht']
    simp [post]
  have cy : δ (-1) 0 (post y b) = 0 := by
    rw [dpost,dy,post_comp,ht b hb,Cochain.ofHom_zero]
  obtain ⟨m,hm⟩ := post_reflect r _ cy _ ey
  rw [noLower m,δ_zero] at hm
  rw [monoPost hb y hm,δ_zero] at dy
  apply HomologicalComplex.Hom.ext
  funext n
  simpa only [Cochain.ofHom_v,Cochain.zero_v,zero_f_apply] using Cochain.congr_v dy.symm n n (add_zero _)

lemma decompose_neg (s : Split N) (x : Cochain (total M) (sky.obj (tgt N)) (-1))
    (hx : δ (-1) 0 x = 0) :
    ∃ (t : double A.c step ⟶ double B.c step) (w : A.van ⟶ B.van)
      (k : Cochain (total M) (sky.obj (double B.c step)) (-1))
      (l : Cochain (total M) (sky.obj (tgt N)) (-2)),
      Components t 0 w ∧ A.c ≫ w = 0 ∧ w ≫ B.v = 0 ∧
      δ (-1) 0 k = Z (projPoint M ≫ sky.map t) ∧
      x = post k (sky.map N.s) + δ (-2) (-1) l := by
  obtain ⟨b,r,hb,hr,fac⟩ := s.fac
  obtain ⟨z,y,hz,hy⟩ := sky_neg M x hx
  obtain ⟨u,v,hu,hv⟩ := induce_neg r z hz
  obtain ⟨k,t,w,hk,ht,hw,h₁,h₂⟩ := vertical hb u hu
  refine ⟨t,w,fromPoint M k,fromPoint M v + y,hw,h₁,h₂,?_,?_⟩
  · rw [dfromPoint,ht,fromPoint_ofHom]
  · rw [hy,hv,fac,← fromPoint_post,← post_post,hk,δ_add,dfromPoint,← add_assoc]
    unfold fromPoint
    rw [Cochain.map_add,pre_add]

/-- A map with both projections zero in the derived category can still carry a nonzero homotopy. Turn it into a correction of the vanishing-space arrow. -/
lemma pure_surjective (s : Split N) (p : total M ⟶ total N)
    (ho : Q.map (p ≫ projOpen N) = 0) (hp : Q.map (p ≫ projPoint N) = 0) :
    ∃ (t : double A.c step ⟶ double B.c step) (w : A.van ⟶ B.van),
      Components t 0 w ∧ A.c ≫ w = 0 ∧ w ≫ B.v = 0 ∧
      ∀ q, Pure M N q t → Q.map p = Q.map q := by
  have := N.R.inj
  have hi : CochainComplex.IsKInjective (push.obj N.R.I) := rightKI oj _
  have := allVec (double B.c step)
  have hj : CochainComplex.IsKInjective (sky.obj (double B.c step)) := rightKI pt _
  have hm : CochainComplex.IsKInjective (middle N) := sumKI _ _
  have hf : Q.map (p ≫ Fst N) = 0 := by
    have e : p ≫ Fst N = (p ≫ projOpen N) ≫ biprod.inl + (p ≫ projPoint N) ≫ biprod.inr := by
      unfold projOpen projPoint Fst φ
      simp only [Category.assoc, ← Preadditive.comp_add,biprod.total,Category.comp_id]
    rw [e,Q.map_add,Q.map_comp (p ≫ projOpen N),Q.map_comp (p ≫ projPoint N),ho,hp]
    simp
  obtain ⟨k,hk⟩ := (homBoundary (p ≫ Fst N) 0).mp (by rw [hf,Q.map_zero])
  rw [Cochain.ofHom_zero,sub_zero] at hk
  let x := -(pre p (Snd N) + post k (φ N))
  have hx : δ (-1) 0 x = 0 := by
    unfold x Snd
    rw [δ_neg,δ_add,dpost,hk,post_comp,closed,Category.assoc,neg_add_cancel,neg_zero]
  obtain ⟨t,w,j,l,ht,hc,hv,hj',hl⟩ := decompose_neg M N s x hx
  refine ⟨t,w,ht,hc,hv,fun q hq => ?_⟩
  have := (costalk _ N.R.inj _ N.s).1
  rw [fiberBoundary (φ N)]
  refine ⟨k - post j biprod.inr,l,?_,?_⟩
  · have e : q ≫ Fst N = (projPoint M ≫ sky.map t) ≫ biprod.inr := by
      apply biprod.hom_ext
      · rw [Category.assoc,Category.assoc,biprod.inr_fst,comp_zero]
        exact hq.op
      · rw [Category.assoc,Category.assoc,biprod.inr_snd,Category.comp_id]
        exact hq.pt
    rw [δ_sub,hk,dpost,hj',post_comp,e]
  · have eq : post (post j biprod.inr) (φ N) = -post j (sky.map N.s) := by
      rw [post_post,φ,diff,biprod.inr_desc]
      simp [post,Cochain.comp_neg]
    rw [hq.snd,sub_zero,post_sub,eq]
    unfold x at hl
    rw [neg_eq_iff_eq_neg] at hl
    change pre p (Snd N) = _
    rw [eq_sub_of_add_eq hl]
    abel
end GeoVolumeTwo.RhDiagrams.DG

end

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex DerivedCategory
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh GeoVolumeTwo.Recollement
open GeoVolumeTwo.Disks GeoVolumeTwo.RhRecollement
namespace GeoVolumeTwo.RhDiagrams.DG
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open scoped Classical
local notation "Z" => Cochain.ofHom
variable {A B : Diagram} (M : Model A) (N : Model B)

lemma opFaithful (a b : Disks.Arrow A B) (p : Q.obj (total M) ⟶ Q.obj (total N))
    (ha : Compatible M N a p) (hb : Compatible M N b p) : a.u = b.u := by
  obtain ⟨f,g,_,_,hf,hg,_,_,_,e,_⟩ := ha
  obtain ⟨f',g',_,_,hf',hg',_,_,_,e',_⟩ := hb
  have := N.R.inj
  have : CochainComplex.IsKInjective (push.obj N.R.I) := rightKI oj _
  have eq := mapEqKI openPull (e.symm.trans e')
  have nat (u : M.R.I ⟶ N.R.I) :
      res.map (projOpen M ≫ push.map u) ≫ (restrictIso _).hom = opRes M ≫ u := by
    have h : res.map (push.map u) ≫ (restrictIso _).hom = (restrictIso _).hom ≫ u := by
      ext n : 1
      exact oj.counit.naturality (u.f n)
    rw [res.map_comp (projOpen M),Category.assoc,h,opRes,Category.assoc]
  have eg : Q.map g = Q.map g' := by
    apply (cancel_epi (Q.map (opRes M))).mp
    rw [← Q.map_comp,← Q.map_comp,← nat,← nat,Q.map_comp _ (restrictIso _).hom,
      Q.map_comp _ (restrictIso _).hom,eq]
  have := N.R.exact
  have ef : f = f' := by
    apply (DerivedCategory.singleFunctor (Sh OpenLine) (-1)).map_injective
    change Q.map (Rh.single.map f) = Q.map (Rh.single.map f')
    apply (cancel_mono (Q.map N.R.aug)).mp
    rw [← Q.map_comp,← Q.map_comp,← Q_map_eq_of_homotopy _ hg.some,
      ← Q_map_eq_of_homotopy _ hg'.some,Q.map_comp,Q.map_comp,eg]
  subst f'
  exact (cancel_epi M.e.hom).mp (hf.symm.trans hf')

lemma componentsSub {t u : double A.c step ⟶ double B.c step}
    {a a' : A.near ⟶ B.near} {b b' : A.van ⟶ B.van}
    (ht : Components t a b) (hu : Components u a' b') :
    Components (t-u) (a-a') (b-b') := by
  constructor
  · rw [sub_f_apply,Preadditive.sub_comp,ht.1,hu.1,Preadditive.comp_sub]
  · rw [sub_f_apply,Preadditive.sub_comp,ht.2,hu.2,Preadditive.comp_sub]

structure Normal (P : Disks.Arrow A B → (total M ⟶ total N)) : Prop where
  compat : ∀ a, Compatible M N a (Q.map (P a))
  pt : ∀ a, ∃ t : double A.c step ⟶ double B.c step,
    Components t a.u a.w ∧ P a ≫ projPoint N = projPoint M ≫ sky.map t
  fixed : ∀ a b, a.u = b.u → P a ≫ projOpen N = P b ≫ projOpen N ∧
    pre (P a) (Snd N) = pre (P b) (Snd N)

lemma diffPure {P : Disks.Arrow A B → (total M ⟶ total N)} (h : Normal M N P)
    (a b : Disks.Arrow A B) (e : a.u = b.u)
    {t : double A.c step ⟶ double B.c step} (ht : Components t 0 (a.w-b.w)) :
    Pure M N (P a - P b) t := by
  obtain ⟨l,hl,el⟩ := h.pt a
  obtain ⟨r,hr,er⟩ := h.pt b
  obtain ⟨eo,es⟩ := h.fixed a b e
  have hd := componentsSub hl hr
  rw [e,sub_self] at hd
  have eq := componentsExt ht hd
  constructor
  · rw [Preadditive.sub_comp,eo,sub_self]
  · rw [Preadditive.sub_comp,el,er,eq,sky.map_sub,Preadditive.comp_sub]
  · unfold pre at *
    rw [Cochain.ofHom_sub,Cochain.sub_comp,es,sub_self]

lemma normal_inj (s : Split N) {P : Disks.Arrow A B → (total M ⟶ total N)}
    (h : Normal M N P) : Function.Injective (fun a => Q.map (P a)) := by
  intro a b e
  change Q.map (P a) = Q.map (P b) at e
  have hu := opFaithful M N a b _ (h.compat a) (e.symm ▸ h.compat b)
  have hc : A.c ≫ (a.w - b.w) = (0 : A.near ⟶ B.near) ≫ B.c := by
    rw [Preadditive.comp_sub,a.can,b.can,hu,sub_self,zero_comp]
  obtain ⟨t,ht⟩ := doubleMap _ _ hc
  have tz : t = 0 := by
    apply pure_injective M N s _ t (diffPure M N h a b hu ht) _ (by rw [Q.map_sub,e,sub_self])
    intro v hv
    have l := componentsComp ht hv
    rw [Preadditive.sub_comp,← a.var,← b.var,hu,sub_self,zero_comp] at l
    exact componentsExt l (by simp [Components])
  apply Disks.Arrow.ext hu
  apply sub_eq_zero.mp
  apply (cancel_epi (doubleXIso₁ A.c step (by decide)).hom).mp
  rw [← ht.2,tz];simp

lemma sameProj (a : Disks.Arrow A B) (p q : total M ⟶ total N)
    (hp : Compatible M N a (Q.map p)) (hq : Compatible M N a (Q.map q)) :
    Q.map ((p-q) ≫ projOpen N) = 0 ∧ Q.map ((p-q) ≫ projPoint N) = 0 := by
  obtain ⟨f,g,t,_,hf,hg,ht,_,_,l,r⟩ := hp
  obtain ⟨f',g',t',_,hf',hg',ht',_,_,l',r'⟩ := hq
  have ef := (openArrow M N a).unique hf hf'
  have et := componentsExt ht ht'
  subst f' t'
  have := N.R.inj
  have := M.R.exact
  have eg : Q.map g = Q.map g' := by
    apply (cancel_epi (Q.map M.R.aug)).mp
    rw [← Q.map_comp,← Q.map_comp,Q_map_eq_of_homotopy _ hg.some,
      Q_map_eq_of_homotopy _ hg'.some]
  constructor
  · rw [Q.map_comp,Q.map_sub,Preadditive.sub_comp,l,l',Q.map_comp (projOpen M),
      Q.map_comp (projOpen M),mapEqKI J eg,sub_self]
  · rw [Q.map_comp,Q.map_sub,Preadditive.sub_comp,r,r',sub_self]

theorem normal_bijective (s : Split N) (m : Marked M) (n : Marked N)
    {P : Disks.Arrow A B → (total M ⟶ total N)} (h : Normal M N P) :
    Function.Bijective (fun a => Q.map (P a)) := by
  refine ⟨normal_inj M N s h,?_⟩
  intro z
  have := (costalk _ N.R.inj _ N.s).1
  obtain ⟨p,rfl⟩ := represent z
  obtain ⟨a,ha⟩ := compatible_surjective M N m n (Q.map p)
  obtain ⟨ho,hp⟩ := sameProj M N a p (P a) ha (h.compat a)
  obtain ⟨t,w,ht,hc,hv,hq⟩ := pure_surjective M N s _ ho hp
  let b : Disks.Arrow A B := ⟨a.u,w+a.w,
    by rw [Preadditive.comp_add,hc,zero_add,a.can],
    by rw [Preadditive.add_comp,hv,zero_add,a.var]⟩
  have e : Components t 0 (b.w-a.w) := by simpa [b] using ht
  have eq := hq _ (diffPure M N h b a rfl e)
  rw [Q.map_sub,Q.map_sub] at eq
  exact ⟨b,(sub_left_inj.mp eq).symm⟩

end GeoVolumeTwo.RhDiagrams.DG

end

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex DerivedCategory
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.Rh
open GeoVolumeTwo.RhMonodromy
open GeoVolumeTwo.RhMonodromy.Acyclic GeoVolumeTwo.RhMonodromy.Cech GeoVolumeTwo.RhMonodromy.Circle
namespace GeoVolumeTwo.RhDiagrams.DG
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
local notation "Z" => Cochain.ofHom
variable {L M N : LS} {R : Res L} {P : Res M} {O : Res N}
  {T : Rh.fiber L ≅ Rh.fiber L} {S : Rh.fiber M ≅ Rh.fiber M} {W : Rh.fiber N ≅ Rh.fiber N}
  (D : Data 0 R T) (E : Data 0 P S) (F : Data 0 O W)

/-- Measure the discrepancy of the two sector splittings on disk sections, then take its germ. The restriction formula gives both the composition law and the change under a homotopy of lifts. -/
def Defect (g : R.I ⟶ P.I) (u : DD L ⟶ DD M)
    (h : Cochain (two (Circle.δ T)) (Rh.B.obj P.I) (-1)) : Prop :=
  ∀ x : DD L, ∃ y : Sec (P.I.X (-1)) (diskU 0),
    ρ 0 _ y = E.spl (u x) - pm 0 (g.f (-1)) (D.spl x) ∧
    h.v 0 (-1) (by decide) ((right (Circle.δ T)).inv x) = germD 0 _ y

lemma defect_ext {g g' : R.I ⟶ P.I} {u : DD L ⟶ DD M}
    {h h' : Cochain (two (Circle.δ T)) (Rh.B.obj P.I) (-1)}
    (a : Defect D E g u h) (b : Defect D E g' u h')
    (k : Cochain R.I P.I (-1)) (e : HomComplex.δ (-1) 0 k = Z g - Z g') :
    h - h' = pre D.comparisonMap (k.map boundary) := by
  have he := Cochain.congr_v e (-1) (-1) (add_zero _)
  rw [δ_v _ _ (by decide) _ _ _ _ (-2) 0 (by decide) (by decide)] at he
  have := P.bound
  rw [(P.I.isZero_of_isStrictlyGE (-1) (-2)).eq_of_tgt (k.v _ _ _) 0,zero_comp,zero_add,
    Int.negOnePow_zero,one_smul,Cochain.sub_v,Cochain.ofHom_v,Cochain.ofHom_v] at he
  apply Cochain.ext
  intro i j hij
  by_cases hi : i = 0
  · subst i
    have hj : j = -1 := by omega
    subst hj
    apply (cancel_epi (right (Circle.δ T)).inv).mp
    rw [Cochain.sub_v,Preadditive.comp_sub]
    simp only [pre,Cochain.zero_cochain_comp_v,Cochain.ofHom_v,D.map_right,
      Category.assoc,Iso.inv_hom_id_assoc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y,ey,hy⟩ := a x
    obtain ⟨z,ez,hz⟩ := b x
    change h.v 0 (-1) _ ((right _).inv x) - h'.v 0 (-1) _ ((right _).inv x) =
      boundary.map (k.v 0 (-1) _) (germD 0 _ (D.hi x))
    rw [hy,hz,germ_app]
    erw [← map_sub (germD 0 (P.I.X (-1))).hom y z]
    apply congrArg (germD 0 _)
    apply ρ_inj 0
    rw [map_sub,ey,ez,ρ_app,D.right_eq,map_neg,pm_comp,he]
    have eq : pm 0 (g.f (-1) - g'.f (-1)) (D.spl x) =
        pm 0 (g.f (-1)) (D.spl x) - pm 0 (g'.f (-1)) (D.spl x) := rfl
    rw [eq]; abel
  by_cases hl : i = -1
  · exact (boundary.map_isZero (P.I.isZero_of_isStrictlyGE (-1) j (by omega))).eq_of_tgt _ _
  exact (isZero_double_X _ step i hl hi).eq_of_src _ _

lemma defect_comp {g : R.I ⟶ P.I} {g' : P.I ⟶ O.I} {u : DD L ⟶ DD M} {v : DD M ⟶ DD N}
    {h : Cochain (two (Circle.δ T)) (Rh.B.obj P.I) (-1)}
    {k : Cochain (two (Circle.δ S)) (Rh.B.obj O.I) (-1)}
    (a : Defect D E g u h) (b : Defect E F g' v k)
    (t : two (Circle.δ T) ⟶ two (Circle.δ S))
    (ht : t.f 0 ≫ (right _).hom = (right _).hom ≫ u) :
    Defect D F (g ≫ g') (u ≫ v) (post h (Rh.B.map g') + pre t k) := by
  intro x
  obtain ⟨y,ey,hy⟩ := a x
  obtain ⟨z,ez,hz⟩ := b (u x)
  refine ⟨app (g'.f (-1)) _ y + z,?_,?_⟩
  · rw [map_add,ρ_app,ey,ez,map_sub,pm_comp,comp_f,ConcreteCategory.comp_apply]
    abel
  · have et : (right _).inv ≫ t.f 0 = u ≫ (right _).inv := by
      rw [Iso.inv_comp_eq,← Category.assoc,← ht,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    simp only [Cochain.add_v,post,pre,Cochain.comp_zero_cochain_v,Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v]
    have ex : t.f 0 ((right _).inv x) = (right _).inv (u x) := CategoryTheory.congr_fun et x
    change (Rh.B.map g').f (-1) (h.v 0 (-1) _ ((right _).inv x)) +
      k.v 0 (-1) _ (t.f 0 ((right _).inv x)) = _
    rw [hy,ex,hz]
    erw [germ_app,map_add (germD 0 (O.I.X (-1))).hom]


lemma defect_exists (f : L.val ⟶ M.val)
    (j : T.hom ≫ action (L := L) (M := M) f = action (L := L) (M := M) f ≫ S.hom) :
    ∃ h, Defect D E (liftMap R P f) (twiceMap L M f) h ∧
      HomComplex.δ (-1) 0 h = Z (D.comparisonMap ≫ Rh.B.map (liftMap R P f)) -
        Z (onCover _ j ≫ E.comparisonMap) := by
  let g := liftMap R P f
  let u := twiceMap L M f
  let d := Circle.δ T
  let m := E.spl.comp u.hom - (pm 0 (g.f (-1))).comp D.spl
  have hm (x) : Cech.δ 0 _ (m x) = 0 := by
    change Cech.δ 0 _ (E.spl (twiceMap L M f x) - pm 0 ((liftMap R P f).f (-1)) (D.spl x)) = 0
    rw [map_sub,E.split_eq,δ_pm,D.split_eq,ea_nat,sub_self]
  obtain ⟨w,hw⟩ := linear_glue 0 m hm
  have ew (x) : ρ 0 _ (w x) = E.spl (u x) - pm 0 (g.f (-1)) (D.spl x) := hw x
  let H : Cochain (two d) (Rh.B.obj P.I) (-1) :=
    Cochain.mk fun i l _ => if e : i = 0 ∧ l = -1 then
      eqToHom (congrArg (two d).X e.1) ≫ (right d).hom ≫ ModuleCat.ofHom w ≫
        germD 0 _ ≫ eqToHom (congrArg (Rh.B.obj P.I).X e.2.symm) else 0
  have ev : H.v 0 (-1) (by decide) = (right d).hom ≫ ModuleCat.ofHom w ≫ germD 0 _ := by simp [H]
  refine ⟨H,fun x => ⟨w x,ew x,?_⟩,?_⟩
  · rw [ev]
    simp [d]
  have lo (x) : app (g.f (-1)) _ (D.lo x) - E.lo (u x) = w (d x) := by
    apply ρ_inj 0
    rw [map_sub,ρ_app,D.left_eq,E.left_eq,map_sub,ew]
    have h₁ : Circle.δ S (u x) = u (d x) := intertwine_δ f j x
    rw [h₁,show pm 0 (g.f (-1)) (pa 0 R x) = pa 0 P (u x) from pa_nat R P f x]
    unfold d; abel
  have hi (x) : app (g.f 0) _ (D.hi x) - E.hi (u x) = app (P.I.d (-1) 0) _ (w x) := by
    apply ρ_inj 0
    rw [map_sub,ρ_app,ρ_app,D.right_eq,E.right_eq,ew,map_sub,map_neg,pm_comp,pm_comp,g.comm]
    abel
  apply Cochain.ext
  intro i l hil
  have el : i = l := by omega
  cases el
  rw [Cochain.sub_v,Cochain.ofHom_v,Cochain.ofHom_v,comp_f,comp_f]
  by_cases hn : i = -1
  · subst i
    rw [δ_v _ _ (by decide) _ _ _ _ (-2) 0 (by decide) (by decide),ev,
      show H.v (-1) (-2) _ = 0 by simp [H],zero_comp,zero_add,Int.negOnePow_zero,one_smul,
      double_d _ step (by decide),D.map_left,E.map_left,← Category.assoc ((onCover _ j).f (-1)),
      onCover_left f j]
    simp only [d,right,left,Category.assoc,Iso.inv_hom_id_assoc,← Preadditive.comp_sub]
    apply congrArg (fun v => (left d).hom ≫ v)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change germD 0 _ (w (d x)) =
      boundary.map (g.f (-1)) (germD 0 _ (D.lo x)) - germD 0 _ (E.lo (u x))
    rw [germ_app,← lo,map_sub]
  by_cases hz : i = 0
  · subst i
    rw [δ_v _ _ (by decide) _ _ _ _ (-1) 1 (by decide) (by decide),ev,
      double_d_eq_zero₀ _ step 0 1 (by decide),zero_comp,smul_zero,add_zero,
      D.map_right,E.map_right,← Category.assoc ((onCover _ j).f 0),onCover_right f j]
    simp only [d,Category.assoc,← Preadditive.comp_sub]
    apply congrArg (fun v => (right d).hom ≫ v)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change boundary.map (P.I.d (-1) 0) (germD 0 _ (w x)) =
      boundary.map (g.f 0) (germD 0 _ (D.hi x)) - germD 0 _ (E.hi (u x))
    rw [germ_app,germ_app,← hi,map_sub]
  exact (isZero_double_X _ step i hn hz).eq_of_src _ _

end GeoVolumeTwo.RhDiagrams.DG

end

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex DerivedCategory
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh GeoVolumeTwo.Recollement
open GeoVolumeTwo.Disks GeoVolumeTwo.RhRecollement GeoVolumeTwo.RhMonodromy
open GeoVolumeTwo.RhMonodromy.Acyclic GeoVolumeTwo.RhMonodromy.Cech GeoVolumeTwo.RhMonodromy.Circle
namespace GeoVolumeTwo.RhDiagrams.DG
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open scoped Classical
local notation "Z" => Cochain.ofHom

structure Frame (A : Diagram) where
  L : LS
  T : Rh.fiber L ≅ Rh.fiber L
  pos : Positive L T
  e : Rh.fiber L ≅ A.near
  inter : T.hom ≫ e.hom = e.hom ≫ (mon A).hom
  j : cell T ≅ cell (mon A)
  hj : OnCells e.hom j.hom
  b : double A.c step ⟶ cell (mon A)
  hb : Components b (𝟙 _) A.v

def frame (A : Diagram) : Frame A := by
  let M := (model_exists A).choose
  let j := changeBasis M.e M.inter
  exact ⟨M.L,M.T,M.pos,M.e,M.inter,j.choose,j.choose_spec,M.normalized.choose,
    M.normalized.choose_spec.1⟩

namespace Frame
variable {A B C : Diagram} (X : Frame A) (Y : Frame B) (W : Frame C)
abbrev R := chooseRes X.L
abbrev data := Cech.model X.L X.T X.pos
abbrev α := X.b ≫ X.j.inv ≫ Circle.embed X.T
abbrev r := X.j.inv ≫ Circle.embed X.T ≫ X.data.comparisonMap

def comparison : Q.obj (atZero.obj (push.obj X.R.I)) ≅ Q.obj (cell (mon A)) :=
  (Cech.iso X.L X.T X.pos).symm ≪≫ Circle.reduction X.T ≪≫ Q.mapIso X.j

lemma compare_inv : X.comparison.inv = Q.map X.r := by
  unfold r
  rw [Q.map_comp,Q.map_comp]
  rfl

def model : Model A where
  L := X.L
  T := X.T
  pos := X.pos
  e := X.e
  inter := X.inter
  R := X.R.toResolution
  compare := X.comparison
  s := X.b ≫ X.r
  normalized := ⟨X.b,X.hb,by rw [Q.map_comp,← X.compare_inv,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

lemma marked : Marked X.model := by
  refine ⟨X.j.hom,X.hj,?_⟩
  change X.comparison.hom = (canonical X.L X.T X.pos X.R.toResolution).hom ≫ Q.map X.j.hom
  simp only [comparison,canonical,R,Iso.trans_hom,RhMonodromy.Boundary.changeResolution,
    RhMonodromy.Boundary.induced_id,Category.id_comp,Category.assoc]
  rfl

lemma split : Split X.model := by
  refine ⟨X.R.bound,X.b,X.r,X.hb,?_,rfl⟩
  rw [← X.compare_inv]
  infer_instance

lemma α_s : X.α ≫ X.data.comparisonMap = X.model.s := by
  simp only [α,Category.assoc]
  rfl

lemma α_nat (a : Disks.Arrow A B) (t : double A.c step ⟶ double B.c step)
    (ht : Components t a.u a.w) (f : X.L.val ⟶ Y.L.val)
    (hf : action (L := X.L) (M := Y.L) f ≫ Y.e.hom = X.e.hom ≫ a.u)
    (j : X.T.hom ≫ action (L := X.L) (M := Y.L) f = action (L := X.L) (M := Y.L) f ≫ Y.T.hom) :
    X.α ≫ onCover _ j = t ≫ Y.α := by
  obtain ⟨u,hu,_⟩ := RhMonodromy.cellularMap _ _ _ _ _ j
  obtain ⟨v,hv,_⟩ := RhMonodromy.cellularMap _ _ _ _ _ (interArrow a)
  have h₁ : X.b ≫ v = t ≫ Y.b := by
    have h := componentsComp X.hb (show Components v a.u a.u from hv)
    have k := componentsComp ht Y.hb
    rw [Category.id_comp,a.var] at h
    rw [Category.comp_id] at k
    exact componentsExt h k
  have h₂ : X.j.inv ≫ u = v ≫ Y.j.inv := by
    rw [Iso.inv_comp_eq,← Category.assoc]
    apply (cancel_mono Y.j.hom).mp
    rw [Category.assoc (X.j.hom ≫ v),Iso.inv_hom_id,Category.comp_id]
    have h := componentsComp (show Components u _ _ from hu) (show Components Y.j.hom _ _ from Y.hj)
    rw [hf] at h
    exact componentsExt h (componentsComp (show Components X.j.hom _ _ from X.hj) hv)
  have h₃ : Circle.embed X.T ≫ onCover _ j = u ≫ Circle.embed Y.T := by
    have d : Circle.diag _ ≫ twice (action (L := X.L) (M := Y.L) f) =
        action (L := X.L) (M := Y.L) f ≫ Circle.diag _ := rfl
    have i : incl _ ≫ twice (action (L := X.L) (M := Y.L) f) =
        action (L := X.L) (M := Y.L) f ≫ incl _ := by
      ext x
      · exact map_zero (action (L := X.L) (M := Y.L) f).hom
      · rfl
    apply from_double_hom_ext
    · apply (cancel_mono (left _).hom).mp
      simp [embed,onCover,Circle.square,left,right,reassoc_of% hu.1,d]
    · apply (cancel_mono (right _).hom).mp
      simp [embed,onCover,Circle.square,left,right,reassoc_of% hu.2,i]
  unfold α
  rw [Category.assoc,Category.assoc,h₃,← Category.assoc X.j.inv,h₂,Category.assoc v,
    ← Category.assoc X.b,h₁,Category.assoc]
end Frame
end GeoVolumeTwo.RhDiagrams.DG

end

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex DerivedCategory
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh GeoVolumeTwo.Recollement
open GeoVolumeTwo.Disks GeoVolumeTwo.RhRecollement GeoVolumeTwo.RhMonodromy
open GeoVolumeTwo.RhMonodromy.Acyclic GeoVolumeTwo.RhMonodromy.Cech GeoVolumeTwo.RhMonodromy.Circle
namespace GeoVolumeTwo.RhDiagrams.DG
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open scoped Classical
local notation "Z" => Cochain.ofHom
variable {A B C : Diagram} (M : Model A) (N : Model B) (O : Model C)

abbrev between (g : M.R.I ⟶ N.R.I) (t : double A.c step ⟶ double B.c step) :=
  biprod.map (push.map g) (sky.map t)
abbrev shiftH (h : Cochain (double A.c step) (tgt N) (-1)) : Cochain (middle M) (sky.obj (tgt N)) (-1) :=
  -pre biprod.snd (h.map Zp)

abbrev Over (g : M.R.I ⟶ N.R.I) (t : double A.c step ⟶ double B.c step)
    (h : Cochain (double A.c step) (tgt N) (-1)) (p : total M ⟶ total N) :=
  Tracks (φ M) (φ N) (between M N g t) (sky.map (atZero.map (push.map g))) (shiftH M N h) p

lemma over_exists (g : M.R.I ⟶ N.R.I) (t : double A.c step ⟶ double B.c step)
    (h : Cochain (double A.c step) (tgt N) (-1))
    (e : HomComplex.δ (-1) 0 h = Z (M.s ≫ atZero.map (push.map g)) - Z (t ≫ N.s)) :
    ∃ p, Over M N g t h p := by
  have eq : φ M ≫ sky.map (atZero.map (push.map g)) - between M N g t ≫ φ N =
      -((biprod.snd : middle M ⟶ _) ≫ sky.map (M.s ≫ atZero.map (push.map g))) +
        biprod.snd ≫ sky.map (t ≫ N.s) := by
    apply biprod.hom_ext'
    · simp [φ,diff,between,Preadditive.comp_sub,Preadditive.comp_add]
      rw [sub_eq_zero]
      ext i : 1
      exact (pt.unit.naturality ((push.map g).f i)).symm
    · simp [φ,diff,between,Preadditive.comp_sub,Preadditive.comp_add,Preadditive.neg_comp]
  apply tracks_exists
  unfold shiftH
  rw [δ_neg,dpre,δ_map,e,Cochain.map_sub,Cochain.map_ofHom,Cochain.map_ofHom,pre_sub,
    pre_comp,pre_comp,← Cochain.ofHom_sub (φ M ≫ sky.map (atZero.map (push.map g))),eq,Cochain.ofHom_add,Cochain.ofHom_neg]
  rw [neg_sub,neg_add_eq_sub]

lemma over_op {g : M.R.I ⟶ N.R.I} {t h p} (x : Over M N g t h p) :
    p ≫ projOpen N = projOpen M ≫ push.map g := by
  unfold projOpen
  rw [← Category.assoc,x.fst,Category.assoc,between,biprod.map_fst,Category.assoc]

lemma over_pt {g : M.R.I ⟶ N.R.I} {t h p} (x : Over M N g t h p) :
    p ≫ projPoint N = projPoint M ≫ sky.map t := by
  unfold projPoint
  rw [← Category.assoc,x.fst,Category.assoc,between,biprod.map_snd,Category.assoc]

lemma over_comp {g : M.R.I ⟶ N.R.I} {g' : N.R.I ⟶ O.R.I} {t h p t' h' p'}
    (x : Over M N g t h p) (y : Over N O g' t' h' p') :
    Over M O (g ≫ g') (t ≫ t') (post h (atZero.map (push.map g')) + pre t h') (p ≫ p') := by
  have eq : between M O (g ≫ g') (t ≫ t') = between M N g t ≫ between N O g' t' := by
    unfold between
    apply biprod.hom_ext <;> simp
  have e : shiftH M O (post h (atZero.map (push.map g')) + pre t h') =
      post (shiftH M N h) (sky.map (atZero.map (push.map g'))) + pre (between M N g t) (shiftH N O h') := by
    unfold shiftH
    rw [Cochain.map_add,map_post,map_pre,pre_add,pre_post,pre_pre]
    have ep {G H I : X} (f : G ⟶ H) (z : Cochain H I (-1)) :
        pre f (-z) = -pre f z := by simp [pre,Cochain.comp_neg]
    have eqn {G H I : X} (f : H ⟶ I) (z : Cochain G H (-1)) :
        post (-z) f = -post z f := by simp [post,Cochain.neg_comp]
    rw [eqn,ep,pre_pre,between,biprod.map_snd,neg_add]
  unfold Over
  rw [eq,e,push.map_comp,atZero.map_comp,sky.map_comp]
  exact x.comp y

lemma over_equal {g g' : M.R.I ⟶ N.R.I} {t h p h' p'}
    (x : Over M N g t h p) (y : Over M N g' t h' p')
    (k : Cochain M.R.I N.R.I (-1))
    (hk : HomComplex.δ (-1) 0 k = Z g - Z g')
    (he : h - h' = pre M.s (k.map boundary)) : Q.map p = Q.map p' := by
  have := (costalk _ N.R.inj _ N.s).1
  let a := pre (biprod.fst : middle M ⟶ _) (post (k.map J) (biprod.inl : _ ⟶ middle N))
  let l := (k.map boundary).map Zp
  apply x.equal y a l
  · have e : between M N g t - between M N g' t =
        (biprod.fst ≫ push.map g ≫ biprod.inl) - (biprod.fst ≫ push.map g' ≫ biprod.inl) := by
      apply biprod.hom_ext <;> simp [between,Preadditive.sub_comp]
    unfold a
    rw [dpre,dpost,δ_map,hk,Cochain.map_sub,Cochain.map_ofHom,Cochain.map_ofHom,
      post_sub,post_comp,post_comp,pre_sub,pre_comp,pre_comp,← Cochain.ofHom_sub
      (between M N g t),e,Cochain.ofHom_sub]
  · unfold l
    rw [δ_map,δ_map,hk,Cochain.map_sub,Cochain.map_sub,Cochain.map_ofHom,
      Cochain.map_ofHom,Cochain.map_ofHom,Cochain.map_ofHom]
    rfl
  · have nat : pre (unit (push.obj M.R.I)) l = post (k.map J) (unit (push.obj N.R.I)) := by
      refine Cochain.ext _ _ fun i j hij => ?_
      simp only [pre,post,Cochain.zero_cochain_comp_v,Cochain.comp_zero_cochain_v,Cochain.ofHom_v]
      exact (pt.unit.naturality (J.map (k.v i j hij))).symm
    have mid : post a (φ N) = pre biprod.fst (post (k.map J) (unit (push.obj N.R.I))) := by
      unfold a
      rw [← pre_post,post_post,φ,diff,biprod.inl_desc]
    have d : φ M = biprod.fst ≫ unit (push.obj M.R.I) - biprod.snd ≫ sky.map M.s := by
      rw [φ,diff,biprod.desc_eq,Preadditive.comp_neg,sub_eq_add_neg]
    have sub {G H I : X} (f g : G ⟶ H) (z : Cochain H I (-1)) :
        pre (f-g) z = pre f z - pre g z := by simp only [pre,Cochain.ofHom_sub,Cochain.sub_comp]
    have ep {G H I : X} (f : G ⟶ H) (z : Cochain H I (-1)) :
        pre f (-z) = -pre f z := by simp [pre,Cochain.comp_neg]
    unfold shiftH
    rw [neg_sub_neg,← pre_sub,← Cochain.map_sub,← neg_sub,he,Cochain.map_neg,map_pre,
      mid,d,sub,← pre_pre,← pre_pre,nat,ep]
    change -pre (biprod.snd : middle M ⟶ _) (pre (sky.map M.s) l) = _
    abel
end GeoVolumeTwo.RhDiagrams.DG

end

noncomputable section
open CategoryTheory Limits CochainComplex HomComplex HomologicalComplex DerivedCategory
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh GeoVolumeTwo.Recollement
open GeoVolumeTwo.Disks GeoVolumeTwo.RhRecollement GeoVolumeTwo.RhMonodromy
open GeoVolumeTwo.RhMonodromy.Acyclic GeoVolumeTwo.RhMonodromy.Cech GeoVolumeTwo.RhMonodromy.Circle
namespace GeoVolumeTwo.RhDiagrams.DG
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open scoped Classical
local notation "Z" => Cochain.ofHom
namespace Frame
variable {A B C : Diagram} (X : Frame A) (Y : Frame B) (W : Frame C)

abbrev admissible (a : Disks.Arrow A B) (f : X.L.val ⟶ Y.L.val) :=
  action (L := X.L) (M := Y.L) f ≫ Y.e.hom = X.e.hom ≫ a.u

/-- A realization records the actual resolution lift, the point map and the correction specified by the chosen sector splittings. -/
structure Real (a : Disks.Arrow A B) (p : total X.model ⟶ total Y.model) where
  f : X.L.val ⟶ Y.L.val
  hf : X.admissible Y a f
  g : X.R.I ⟶ Y.R.I
  hg : Q.map X.R.aug ≫ Q.map g = Q.map (Rh.single.map f) ≫ Q.map Y.R.aug
  t : double A.c step ⟶ double B.c step
  ht : Components t a.u a.w
  h : Cochain (two (Circle.δ X.T)) (Rh.B.obj Y.R.I) (-1)
  hh : Defect X.data Y.data g (twiceMap X.L Y.L f) h
  hp : Over X.model Y.model g t (pre X.α h) p

lemma uniqueOpen {a b : Disks.Arrow A B} {f g : X.L.val ⟶ Y.L.val}
    (hf : X.admissible Y a f) (hg : X.admissible Y b g) (e : a.u = b.u) : f = g := by
  apply (openArrow X.model Y.model a).unique hf
  change X.admissible Y a g
  unfold admissible
  rw [e]
  exact hg

lemma exists_real (a : Disks.Arrow A B) :
    ∃ (p : total X.model ⟶ total Y.model) (z : Real X Y a p),
      z.g = liftMap X.R Y.R z.f := by
  obtain ⟨f,hf,_⟩ := openArrow X.model Y.model a
  change X.admissible Y a f at hf
  obtain ⟨t,ht⟩ := doubleMap _ _ a.can
  let j := RhMonodromy.intertwines _ _ _ _ X.pos Y.pos f
  obtain ⟨h,hh,e⟩ := defect_exists X.data Y.data f j
  let g := liftMap X.R Y.R f
  have he : HomComplex.δ (-1) 0 (pre X.α h) =
      Z (X.model.s ≫ Rh.B.map g) - Z (t ≫ Y.α ≫ Y.data.comparisonMap) := by
    rw [dpre,e,pre_sub,pre_comp,pre_comp,← Category.assoc,X.α_s,
      ← Category.assoc X.α,X.α_nat Y a t ht f hf j,Category.assoc]
  let G : X.model.R.I ⟶ Y.model.R.I := g
  have he' : HomComplex.δ (-1) 0 (pre X.α h) =
      Z (X.model.s ≫ atZero.map (push.map G)) - Z (t ≫ Y.model.s) := by
    rw [Y.α_s] at he
    exact he
  obtain ⟨p,hp⟩ := over_exists X.model Y.model G t _ he'
  exact ⟨p,⟨f,hf,g,RhMonodromy.Boundary.lift_fac _ _ f,t,ht,h,hh,hp⟩,rfl⟩

variable {X Y W}

lemma Real.equal {a : Disks.Arrow A B} {p q : total X.model ⟶ total Y.model}
    (x : Real X Y a p) (y : Real X Y a q) : Q.map p = Q.map q := by
  have ef := uniqueOpen X Y x.hf y.hf rfl
  have et := componentsExt x.ht y.ht
  have := X.R.exact
  have := Y.R.inj
  have eg : Q.map x.g = Q.map y.g := by
    apply (cancel_epi (Q.map X.R.aug)).mp
    rw [x.hg,y.hg,ef]
  obtain ⟨k,hk⟩ := (homBoundary _ _).mp eg
  have a' := x.hh
  rw [ef] at a'
  have e := defect_ext X.data Y.data a' y.hh k hk
  have h := x.hp
  rw [et] at h
  apply over_equal X.model Y.model h y.hp k hk
  rw [← pre_sub,e,pre_pre,X.α_s]

def Real.comp {a : Disks.Arrow A B} {b : Disks.Arrow B C}
    {p : total X.model ⟶ total Y.model} {q : total Y.model ⟶ total W.model}
    (x : Real X Y a p) (y : Real Y W b q) :
    Real X W (@CategoryStruct.comp Diagram _ A B C a b) (p ≫ q) := by
  let j := RhMonodromy.intertwines _ _ _ _ X.pos Y.pos x.f
  let v := onCover _ j
  let h := post x.h (Rh.B.map y.g) + pre v y.h
  refine ⟨x.f ≫ y.f,?_,x.g ≫ y.g,?_,x.t ≫ y.t,componentsComp x.ht y.ht,h,?_,?_⟩
  · change (stalk Rh.base).map (x.f ≫ y.f) ≫ W.e.hom = X.e.hom ≫ a.u ≫ b.u
    rw [Functor.map_comp,Category.assoc,y.hf,← Category.assoc,x.hf,Category.assoc]
  · rw [Q.map_comp,← Category.assoc,x.hg,Category.assoc,y.hg,Rh.single.map_comp,
      Q.map_comp,Category.assoc]
  · have u : twiceMap X.L W.L (x.f ≫ y.f) = twiceMap X.L Y.L x.f ≫ twiceMap Y.L W.L y.f := by
      unfold twiceMap action
      rw [Functor.map_comp]; rfl
    rw [u]
    exact defect_comp X.data Y.data W.data x.hh y.hh v (onCover_right x.f j)
  · unfold h
    rw [pre_add,pre_post,pre_pre,X.α_nat Y a x.t x.ht x.f x.hf j,← pre_pre x.t Y.α]
    exact over_comp X.model Y.model W.model (g := x.g) (g' := y.g) (t := x.t) (t' := y.t)
      (h := pre X.α x.h) (h' := pre Y.α y.h) (p := p) (p' := q) x.hp y.hp

lemma Real.compat {a : Disks.Arrow A B} {p : total X.model ⟶ total Y.model}
    (x : Real X Y a p) : Compatible X.model Y.model a (Q.map p) := by
  obtain ⟨u,hu,_⟩ := RhMonodromy.cellularMap _ _ _ _ _ (interArrow a)
  have := Y.R.inj
  have hg : Nonempty (Homotopy (X.R.aug ≫ x.g) (Rh.single.map x.f ≫ Y.R.aug)) := by
    obtain ⟨k,hk⟩ := (homBoundary (X.R.aug ≫ x.g) (Rh.single.map x.f ≫ Y.R.aug)).mp
      (by rw [Q.map_comp,Q.map_comp,x.hg])
    exact ⟨(Cochain.equivHomotopy _ _).symm ⟨k,by rw [hk,sub_add_cancel]⟩⟩
  exact ⟨x.f,x.g,x.t,u,x.hf,hg,x.ht,hu,
    compareNatural _ _ X.marked Y.marked a.u x.f x.g x.hf hg u hu,
    by rw [← Q.map_comp,over_op _ _ x.hp],by rw [← Q.map_comp,over_pt _ _ x.hp]⟩

variable (X Y)
def arrowMap (a : Disks.Arrow A B) := (exists_real X Y a).choose
def witness (a : Disks.Arrow A B) : Real X Y a (X.arrowMap Y a) :=
  (exists_real X Y a).choose_spec.choose

lemma normal : Normal X.model Y.model (X.arrowMap Y) := by
  refine ⟨fun a => (X.witness Y a).compat,?_,?_⟩
  · intro a
    let x := X.witness Y a
    exact ⟨x.t,x.ht,over_pt _ _ x.hp⟩
  intro a b hu
  let x := X.witness Y a
  let y := X.witness Y b
  have ef := uniqueOpen X Y x.hf y.hf hu
  have eg : x.g = y.g := by
    have a₁ : x.g = liftMap X.R Y.R x.f := (exists_real X Y a).choose_spec.choose_spec
    have b₁ : y.g = liftMap X.R Y.R y.f := (exists_real X Y b).choose_spec.choose_spec
    rw [a₁,b₁,ef]
  have eh : x.h = y.h := by
    have e := x.hh
    rw [ef,eg] at e
    have k := defect_ext X.data Y.data e y.hh 0 (by simp)
    rw [Cochain.map_zero,pre_zero] at k
    exact sub_eq_zero.mp k
  constructor
  · rw [over_op _ _ x.hp,over_op _ _ y.hp,eg]
  · have e := x.hp.snd
    rw [eg,eh] at e
    exact e.trans y.hp.snd.symm

def homEquiv : (A ⟶ B) ≃ (Q.obj (total X.model) ⟶ Q.obj (total Y.model)) :=
  Equiv.ofBijective _ (normal_bijective _ _ Y.split X.marked Y.marked (X.normal Y))

lemma hom_comp (f : A ⟶ B) (g : B ⟶ C) (W : Frame C) :
    X.homEquiv W (f ≫ g) = X.homEquiv Y f ≫ Y.homEquiv W g := by
  have e := (X.witness W (f ≫ g)).equal ((X.witness Y f).comp (Y.witness W g))
  exact e.trans (Q.map_comp _ _)

lemma hom_id : X.homEquiv X (𝟙 A) = 𝟙 _ := by
  obtain ⟨f,hf⟩ := (X.homEquiv X).surjective (𝟙 _)
  have h := X.hom_comp X (𝟙 A) f X
  rw [Category.id_comp,hf,Category.comp_id] at h
  exact h.symm

end Frame
end GeoVolumeTwo.RhDiagrams.DG

namespace GeoVolumeTwo.RhDiagrams
open DG
theorem classification : Specs.GeoVolumeTwo.RhDiagrams.classification := by
  exact classification_of_maps (fun A => (frame A).model) (fun A => (frame A).marked)
    (fun A B => (frame A).homEquiv (frame B))
    (fun A B f => ((frame A).witness (frame B) f).compat)
    (fun A => (frame A).hom_id)
    (fun A B C f g => (frame A).hom_comp (frame B) f g (frame C))
end GeoVolumeTwo.RhDiagrams

end
