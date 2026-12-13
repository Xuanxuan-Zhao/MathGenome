import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BundleQuotients
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BundleDescent
import Mathlib.AlgebraicGeometry.RelativeGluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.GeoVolumeTwo.BundleQuotients
open AlgebraicGeometry.Scheme.Modules
universe u
noncomputable section
namespace GeoVolumeTwo.BundleDescent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {S T X Y Z : Scheme.{u}} {E : S.Modules} {P R W : Over S}
local notation "pb" => Scheme.Modules.pullback

structure Pair (E : S.Modules) (P : Over S) where
  L : LineBundle P.left
  q : (pb P.hom).obj E ⟶ L.val
  epi : Epi q

attribute [local instance] Pair.epi

def rel (A B : Pair E P) := ∃ e : A.L.val ≅ B.L.val, A.q ≫ e.hom = B.q

instance pairSetoid : Setoid (Pair E P) where
  r := rel
  iseqv := by
    constructor
    · exact fun A => ⟨Iso.refl _, Category.comp_id _⟩
    · rintro A B ⟨e,h⟩
      exact ⟨e.symm, by simp [← h]⟩
    · rintro A B C ⟨e,h⟩ ⟨d,k⟩
      exact ⟨e ≪≫ d, by rw [Iso.trans_hom, ← Category.assoc, h, k]⟩

/-- Isomorphism classes of line quotients of the pullback of E. -/
abbrev Q (E : S.Modules) (P : Over S) := Quotient (pairSetoid (E := E) (P := P))

def res (g : R ⟶ P) (A : Pair E P) : Pair E R where
  L := ⟨(pb g.left).obj A.L.val, LineMaps.operations.2.2.2.2.1 _ _ A.L.property⟩
  q := (triangle E g).hom ≫ (pb g.left).map A.q
  epi := by infer_instance

def pull (g : R ⟶ P) : Q E P → Q E R :=
  Quotient.map (res g) (by
    rintro A B ⟨e,h⟩
    exact ⟨(pb g.left).mapIso e, by simp only [res, Functor.mapIso_hom, Category.assoc,
      ← Functor.map_comp, h]⟩)

lemma assocInv (E : S.Modules) (i : Y ⟶ X) (g : X ⟶ Z) (p : Z ⟶ S) :
    (pullbackComp i (g ≫ p)).inv.app E ≫
      (pb i).map ((pullbackComp g p).inv.app E) ≫
      (pullbackComp i g).hom.app ((pb p).obj E) =
    (pullbackCongr (Category.assoc i g p).symm).hom.app E ≫
      (pullbackComp (i ≫ g) p).inv.app E := by
  apply (cancel_mono ((pullbackComp (i ≫ g) p).hom.app E)).mp
  have h := NatTrans.congr_app (pseudofunctor_associativity i g p) E
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, eqToHom_app] at h
  simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, pullbackCongr,
    eqToIso.hom, eqToHom_app] using h

lemma triComp (E : S.Modules) (i : W ⟶ R) (g : R ⟶ P) :
    (triangle E i).hom ≫ (pb i.left).map (triangle E g).hom ≫
      (pullbackComp i.left g.left).hom.app ((pb P.hom).obj E) =
    (triangle E (i ≫ g)).hom := by
  have nat (k l : R.left ⟶ S) (e : k = l) :
      (pullbackComp i.left k).inv.app E ≫ (pb i.left).map ((pullbackCongr e).hom.app E) =
      (pullbackCongr (congrArg (i.left ≫ ·) e)).hom.app E ≫ (pullbackComp i.left l).inv.app E := by
    subst l
    simp [pullbackCongr]
  simp only [triangle, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, Over.comp_left]
  rw [← Category.assoc ((pullbackComp i.left R.hom).inv.app E), nat, Category.assoc, assocInv]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]

lemma pull_comp (i : W ⟶ R) (g : R ⟶ P) (A : Q E P) :
    pull i (pull g A) = pull (i ≫ g) A := by
  induction A using Quotient.inductionOn with
  | _ A =>
    apply Quotient.sound
    refine ⟨(pullbackComp i.left g.left).app A.L.val, ?_⟩
    simp only [res, Iso.app_hom, Functor.map_comp, Category.assoc, Over.comp_left]
    erw [(pullbackComp i.left g.left).hom.naturality A.q]
    exact (reassoc_of% (triComp E i g)) _

@[simp] lemma pull_id (A : Q E P) : pull (𝟙 P) A = A := by
  induction A using Quotient.inductionOn with
  | _ A =>
    apply Quotient.sound
    refine ⟨(pullbackId P.left).app A.L.val, ?_⟩
    have h := NatTrans.congr_app (pseudofunctor_right_unitality P.hom) E
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      eqToHom_app] at h
    erw [Category.comp_id] at h
    simp only [res, triangle, Over.id_left, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
      Category.assoc]
    erw [(pullbackId P.left).hom.naturality A.q]
    rw [← Category.assoc ((pullbackComp _ _).inv.app E), h]
    simp [pullbackCongr]

/-- A representative over a base open. The test object stays over S, and its structure map must factor through the open. -/
structure Chart (E : S.Modules) (f : T ⟶ S) where
  space : Over T
  point : Q E ((Over.map f).obj space)
  classifies : ∀ (R : Over S), (∃ a : R.left ⟶ T, a ≫ f = R.hom) →
    ∀ A : Q E R, ∃! g : R ⟶ (Over.map f).obj space, pull g point = A

lemma triMap (f : T ⟶ S) (E : S.Modules) {A B : Over T} (g : A ⟶ B) :
    (triangle E ((Over.map f).map g)).hom ≫
      (pb g.left).map ((pullbackComp B.hom f).inv.app E) =
    (pullbackComp A.hom f).inv.app E ≫ (triangle ((pb f).obj E) g).hom := by
  have nat (a b : A.left ⟶ T) (e : a = b) :
      (pullbackComp a f).inv.app E ≫ (pullbackCongr e).hom.app ((pb f).obj E) =
      (pullbackCongr (congrArg (· ≫ f) e)).hom.app E ≫ (pullbackComp b f).inv.app E := by
    subst b
    simp [pullbackCongr]
  apply (cancel_mono ((pullbackComp g.left B.hom).hom.app ((pb f).obj E))).mp
  simp only [triangle, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc,
    Over.map_map_left, Over.map_obj_hom, Iso.inv_hom_id_app, Category.comp_id]
  rw [assocInv, nat]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]

lemma chartOfFree (f : T ⟶ S) [Mono f] (E : S.Modules) (n : ℕ)
    (b : Specs.GeoVolumeTwo.BundleQuotients.Free T n ≅ (pb f).obj E) :
    Nonempty (Chart E f) := by
  obtain ⟨B,L,q,hq,h⟩ := BundleQuotients.existence _ n b
  let D : Pair E ((Over.map f).obj B) :=
    ⟨L, (pullbackComp B.hom f).inv.app E ≫ q, by infer_instance⟩
  refine ⟨B, ⟦D⟧, ?_⟩
  rintro R ⟨a,ha⟩
  suffices ∀ (A : Over T) (C : Q E ((Over.map f).obj A)),
      ∃! g : (Over.map f).obj A ⟶ (Over.map f).obj B, pull g ⟦D⟧ = C by
    have e : (Over.map f).obj (Over.mk a) = R := by
      change Over.mk (a ≫ f) = R
      rw [ha]
      rfl
    rw [← e]
    exact this _
  intro A C
  induction C using Quotient.inductionOn with
  | _ C =>
    let r := (pullbackComp A.hom f).hom.app E ≫ C.q
    have hr : Epi r := by unfold r; infer_instance
    have key (g : A ⟶ B) : pull ((Over.map f).map g) ⟦D⟧ = ⟦C⟧ ↔
        ∃ e : (pb g.left).obj L.val ≅ C.L.val,
          (triangle ((pb f).obj E) g).hom ≫ (pb g.left).map q ≫ e.hom = r := by
      change (⟦res ((Over.map f).map g) D⟧ = ⟦C⟧) ↔ _
      rw [Quotient.eq]
      apply exists_congr
      intro e
      simp only [res, D, r, Functor.map_comp, Category.assoc, Over.map_map_left]
      rw [← Category.assoc (triangle _ _).hom, triMap, Category.assoc,
        ← cancel_epi ((pullbackComp A.hom f).hom.app E), Iso.hom_inv_id_app_assoc]
    obtain ⟨g,hg,ug⟩ := h A C.L r hr
    refine ⟨_, (key g).mpr hg, fun k hk => ?_⟩
    let l : A ⟶ B := Over.homMk k.left ((cancel_mono f).mp (by rw [Category.assoc]; exact Over.w k))
    have el : (Over.map f).map l = k := Over.OverMorphism.ext rfl
    rw [← el, ug l ((key l).mp (by rw [el]; exact hk))]

namespace Chart
variable {f : T ⟶ S} {g : X ⟶ S} {k : Y ⟶ S}
abbrev obj (C : Chart E f) := (Over.map f).obj C.space

lemma liftUnique (C : Chart E f) (D : Chart E g) (a : T ⟶ X) (w : a ≫ g = f) :
    ∃! i : C.obj ⟶ D.obj, pull i D.point = C.point :=
  D.classifies _ ⟨C.space.hom ≫ a, by rw [Category.assoc,w]; rfl⟩ _

def incl (C : Chart E f) (D : Chart E g) (a : T ⟶ X) (w : a ≫ g = f) :
    C.obj ⟶ D.obj := (C.liftUnique D a w).exists.choose

@[simp] lemma incl_pull (C : Chart E f) (D : Chart E g) (a : T ⟶ X) (w : a ≫ g = f) :
    pull (C.incl D a w) D.point = C.point := (C.liftUnique D a w).exists.choose_spec

lemma incl_id (C : Chart E f) : C.incl C (𝟙 _) (Category.id_comp _) = 𝟙 _ :=
  (C.liftUnique C (𝟙 _) (Category.id_comp _)).unique (incl_pull ..) (pull_id _)

lemma incl_comp (C : Chart E f) (D : Chart E g) (H : Chart E k)
    (a : T ⟶ X) (w : a ≫ g = f) (b : X ⟶ Y) (v : b ≫ k = g) :
    C.incl H (a ≫ b) (by rw [Category.assoc,v,w]) = C.incl D a w ≫ D.incl H b v :=
  (C.liftUnique H (a ≫ b) (by rw [Category.assoc,v,w])).unique (incl_pull ..)
    (by rw [← pull_comp, incl_pull, incl_pull])

lemma incl_w [Mono g] (C : Chart E f) (D : Chart E g) (a : T ⟶ X) (w : a ≫ g = f) :
    (C.incl D a w).left ≫ D.space.hom = C.space.hom ≫ a := by
  apply (cancel_mono g).mp
  rw [Category.assoc, Category.assoc, w]
  exact Over.w _

/-- The classifier on the smaller open represents the pullback of the larger chart. -/
lemma incl_pb [Mono f] [Mono g] (C : Chart E f) (D : Chart E g) (a : T ⟶ X) (w : a ≫ g = f) :
    IsPullback (C.incl D a w).left C.space.hom D.space.hom a := by
  let i := C.incl D a w
  have h (s : PullbackCone D.space.hom a) :
      ∃! l : s.pt ⟶ C.space.left, l ≫ i.left = s.fst ∧ l ≫ C.space.hom = s.snd := by
    let R : Over S := Over.mk (s.snd ≫ f)
    let b : R ⟶ D.obj := Over.homMk s.fst (by
      change s.fst ≫ D.space.hom ≫ g = s.snd ≫ f
      rw [← Category.assoc,s.condition,Category.assoc,w])
    have hf : ∃ l : R.left ⟶ T, l ≫ f = R.hom := ⟨s.snd,rfl⟩
    have hg : ∃ l : R.left ⟶ X, l ≫ g = R.hom := ⟨s.snd ≫ a,by rw [Category.assoc,w];rfl⟩
    obtain ⟨l,hl,ul⟩ := C.classifies R hf (pull b D.point)
    have e : l ≫ i = b := (D.classifies R hg _).unique
      (by rw [← pull_comp, show pull i D.point = C.point from incl_pull ..,hl]) rfl
    refine ⟨l.left, ⟨congrArg Over.Hom.left e, (cancel_mono f).mp (by rw [Category.assoc]; exact Over.w l)⟩, ?_⟩
    rintro m ⟨hm,hn⟩
    let t : R ⟶ C.obj := Over.homMk m (by
      change m ≫ C.space.hom ≫ f = s.snd ≫ f
      rw [← Category.assoc,hn])
    have ht : t ≫ i = b := Over.OverMorphism.ext hm
    exact congrArg Over.Hom.left (ul t (by rw [← ht, ← pull_comp,
      show pull i D.point = C.point from incl_pull ..]))
  refine ⟨⟨C.incl_w D a w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (h s).exists.choose)
    (fun s => (h s).exists.choose_spec.1) (fun s => (h s).exists.choose_spec.2) ?_⟩⟩
  exact fun s m h₁ h₂ => (h s).unique ⟨h₁,h₂⟩ (h s).exists.choose_spec
end Chart

section
variable (U : S.OpenCover) [Category U.I₀] [U.LocallyDirected]
    (C : ∀ i, Chart E (U.f i))

def diagram : U.I₀ ⥤ Scheme.{u} where
  obj i := (C i).space.left
  map {i j} h := ((C i).incl (C j) (U.trans h) (U.trans_map h)).left
  map_id i := congrArg Over.Hom.left (((C i).liftUnique (C i) _ (U.trans_map (𝟙 i))).unique
    (Chart.incl_pull ..) (pull_id _))
  map_comp {i j k} h l := congrArg Over.Hom.left (((C i).liftUnique (C k) _ (U.trans_map (h ≫ l))).unique
    (Chart.incl_pull ..) (show pull ((C i).incl (C j) _ (U.trans_map h) ≫ (C j).incl (C k) _ (U.trans_map l)) _ = _ by
      rw [← pull_comp, Chart.incl_pull, Chart.incl_pull]))

def glueData : U.RelativeGluingData where
  functor := diagram U C
  natTrans := { app := fun i => (C i).space.hom
                naturality := fun i j h => Chart.incl_w (C i) (C j) (U.trans h) (U.trans_map h) }
  equifibered := fun i j h => Chart.incl_pb (C i) (C j) (U.trans h) (U.trans_map h)
end

/-- All opens admitting a chart form a basis, since every subopen of a trivializing open admits one. -/
def trivialOpens (E : S.Modules) : Set S.Opens :=
  {U | Nonempty (Chart E U.ι)}

lemma basis (h : IsFiniteLocallyFree E) : TopologicalSpace.Opens.IsBasis (trivialOpens E) := by
  apply TopologicalSpace.Opens.isBasis_iff_nbhd.mpr
  intro V x hx
  obtain ⟨U,hu,n,⟨b⟩⟩ := h x
  let W : S.Opens := V ⊓ U
  let a := S.homOfLE (show W ≤ U from inf_le_right)
  refine ⟨W, ?_, ⟨hx,hu⟩, inf_le_left⟩
  apply chartOfFree W.ι E n
  refine (SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom (ULift.{u} (Fin n))).symm ≪≫
    (pb a).mapIso (b.symm ≪≫ (restrictFunctorIsoPullback U.ι).app E) ≪≫
    (pullbackComp a U.ι).app E ≪≫ (pullbackCongr ?_).app E
  simp [a]

def trivialCover (h : IsFiniteLocallyFree E) : S.OpenCover where
  I₀ := trivialOpens E
  X i := i.val.toScheme
  f i := i.val.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    obtain ⟨U,hu,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp (basis h)
      (TopologicalSpace.Opens.mem_top x)
    use ⟨U,hu⟩
    simpa using hx

instance (h : IsFiniteLocallyFree E) : Preorder (trivialCover h).I₀ :=
  inferInstanceAs (Preorder (trivialOpens E))

instance (h : IsFiniteLocallyFree E) : (trivialCover h).LocallyDirected :=
  .ofIsBasisOpensRange (by intros; simp [trivialCover]) (by
    convert basis h
    simp [trivialCover])

def leg (R : Over S) {X : Scheme.{u}} (a : X ⟶ R.left) :
    Over.mk (a ≫ R.hom) ⟶ R := Over.homMk a rfl

def Separated (E : S.Modules) : Prop :=
  ∀ (R : Over S) (V : R.left.OpenCover.{u}) (A B : Q E R),
    (∀ i, pull (leg R (V.f i)) A = pull (leg R (V.f i)) B) → A = B

def Represents (A : Q E P) (R : Over S) :=
  ∀ B : Q E R, ∃! g : R ⟶ P, pull g A = B

/-- Glue the local classifying maps. Uniqueness gives compatibility, and separatedness identifies the resulting quotient. -/
lemma represents_glue (sep : Separated E) (A : Q E P) (R : Over S)
    (V : R.left.OpenCover.{u}) [Category V.I₀] [V.LocallyDirected]
    (h : ∀ i, Represents A (Over.mk (V.f i ≫ R.hom))) : Represents A R := by
  intro B
  let l i := leg R (V.f i)
  choose g hg using fun i => (h i (pull (l i) B)).exists
  have compat {i j : V.I₀} (k : i ⟶ j) : V.trans k ≫ (g j).left = (g i).left := by
    let t : Over.mk (V.f i ≫ R.hom) ⟶ Over.mk (V.f j ≫ R.hom) :=
      Over.homMk (V.trans k) (by simp only [Over.mk_hom]; rw [← Category.assoc,V.trans_map])
    have e : t ≫ l j = l i := Over.OverMorphism.ext (V.trans_map k)
    have eq : t ≫ g j = g i := (h i _).unique
      (by rw [← pull_comp,hg,pull_comp,e]) (hg i)
    exact congrArg Over.Hom.left eq
  let f := V.glueMorphismsOverOfLocallyDirected (X := R) (Y := P)
    (fun i => (g i).left) compat (fun i => Over.w (g i))
  have hf (i) : l i ≫ f = g i := Over.OverMorphism.ext
    (V.map_glueMorphismsOverOfLocallyDirected_left _ _ _ i)
  refine ⟨f, sep R V _ _ (fun i => ?_), fun k hk => ?_⟩
  · rw [pull_comp, show leg R (V.f i) ≫ f = g i from hf i,hg]
  · apply Over.OverMorphism.ext
    apply V.hom_ext
    intro i
    have e : l i ≫ k = g i := (h i _).unique (by rw [← pull_comp,hk]) (hg i)
    exact congrArg Over.Hom.left (e.trans (hf i).symm)

lemma represents_chart {f : T ⟶ S} (C : Chart E f) (i : C.obj ⟶ P)
    (sq : IsPullback C.space.hom i.left f P.hom) (A : Q E P)
    (hi : pull i A = C.point) (R : Over S) (a : R.left ⟶ T) (ha : a ≫ f = R.hom) :
    Represents A R := by
  intro B
  obtain ⟨g,hg,ug⟩ := C.classifies R ⟨a,ha⟩ B
  refine ⟨g ≫ i, by dsimp only; rw [← pull_comp,hi,hg], fun k hk => ?_⟩
  let b := sq.lift a k.left (ha.trans (Over.w k).symm)
  have hb : b ≫ i.left = k.left := sq.lift_snd _ _ _
  let l : R ⟶ C.obj := Over.homMk b (by rw [← Over.w i, ← Category.assoc,hb,Over.w])
  have e : l ≫ i = k := Over.OverMorphism.ext hb
  rw [← e, ug l (by dsimp only; rw [← hi,pull_comp,e,hk])]

lemma universal_of_represents (A : Q E P) (h : ∀ R, Represents A R) :
    ∃ (L : LineBundle P.left) (q : (pb P.hom).obj E ⟶ L.val), Universal E P L q := by
  induction A using Quotient.inductionOn with
  | _ A =>
    refine ⟨A.L,A.q,A.epi,?_⟩
    intro R K r hr
    let B : Pair E R := ⟨K,r,hr⟩
    have key (g : R ⟶ P) : pull g ⟦A⟧ = ⟦B⟧ ↔
        ∃ e : (pb g.left).obj A.L.val ≅ K.val,
          (triangle E g).hom ≫ (pb g.left).map A.q ≫ e.hom = r := by
      change (⟦res g A⟧ = ⟦B⟧) ↔ _
      rw [Quotient.eq]
      apply exists_congr
      intro e
      simp only [res, B, Category.assoc]
    obtain ⟨g,hg,ug⟩ := h R ⟦B⟧
    exact ⟨g,(key g).mp hg,fun l hl => ug l ((key l).mpr hl)⟩


lemma local_zero {M N : X.Modules} (t : M ⟶ N)
    (h : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V : X.Opens, ∃ a : V ⟶ U,
      x ∈ V ∧ t.app U ≫ N.presheaf.map a.op = 0) : t = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  choose V a hv ha using fun x : U => h U x x.property
  have cov : U ≤ iSup V := fun x hx => (le_iSup V (⟨x,hx⟩ : U)) (hv ⟨x,hx⟩)
  ext s
  apply (show TopCat.Sheaf Ab X from ⟨N.presheaf, N.isSheaf⟩).eq_of_locally_eq' V U a cov
  intro i
  change N.presheaf.map (a i).op (t.app U s) = N.presheaf.map (a i).op 0
  rw [← ConcreteCategory.comp_apply,ha,map_zero]
  rfl

lemma res_zero {M N : X.Modules} (t : M ⟶ N) (f : Y ⟶ X) [IsOpenImmersion f] :
    (pb f).map t = 0 ↔ (restrictFunctor f).map t = 0 := by
  let e := restrictFunctorIsoPullback f
  rw [← cancel_epi (e.hom.app M), ← e.hom.naturality, comp_zero,
    ← cancel_mono (e.hom.app N), zero_comp]

lemma cover_zero {M N : X.Modules} (t : M ⟶ N) (V : X.OpenCover)
    (h : ∀ i, (pb (V.f i)).map t = 0) : t = 0 := by
  apply local_zero
  intro U x hx
  obtain ⟨i,y,rfl⟩ := V.exists_eq x
  let f := V.f i
  let a := homOfLE (f.image_preimage_le U)
  refine ⟨_, a, ⟨y,hx,rfl⟩, ?_⟩
  have e : t.app (f ''ᵁ (f ⁻¹ᵁ U)) = 0 :=
    congrArg (fun z => Scheme.Modules.Hom.app z (f ⁻¹ᵁ U)) ((res_zero t f).mp (h i))
  exact (t.mapPresheaf.naturality a.op).symm.trans (by simp [a,e])

/-- Restriction to an open preserves joint detection of zero by product projections, by evaluation on sections. -/
lemma pi_zero {I : Type u} {D : I → X.Modules} (f : Y ⟶ X) [IsOpenImmersion f]
    {M : Y.Modules} (t : M ⟶ (pb f).obj (∏ᶜ D))
    (h : ∀ i, t ≫ (pb f).map (Pi.π D i) = 0) : t = 0 := by
  let e := restrictFunctorIsoPullback f
  rw [← cancel_mono (e.inv.app _), zero_comp]
  apply Scheme.Modules.hom_ext
  intro U
  let F := SheafOfModules.evaluation.{u} X.ringCatSheaf (op (f ''ᵁ U)) ⋙ forget₂ _ Ab
  have l := isLimitOfPreserves F (limit.isLimit (Discrete.functor D))
  apply l.hom_ext
  rintro ⟨i⟩
  have a : (t ≫ e.inv.app _) ≫ (restrictFunctor f).map (Pi.π D i) = 0 := by
    rw [Category.assoc, ← e.inv.naturality, ← Category.assoc,h,zero_comp]
  change (t ≫ e.inv.app _).app U ≫ ((restrictFunctor f).map (Pi.π D i)).app U =
    (0 : M ⟶ _).app U ≫ ((restrictFunctor f).map (Pi.π D i)).app U
  rw [← Scheme.Modules.Hom.comp_app,a,Scheme.Modules.Hom.zero_app,Scheme.Modules.Hom.zero_app,zero_comp]

lemma pb_mono {M N : X.Modules} (t : M ⟶ N) [Mono t] (f : Y ⟶ X) [IsOpenImmersion f] :
    Mono ((pb f).map t) := by
  have m : Mono ((restrictFunctor f).map t) := by
    constructor
    intro L a b e
    apply Scheme.Modules.hom_ext
    intro U
    let F := SheafOfModules.evaluation.{u} X.ringCatSheaf (op (f ''ᵁ U)) ⋙ forget₂ _ Ab
    apply (cancel_mono (F.map t)).mp
    exact congrArg (fun z => Scheme.Modules.Hom.app z U) e
  let e := restrictFunctorIsoPullback f
  have eq : (pb f).map t = e.inv.app _ ≫ (restrictFunctor f).map t ≫ e.hom.app _ := by
    rw [← e.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [eq]
  infer_instance

/-- The kernel determines an epi up to isomorphism of its target. Kernel vanishing can be checked locally. -/
lemma separated : Separated E := by
  intro R V A B
  induction A using Quotient.inductionOn with
  | _ A =>
   induction B using Quotient.inductionOn with
   | _ B =>
    intro h
    have fac (A B : Pair E R)
        (h : ∀ i, pull (leg R (V.f i)) ⟦A⟧ = pull (leg R (V.f i)) ⟦B⟧) :
        kernel.ι A.q ≫ B.q = 0 := by
      apply cover_zero _ V
      intro i
      obtain ⟨e,he⟩ : rel (res (leg R (V.f i)) A) (res (leg R (V.f i)) B) :=
        Quotient.exact (h i)
      simp only [res, Category.assoc, cancel_epi] at he
      rw [Functor.map_comp, ← show (pb (V.f i)).map A.q ≫ e.hom = (pb (V.f i)).map B.q from he,
        ← Category.assoc, ← Functor.map_comp,kernel.condition,Functor.map_zero,zero_comp]
    apply Quotient.sound
    refine ⟨⟨Abelian.epiDesc _ _ (fac A B h), Abelian.epiDesc _ _ (fac B A (fun i => (h i).symm)),
      ?_, ?_⟩, Abelian.comp_epiDesc ..⟩
    · simp [← cancel_epi A.q]
    · simp [← cancel_epi B.q]

/-- To test vanishing into the restriction of a direct image along an open immersion, it suffices to restrict further to the intersection. -/
lemma support_zero (i : Y ⟶ X) (j : Z ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    {M : Y.Modules} {N : Z.Modules} (t : M ⟶ (pb i).obj ((pushforward j).obj N))
    (h : (pb (pullback.fst i j)).map t = 0) : t = 0 := by
  let f := pullback.fst i j
  let d := (restrictFunctorIsoPullback i).inv.app ((pushforward j).obj N)
  let b := t ≫ d
  have hb : (restrictFunctor f).map b = 0 := (res_zero b f).mp (by
    unfold b
    rw [Functor.map_comp, show (pb f).map t = 0 from h, zero_comp])
  rw [← cancel_mono d,zero_comp]
  apply Scheme.Modules.hom_ext
  intro U
  let V := f ''ᵁ (f ⁻¹ᵁ U)
  let a : V ⟶ U := homOfLE (f.image_preimage_le U)
  have e : j ⁻¹ᵁ (i ''ᵁ V) = j ⁻¹ᵁ (i ''ᵁ U) := by
    apply le_antisymm (j.preimage_mono (i.image_mono a.le))
    rintro z ⟨y,hy,he⟩
    obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback y z he
    exact ⟨y,⟨w,show f w ∈ U by rwa [show f w = y from hw],hw⟩,he⟩
  let L := (restrictFunctor i).obj ((pushforward j).obj N)
  have iso : IsIso (L.presheaf.map a.op) := by
    change IsIso (N.presheaf.map (homOfLE (j.preimage_mono (i.image_mono a.le))).op)
    have : IsIso (homOfLE (j.preimage_mono (i.image_mono a.le))) := by
      rw [show homOfLE (j.preimage_mono (i.image_mono a.le)) = eqToHom e by subsingleton]
      infer_instance
    infer_instance
  have eb : b.app V = 0 :=
    congrArg (fun z => Scheme.Modules.Hom.app z (f ⁻¹ᵁ U)) hb
  change b.app U = 0
  apply (cancel_mono (L.presheaf.map a.op)).mp
  rw [zero_comp]
  exact (b.mapPresheaf.naturality a.op).symm.trans (by simp [eb])


lemma pull_zero_comp (f : X ⟶ Y) (g : Y ⟶ Z) {M N : Z.Modules} (t : M ⟶ N) :
    (pb f).map ((pb g).map t) = 0 ↔ (pb (f ≫ g)).map t = 0 := by
  let e := pullbackComp f g
  change (pb g ⋙ pb f).map t = 0 ↔ _
  rw [← cancel_mono (e.hom.app N), e.hom.naturality,zero_comp,
    ← cancel_epi (e.hom.app M), comp_zero]

lemma detect {V : X.OpenCover.{u}} [Category.{u} V.I₀] [V.LocallyDirected]
    {D : V.I₀ → X.Modules} (N : ∀ j, (V.X j).Modules)
    (e : ∀ j, D j ≅ (pushforward (V.f j)).obj (N j))
    (i j : V.I₀) {M : (V.X i).Modules} (t : M ⟶ (pb (V.f i)).obj (D j))
    (h : ∀ (k : V.I₀) (a : k ⟶ i) (_ : k ⟶ j), (pb (V.trans a)).map t = 0) : t = 0 := by
  rw [← cancel_mono ((pb (V.f i)).mapIso (e j)).hom,zero_comp]
  apply support_zero (V.f i) (V.f j)
  rw [Functor.map_comp]
  suffices (pb (pullback.fst (V.f i) (V.f j))).map t = 0 by rw [this,zero_comp]
  apply cover_zero _ (V.intersectionOfLocallyDirected i j)
  rintro ⟨k,a,b⟩
  rw [pull_zero_comp]
  change (pb (pullback.lift (V.trans a) (V.trans b) _ ≫ pullback.fst _ _)).map t = 0
  rw [pullback.lift_fst]
  exact h k a b

lemma counit_iso (f : X ⟶ Y) [IsOpenImmersion f] (M : X.Modules) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app M) := by infer_instance

attribute [local instance] counit_iso

section
variable {V : X.OpenCover.{u}} [Category.{u} V.I₀] [V.LocallyDirected]
    (N : ∀ j, (V.X j).Modules)
    {M : X.Modules}
    (r : ∀ i, M ⟶ (pushforward (V.f i)).obj (N i))

/-- Take the image of the map to the product of the direct images. Each local projection is epi and has zero kernel by compatibility on common refinements. -/
lemma glue_modules
    (ep : ∀ i, Epi ((pb (V.f i)).map (r i)))
    (compat : ∀ {k i : V.I₀} (_ : k ⟶ i),
      ∃ e : (pb (V.f k)).obj ((pushforward (V.f i)).obj (N i)) ≅
          (pb (V.f k)).obj ((pushforward (V.f k)).obj (N k)),
        (pb (V.f k)).map (r i) ≫ e.hom = (pb (V.f k)).map (r k)) :
    ∃ (L : X.Modules) (q : M ⟶ L), Epi q ∧ ∀ i,
      ∃ e : (pb (V.f i)).obj L ≅ (pb (V.f i)).obj ((pushforward (V.f i)).obj (N i)),
        (pb (V.f i)).map q ≫ e.hom = (pb (V.f i)).map (r i) := by
  let D i := (pushforward (V.f i)).obj (N i)
  let p : M ⟶ ∏ᶜ D := Pi.lift r
  let q := factorThruImage p
  let d (j) : image p ⟶ D j := image.ι p ≫ Pi.π D j
  have fac (i) : q ≫ d i = r i := by simp [q,d,p]
  have compat' {k i : V.I₀} (a : k ⟶ i) :
      ∃ e : (pb (V.f k)).obj (D i) ≅ (pb (V.f k)).obj (D k),
        (pb (V.f k)).map (d i) ≫ e.hom = (pb (V.f k)).map (d k) := by
    obtain ⟨e,he⟩ := compat a
    refine ⟨e, ?_⟩
    apply (cancel_epi ((pb (V.f k)).map q)).mp
    rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,fac,fac,he]
  refine ⟨_,q,by infer_instance,fun i => ?_⟩
  let F := pb (V.f i)
  have hi : Epi (F.map (d i)) := by
    have : Epi (F.map q ≫ F.map (d i)) := by rw [← Functor.map_comp,fac]; exact ep i
    exact epi_of_epi (F.map q) _
  have hm : Mono (F.map (d i)) := by
    apply Preadditive.mono_of_cancel_zero
    intro T t ht
    have m := pb_mono (image.ι p) (V.f i)
    apply (cancel_mono (F.map (image.ι p))).mp
    rw [zero_comp]
    apply pi_zero
    intro j
    rw [Category.assoc, ← Functor.map_comp]
    change t ≫ F.map (d j) = 0
    apply detect (V := V) (D := D) N (fun j => Iso.refl _) i j
    intro k a b
    obtain ⟨ei,hi⟩ := compat' a
    obtain ⟨ej,hj⟩ := compat' b
    let G := pb (V.trans a)
    let e := pullbackComp (V.trans a) (V.f i) ≪≫ pullbackCongr (V.trans_map a)
    have eq (j) : G.map (t ≫ F.map (d j)) ≫ e.hom.app (D j) =
        G.map t ≫ e.hom.app _ ≫ (pb (V.f k)).map (d j) := by
      rw [Functor.map_comp,Category.assoc]
      exact congrArg (G.map t ≫ ·) (e.hom.naturality (d j))
    apply (cancel_mono (e.hom.app (D j))).mp
    rw [eq,zero_comp]
    apply (cancel_mono ej.hom).mp
    rw [Category.assoc,Category.assoc,hj,← hi,← Category.assoc (e.hom.app _),
      ← Category.assoc,← eq,ht,Functor.map_zero,zero_comp,zero_comp,zero_comp]
  have := isIso_of_mono_of_epi (F.map (d i))
  exact ⟨asIso (F.map (d i)), by rw [asIso_hom,← Functor.map_comp,fac]⟩
end

open SchemeFoundations.LineBundleSpecs (IsLineBundle unit)

lemma line_local (V : X.OpenCover.{u}) (L : X.Modules)
    (N : ∀ i, LineBundle (V.X i)) (h : ∀ i, Nonempty ((pb (V.f i)).obj L ≅ (N i).val)) :
    IsLineBundle L := by
  intro x
  obtain ⟨i,y,rfl⟩ := V.exists_eq x
  obtain ⟨U,hy,⟨a⟩⟩ := (N i).property y
  let f := U.ι ≫ V.f i
  let W := f.opensRange
  have hW : Set.range W.ι = Set.range f := by
    change (W.ι.opensRange : Set X) = _
    rw [Scheme.Opens.opensRange_ι]
    rfl
  let e := IsOpenImmersion.isoOfRangeEq W.ι f hW
  have b : L.restrict f ≅ unit U.toScheme :=
    (restrictFunctorComp U.ι (V.f i)).app L ≪≫
      (restrictFunctor U.ι).mapIso ((restrictFunctorIsoPullback (V.f i)).app L ≪≫
        (h i).some) ≪≫ a
  exact ⟨W, ⟨⟨y,hy⟩,rfl⟩, ⟨(restrictFunctorCongr
    (IsOpenImmersion.isoOfRangeEq_hom_fac W.ι f hW).symm).app L ≪≫
    (restrictFunctorComp e.hom f).app L ≪≫ (restrictFunctor e.hom).mapIso b ≪≫
      restrictUnitIso e.hom⟩⟩

def Matches (g : R ⟶ P) {N : P.left.Modules} (r : (pb P.hom).obj E ⟶ N)
    (A : Pair E R) : Prop :=
  ∃ e : (pb g.left).obj N ≅ A.L.val, (triangle E g).hom ≫ (pb g.left).map r ≫ e.hom = A.q

lemma matches_comp (g : R ⟶ P) {N : P.left.Modules} (r : (pb P.hom).obj E ⟶ N)
    (A : Pair E R) (h : Matches g r A) (i : W ⟶ R) (B : Pair E W)
    (eq : pull i ⟦A⟧ = ⟦B⟧) : Matches (i ≫ g) r B := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ : rel (res i A) B := Quotient.exact eq
  refine ⟨((pullbackComp i.left g.left).app N).symm ≪≫ (pb i.left).mapIso e ≪≫ d,?_⟩
  rw [← hd]
  simp only [res,← he,Functor.map_comp,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
    Functor.mapIso_hom,Category.assoc,Over.comp_left]
  rw [← triComp E i g]
  simp only [Category.assoc]
  erw [← (pullbackComp i.left g.left).hom.naturality_assoc r]
  simp only [Functor.comp_map,Iso.hom_inv_id_app_assoc]

lemma matches_compare (g : R ⟶ P) {N M : P.left.Modules} (r : (pb P.hom).obj E ⟶ N)
    (s : (pb P.hom).obj E ⟶ M) (A : Pair E R) (hr : Matches g r A) (hs : Matches g s A) :
    ∃ e : (pb g.left).obj N ≅ (pb g.left).obj M, (pb g.left).map r ≫ e.hom = (pb g.left).map s := by
  obtain ⟨d,hd⟩ := hr
  obtain ⟨e,he⟩ := hs
  refine ⟨d ≪≫ e.symm,?_⟩
  rw [Iso.trans_hom,Iso.symm_hom,← Category.assoc,(cancel_epi (triangle E g).hom).mp (hd.trans he.symm)]
  simp

abbrev piece (P : Over S) (V : P.left.OpenCover.{u}) (i : V.I₀) : Over S :=
  Over.mk (V.f i ≫ P.hom)

def step (P : Over S) (V : P.left.OpenCover.{u}) [Category.{u} V.I₀] [V.LocallyDirected]
    {i j : V.I₀} (a : i ⟶ j) : piece P V i ⟶ piece P V j :=
  Over.homMk (V.trans a) (by
    change V.trans a ≫ V.f j ≫ P.hom = V.f i ≫ P.hom
    rw [← Category.assoc,V.trans_map])

/-- Adjoint the local quotients to maps on the whole scheme and apply the image construction. -/
lemma glue_points (P : Over S) (V : P.left.OpenCover.{u}) [Category.{u} V.I₀] [V.LocallyDirected]
    (A : ∀ i, Q E (piece P V i))
    (h : ∀ {k i : V.I₀} (a : k ⟶ i), pull (step P V a) (A i) = A k) :
    ∃ B : Q E P, ∀ i, pull (leg P (V.f i)) B = A i := by
  let B i := (A i).out
  have hout (i) : ⟦B i⟧ = A i := Quotient.out_eq _
  let N (i : V.I₀) : (V.X i).Modules := (B i).L.val
  let l (i : V.I₀) := leg P (V.f i)
  let adj (i : V.I₀) := pullbackPushforwardAdjunction (V.f i)
  let r (i : V.I₀) := ((adj i).homEquiv ((pb P.hom).obj E) (N i))
    ((triangle E (l i)).inv ≫ (B i).q)
  have hr (i) : Matches (l i) (r i) (B i) := by
    refine ⟨asIso ((adj i).counit.app (N i)),?_⟩
    have e := ((adj i).homEquiv ((pb P.hom).obj E) (N i)).symm_apply_apply
      ((triangle E (l i)).inv ≫ (B i).q)
    rw [Adjunction.homEquiv_counit] at e
    exact (congrArg ((triangle E (l i)).hom ≫ ·) e).trans (Iso.hom_inv_id_assoc _ _)
  have ep (i) : Epi ((pb (V.f i)).map (r i)) := by
    obtain ⟨e,he⟩ := hr i
    have hcomp : Epi ((pb (l i).left).map (r i) ≫ e.hom) := epi_of_epi_fac he
    change Epi ((pb (l i).left).map (r i))
    rw [show (pb (l i).left).map (r i) = ((pb (l i).left).map (r i) ≫ e.hom) ≫ e.inv by simp]
    infer_instance
  obtain ⟨L,q,hq,hL⟩ := glue_modules (V := V) N r ep (by
    intro k i a
    have e := matches_comp (l i) (r i) (B i) (hr i) (step P V a) (B k)
      (by rw [hout,hout,h])
    rw [show step P V a ≫ l i = l k from Over.OverMorphism.ext (V.trans_map a)] at e
    exact matches_compare _ _ _ _ e (hr k))
  choose d hd using hL
  have line := line_local V L (fun i => (B i).L) fun i =>
    ⟨d i ≪≫ asIso ((adj i).counit.app (N i))⟩
  let C : Pair E P := ⟨⟨L,line⟩,q,hq⟩
  refine ⟨⟦C⟧,fun i => ?_⟩
  rw [← hout i]
  obtain ⟨e,he⟩ := hr i
  apply Quotient.sound
  refine ⟨d i ≪≫ e,?_⟩
  change ((triangle E (l i)).hom ≫ (pb (V.f i)).map q) ≫ (d i ≪≫ e).hom = _
  rw [Iso.trans_hom,Category.assoc,← Category.assoc ((pb (V.f i)).map q),hd]
  exact he


/-- Glue the chart schemes and their distinguished quotient classes, then classify on the induced cover of each test scheme. -/
lemma assemble (U : S.OpenCover.{u}) [Category.{u} U.I₀] [U.LocallyDirected]
    [Quiver.IsThin U.I₀] (C : ∀ i, Chart E (U.f i)) :
    ∃ (P : Over S) (L : LineBundle P.left) (q : (pb P.hom).obj E ⟶ L.val),
      Universal E P L q := by
  let d := glueData U C
  let P : Over S := Over.mk d.toBase
  let V := d.cover
  have w (i : U.I₀) : V.f i ≫ P.hom = (C i).obj.hom := d.ι_toBase i
  let s (i : U.I₀) : piece P V i ⟶ (C i).obj :=
    Over.homMk (𝟙 (C i).space.left) ((Category.id_comp _).trans (w i).symm)
  let t (i : U.I₀) : (C i).obj ⟶ piece P V i :=
    Over.homMk (𝟙 (C i).space.left) ((Category.id_comp _).trans (w i))
  let A (i : U.I₀) := pull (s i) (C i).point
  have ha {k i : U.I₀} (a : k ⟶ i) : pull (step P V a) (A i) = A k := by
    let j := (C k).incl (C i) (U.trans a) (U.trans_map a)
    have e : step P V a ≫ s i = s k ≫ j := by
      apply Over.OverMorphism.ext
      change j.left ≫ 𝟙 _ = 𝟙 _ ≫ j.left
      rw [Category.comp_id,Category.id_comp]
    unfold A
    rw [pull_comp,e,← pull_comp,show pull j (C i).point = (C k).point from Chart.incl_pull ..]
  obtain ⟨B,hB⟩ := glue_points P V A ha
  refine ⟨P,universal_of_represents B ?_⟩
  intro R
  apply represents_glue separated B R (U.pullback₁ R.hom)
  intro i
  let j : (C i).obj ⟶ P := Over.homMk (V.f i) (w i)
  have hj : pull j B = (C i).point := by
    have e : t i ≫ s i = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
    have e' : t i ≫ leg P (V.f i) = j := Over.OverMorphism.ext (Category.id_comp _)
    rw [← e',← pull_comp,hB]
    unfold A
    rw [pull_comp,e,pull_id]
  exact represents_chart (C i) j (d.isPullback_natTrans_ι_toBase i) B hj _
    (U.pullbackHom R.hom i) (U.pullbackHom_map R.hom i)

theorem existence : Specs.GeoVolumeTwo.BundleDescent.existence.{u} := by
  intro S E h
  exact assemble (trivialCover h) fun i => Classical.choice
    (show Nonempty (Chart E ((trivialCover h).f i)) from
      (show ↑(trivialOpens E) from i).property)

end GeoVolumeTwo.BundleDescent
