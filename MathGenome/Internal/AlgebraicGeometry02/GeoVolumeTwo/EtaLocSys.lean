import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.CategoryTheory.Sites.LocalProperties
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesFlatLocal
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.CategoryTheory.Limits.FullSubcategory
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLocSys
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.AlgebraicGeometry.Sites.Proetale

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaLocSys
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem subcanonical : Specs.GeoVolumeTwo.EtaLocSys.subcanonical.{u} := by
  intro X
  have : Scheme.etaleTopology.{u}.Subcanonical :=
    .of_le (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
  have : (Scheme.Etale.forget X).IsContinuous X.smallEtaleTopology
      (Scheme.etaleTopology.over X) := by
    have : RepresentablyFlat (Scheme.Etale.forget X) := flat_of_preservesFiniteLimits _
    have : (Scheme.Etale.forget X).LocallyCoverDense (Scheme.etaleTopology.over X) :=
      Scheme.locallyCoverDense_of_le X (P := @Etale.{u}) (Q := @Etale.{u}) le_rfl
    apply Functor.isContinuous_iff_coverPreserving.mpr
    exact Functor.coverPreserving_restrictedTopology
      (Scheme.Etale.forget X) (Scheme.etaleTopology.over X)
  exact GrothendieckTopology.subcanonical_of_full_of_faithful (Scheme.Etale.forget X)
    _ (Scheme.etaleTopology.over X)

theorem maps : Specs.GeoVolumeTwo.EtaLocSys.maps.{u} := by
  intro X _
  exact ⟨inferInstance, inferInstance⟩

theorem fibres : Specs.GeoVolumeTwo.EtaLocSys.fibres.{u} := by
  intro X _ Ω _ _ s
  let p := Scheme.pointSmallEtale s
  exact ⟨Functor.isoWhiskerRight shrinkYonedaIsoYoneda.symm p.presheafFiber ≪≫
    p.shrinkYonedaCompPresheafFiberIso⟩

open Functor

theorem pullbacks : Specs.GeoVolumeTwo.EtaLocSys.pullbacks.{u} := by
  intro X Y _ _ f
  constructor
  · intro U h
    change IsFinite U.hom at h
    change IsFinite (pullback.snd U.hom f)
    infer_instance
  obtain ⟨a⟩ := EtaImages.sets.1 EtaImages.continuity.1
  let L := Y.smallEtaleTopology.yoneda ⋙ inverseImage (Type u) f
  let R := change f ⋙ X.smallEtaleTopology.yoneda
  let e : L.op ⋙ coyoneda ≅ R.op ⋙ coyoneda :=
    isoWhiskerLeft Y.smallEtaleTopology.yoneda.op (a f).compCoyonedaIso ≪≫
    isoWhiskerRight Y.smallEtaleTopology.yonedaOpCompCoyoneda
      ((whiskeringLeft _ _ _).obj (direct (Type u) EtaImages.continuity.1 f)) ≪≫
    isoWhiskerLeft (change f).op X.smallEtaleTopology.yonedaOpCompCoyoneda.symm
  exact ⟨NatIso.unop (((whiskeringRight _ _ _).obj coyoneda).preimageIso
    (X := L.op) (Y := R.op) e).symm⟩

theorem limits : Specs.GeoVolumeTwo.EtaLocSys.limits.{u} := by
  intro X _
  let P : MorphismProperty Scheme.{u} := @IsFinite
  have : MorphismProperty.HasOfPostcompProperty P P :=
    ⟨fun f g (hg : IsFinite g) (h : IsFinite (f ≫ g)) => IsFinite.of_comp f g⟩
  let Q := (P.overObj (X := X)).inverseImage (Scheme.Etale.forget X)
  have : (finiteObjects X).IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    inferInstanceAs (Q.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}))
  have : (finiteObjects X).IsClosedUnderLimitsOfShape WalkingCospan :=
    inferInstanceAs (Q.IsClosedUnderLimitsOfShape WalkingCospan)
  have : HasFiniteLimits (finiteObjects X).FullSubcategory :=
    hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : PreservesFiniteLimits (finiteObjects X).ι :=
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks _
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable {X : Scheme.{u}} [X.smallEtaleTopology.Subcanonical]

/-- A disjoint cover by copies of the terminal object represents the
constant sheaf, including the empty set. -/
def splitConstant {T V : X.Etale} (t : IsTerminal T) {A : Type u}
    (i : A → (T ⟶ V)) (cover : ⋃ a, Set.range (i a).left = Set.univ)
    (disj : ∀ a b x y, (i a).left x = (i b).left y → a = b) :
    (constantSet X).obj A ≅ X.smallEtaleTopology.yoneda.obj V := by
  let J := X.smallEtaleTopology
  let α : (Functor.const X.Etaleᵒᵖ).obj A ⟶ yoneda.obj V :=
    { app := fun U => ↾fun a => t.from U.unop ≫ i a
      naturality := by
        intro U W g
        ext a
        change t.from W.unop ≫ i a = g.unop ≫ t.from U.unop ≫ i a
        rw [← Category.assoc, t.hom_ext (g.unop ≫ _) (t.from W.unop)] }
  have h : J.W α := by
    rw [J.W_iff_isLocallyBijective]
    constructor
    · constructor
      intro U a b e
      change t.from U.unop ≫ i a = t.from U.unop ≫ i b at e
      by_cases h : Nonempty U.unop.left
      · obtain ⟨x⟩ := h
        have eq : a = b := disj a b ((t.from _).left x) ((t.from _).left x)
          (congrArg (fun f : U.unop ⟶ V => f.left x) e)
        subst b
        simp
      · let k : ∀ _ : Empty, U.unop ⟶ U.unop := fun _ => 𝟙 _
        have hk := (Scheme.ofArrows_mem_smallEtaleTopology_iff k).2 (by
          ext x
          exact (h ⟨x⟩).elim)
        refine J.superset_covering ?_ hk
        rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
        exact fun a => a.elim
    · constructor
      intro U s
      change U ⟶ V at s
      have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff i).2 cover
      refine J.superset_covering ?_ (J.pullback_stable s hc)
      rintro W g ⟨Z, l, r, ⟨a⟩, e⟩
      exact ⟨a, (congrArg (fun k => k ≫ i a) (t.hom_ext _ l)).trans e⟩
  have := (J.W_iff α).mp h
  exact asIso ((presheafToSheaf J (Type u)).map α) ≪≫
    asIso ((sheafificationAdjunction J (Type u)).counit.app (J.yoneda.obj V))

omit [X.smallEtaleTopology.Subcanonical] in
theorem sheets (X : Scheme.{u}) (A : Type u) [Finite A] :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X), IsFinite p ∧ Etale p ∧
      ∃ i : A → (X ⟶ Y), (∀ a, i a ≫ p = 𝟙 X) ∧
      (∀ y : Y, ∃ a x, i a x = y) ∧
      ∀ a b x y, i a x = i b y → a = b := by
  induction A using Finite.induction_empty_option with
  | of_equiv e h =>
    obtain ⟨Y,p,hp,he,i,w,c,d⟩ := h
    refine ⟨Y,p,hp,he,i ∘ e.symm, fun a => w _, ?_, fun a b x y h =>
      e.symm.injective (d _ _ x y h)⟩
    intro y
    obtain ⟨a,x,rfl⟩ := c y
    exact ⟨e a,x,by simp⟩
  | h_empty =>
    refine ⟨⊥_ Scheme, initial.to X, inferInstance, inferInstance, PEmpty.elim,
      fun a => a.elim, fun y => isEmptyElim y, fun a => a.elim⟩
  | @h_option A _ h =>
    obtain ⟨Y,p,hp,he,i,w,c,d⟩ := h
    let j : Option A → (X ⟶ X ⨿ Y)
      | none => coprod.inl
      | some a => i a ≫ coprod.inr
    refine ⟨_, coprod.desc (𝟙 X) p, inferInstance, ?_, j, ?_, ?_, ?_⟩
    · apply IsZariskiLocalAtSource.of_openCover (P := @Etale) (coprodOpenCover.{_,0} X Y)
      rintro (a|a)
      · change Etale (coprod.inl ≫ coprod.desc (𝟙 X) p)
        rw [coprod.inl_desc]
        infer_instance
      · change Etale (coprod.inr ≫ coprod.desc (𝟙 X) p)
        rw [coprod.inr_desc]
        exact he
    · rintro (_|a) <;> simp [j,w]
    · intro y
      obtain ⟨x|z,rfl⟩ := (coprodMk X Y).surjective y
      · exact ⟨none,x,(coprodMk_inl _ _ x).symm⟩
      · obtain ⟨a,x,rfl⟩ := c z
        exact ⟨some a,x,(coprodMk_inr _ _ _).symm⟩
    · rintro (_|a) (_|b) x y h
      · rfl
      · exact (inl_ne_inr X Y x (i b y) h).elim
      · exact (inl_ne_inr X Y y (i a x) h.symm).elim
      · apply congrArg some
        apply d a b x y
        apply Sum.inr.inj (α := X.carrier)
        apply (coprodMk X Y).injective
        rw [coprodMk_inr, coprodMk_inr]
        exact h

theorem constantRepresentable (X : Scheme.{u}) [X.smallEtaleTopology.Subcanonical]
    (A : Type u) [Finite A] :
    ∃ V : X.Etale, IsFinite V.hom ∧
      Nonempty ((constantSet X).obj A ≅ X.smallEtaleTopology.yoneda.obj V) := by
  obtain ⟨Y,p,hp,he,i,w,c,d⟩ := sheets X A
  let V : X.Etale := MorphismProperty.Over.mk ⊤ p he
  refine ⟨V,hp,⟨splitConstant (MorphismProperty.Over.mkIdTerminal @Etale X)
    (fun a : A => MorphismProperty.Over.homMk (i a) (w a)) ?_ d⟩⟩
  exact Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (c y)

/-- Local constancy gives actual local representatives on the slice sites. -/
theorem localRepresentatives {F : SetSheaf X} (h : finiteLocallyConstantSet F) (x : X) :
    ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧
      ∃ V : X.Etale, IsFinite V.hom ∧ Nonempty
        ((Over.forget U).op ⋙ F.obj ≅ yoneda.obj ((Over.star U).obj V)) := by
  obtain ⟨U,y,hy,A,hA,⟨e⟩⟩ := h x
  obtain ⟨V,hV,⟨v⟩⟩ := constantRepresentable X A
  exact ⟨U,y,hy,V,hV,⟨e ≪≫ isoWhiskerLeft (Over.forget U).op
    ((sheafToPresheaf _ _).mapIso v) ≪≫
    ((Over.forgetAdjStar U).compYonedaIso.app V).symm⟩⟩

/-- A geometric splitting after passage to slice categories suffices. -/
theorem locallyConstantOfSplit (V : X.Etale)
    (split : ∀ x : X, ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧
      ∃ (A : Type u) (_ : Finite A) (W : X.Etale),
        Nonempty ((constantSet X).obj A ≅ X.smallEtaleTopology.yoneda.obj W) ∧
        Nonempty ((Over.star U).obj V ≅ (Over.star U).obj W)) :
    finiteLocallyConstantSet (X.smallEtaleTopology.yoneda.obj V) := by
  intro x
  obtain ⟨U,y,hy,A,hA,W,⟨e⟩,⟨i⟩⟩ := split x
  exact ⟨U,y,hy,A,hA,⟨((Over.forgetAdjStar U).compYonedaIso.app V).symm ≪≫
    yoneda.mapIso i ≪≫ (Over.forgetAdjStar U).compYonedaIso.app W ≪≫
    isoWhiskerLeft (Over.forget U).op ((sheafToPresheaf _ _).mapIso e.symm)⟩⟩

section
omit [X.smallEtaleTopology.Subcanonical]

def toSlice (U : X.Etale) : U.left.Etale ⥤ Over U :=
  Over.lift (post U.hom)
    { app := fun V => MorphismProperty.Over.homMk V.hom rfl
      naturality := by
        intro A B g
        apply MorphismProperty.Over.Hom.ext
        exact (MorphismProperty.Over.w g).trans (Category.comp_id _).symm }

def fromSlice (U : X.Etale) : Over U ⥤ U.left.Etale where
  obj V := MorphismProperty.Over.mk ⊤ V.hom.left (by infer_instance)
  map g := MorphismProperty.Over.homMk g.left.left
    (congrArg (fun f => f.left) (Over.w g))
  map_id _ := by apply MorphismProperty.Over.Hom.ext; rfl
  map_comp _ _ := by apply MorphismProperty.Over.Hom.ext; rfl

def sliceComparison (U : X.Etale) : fromSlice U ⋙ post U.hom ≅ Over.forget U :=
  NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk (Iso.refl V.left.left)
    (by change 𝟙 _ ≫ V.left.hom = V.hom.left ≫ U.hom
        rw [Category.id_comp, MorphismProperty.Over.w])) (by
    intro V W g
    apply MorphismProperty.Over.Hom.ext
    exact (Category.comp_id g.left.left).trans (Category.id_comp _).symm)

def restrictYoneda (U V : X.Etale) :
    (post U.hom).op ⋙ yoneda.obj V ≅ yoneda.obj ((change U.hom).obj V) :=
  ((MorphismProperty.Over.mapPullbackAdj @Etale ⊤ U.hom U.prop trivial).compYonedaIso.app V).symm

end

theorem locallyRepresented {F : SetSheaf X} (h : finiteLocallyConstantSet F) (x : X) :
    ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧
      ∃ W : U.left.Etale, IsFinite W.hom ∧
        Nonempty ((post U.hom).op ⋙ F.obj ≅ yoneda.obj W) := by
  obtain ⟨U,y,hy,V,hV,⟨e⟩⟩ := localRepresentatives h x
  have : IsFinite (pullback.snd V.hom U.hom) := inferInstance
  exact ⟨U,y,hy,(change U.hom).obj V,this,⟨isoWhiskerLeft (toSlice U).op
    (e ≪≫ (Over.forgetAdjStar U).compYonedaIso.app V) ≪≫ restrictYoneda U V⟩⟩

theorem locallyConstantOfChange (V : X.Etale)
    (split : ∀ x : X, ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧
      ∃ (A : Type u) (_ : Finite A) (W : X.Etale),
        Nonempty ((constantSet X).obj A ≅ X.smallEtaleTopology.yoneda.obj W) ∧
        Nonempty ((change U.hom).obj V ≅ (change U.hom).obj W)) :
    finiteLocallyConstantSet (X.smallEtaleTopology.yoneda.obj V) := by
  intro x
  obtain ⟨U,y,hy,A,hA,W,⟨e⟩,⟨i⟩⟩ := split x
  let k := NatIso.op (sliceComparison U)
  exact ⟨U,y,hy,A,hA,⟨isoWhiskerRight k (yoneda.obj V) ≪≫
    isoWhiskerLeft (fromSlice U).op (restrictYoneda U V ≪≫ yoneda.mapIso i ≪≫
      (restrictYoneda U W).symm) ≪≫ isoWhiskerRight k.symm (yoneda.obj W) ≪≫
    isoWhiskerLeft (Over.forget U).op ((sheafToPresheaf _ _).mapIso e.symm)⟩⟩

open Specs.GeoVolumeTwo.RelSpec
universe v
section Descent
variable {ι : Type v} {S : Scheme.{u}} {T : ι → Scheme.{u}} (p : ∀ i, T i ⟶ S)
    (hp : Presieve.ofArrows T p ∈ Descent.fpqcPrecoverage S)

include hp in
theorem descendFiniteEtale (L : ∀ i, Aff (T i)) (D : DES02.Datum p L)
    (hf : ∀ i, IsFinite (L i).obj.hom) (he : ∀ i, Etale (L i).obj.hom) :
    ∃ B : Aff S, Nonempty (DES02.Solution D B) ∧ IsFinite B.obj.hom ∧ Etale B.obj.hom := by
  obtain ⟨B,⟨s⟩⟩ := (DES02.effective.2.2.2.2.2 p hp).2.1 L D
  have localProperty (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
      (h : ∀ i, P (L i).obj.hom) (i : ι) : P (pullback.snd B.obj.hom (p i)) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := P) (s.square i).isoPullback.hom,
      (s.square i).isoPullback_hom_snd]
    exact h i
  have e : Etale B.obj.hom :=
    DesFlatLocal.of_single_descent p hp @Etale _ (localProperty @Etale he)
  have c : UniversallyClosed B.obj.hom :=
    DesFlatLocal.of_single_descent p hp @UniversallyClosed _
      (localProperty @UniversallyClosed fun i => by infer_instance)
  exact ⟨B,⟨s⟩,(IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨c,B.property⟩,
      inferInstance⟩,e⟩
end Descent

section Charts
omit [X.smallEtaleTopology.Subcanonical]
variable {F : SetSheaf X}

/-- A finite étale local representative, with its universal section. -/
structure Chart (F : SetSheaf X) where
  U : X.Etale
  V : X.Etale
  a : V ⟶ U
  fin : IsFinite a.left
  s : F.obj.obj (op V)
  universal : ∀ (W : X.Etale) (b : W ⟶ U) (t : F.obj.obj (op W)),
    ∃! g : W ⟶ V, g ≫ a = b ∧ F.obj.map g.op s = t

namespace Chart
variable (C D E : Chart F)

/-- Coincidence of two generalized points as sections, tested through
a common étale object. The test scheme itself can be arbitrary. -/
def agree {Z : Scheme.{u}} (x : Z ⟶ C.V.left) (y : Z ⟶ D.V.left) : Prop :=
  ∃ (W : X.Etale) (g : W ⟶ C.V) (h : W ⟶ D.V) (z : Z ⟶ W.left),
    z ≫ g.left = x ∧ z ≫ h.left = y ∧ F.obj.map g.op C.s = F.obj.map h.op D.s

lemma agree_base {Z : Scheme.{u}} {x : Z ⟶ C.V.left} {y : Z ⟶ D.V.left}
    (e : C.agree D x y) : x ≫ C.V.hom = y ≫ D.V.hom := by
  obtain ⟨W,g,h,z,rfl,rfl,_⟩ := e
  rw [Category.assoc, Category.assoc, MorphismProperty.Over.w, MorphismProperty.Over.w]

lemma agree_trans {Z : Scheme.{u}} {x : Z ⟶ C.V.left} {y : Z ⟶ D.V.left}
    {z : Z ⟶ E.V.left} (e : C.agree D x y) (d : D.agree E y z) :
    C.agree E x z := by
  obtain ⟨W,g,h,r,rfl,rfl,eq⟩ := e
  obtain ⟨T,k,l,s,w,rfl,eq'⟩ := d
  let P := pullback h.left k.left
  let p := pullback.fst h.left k.left
  let q := pullback.snd h.left k.left
  let R : X.Etale := Scheme.Etale.mk (p ≫ W.hom)
  let a : R ⟶ W := MorphismProperty.Over.homMk p rfl
  let b : R ⟶ T := MorphismProperty.Over.homMk q (by
    change q ≫ T.hom = p ≫ W.hom
    rw [← MorphismProperty.Over.w k, ← MorphismProperty.Over.w h,
      ← Category.assoc, ← Category.assoc, pullback.condition])
  have ab : a ≫ h = b ≫ k := MorphismProperty.Over.Hom.ext pullback.condition
  refine ⟨R,a ≫ g,b ≫ l,pullback.lift r s w.symm,?_,?_,?_⟩
  · change pullback.lift r s w.symm ≫ p ≫ g.left = _
    rw [← Category.assoc, pullback.lift_fst]
  · change pullback.lift r s w.symm ≫ q ≫ l.left = _
    rw [← Category.assoc, pullback.lift_snd]
  · simp only [op_comp,Functor.map_comp_apply,eq,← eq']
    simp only [← Functor.map_comp_apply, ← op_comp, ab]

lemma agree_symm {Z : Scheme.{u}} {x : Z ⟶ C.V.left} {y : Z ⟶ D.V.left}
    (e : C.agree D x y) : D.agree C y x := by
  obtain ⟨W,g,h,r,rfl,rfl,eq⟩ := e
  exact ⟨W,h,g,r,rfl,rfl,eq.symm⟩

lemma agree_unique {Z : Scheme.{u}} {x y : Z ⟶ C.V.left} (e : C.agree C x y)
    (w : x ≫ C.a.left = y ≫ C.a.left) : x = y := by
  obtain ⟨W,g,h,r,rfl,rfl,eq⟩ := e
  let k := equalizer.ι (g ≫ C.a) (h ≫ C.a)
  have gh : k ≫ g = k ≫ h := by
    apply (C.universal _ (k ≫ g ≫ C.a) (F.obj.map k.op (F.obj.map g.op C.s))).unique
    · simp
    · exact ⟨(Category.assoc ..).trans (equalizer.condition _ _).symm,
        by simp only [op_comp, Functor.map_comp_apply,eq]⟩
  rw [Category.assoc, Category.assoc] at w
  let s := Fork.ofι r (show r ≫ (g ≫ C.a).left = r ≫ (h ≫ C.a).left from w)
  have l : ∃ t : Z ⟶ (equalizer (g ≫ C.a) (h ≫ C.a)).left, t ≫ k.left = r := by
    let H := Scheme.Etale.forget X ⋙ Over.forget X
    let m := isLimitForkMapOfIsLimit H _ (equalizerIsEqualizer (g ≫ C.a) (h ≫ C.a))
    exact ⟨m.lift s, m.fac s WalkingParallelPair.zero⟩
  obtain ⟨t,ht⟩ := l
  rw [← ht,Category.assoc,Category.assoc]
  exact congrArg (fun f => t ≫ f.left) gh

lemma agree_lift {Z : Scheme.{u}} (x : Z ⟶ C.V.left) (b : Z ⟶ D.U.left)
    (w : x ≫ C.V.hom = b ≫ D.U.hom) :
    ∃! y : Z ⟶ D.V.left, y ≫ D.a.left = b ∧ C.agree D x y := by
  let p := pullback.fst C.V.hom D.U.hom
  let q := pullback.snd C.V.hom D.U.hom
  let R : X.Etale := Scheme.Etale.mk (p ≫ C.V.hom)
  let g : R ⟶ C.V := MorphismProperty.Over.homMk p rfl
  let h : R ⟶ D.U := MorphismProperty.Over.homMk q pullback.condition.symm
  obtain ⟨l,⟨hl,el⟩,_⟩ := D.universal R h (F.obj.map g.op C.s)
  let t := pullback.lift x b w
  have a : C.agree D x (t ≫ l.left) := ⟨R,g,l,t,pullback.lift_fst ..,rfl,el.symm⟩
  have v : (t ≫ l.left) ≫ D.a.left = b := by
    rw [Category.assoc, show l.left ≫ D.a.left = q from congrArg (fun f => f.left) hl]
    exact pullback.lift_snd ..
  refine ⟨_,⟨v,a⟩,?_⟩
  rintro y ⟨hy,ey⟩
  exact D.agree_unique (D.agree_trans C D (C.agree_symm D ey) a) (hy.trans v.symm)

def aff : Aff C.U.left := ⟨Over.mk C.a.left, C.fin.toIsAffineHom⟩

def datum {ι : Type v} (L : ι → Chart F) :
    DES02.Datum (fun i => (L i).U.hom) (fun i => (L i).aff) where
  rel {_ i j} x y := (L i).agree (L j) x y
  base := by
    intro Z i j x y e
    change x ≫ (L i).a.left ≫ (L i).U.hom = y ≫ (L j).a.left ≫ (L j).U.hom
    rw [MorphismProperty.Over.w, MorphismProperty.Over.w]
    exact (L i).agree_base (L j) e
  lift := by
    intro Z i j x b w
    apply (L i).agree_lift (L j) x b
    exact (congrArg (x ≫ ·) (MorphismProperty.Over.w (L i).a).symm).trans w
  natural := by
    intro Z W i j x y e k
    obtain ⟨V,g,h,z,rfl,rfl,eq⟩ := e
    exact ⟨V,g,h,k ≫ z,Category.assoc ..,Category.assoc ..,eq⟩
  symm := by intro Z i j x y e; exact (L i).agree_symm (L j) e
  trans := by intro Z i j k x y z e d; exact (L i).agree_trans (L j) (L k) e d
end Chart
end Charts

section
omit [X.smallEtaleTopology.Subcanonical]
variable {F : SetSheaf X}

lemma Chart.agree_sections (C D : Chart F) {Z : X.Etale} (g : Z ⟶ C.V) (h : Z ⟶ D.V)
    (e : C.agree D g.left h.left) : F.obj.map g.op C.s = F.obj.map h.op D.s := by
  obtain ⟨W,a,b,z,hg,hh,w⟩ := e
  let k : Z ⟶ W := MorphismProperty.Over.homMk z (by
    rw [← MorphismProperty.Over.w a, ← Category.assoc, hg, MorphismProperty.Over.w])
  have kg : k ≫ a = g := MorphismProperty.Over.Hom.ext hg
  have kh : k ≫ b = h := MorphismProperty.Over.Hom.ext hh
  rw [← kg, ← kh,op_comp,op_comp,Functor.map_comp_apply,Functor.map_comp_apply,w]

theorem chartOfLocal (U V : X.Etale) (hv : IsFinite V.hom)
    (e : (Over.forget U).op ⋙ F.obj ≅ yoneda.obj ((Over.star U).obj V)) :
    ∃ C : Chart F, C.U = U := by
  let B := (Over.star U).obj V
  have fin : IsFinite B.hom.left := by
    let t := MorphismProperty.Over.mkIdTerminal (@Etale.{u}) X
    let H := Scheme.Etale.forget X ⋙ Over.forget X
    have sq := ((IsPullback.of_is_product (limit.isLimit (pair U V)) t).flip.map H)
    have v : (t.from V).left = V.hom := by
      exact (Category.comp_id _).symm.trans (MorphismProperty.Over.w (t.from V))
    have hf : IsFinite (H.map (t.from V)) := by
      change IsFinite (t.from V).left
      rw [v]
      exact hv
    have b : B.hom = (prod.fst : U ⨯ V ⟶ U) := Over.star_obj_hom U V
    exact (congrArg (fun l : U ⨯ V ⟶ U => IsFinite (H.map l)) b).mpr (MorphismProperty.of_isPullback (P := @IsFinite) sq hf)
  let s := e.inv.app (op B) (𝟙 B)
  refine ⟨⟨U,B.left,B.hom,fin,s,?_⟩,rfl⟩
  intro W b t
  let H := Over.mk b
  let g : H ⟶ B := e.hom.app (op H) t
  have nat (l : H ⟶ B) : F.obj.map l.left.op s = e.inv.app (op H) l := by
    have h := e.inv.naturality_apply l.op (𝟙 B)
    change e.inv.app (op H) (l ≫ 𝟙 B) = F.obj.map l.left.op s at h
    rw [Category.comp_id] at h
    exact h.symm
  refine ⟨g.left,⟨Over.w g,(nat g).trans ((e.app (op H)).hom_inv_id_apply t)⟩,?_⟩
  rintro l ⟨hl,el⟩
  let k : H ⟶ B := Over.homMk l hl
  have eq : k = g := by
    rw [show g = e.hom.app (op H) t from rfl, ← el]
    change k = e.hom.app (op H) (F.obj.map k.left.op s)
    rw [nat]
    exact ((e.app (op H)).inv_hom_id_apply k).symm
  exact congrArg (fun f => f.left) eq
end

theorem representFromCharts {F : SetSheaf X} {ι : Type v} (L : ι → Chart F)
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (L i).U.hom) :
    ((finiteObjects X).ι ⋙ X.smallEtaleTopology.yoneda).essImage F := by
  let p := fun i => (L i).U.hom
  have hp : Presieve.ofArrows (fun i => (L i).U.left) p ∈ Descent.fpqcPrecoverage X := by
    apply Scheme.fppfPrecoverage_le_fpqcPrecoverage
    rw [Scheme.fppfPrecoverage_eq_inf]
    exact ⟨(Scheme.ofArrows_mem_precoverage_iff _).2 ⟨cov,fun i => by dsimp [p]; infer_instance⟩,
      (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨cov,fun i => by dsimp [p]; infer_instance⟩⟩
  obtain ⟨B,⟨s⟩,hf,he⟩ := descendFiniteEtale p hp _ (Chart.datum L) (fun i => (L i).fin)
    (fun i => inferInstanceAs (Etale (L i).a.left))
  let Y : X.Etale := Scheme.Etale.mk B.obj.hom
  let f : ∀ i, (L i).V ⟶ Y := fun i => MorphismProperty.Over.homMk (s.p i)
    ((s.square i).w.trans (MorphismProperty.Over.w (L i).a))
  have cf : Sieve.ofArrows _ f ∈ X.smallEtaleTopology Y := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨i,u,hu⟩ := cov (Y.hom y)
    obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback y u hu.symm
    exact Set.mem_iUnion.mpr ⟨i,(s.square i).isoPullback.inv z,by
      change s.p i ((s.square i).isoPullback.inv z) = y
      rw [← Scheme.Hom.comp_apply, (s.square i).isoPullback_inv_fst]
      exact hz⟩
  have glue := ((isSheaf_iff_isSheaf_of_type _ _).mp F.property).isSheafFor
    (Presieve.ofArrows _ f) cf
  have compat : Presieve.Arrows.Compatible F.obj f (fun i => (L i).s) := by
    intro i j W g h w
    exact (L i).agree_sections (L j) g h ((s.exactRel g.left h.left).mpr
      (congrArg (fun q => q.left) w))
  obtain ⟨t,ht,_⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp glue _ compat
  let J := X.smallEtaleTopology
  let m : J.yoneda.obj Y ⟶ F := J.yonedaEquiv.symm t
  have top : J.CoversTop (fun i => (L i).U) := by
    let term := MorphismProperty.Over.mkIdTerminal (@Etale.{u}) X
    rw [J.coversTop_iff_of_isTerminal _ term]
    apply J.superset_covering (Sieve.ofArrows_le_ofObjects _ (fun i => term.from (L i).U))
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i,u,hu⟩ := cov x
    have w : (term.from (L i).U).left = (L i).U.hom := by
      exact (Category.comp_id _).symm.trans (MorphismProperty.Over.w (term.from (L i).U))
    exact Set.mem_iUnion.mpr ⟨i,u,by rw [w]; exact hu⟩
  have iso : IsIso m := by
    apply Sheaf.isIso_of_coversTop top
    intro i
    rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
    intro W
    let b := W.unop.hom
    let Z := W.unop.left
    rw [isIso_iff_bijective]
    change Function.Bijective (fun g : Z ⟶ Y => F.obj.map g.op t)
    have lift (g : Z ⟶ Y) : ∃ a : Z ⟶ (L i).V, a ≫ (L i).a = b ∧ a ≫ f i = g := by
      have w : g.left ≫ B.obj.hom = b.left ≫ p i :=
        (MorphismProperty.Over.w g).trans (MorphismProperty.Over.w b).symm
      let l := (s.square i).lift _ _ w
      have el : l ≫ (L i).a.left = b.left := (s.square i).lift_snd .. 
      refine ⟨MorphismProperty.Over.homMk l ?_,MorphismProperty.Over.Hom.ext el,
        MorphismProperty.Over.Hom.ext ((s.square i).lift_fst ..)⟩
      rw [← MorphismProperty.Over.w (L i).a, ← Category.assoc, el, MorphismProperty.Over.w]
    have val (a : Z ⟶ (L i).V) : F.obj.map (a ≫ f i).op t = F.obj.map a.op (L i).s := by
      rw [op_comp,Functor.map_comp_apply,ht]
    constructor
    · intro g h e
      obtain ⟨a,ha,rfl⟩ := lift g
      obtain ⟨c,hc,rfl⟩ := lift h
      have eq : a = c := ((L i).universal Z b (F.obj.map a.op (L i).s)).unique
        ⟨ha,rfl⟩ ⟨hc,(val c).symm.trans (e.symm.trans (val a))⟩
      rw [eq]
    · intro u
      obtain ⟨a,⟨_,ea⟩,_⟩ := (L i).universal Z b u
      exact ⟨a ≫ f i,(val a).trans ea⟩
  exact ⟨⟨Y,hf⟩,⟨asIso m⟩⟩

section Splitting
omit [X.smallEtaleTopology.Subcanonical]

def constantChange {Y : Scheme.{u}} (f : X ⟶ Y) :
    constantSet Y ⋙ inverseImage (Type u) f ≅ constantSet X := by
  let a := (EtaImages.sets.{u}.1 EtaImages.continuity.1).some f
  let t := MorphismProperty.Over.mkIdTerminal (@Etale.{u}) Y
  have : PreservesFiniteLimits (change f) := inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback (@Etale.{u}) ⊤ f))
  exact ((constantSheafAdj Y.smallEtaleTopology (Type u) t).comp a).leftAdjointUniq
    (constantSheafAdj X.smallEtaleTopology (Type u) (IsTerminal.isTerminalObj (change f) _ t))

lemma sectionOpen {Y : Scheme.{u}} (p : Y ⟶ X) [Etale p] (i : X ⟶ Y)
    (h : i ≫ p = 𝟙 X) : IsOpenImmersion i := by
  have : MorphismProperty.HasOfPostcompProperty (@IsOpenImmersion : MorphismProperty Scheme.{u})
      @Etale := MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
        fun _ _ _ _ => inferInstanceAs (IsOpenImmersion _)
  have : IsOpenImmersion (i ≫ p) := by rw [h]; infer_instance
  exact MorphismProperty.of_postcomp @IsOpenImmersion (W' := @Etale) i p
    inferInstance this

lemma sectionClosed {Y : Scheme.{u}} (p : Y ⟶ X) [IsFinite p] (i : X ⟶ Y)
    (h : i ≫ p = 𝟙 X) : IsClosedImmersion i := by
  have : IsClosedImmersion (i ≫ p) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp i p

lemma sectionThrough {Y Z : Scheme.{u}} (p : Y ⟶ X) [Etale p] (i : X ⟶ Y)
    (h : i ≫ p = 𝟙 X) (g : Z ⟶ Y) (hg : Set.range g ⊆ Set.range i) :
    g ≫ p ≫ i = g := by
  have := sectionOpen p i h
  let l := IsOpenImmersion.lift i g hg
  calc
    _ = (l ≫ i) ≫ p ≫ i := by rw [show l ≫ i = g from IsOpenImmersion.lift_fac ..]
    _ = g := by rw [← Category.assoc, Category.assoc l i p, h, Category.comp_id]; exact IsOpenImmersion.lift_fac ..

lemma shrinkSheets {Y : Scheme.{u}} (p : Y ⟶ X) [Etale p] [IsFinite p] (x : X)
    {A : Type u} [Finite A] (i : A → (X ⟶ Y)) (w : ∀ a, i a ≫ p = 𝟙 X)
    (inj : Function.Injective (fun a => i a x)) (sur : ∀ y : Y, p y = x → ∃ a, i a x = y) :
    ∃ U : X.Opens, x ∈ U ∧
      (∀ y : Y, p y ∈ U → ∃ a, i a (p y) = y) ∧
      (∀ z : X, z ∈ U → Function.Injective (fun a => i a z)) := by
  have hi (a : A) := sectionOpen p _ (w a)
  have hc (a : A) := sectionClosed p _ (w a)
  have wi (a : A) (z : X) : p (i a z) = z := by
    rw [← Scheme.Hom.comp_apply,w]; rfl
  let S := ⋃ a, Set.range (i a)
  have hs : IsOpen S := isOpen_iUnion (fun a => (i a).isOpenEmbedding.isOpen_range)
  let B := {ab : A × A // ab.1 ≠ ab.2}
  let T := ⋃ b : B, (i b.val.1) ⁻¹' Set.range (i b.val.2)
  have ht : IsClosed T := isClosed_iUnion_of_finite fun b =>
    ((i b.val.2).isClosedEmbedding.isClosed_range).preimage (i b.val.1).continuous
  refine ⟨⟨(p '' Sᶜ ∪ T)ᶜ, ((p.isClosedMap _ hs.isClosed_compl).union ht).isOpen_compl⟩,
    ?_,?_,?_⟩
  · rintro (⟨y,hy,e⟩ | h)
    · obtain ⟨a,rfl⟩ := sur y e
      exact hy (Set.mem_iUnion.mpr ⟨a,x,rfl⟩)
    · obtain ⟨b,y,h⟩ := Set.mem_iUnion.mp h
      have ey : y = x := (wi _ _).symm.trans ((congrArg p h).trans (wi _ _))
      subst y
      exact b.property (inj h.symm)
  · intro y hy
    have m : y ∈ S := by
      by_contra n
      exact hy (.inl ⟨y,n,rfl⟩)
    obtain ⟨a,z,rfl⟩ := Set.mem_iUnion.mp m
    exact ⟨a,by rw [wi]⟩
  · intro z hz a b e
    by_contra n
    exact hz (.inr (Set.mem_iUnion.mpr ⟨⟨(a,b),n⟩,z,e.symm⟩))

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

lemma finiteLifts (V : X.Etale) (hv : IsFinite V.hom) (s : Point X Ω) :
    Finite (Lifts V.hom s) := by
  let p := pullback.snd V.hom s
  let i (a : Lifts V.hom s) := pullback.lift a.val (𝟙 _) (a.property.trans (Category.id_comp _).symm)
  have wi (a : Lifts V.hom s) : i a ≫ p = 𝟙 _ := pullback.lift_snd ..
  have fin := p.finite_preimage_singleton default
  have : Finite ↥(pullback V.hom s : Scheme.{u}) := by
    apply Set.finite_univ_iff.mp
    exact
      (fin.subset fun z _ => Subsingleton.elim (p z) default)
  apply Finite.of_injective (fun a => i a default)
  intro a b h
  have e := sectionThrough p (i b) (wi b) (i a) (by
    rintro _ ⟨z,rfl⟩
    obtain rfl := Subsingleton.elim z default
    exact ⟨default,h.symm⟩)
  rw [← Category.assoc,wi,Category.id_comp] at e
  apply Subtype.ext
  exact (pullback.lift_fst ..).symm.trans
    ((congrArg (· ≫ pullback.fst V.hom s) e.symm).trans (pullback.lift_fst ..))

lemma commonNeighbourhood (V : X.Etale) (hv : IsFinite V.hom) (s : Point X Ω) :
    ∃ (U : X.Etale) (t : Point U.left Ω), t ≫ U.hom = s ∧
      ∃ g : Lifts V.hom s → (U ⟶ V), ∀ a, t ≫ (g a).left = a.val := by
  classical
  have := finiteLifts V hv s
  let := Fintype.ofFinite (Lifts V.hom s)
  let H := Scheme.Etale.forget X ⋙ coyoneda.obj (op (Over.mk s))
  let j : Lifts V.hom s → H.Elements := fun a => H.elementsMk V (Over.homMk a.val a.property)
  obtain ⟨k,f,_⟩ := IsCofiltered.inf_exists (Finset.univ.image j) ∅
  let d (a : Lifts V.hom s) : k ⟶ j a :=
    f (Finset.mem_image_of_mem j (Finset.mem_univ a))
  exact ⟨k.obj,k.val.left,Over.w k.val,fun a => (d a).1,
    fun a => congrArg (fun l => l.left) (d a).map_val⟩

lemma splitAtPoint (V : X.Etale) (hv : IsFinite V.hom) (s : Point X Ω) :
    ∃ (U : X.Etale) (u : U.left), U.hom u = s default ∧
      ∃ i : Lifts V.hom s → (U.left ⟶ pullback V.hom U.hom),
        (∀ a, i a ≫ pullback.snd V.hom U.hom = 𝟙 _) ∧
        Function.Injective (fun a => i a u) ∧
        ∀ z, pullback.snd V.hom U.hom z = u → ∃ a, i a u = z := by
  obtain ⟨U,t,ht,g,hg⟩ := commonNeighbourhood V hv s
  let p := pullback.snd V.hom U.hom
  let q := pullback.fst V.hom U.hom
  let i (a : Lifts V.hom s) := pullback.lift (g a).left (𝟙 U.left)
    ((MorphismProperty.Over.w (g a)).trans (Category.id_comp _).symm)
  have w (a) : i a ≫ p = 𝟙 _ := pullback.lift_snd ..
  have r (a) : i a ≫ q = (g a).left := pullback.lift_fst ..
  refine ⟨U,t default,congrArg (fun l => l default) ht,i,w,?_,?_⟩
  · intro a b e
    have eq := sectionThrough p (i b) (w b) (t ≫ i a) (by
      rintro _ ⟨z,rfl⟩
      obtain rfl := Subsingleton.elim z default
      exact ⟨_,e.symm⟩)
    rw [← Category.assoc,Category.assoc t (i a) p,w,Category.comp_id] at eq
    apply Subtype.ext
    rw [← hg a, ← hg b, ← r, ← r, ← Category.assoc, ← Category.assoc, eq]
  · intro z hz
    obtain ⟨l,hl,el⟩ := Scheme.exists_fac_of_etale_of_isSepClosed p t z hz
    let a : Lifts V.hom s := ⟨l ≫ q,by
      rw [Category.assoc, show q ≫ V.hom = p ≫ U.hom from pullback.condition,
        ← Category.assoc,hl,ht]⟩
    have e : t ≫ i a = l := by
      apply pullback.hom_ext
      · rw [Category.assoc,r]; exact hg a
      · rw [Category.assoc,w,Category.comp_id,hl]
    exact ⟨a,by rw [← Scheme.Hom.comp_apply,e,el]⟩

lemma splitAfterShrink {Y : Scheme.{u}} (p : Y ⟶ X) [Etale p] [IsFinite p] (x : X)
    {A : Type u} [Finite A] (i : A → (X ⟶ Y)) (w : ∀ a, i a ≫ p = 𝟙 X)
    (inj : Function.Injective (fun a => i a x)) (sur : ∀ y : Y, p y = x → ∃ a, i a x = y) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ [U.toScheme.smallEtaleTopology.Subcanonical],
      Nonempty ((constantSet U.toScheme).obj A ≅
        U.toScheme.smallEtaleTopology.yoneda.obj (Scheme.Etale.mk (pullback.snd p U.ι))) := by
  obtain ⟨U,hx,c,d⟩ := shrinkSheets p x i w inj sur
  refine ⟨U,hx,?_⟩
  intro _
  let r := pullback.fst p U.ι
  let q := pullback.snd p U.ι
  let j (a : A) := pullback.lift (U.ι ≫ i a) (𝟙 _) (by rw [Category.assoc,w,Category.comp_id,Category.id_comp])
  have jr (a : A) (z : U.toScheme) : r (j a z) = i a (U.ι z) := by
    rw [← Scheme.Hom.comp_apply,show j a ≫ r = _ from pullback.lift_fst ..]; rfl
  have jq (a : A) (z : U.toScheme) : q (j a z) = z := by
    rw [← Scheme.Hom.comp_apply,show j a ≫ q = 𝟙 _ from pullback.lift_snd ..]; rfl
  refine ⟨splitConstant (MorphismProperty.Over.mkIdTerminal @Etale U.toScheme)
    (fun a : A => MorphismProperty.Over.homMk (j a) (pullback.lift_snd ..)) ?_ ?_⟩
  · apply Set.eq_univ_of_forall
    intro y
    have e : p (r y) = U.ι (q y) := by
      rw [← Scheme.Hom.comp_apply,show r ≫ p = q ≫ U.ι from pullback.condition]; rfl
    obtain ⟨a,ha⟩ := c (r y) (by rw [e]; exact (q y).property)
    refine Set.mem_iUnion.mpr ⟨a,q y,r.isOpenEmbedding.injective ?_⟩
    change r (j a (q y)) = r y
    rw [jr,← e,ha]
  · intro a b z z' e
    change j a z = j b z' at e
    have ez := congrArg q e
    rw [jq,jq] at ez
    subst z'
    have er := congrArg r e
    rw [jr,jr] at er
    exact d (U.ι z) z.property er

end Splitting

lemma finiteLocallyConstantYoneda (V : X.Etale) (hv : IsFinite V.hom) :
    finiteLocallyConstantSet (X.smallEtaleTopology.yoneda.obj V) := by
  apply locallyConstantOfChange V
  intro x
  let Ω := SeparableClosure (X.residueField x)
  let s : Point X Ω := (Scheme.SpecToEquivOfField Ω X).symm
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) Ω)⟩
  have hs : s default = x := by simp [s]
  obtain ⟨U,u,hu,i,w,d,c⟩ := splitAtPoint V hv s
  let A := Lifts V.hom s
  have hA : Finite A := finiteLifts V hv s
  obtain ⟨O,ho,e⟩ := splitAfterShrink (pullback.snd V.hom U.hom) u i w d c
  let Z : X.Etale := Scheme.Etale.mk (O.ι ≫ U.hom)
  have hJ := subcanonical O.toScheme
  obtain ⟨v⟩ := e
  obtain ⟨W,_,⟨a⟩⟩ := constantRepresentable X A
  refine ⟨Z,⟨u,ho⟩,hu.trans hs,A,hA,W,⟨a⟩,?_⟩
  let J := O.toScheme.smallEtaleTopology
  let k := (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
    O.ι U.hom _ rfl).app V
  obtain ⟨b⟩ := (@pullbacks.{u} Z.left X (subcanonical Z.left) _ Z.hom).2
  exact ⟨J.yoneda.preimageIso (J.yoneda.mapIso k ≪≫ v.symm ≪≫
    (constantChange Z.hom).symm.app A ≪≫ (inverseImage (Type u) Z.hom).mapIso a ≪≫ b.app W)⟩

theorem classification : Specs.GeoVolumeTwo.EtaLocSys.classification.{u} := by
  intro X _ F
  constructor
  · intro h
    have ex (x : X) : ∃ C : Chart F, x ∈ Set.range C.U.hom := by
      obtain ⟨U,y,hy,V,hV,⟨e⟩⟩ := localRepresentatives h x
      obtain ⟨C,rfl⟩ := chartOfLocal U V hV e
      exact ⟨C,y,hy⟩
    choose L hL using ex
    exact representFromCharts L (fun x => ⟨x,hL x⟩)
  · rintro ⟨V,⟨e⟩⟩ x
    obtain ⟨U,y,hy,A,hA,⟨a⟩⟩ := finiteLocallyConstantYoneda V.obj V.property x
    exact ⟨U,y,hy,A,hA,⟨isoWhiskerLeft (Over.forget U).op
      ((sheafToPresheaf _ _).mapIso e.symm) ≪≫ a⟩⟩

end GeoVolumeTwo.EtaLocSys
