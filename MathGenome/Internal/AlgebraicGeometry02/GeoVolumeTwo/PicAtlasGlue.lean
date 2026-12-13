import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicAtlasGlue
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RigidPic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.PicOpen
open SchemeFoundations.LineBundles (pullbackLineBundle pullbackPicClass pullbackPicClass_comp)
universe u
noncomputable section
namespace GeoVolumeTwo.PicAtlasGlue
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X : SchemeOverRing k}
  {e : Over.mk (𝟙 _) ⟶ X} {T U V : Scheme.{u}}

/-- Include the structure map so we can apply local representability on all schemes. -/
def Total (e : Over.mk (𝟙 _) ⟶ X) (T : Scheme.{u}) :=
  Σ p : T ⟶ Spec (.of k), PicRigid e (Over.mk p)

def res (s : Total e T) (f : U ⟶ T) : Total e U :=
  ⟨f ≫ s.1, pull (Over.homMk f rfl : Over.mk (f ≫ s.1) ⟶ Over.mk s.1) s.2⟩

def pack {Y : SchemeOverRing k} (a : PicRigid e Y) : Total e Y.left := ⟨Y.hom,a⟩

lemma inj {Y : SchemeOverRing k} {a b : PicRigid e Y} (h : pack a = pack b) : a = b :=
  eq_of_heq (Sigma.mk.inj h).2

lemma restrict {R S : SchemeOverRing k} (a : PicRigid e S) (f : R ⟶ S) :
    res (pack a) f.left = pack (pull f a) := by
  obtain ⟨R,_,p⟩ := R
  obtain ⟨g,_,h⟩ := f
  change R ⟶ S.left at g
  dsimp at h
  rw [Category.comp_id] at h
  subst p
  rfl

lemma rid (s : Total e T) : res s (𝟙 T) = s := by
  obtain ⟨p,a⟩ := s
  exact (restrict a (𝟙 _)).trans (congrArg (pack (Y := Over.mk p) (e := e))
    (PicFunctor.functorial (𝟙 _) (𝟙 _) a).1)

lemma comp (s : Total e T) (f : U ⟶ T) (g : V ⟶ U) :
    res s (g ≫ f) = res (res s f) g := by
  obtain ⟨p,x⟩ := s
  let a : Over.mk (f ≫ p) ⟶ Over.mk p := Over.homMk f rfl
  let b : Over.mk (g ≫ f ≫ p) ⟶ Over.mk (f ≫ p) := Over.homMk g rfl
  exact (restrict x (b ≫ a)).trans (congrArg (pack (Y := Over.mk (g ≫ f ≫ p)) (e := e))
    (PicFunctor.functorial a b x).2)

lemma unpack {p : T ⟶ Spec (.of k)} (s : Total e T) (h : s.1 = p) :
    ∃ a : PicRigid e (Over.mk p), pack a = s := by
  subst p
  exact ⟨s.2,rfl⟩

def Glues (e : Over.mk (𝟙 _) ⟶ X) : Prop :=
  ∀ {T : Scheme.{u}} (C : T.OpenCover.{u}) (s : ∀ i, Total e (C.X i)),
    (∀ i j {S : Scheme.{u}} (a : S ⟶ C.X i) (b : S ⟶ C.X j),
      a ≫ C.f i = b ≫ C.f j → res (s i) a = res (s j) b) →
    ∃! t : Total e T, ∀ i, res t (C.f i) = s i

/-- Glue the structure maps first. The rigidified classes then descend over their common base. -/
lemma glues [IsProper X.hom] [GeometricallyIntegral X.hom]
    (D : Specs.GeoVolumeTwo.RigidPic.descent.{u,u}) : Glues e := by
  intro T C s h
  let p := C.glueMorphisms (fun i => (s i).1) (fun i j =>
    congrArg Sigma.fst (h i j _ _ pullback.condition))
  choose x hx using fun i => unpack (p := C.f i ≫ p) (s i) (by simp [p])
  let f : ∀ i, Over.mk (C.f i ≫ p) ⟶ Over.mk p := fun i => Over.homMk (C.f i) rfl
  obtain ⟨y,hy,hu⟩ := D e f (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ C.mem₀) x (by
    intro i j R a b hab
    apply inj
    rw [← restrict, ← restrict, hx, hx]
    exact h i j _ _ (congrArg Over.Hom.left hab))
  refine ⟨pack y, fun i => (restrict y (f i)).trans
    ((congrArg (pack (Y := Over.mk (C.f i ≫ p)) (e := e)) (hy i)).trans (hx i)), ?_⟩
  intro t ht
  obtain ⟨z,rfl⟩ := unpack (p := p) t (C.hom_ext _ _ fun i =>
    congrArg Sigma.fst ((ht i).trans (hx i).symm))
  apply congrArg (pack (Y := Over.mk p) (e := e))
  exact hu z fun i => inj ((restrict z (f i)).symm.trans ((ht i).trans (hx i).symm))

variable {I : Type u} {H : Scheme.{u}}
def Atlas (j : I → Total e H) : Prop :=
  ∀ (T : Scheme.{u}) (s : Total e T), ∃ W : I → T.Opens,
    TopologicalSpace.IsOpenCover W ∧ ∀ i {S : Scheme.{u}} (f : S ⟶ T),
      (∃ a : S ⟶ H, res (j i) a = res s f) ↔ Set.range f ⊆ (W i : Set T)

/-- Record all chart factorizations on all open subschemes. This data lives in
universe u, and on a covering family it recovers the restrictions of the section. -/
lemma smallTotal (d : Glues e) {j : I → Total e H} (h : Atlas j) (T : Scheme.{u}) :
    Small.{u} (Total e T) := by
  let code : Total e T → I → ∀ W : T.Opens, Set (W.toScheme ⟶ H) :=
    fun s i W => {a | res (j i) a = res s W.ι}
  apply small_of_injective (f := code)
  intro s t eq
  obtain ⟨W,c,hW⟩ := h T s
  let C := T.openCoverOfIsOpenCover W c
  apply (d C (fun i => res s (C.f i)) (by
    intro i l S a b hab
    rw [← comp, ← comp, hab])).unique (fun i => rfl)
  intro i
  obtain ⟨a,ha⟩ := (hW i (W i).ι).mpr (by rw [Scheme.Opens.range_ι])
  have hb : a ∈ code t i (W i) := eq ▸ (show a ∈ code s i (W i) from ha)
  exact Eq.trans (Eq.symm hb) ha

section SmallSheaf
variable {A : Scheme.{u} → Type u} (E : ∀ T, Total e T ≃ A T) (d : Glues e)

/-- Transport restriction along the chosen equivalences with small types. -/
def F : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := A T.unop
  map f := TypeCat.ofHom fun x => E _ (res ((E _).symm x) f.unop)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (congrArg (E _) (rid ((E T.unop).symm x))).trans ((E _).apply_symm_apply x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change E _ (res ((E _).symm x) (g.unop ≫ f.unop)) =
      E _ (res ((E _).symm (E _ (res ((E _).symm x) f.unop))) g.unop)
    rw [Equiv.symm_apply_apply, comp]

def sheaf : Sheaf Scheme.zariskiTopology.{u} (Type u) := by
  refine ⟨F E, ?_⟩
  rw [isSheaf_iff_isSheaf_of_type,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small.{u}]
  intro T C x hx
  obtain ⟨s,hs,hu⟩ := d C (fun i => (E _).symm (x (C.f i) (.mk i))) (by
    intro i j S a b hab
    apply (E _).injective
    exact hx a b (.mk i) (.mk j) hab)
  refine ⟨E T s, ?_, ?_⟩
  · rintro S f ⟨i⟩
    change E _ (res ((E T).symm (E T s)) (C.f i)) = _
    rw [Equiv.symm_apply_apply, hs, Equiv.apply_symm_apply]
  · intro t ht
    apply (E T).symm.injective
    rw [Equiv.symm_apply_apply]
    exact hu _ fun i => (E _).eq_symm_apply.mpr (ht (C.f i) (.mk i))

def chartMap (s : Total e T) : yoneda.obj T ⟶ (sheaf E d).obj :=
  yonedaEquiv.symm (E T s)

lemma app (s : Total e T) (f : U ⟶ T) :
    (chartMap E d s).app (op U) f = E U (res s f) := by
  change E U (res ((E T).symm (E T s)) f) = _
  rw [Equiv.symm_apply_apply]

variable {j : I → Total e H}

/-- The open locus represents the pullback against every map from a scheme. -/
lemma chartOpen (h : Atlas j) (m : ∀ i (S : Scheme.{u}), Function.Injective (res (U := S) (j i)))
    (i : I) : IsOpenImmersion.presheaf (chartMap E d (j i)) := by
  apply MorphismProperty.relative.of_exists
  intro T g
  let s := (E T).symm (yonedaEquiv g)
  have eg : g = chartMap E d s := by
    unfold chartMap s
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [eg]
  obtain ⟨W,_,hw⟩ := h T s
  obtain ⟨b,hb⟩ := (hw i (W i).ι).mpr (by rw [Scheme.Opens.range_ι])
  refine ⟨_, yoneda.map b, (W i).ι, ?_, inferInstance⟩
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨S⟩
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro f
    change (chartMap E d (j i)).app (op S) (f ≫ b) =
      (chartMap E d s).app (op S) (f ≫ (W i).ι)
    rw [app,app,comp,hb,← comp]
  · intro x y hxy
    exact (cancel_mono (W i).ι).mp hxy.2
  · intro x y hxy
    rw [app, app] at hxy
    have eq := (E S).injective hxy
    change S ⟶ T at y
    have hy : Set.range y ⊆ Set.range (W i).ι := by
      rw [Scheme.Opens.range_ι]
      exact (hw i y).mp ⟨x,eq⟩
    let z := IsOpenImmersion.lift (W i).ι y hy
    have hz : z ≫ (W i).ι = y := IsOpenImmersion.lift_fac _ _ _
    refine ⟨z, ?_, hz⟩
    change z ≫ b = x
    apply m i S
    rw [comp, hb, ← comp, hz, eq]

lemma localSurj (h : Atlas j) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc (fun i => chartMap E d (j i))) := by
  constructor
  intro T x
  obtain ⟨s,rfl⟩ := (E T).surjective x
  obtain ⟨W,c,hw⟩ := h T s
  let C := T.openCoverOfIsOpenCover W c
  refine GrothendieckTopology.superset_covering _ ?_ C.mem_grothendieckTopology
  rintro S f ⟨Y,a,_,⟨i⟩,rfl⟩
  obtain ⟨b,hb⟩ := (hw i (W i).ι).mpr (by rw [Scheme.Opens.range_ι])
  refine ⟨(Sigma.ι (fun _ : I => yoneda.obj H) i).app (op S) (a ≫ b), ?_⟩
  rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc, app]
  change _ = E S (res ((E T).symm (E T s)) (a ≫ (W i).ι))
  rw [Equiv.symm_apply_apply,comp,hb,← comp]

open Scheme.LocalRepresentability
lemma represent (h : Atlas j) (m : ∀ i (S : Scheme.{u}), Function.Injective (res (U := S) (j i)))
    (E : ∀ T, Total e T ≃ A T) (d : Glues e) :
    ∃ (P : Scheme.{u}) (s : Total e P), ∀ S : Scheme.{u}, Function.Bijective (res (U := S) s) := by
  let := localSurj E d h
  obtain ⟨P,⟨r⟩⟩ := isRepresentable (chartOpen E d h m)
  let s := (E P).symm (r.homEquiv (𝟙 P))
  refine ⟨P,s,fun S => ?_⟩
  have eq : res (U := S) s = fun f => (E S).symm (r.homEquiv f) := by
    funext f
    apply (E S).injective
    rw [Equiv.apply_symm_apply]
    have he := r.homEquiv_comp f (𝟙 P)
    rw [Category.comp_id] at he
    exact he.symm
  rw [eq]
  exact (E S).symm.bijective.comp r.homEquiv.bijective
end SmallSheaf

lemma image {R Y : SchemeOverRing k} (a : PicRigid e Y) (b : PicRigid e R) :
    (∃ f : R.left ⟶ Y.left, res (pack a) f = pack b) ↔ ∃ f : R ⟶ Y, pull f a = b := by
  constructor
  · rintro ⟨f,hf⟩
    let g : R ⟶ Y := Over.homMk f (congrArg Sigma.fst hf)
    exact ⟨g,inj ((restrict a g).symm.trans hf)⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.left,restrict a f⟩

/-- Restrict the universal bijections to maps over k and choose a framed representative. -/
lemma slice {Y : SchemeOverRing k} (a : PicRigid e Y)
    (bij : ∀ S : Scheme.{u}, Function.Bijective (res (U := S) (pack a))) :
    Nonempty (Representation e Y) := by
  have hb (R : SchemeOverRing k) : Function.Bijective (fun f : R ⟶ Y => pull f a) := by
    constructor
    · intro f g h
      apply Over.OverMorphism.ext
      apply (bij R.left).1
      exact (restrict a f).trans ((congrArg (pack (Y := R) (e := e)) h).trans (restrict a g).symm)
    · exact fun b => (image a b).mp ((bij R.left).2 (pack b))
  refine ⟨⟨Quotient.out (s := relation e Y) a, fun R => Equiv.ofBijective _ (hb R),
    fun f g => (PicFunctor.functorial g f a).2, ?_⟩⟩
  exact (PicFunctor.functorial (𝟙 _) (𝟙 _) a).1.trans (Quotient.out_eq (s := relation e Y) a).symm

section
variable {T U : SchemeOverRing k}
def translate (a : PicRigid e T) (L : LineBundle X.left) : PicRigid e T :=
  product a (lineClass e T (pullbackLineBundle (pullback.fst X.hom T.hom) L))
lemma pull_translate (a : PicRigid e T) (L : LineBundle X.left) (f : U ⟶ T) :
    pull f (translate a L) = translate (pull f a) L := by
  unfold translate
  rw [PicFunctor.pull_product, PicFunctor.pull_lineClass]
  congr 1
  apply PicFunctor.forget_injective
  rw [PicFunctor.forget_lineClass, PicFunctor.forget_lineClass]
  have eq : picClass (pullbackLineBundle (testMap X f)
      (pullbackLineBundle (pullback.fst X.hom T.hom) L)) =
      picClass (pullbackLineBundle (pullback.fst X.hom U.hom) L) := by
    change pullbackPicClass (testMap X f) (pullbackPicClass (pullback.fst X.hom T.hom) (picClass L)) = _
    rw [← pullbackPicClass_comp, show testMap X f ≫ pullback.fst X.hom T.hom =
      pullback.fst X.hom U.hom from pullback.lift_fst _ _ _]
    rfl
  rw [eq]

lemma translate_bijective (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (e : Over.mk (𝟙 _) ⟶ X) (T : SchemeOverRing k) (L : LineBundle X.left) :
    Function.Bijective (fun a : PicRigid e T => translate a L) := by
  obtain ⟨G,q,hm,_⟩ := groups e
  let := G
  unfold translate
  simp only [← hm]
  exact (Equiv.mulRight _).bijective

/-- Translate the universal chart class back by L to parametrize classes that become good after twisting. -/
lemma translatedChart (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    {Y : SchemeOverRing k} (c : ∀ T : SchemeOverRing k, (T ⟶ Y) ≃ {a : PicRigid e T // Good a})
    (hc : ∀ {U T : SchemeOverRing k} (f : U ⟶ T) (g : T ⟶ Y),
      (c U (f ≫ g)).val = pull f (c T g).val) (L : LineBundle X.left) :
    ∃ a : PicRigid e Y,
      (∀ S : Scheme.{u}, Function.Injective (res (U := S) (pack a))) ∧
      ∀ (R : SchemeOverRing k) (b : PicRigid e R),
        (∃ f : R ⟶ Y, pull f a = b) ↔ Good (translate b L) := by
  obtain ⟨a,ha⟩ := (translate_bijective groups e Y L).2 (c Y (𝟙 _)).val
  change translate a L = _ at ha
  have eq {R : SchemeOverRing k} (f : R ⟶ Y) : translate (pull f a) L = (c R f).val := by
    rw [← pull_translate,ha,← hc,Category.comp_id]
  refine ⟨a,?_,?_⟩
  · intro S f g h
    let R := Over.mk (f ≫ Y.hom)
    let v : R ⟶ Y := Over.homMk f rfl
    let w : R ⟶ Y := Over.homMk g (congrArg Sigma.fst h.symm)
    have he := inj ((restrict a v).symm.trans (h.trans (restrict a w)))
    have hv : v = w := (c R).injective (Subtype.ext (by rw [← eq,← eq,he]))
    exact congrArg Over.Hom.left hv
  · intro R b
    constructor
    · rintro ⟨f,rfl⟩
      rw [eq]
      exact (c R f).property
    · intro h
      obtain ⟨f,hf⟩ := (c R).surjective ⟨_,h⟩
      exact ⟨f,(translate_bijective groups e R L).1 ((eq f).trans (congrArg Subtype.val hf))⟩
end

open SchemeFoundations.ProjectiveMorphismCalculus

lemma assemble (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (locus : Specs.GeoVolumeTwo.PicOpen.locus.{u})
    (chart : Specs.GeoVolumeTwo.PicOpen.chart.{u})
    (cartier : Specs.GeoVolumeTwo.LineMaps.cartier.{u})
    (D : Specs.GeoVolumeTwo.RigidPic.descent.{u,u}) :
    Specs.GeoVolumeTwo.PicAtlasGlue.glue.{u} := by
  intro k _ _ X hx e I L ht
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hg := hx.2.2.2
  have d : Glues e := glues D
  obtain ⟨_,_,_,_,Y,_,_,_,c,_,hc⟩ := chart hx e cartier
  choose a hm ha using fun i => translatedChart groups c hc (L i)
  let j : I → Total e Y.left := fun i => pack (a i)
  have atlas : Atlas j := by
    rintro T ⟨p,b⟩
    let R := Over.mk p
    have ho (i : I) := (locus hx e R (translate b (L i))).1
    unfold OpenAt at ho
    choose W hW using ho
    refine ⟨W,TopologicalSpace.IsOpenCover.mk (top_unique ?_),?_⟩
    · intro x _
      let K := T.residueField x
      let g := T.fromSpecResidueField x
      obtain ⟨φ,hφ⟩ := Spec.map_surjective (g ≫ p)
      let := φ.hom.toAlgebra
      let v : FieldPoint R K := Over.homMk g hφ.symm
      obtain ⟨G,q,_,hq,hs,_⟩ := groups e
      obtain ⟨z,hz⟩ := hs _ (pull v b)
      obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) z
      obtain ⟨i,hi⟩ := ht K M
      change Good (translate (lineClass e _ M) (L i)) at hi
      change q _ (SchemeFoundations.LineBundles.picClass M) = pull v b at hz
      rw [← hq, hz, ← pull_translate] at hi
      apply (le_iSup W i : W i ≤ _) (show x ∈ W i from ?_)
      exact (hW i v).mp hi ⟨IsLocalRing.closedPoint K,T.fromSpecResidueField_apply x _⟩
    · intro i S f
      let v : Over.mk (f ≫ p) ⟶ R := Over.homMk f rfl
      change (∃ g : S ⟶ Y.left, res (pack (a i)) g = pack (pull v b)) ↔ _
      refine (image (a i) (pull v b)).trans ((ha i _ _).trans ?_)
      rw [← pull_translate]
      exact hW i v
  let small := smallTotal d atlas
  obtain ⟨P,⟨p,b⟩,hb⟩ := represent (A := fun T => Shrink.{u} (Total e T)) atlas hm
    (fun T => equivShrink (Total e T)) d
  exact ⟨Over.mk p,slice b hb⟩

theorem glue : Specs.GeoVolumeTwo.PicAtlasGlue.glue.{u} :=
  assemble.{u} RigidPic.groups.{u} PicOpen.locus.{u} PicOpen.chart.{u}
    LineMaps.cartier.{u} RigidPic.descent.{u,u}

end GeoVolumeTwo.PicAtlasGlue
