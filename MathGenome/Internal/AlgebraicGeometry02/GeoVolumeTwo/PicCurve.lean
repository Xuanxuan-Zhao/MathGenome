import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicCurve
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFieldTwists
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicAtlasGlue

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.PicOpen Specs.GeoVolumeTwo.PicCurve
open SchemeFoundations.LineBundles (pullbackLineBundle pullbackPicClass pullbackPicClass_comp)
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Opposite
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace GeoVolumeTwo.PicCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X : SchemeOverRing k}
  {e : Over.mk (𝟙 _) ⟶ X} {T U : SchemeOverRing k}

lemma pull_translate (a : PicRigid e T) (L : LineBundle X.left) (f : U ⟶ T) :
    pull f (translate a L) = translate (pull f a) L :=
  PicAtlasGlue.pull_translate a L f

lemma cover_of_field (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (locus : Specs.GeoVolumeTwo.PicOpen.locus.{u})
    (ht : Specs.GeoVolumeTwo.PicCurve.fieldTwist.{u}) :
    Specs.GeoVolumeTwo.PicCurve.cover.{u} := by
  intro k _ _ X hx e T a
  have ho (L : LineBundle X.left) := (locus hx e T (translate a L)).1
  unfold OpenAt at ho
  choose W hW using ho
  refine ⟨W,top_unique ?_,?_⟩
  · intro x _
    let K := T.left.residueField x
    let g := T.left.fromSpecResidueField x
    obtain ⟨φ,hφ⟩ := Spec.map_surjective (g ≫ T.hom)
    let := φ.hom.toAlgebra
    let v : FieldPoint T K := Over.homMk g hφ.symm
    obtain ⟨G,q,_,hq,hs,_⟩ := groups e
    obtain ⟨b,hb⟩ := hs _ (pull v a)
    obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) b
    obtain ⟨L,hL⟩ := ht hx e K M
    change q _ (SchemeFoundations.LineBundles.picClass M) = pull v a at hb
    rw [← hq, hb, ← pull_translate] at hL
    apply (le_iSup W L : W L ≤ _) (show x ∈ W L from ?_)
    exact (hW L v).mp hL ⟨IsLocalRing.closedPoint K,T.left.fromSpecResidueField_apply x _⟩
  · intro L U f
    rw [← pull_translate, hW]

lemma closedUnit (P : SchemeOverRing k) [GrpObj P] :
    IsClosedImmersion (groupUnit P).left :=
  isClosedImmersion_of_comp_eq_id P.hom _ (Over.w (groupUnit P))

lemma separated (P : SchemeOverRing k) [GrpObj P] : IsSeparated P.hom := by
  let d : P ⊗ P ⟶ P := fst P P * (snd P P)⁻¹
  let z := groupUnit P
  let δ : P ⟶ P ⊗ P := lift (𝟙 _) (𝟙 _)
  have w : δ ≫ d = toUnit P ≫ z := by
    change _ = (1 : P ⟶ P)
    simp [δ,d,MonObj.comp_mul,GrpObj.comp_inv]
  have h : IsPullback (pullback.diagonal P.hom) P.hom d.left z.left := by
    refine ⟨⟨congrArg (fun m : P ⟶ P => m.left) w⟩,⟨?_⟩⟩
    refine PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ pullback.fst P.hom P.hom) ?_ ?_ ?_
    · intro s
      let A : SchemeOverRing k := Over.mk (s.fst ≫ (P ⊗ P).hom)
      let a : A ⟶ P ⊗ P := Over.homMk s.fst rfl
      have ha : a ≫ d = 1 := by
        apply Over.OverMorphism.ext
        have he : s.fst ≫ (P ⊗ P).hom = s.snd := by
          rw [← Over.w d, ← Category.assoc, s.condition, Category.assoc, Over.w z]
          exact Category.comp_id _
        change s.fst ≫ d.left = (s.fst ≫ (P ⊗ P).hom) ≫ z.left
        rw [he,s.condition]
      unfold d at ha
      rw [MonObj.comp_mul, GrpObj.comp_inv] at ha
      have he := mul_inv_eq_one.mp ha
      apply pullback.hom_ext
      · simp
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        exact congrArg (fun m : A ⟶ P => m.left) he
    · intro s
      rw [Category.assoc, ← Over.tensorObj_hom, ← Over.w d, ← Category.assoc,
        s.condition, Category.assoc, Over.w z]
      exact Category.comp_id _
    · intro s m hm _
      rw [← hm]
      simp
  exact ⟨MorphismProperty.of_isPullback h.flip (closedUnit P)⟩

lemma tensorGroup (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    {P : SchemeOverRing k} (R : Representation e P) :
    ∃ _ : GrpObj P, ∀ (T : SchemeOverRing k) (f g : T ⟶ P),
      R.classify T (f * g) = product (R.classify T f) (R.classify T g) := by
  obtain ⟨G,q,hm,_,_,_,_,hp,_⟩ := groups e
  let := G
  let F : (SchemeOverRing k)ᵒᵖ ⥤ GrpCat.{u+1} :=
    { obj := fun T => GrpCat.of (PicRigid e T.unop)
      map := fun f => GrpCat.ofHom
        { toFun := pull f.unop
          map_one' := (hp f.unop).1
          map_mul' := (hp f.unop).2 }
      map_id := by
        intro T
        apply GrpCat.hom_ext
        exact MonoidHom.ext fun a => (PicFunctor.functorial (𝟙 _) (𝟙 _) a).1
      map_comp := by
        intro T U V f g
        apply GrpCat.hom_ext
        exact MonoidHom.ext fun a => (PicFunctor.functorial f.unop g.unop a).2 }
  let r : (F ⋙ forget _).RepresentableBy P :=
    { homEquiv := R.classify _
      homEquiv_comp := R.natural }
  let := GrpObj.ofRepresentableBy P F r
  refine ⟨inferInstance,?_⟩
  intro T f g
  rw [← hm]
  change r.homEquiv' (lift f g ≫ r.homEquiv'.symm (r.homEquiv' (fst P P) *
    r.homEquiv' (snd P P))) = r.homEquiv' f * r.homEquiv' g
  rw [r.homEquiv'_comp, Equiv.apply_symm_apply, map_mul, ← r.homEquiv'_comp,
    ← r.homEquiv'_comp, lift_fst, lift_snd]

lemma smooth_open {V H : SchemeOverRing k} {n : ℕ}
    (i : V ⟶ H) (hi : IsOpenImmersion i.left)
    (hs : SmoothOfRelativeDimension n H.hom) :
    SmoothOfRelativeDimension n V.hom := by
  rw [← Over.w i]
  simpa only [zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0+n) (i.left ≫ H.hom))

lemma smooth_iso {V H : SchemeOverRing k} {n : ℕ}
    (i : V ≅ H) (hs : SmoothOfRelativeDimension n H.hom) :
    SmoothOfRelativeDimension n V.hom :=
  smooth_open i.hom (inferInstanceAs (IsOpenImmersion ((Over.forget _).mapIso i).hom)) hs

lemma chart_iso (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    {P V : SchemeOverRing k} (R : Representation e P) (L : LineBundle X.left)
    (c : ∀ T : SchemeOverRing k, (T ⟶ V) ≃ {a : PicRigid e T // Good a})
    (hc : ∀ {U T : SchemeOverRing k} (f : U ⟶ T) (g : T ⟶ V),
      (c U (f ≫ g)).val = pull f (c T g).val)
    (W : P.left.Opens)
    (hw : ∀ {U : SchemeOverRing k} (f : U ⟶ P),
      Good (translate (R.classify U f) L) ↔ Set.range f.left ⊆ (W : Set P.left)) :
    Nonempty ((Over.mk (W.ι ≫ P.hom)) ≅ V) := by
  let Y : SchemeOverRing k := Over.mk (W.ι ≫ P.hom)
  let i : Y ⟶ P := Over.homMk W.ι rfl
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion W.ι)
  let b (T : SchemeOverRing k) := (R.classify T).trans
    (Equiv.ofBijective _ (PicAtlasGlue.translate_bijective groups e T L))
  let a (T : SchemeOverRing k) (f : T ⟶ Y) : {x : PicRigid e T // Good x} :=
    ⟨b T (f ≫ i), (hw _).mpr (by
      rintro _ ⟨x,rfl⟩
      exact (W.range_ι.subset ⟨f.left x,rfl⟩))⟩
  have bij (T : SchemeOverRing k) : Function.Bijective (a T) := by
    constructor
    · intro f g he
      have he' : f ≫ i = g ≫ i := (b T).injective (congrArg Subtype.val he)
      exact Over.OverMorphism.ext ((cancel_mono i.left).mp
        (congrArg (fun z : T ⟶ P => z.left) he'))
    · rintro ⟨x,hx⟩
      obtain ⟨f,rfl⟩ := (b T).surjective x
      have h : Set.range f.left ⊆ Set.range i.left := by
        rw [show Set.range i.left = _ from W.range_ι]
        exact (hw _).mp hx
      let g := IsOpenImmersion.lift i.left f.left h
      have hg : g ≫ i.left = f.left := IsOpenImmersion.lift_fac _ _ _
      have w : g ≫ Y.hom = T.hom := by
        rw [← Over.w i, ← Category.assoc, hg, Over.w]
      refine ⟨Over.homMk g w, Subtype.ext ?_⟩
      exact congrArg (b T) (show Over.homMk g w ≫ i = f from Over.OverMorphism.ext hg)
  let t (T) := (Equiv.ofBijective _ (bij T)).trans (c T).symm
  have nat {U T : SchemeOverRing k} (f : U ⟶ T) (g : T ⟶ Y) :
      t U (f ≫ g) = f ≫ t T g := by
    apply (c U).injective
    apply Subtype.ext
    simp only [t, Equiv.trans_apply, Equiv.apply_symm_apply, hc]
    change translate (R.classify U ((f ≫ g) ≫ i)) L =
      pull f (translate (R.classify T (g ≫ i)) L)
    rw [Category.assoc, R.natural, pull_translate]
  refine ⟨⟨t Y (𝟙 Y), (t V).symm (𝟙 V), ?_, ?_⟩⟩
  · apply (t Y).injective
    rw [nat, Equiv.apply_symm_apply, Category.comp_id]
  · rw [← nat, Category.comp_id, Equiv.apply_symm_apply]

lemma smooth_of_cover (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (chart : Specs.GeoVolumeTwo.PicOpen.chart.{u})
    (cartier : Specs.GeoVolumeTwo.LineMaps.cartier.{u})
    (div : Specs.GeoVolumeTwo.MODA04.represents.{u})
    (cov : Specs.GeoVolumeTwo.PicCurve.cover.{u})
    [IsAlgClosed k] (hx : Hyp X) {P : SchemeOverRing k} (R : Representation e P) :
    SmoothOfRelativeDimension (genus X.hom) P.hom := by
  obtain ⟨_,_,H,r,V,i,hi,_,c,_,hc⟩ := chart hx e cartier
  obtain ⟨H',_,hs,_,_,_,⟨r'⟩⟩ := div X hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 (genus X.hom)
  have hv := smooth_open i hi (smooth_iso (r.uniqueUpToIso r') hs)
  obtain ⟨W,hw,hL⟩ := cov hx e P (R.classify P (𝟙 P))
  refine IsZariskiLocalAtSource.of_iSup_eq_top
    (P := @SmoothOfRelativeDimension (genus X.hom)) W hw ?_
  intro L
  have hl {U : SchemeOverRing k} (f : U ⟶ P) := hL L f
  have hh {U : SchemeOverRing k} (f : U ⟶ P) :
      Good (translate (R.classify U f) L) ↔ Set.range f.left ⊆ (W L : Set P.left) := by
    simpa only [← R.natural, Category.comp_id] using hl f
  obtain ⟨j⟩ := chart_iso groups R L c hc (W L) hh
  exact smooth_iso j hv

open SchemeFoundations.SchemeComponentDimensions SchemeFoundations.SmoothDimensionStrata
open private topologicalKrullDim_eq_iSup_openCover from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension

lemma smooth_dimension [IsAlgClosed k] {n : ℕ} {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsSeparated p] [SmoothOfRelativeDimension n p]
    (hy : Nonempty Y) : schemeDimension Y = n := by
  let C := Y.affineCover
  have dim (i : C.I₀) (hi : Nonempty (C.X i)) : topologicalKrullDim (C.X i) = n := by
    let f := C.f i ≫ p
    have : IsAffine (C.X i) := inferInstanceAs (IsAffine (Y.affineCover.X i))
    have hf : SmoothOfRelativeDimension n f := by
      simpa only [zero_add] using
        (inferInstance : SmoothOfRelativeDimension (0+n) (C.f i ≫ p))
    have := SmoothOfRelativeDimension.smooth n f
    obtain ⟨D,hd,_⟩ := dimensionMaxComponent f hi
    rw [(reducedComponentStructure _ D).2.2.2] at hd
    obtain ⟨W,hw,_,_,h⟩ := (integralComponents f).2 D.val D.property
    obtain ⟨x,hx⟩ := D.property.1.nonempty
    rw [← hw] at hd
    refine hd.trans ((h x hx).trans ?_)
    rw [rankOfRelativeDimension f n x]
  unfold schemeDimension
  rw [topologicalKrullDim_eq_iSup_openCover C]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    cases isEmpty_or_nonempty (C.X i) with
    | inl h => rw [dimensionEmpty _ h]; exact bot_le
    | inr h => exact (dim i h).le
  · obtain ⟨i,y,_⟩ := C.exists_eq hy.some
    exact (dim i ⟨y⟩).ge.trans (le_iSup (fun j => topologicalKrullDim (C.X j)) i)

lemma geoPoint (T : SchemeOverRing k) (x : T.left) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K)
      (v : FieldPoint T K), ∀ z, v.left z = x := by
  let K := AlgebraicClosure (T.left.residueField x)
  let j := Spec.map (CommRingCat.ofHom (algebraMap (T.left.residueField x) K))
  let g := j ≫ T.left.fromSpecResidueField x
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (g ≫ T.hom)
  let := φ.hom.toAlgebra
  let v : FieldPoint T K := Over.homMk g hφ.symm
  exact ⟨K,inferInstance,inferInstance,inferInstance,v,
    fun z => T.left.fromSpecResidueField_apply x (j z)⟩

lemma geometric_degree (a : PicRigid e T) (x : T.left) :
    ∃ d : ℤ, ∀ (W : T.left.Opens) (b : ℤ), x ∈ W →
      (∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (f : FieldPoint T K),
        Set.range f.left ⊆ (W : Set T.left) →
        ∀ (A : Pair e (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))),
          classOfPair A = pull f a → lineBundleDegree (k := K) (proj X _) A.line = b) →
      d = b := by
  obtain ⟨K,hK,hc,hk,v,hv⟩ := geoPoint T x
  let B : SchemeOverRing k := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let A : Pair e B := Quotient.out (s := relation e B) (pull v a)
  have hA : classOfPair A = pull v a := Quotient.out_eq (s := relation e B) _
  refine ⟨lineBundleDegree (k := K) (proj X B) A.line, ?_⟩
  intro W b hx h
  refine h K v ?_ A hA
  rintro _ ⟨z,rfl⟩
  rw [hv z]
  exact hx

lemma degree_function (cov : Specs.GeoVolumeTwo.PicCurve.cover.{u})
    [IsAlgClosed k] (hx : Hyp X) {P : SchemeOverRing k} (R : Representation e P)
    (ht : ∀ {T : SchemeOverRing k} (a : PicRigid e T) (L : LineBundle X.left),
      Good (translate a L) → OfDegree a (genus X.hom - lineBundleDegree X.hom L)) :
    ∃ d : P.left → ℤ, IsLocallyConstant d ∧
      ∀ (T : SchemeOverRing k) (f : T ⟶ P) (b : ℤ),
        OfDegree (R.classify T f) b ↔ ∀ x : T.left, d (f.left x) = b := by
  let a := R.classify P (𝟙 P)
  obtain ⟨W,hw,ho⟩ := cov hx e P a
  choose d hd using geometric_degree a
  have hW (x : P.left) : ∃ L, x ∈ W L :=
    TopologicalSpace.Opens.mem_iSup.mp (show x ∈ ⨆ L, W L by rw [hw]; trivial)
  have val (x : P.left) (L) (h : x ∈ W L) :
      d x = genus X.hom - lineBundleDegree X.hom L := by
    apply hd x (W L) _ h
    intro K _ _ _ f hf A hA
    have ht' := ht _ L ((ho L f).mpr hf)
    have id := (PicFunctor.functorial (𝟙 _) (𝟙 _) (pull f a)).1
    exact ht' K (𝟙 _) A (hA.trans id.symm)
  refine ⟨d,?_,?_⟩
  · intro s
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨L,hL⟩ := hW x
    exact ⟨W L,fun y hy => show d y ∈ s by rw [val y L hy, ← val x L hL]; exact hx,
      (W L).isOpen,hL⟩
  · intro T f b
    have he : R.classify T f = pull f a := by
      simpa only [Category.comp_id] using R.natural f (𝟙 P)
    rw [he]
    constructor
    · intro hb x
      obtain ⟨L,hL⟩ := hW (f.left x)
      rw [val _ L hL]
      obtain ⟨r,hr⟩ := geometric_degree (pull f a) x
      have e₁ : r = b := hr ⊤ b (by trivial) (fun K _ _ _ g _ => hb K g)
      have e₂ : r = genus X.hom - lineBundleDegree X.hom L := by
        apply hr (f.left ⁻¹ᵁ W L) _ hL
        intro K _ _ _ g hg A hA
        have sub : Set.range (g ≫ f).left ⊆ (W L : Set P.left) := by
          rintro _ ⟨y,rfl⟩
          exact hg ⟨y,rfl⟩
        have t := ht _ L ((ho L (g ≫ f)).mpr sub)
        rw [(PicFunctor.functorial f g a).2] at t
        exact t K (𝟙 _) A (hA.trans (PicFunctor.functorial (𝟙 _) (𝟙 _) _).1.symm)
      exact e₂.symm.trans e₁
    · intro hb K _ _ _ g A hA
      let x := IsLocalRing.closedPoint K
      obtain ⟨L,hL⟩ := hW (f.left (g.left x))
      have sub : Set.range (g ≫ f).left ⊆ (W L : Set P.left) := by
        rintro _ ⟨y,rfl⟩
        rw [Subsingleton.elim (α := Spec (.of K)) y x]
        exact hL
      have t := ht _ L ((ho L (g ≫ f)).mpr sub)
      rw [(PicFunctor.functorial f g a).2] at t
      rw [← hb (g.left x),val _ L hL]
      exact t K (𝟙 _) A (hA.trans (PicFunctor.functorial (𝟙 _) (𝟙 _) _).1.symm)

lemma strata_of_degrees (cov : Specs.GeoVolumeTwo.PicCurve.cover.{u})
    [IsAlgClosed k] (hx : Hyp X) {P : SchemeOverRing k} (R : Representation e P)
    [IsSeparated P.hom] [SmoothOfRelativeDimension (genus X.hom) P.hom]
    (ht : ∀ {T : SchemeOverRing k} (a : PicRigid e T) (L : LineBundle X.left),
      Good (translate a L) → OfDegree a (genus X.hom - lineBundleDegree X.hom L))
    (hne : ∀ d : ℤ, ∃ a : PicRigid e (Over.mk (𝟙 _)), OfDegree a d) :
    Strata R := by
  obtain ⟨d,hd,h⟩ := degree_function cov hx R ht
  intro b
  let W : P.left.Opens := ⟨{x | d x = b},hd.isOpen_fiber b⟩
  let D : SchemeOverRing k := Over.mk (W.ι ≫ P.hom)
  let i : D ⟶ P := Over.homMk W.ι rfl
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion W.ι)
  have hc : IsClosedImmersion i.left := IsClosedImmersion.of_isPreimmersion _ (by
    rw [show Set.range i.left = _ from W.range_ι]
    exact hd.isClosed_fiber b)
  have hs := smooth_open i hi (n := genus X.hom) inferInstance
  have hsep : IsSeparated D.hom := by rw [← Over.w i]; infer_instance
  obtain ⟨a,ha⟩ := hne b
  obtain ⟨f,rfl⟩ := (R.classify _).surjective a
  let x := IsLocalRing.closedPoint k
  have hn : Nonempty D.left := ⟨⟨f.left x,(h _ f b).mp ha x⟩⟩
  refine ⟨D,i,hi,hc,hs,smooth_dimension D.hom hn,?_⟩
  intro T g
  rw [h]
  constructor
  · intro hg
    have sub : Set.range g.left ⊆ Set.range i.left := by
      rw [show Set.range i.left = _ from W.range_ι]
      rintro _ ⟨y,rfl⟩
      exact hg y
    let l := IsOpenImmersion.lift i.left g.left sub
    have hl : l ≫ i.left = g.left := IsOpenImmersion.lift_fac _ _ _
    have w : l ≫ D.hom = T.hom := by rw [← Over.w i, ← Category.assoc, hl, Over.w]
    exact ⟨Over.homMk l w, Over.OverMorphism.ext hl⟩
  · rintro ⟨l,rfl⟩ y
    exact (show (l.left y : W).val ∈ W from (l.left y : W).property)

open private euler_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch
open SchemeFoundations.LineBundles (tensorLineBundle pullbackPic)
open PicFunctor (forgetFrame forget_lineClass forget_product)

abbrev pointBase (k K : Type u) [Field k] [Field K] [Algebra k K] : SchemeOverRing k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))

lemma degree_congr {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) (M N : LineBundle Y)
    (h : picClass M = picClass N) : lineBundleDegree p M = lineBundleDegree p N := by
  obtain ⟨i⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso Y)
    (a := M) (b := N) h
  exact congrArg (fun z : ℤ => z - _) (euler_congr p i)

lemma forget_field (triv : ∀ {K : Type u} [Field K] (b : Pic (Spec (.of K))), b = 1)
    {K : Type u} [Field K] [Algebra k K] (e : Over.mk (𝟙 _) ⟶ X)
    (M : LineBundle (space X (pointBase k K))) :
    forgetFrame (lineClass e (pointBase k K) M) = picClass M := by
  rw [forget_lineClass, triv (K := K) (pullbackPicClass (mark e (pointBase k K)) _), inv_one,
    show pullbackPicClass (proj X (pointBase k K)) 1 = 1 from map_one (pullbackPic _),_root_.mul_one]

lemma translated_degree
    (triv : ∀ {K : Type u} [Field K] (b : Pic (Spec (.of K))), b = 1)
    (add : Specs.GeoVolumeTwo.CurveDegree.additive.{u})
    (ext : Specs.GeoVolumeTwo.CurveDegree.fieldExtension.{u})
    (locus : Specs.GeoVolumeTwo.PicOpen.locus.{u})
    [IsAlgClosed k] (hx : Hyp X) [IsProper X.hom]
    (hc : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K],
      IsIntegralCurve (k := K) (proj X (pointBase k K)))
    (a : PicRigid e T) (L : LineBundle X.left) (h : Good (translate a L)) :
    OfDegree a (genus X.hom - lineBundleDegree X.hom L) := by
  intro K _ _ _ f A hA
  let B := pointBase k K
  let M := pullbackLineBundle (pullback.fst X.hom B.hom) L
  let N := tensorLineBundle A.line M
  let b := pull f (translate a L)
  let D : Pair e B := Quotient.out (s := relation e B) b
  have hD : classOfPair D = pull f (translate a L) := Quotient.out_eq (s := relation e B) b
  have hd := (locus hx e T _).2 h K f D hD
  have eq : picClass D.line = picClass N := by
    change forgetFrame (classOfPair D) = picClass A.line * picClass M
    rw [hD, pull_translate, ← hA]
    unfold translate
    rw [forget_product, forget_field triv (K := K)]
    rfl
  let p := proj X B
  have hp : IsProper p := inferInstanceAs (IsProper (pullback.snd X.hom B.hom))
  have ht : lineBundleDegree (k := K) p N = lineBundleDegree (k := K) p A.line +
      lineBundleDegree (k := K) p M := add p (hc K) A.line M N.property
  have hm : lineBundleDegree (k := K) p M = lineBundleDegree X.hom L :=
    ext (K := K) X.hom L M.property
  exact eq_sub_iff_add_eq.mpr (by
    rw [← hm, ← ht, ← degree_congr (k := K) p D.line N eq]
    exact hd)

lemma degree_exists
    (triv : ∀ {K : Type u} [Field K] (b : Pic (Spec (.of K))), b = 1)
    (ext : Specs.GeoVolumeTwo.CurveDegree.fieldExtension.{u})
    [IsProper X.hom] (e : Over.mk (𝟙 _) ⟶ X) (d : ℤ)
    (hd : ∃ L : LineBundle X.left, lineBundleDegree X.hom L = d) :
    ∃ a : PicRigid e (Over.mk (𝟙 _)), OfDegree a d := by
  obtain ⟨L,rfl⟩ := hd
  let T : SchemeOverRing k := Over.mk (𝟙 _)
  let N := pullbackLineBundle (pullback.fst X.hom T.hom) L
  refine ⟨lineClass e T N,?_⟩
  intro K _ _ _ f A hA
  let B := pointBase k K
  let M := pullbackLineBundle (pullback.fst X.hom B.hom) L
  rw [PicFunctor.pull_lineClass] at hA
  have he : picClass A.line = picClass M := by
    change forgetFrame (classOfPair A) = _
    rw [hA,forget_field triv (K := K)]
    change pullbackPicClass (testMap X f)
      (pullbackPicClass (pullback.fst X.hom T.hom) (picClass L)) = _
    rw [← pullbackPicClass_comp, show testMap X f ≫ pullback.fst X.hom T.hom =
      pullback.fst X.hom B.hom from pullback.lift_fst _ _ _]
    rfl
  exact (degree_congr (k := K) (proj X B) A.line M he).trans (ext (K := K) X.hom L M.property)

open SchemeFoundations.ProjectiveMorphismCalculus

theorem fieldTwist : Specs.GeoVolumeTwo.PicCurve.fieldTwist.{u} := by
  intro k _ _ X hx e K _ _ M
  obtain ⟨I,L,hL⟩ := (PicFieldTwists.twists hx e).1
  obtain ⟨i,hi⟩ := hL K M
  exact ⟨L i,hi⟩

theorem cover : Specs.GeoVolumeTwo.PicCurve.cover.{u} :=
  cover_of_field RigidPic.groups PicOpen.locus fieldTwist

theorem represents : Specs.GeoVolumeTwo.PicCurve.represents.{u} := by
  intro k _ _ X hx e
  obtain ⟨⟨I,L,hL⟩,hd⟩ := PicFieldTwists.twists hx e
  obtain ⟨P,⟨R⟩⟩ := PicAtlasGlue.glue hx e L hL
  obtain ⟨G,hm⟩ := tensorGroup RigidPic.groups R
  have hsep := separated P
  have hs := smooth_of_cover RigidPic.groups PicOpen.chart LineMaps.cartier
    MODA04.represents cover hx R
  refine ⟨P,G,R,hm,closedUnit P,hsep,hs,?_⟩
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hr := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  have hg := hx.2.2.2
  refine strata_of_degrees cover hx R ?_
    (fun d => degree_exists RigidPic.field_pic CurveDegree.fieldExtension e d (hd d))
  intro T a M h
  refine translated_degree RigidPic.field_pic CurveDegree.additive CurveDegree.fieldExtension
    PicOpen.locus hx ?_ a M h
  intro K _ _ _
  let p := pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  have hi := GeometricallyIntegral.isIntegral_of_subsingleton p
  have dim := PicOpen.curveDim p
  exact ⟨hi,inferInstanceAs (LocallyOfFiniteType p),inferInstanceAs (QuasiCompact p),
    dim⟩

end GeoVolumeTwo.PicCurve
