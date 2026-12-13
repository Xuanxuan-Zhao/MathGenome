import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperConstants
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveRR
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.PicOpen
open Specs.GeoVolumeTwo.LineMaps
universe u
noncomputable section
namespace GeoVolumeTwo.PicOpen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X : SchemeOverRing k}
  {e : Over.mk (𝟙 _) ⟶ X} {T U : SchemeOverRing k}

lemma good_pull {a : PicRigid e T} (ha : Good a) (f : U ⟶ T) :
    Good (pull f a) := by
  intro K _ _ _ g A hA
  exact ha K (g ≫ f) A (hA.trans (PicFunctor.functorial f g a).2.symm)

lemma evaluation_unique {A : Pair e T} {D E : Div X T}
    (hd : Evaluation A D) (he : Evaluation A E) : D = E := by
  obtain ⟨h, i, d⟩ := hd
  obtain ⟨h', j, e'⟩ := he
  apply Subtype.ext
  ext V a
  exact (d V a).trans (e' V a).symm

variable (e) (h : cartier.{u})

def Natural : Prop :=
  ∀ {U T : SchemeOverRing k} (f : U ⟶ T) (D : Div X T),
    abel e h (Divisor.pull X f D) = pull f (abel e h D)

def Unique : Prop :=
  ∀ (T : SchemeOverRing k) (a : PicRigid e T), Good a →
    ∃! D : Div X T, abel e h D = a

/-- Restrict the representing scheme of divisors to the good locus of its
universal Abel class. Uniqueness makes the equivalences natural. -/
lemma representsOpen (hn : Natural e h) (hu : Unique e h)
    (H : SchemeOverRing k) (r : (Divisor.presheaf X (some (genus X.hom))).RepresentableBy H)
    (ho : OpenAt (abel e h (r.homEquiv (𝟙 H)))) :
      ∃ (V : SchemeOverRing k) (i : V ⟶ H), IsOpenImmersion i.left ∧
      (∀ (T : SchemeOverRing k) (g : T ⟶ H),
        Good (abel e h (r.homEquiv g)) ↔ ∃ f : T ⟶ V, f ≫ i = g) ∧
      ∃ c : ∀ T : SchemeOverRing k, (T ⟶ V) ≃ {a : PicRigid e T // Good a},
        (∀ T f, (c T f).val = abel e h (r.homEquiv (f ≫ i))) ∧
        ∀ {U T : SchemeOverRing k} (f : U ⟶ T) (g : T ⟶ V),
          (c U (f ≫ g)).val = pull f (c T g).val := by
  obtain ⟨W,hW⟩ := ho
  let V : SchemeOverRing k := Over.mk (W.ι ≫ H.hom)
  let i : V ⟶ H := Over.homMk W.ι rfl
  have range_i : Set.range i.left = (W : Set H.left) := W.range_ι
  have oi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion W.ι)
  have fac (T : SchemeOverRing k) (g : T ⟶ H) :
      Good (abel e h (r.homEquiv g)) ↔ ∃ f : T ⟶ V, f ≫ i = g := by
    have eq : Divisor.pull X g (r.homEquiv (𝟙 H)) = r.homEquiv g := by
      have q := (r.homEquiv_comp g (𝟙 H)).symm
      rw [Category.comp_id] at q
      exact q
    rw [← eq, hn g, hW, ← range_i]
    constructor
    · intro hg
      let a := IsOpenImmersion.lift i.left g.left hg
      have ha : a ≫ i.left = g.left := IsOpenImmersion.lift_fac _ _ _
      have w : a ≫ V.hom = T.hom := by
        rw [← Over.w i, ← Category.assoc, ha, Over.w]
      exact ⟨Over.homMk a w, Over.OverMorphism.ext ha⟩
    · rintro ⟨f,rfl⟩ _ ⟨x,rfl⟩
      exact ⟨f.left x,rfl⟩
  refine ⟨V,i,oi,fac,?_⟩
  let c (T : SchemeOverRing k) (f : T ⟶ V) : {a : PicRigid e T // Good a} :=
    ⟨_, (fac T (f ≫ i)).mpr ⟨f,rfl⟩⟩
  have bij (T : SchemeOverRing k) : Function.Bijective (c T) := by
    constructor
    · intro f g eq
      have q := (hu T (c T g).val (c T g).property).unique
        (y₁ := r.homEquiv (f ≫ i)) (y₂ := r.homEquiv (g ≫ i)) (congrArg Subtype.val eq) rfl
      have eq' := r.homEquiv.injective q
      apply Over.OverMorphism.ext
      apply (cancel_mono i.left).mp
      exact congrArg (fun z : T ⟶ H => z.left) eq'
    · rintro ⟨a,ha⟩
      obtain ⟨D,hD,_⟩ := hu T a ha
      obtain ⟨g,rfl⟩ := r.homEquiv.surjective D
      obtain ⟨f,rfl⟩ := (fac T g).mp (hD.symm ▸ ha)
      exact ⟨f,Subtype.ext hD⟩
  refine ⟨fun T => Equiv.ofBijective _ (bij T),fun _ _ => rfl,?_⟩
  intro U T f g
  change abel e h (r.homEquiv ((f ≫ g) ≫ i)) = pull f (abel e h (r.homEquiv (g ≫ i)))
  rw [Category.assoc, r.homEquiv_comp]
  exact hn f _

open SchemeFoundations.SmoothDimensionStrata
open private dimensionAtIntegral from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata

lemma curveDim {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (.of K)) [IsProper p] [SmoothOfRelativeDimension 1 p] :
    topologicalKrullDim Y = 1 := by
  have := SmoothOfRelativeDimension.smooth 1 p
  let x : Y := Classical.arbitrary Y
  rw [← dimensionAtIntegral p x, neighbourhoodDimension p x, rankOfRelativeDimension p 1 x]
  simp

open SchemeFoundations.ProjectiveMorphismCalculus
open SchemeFoundations.LineBundles (trivialLineBundle)
lemma degree [IsAlgClosed k] (hx : Hyp X) {a : PicRigid e T} (ha : Good a) :
    Degree a := by
  intro K _ _ _ f A hA
  obtain ⟨h0,h1⟩ := ha K f A hA
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let p := pullback.snd X.hom g
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  have hi := hx.2.2.2
  have hI : IsIntegral (pullback X.hom g) :=
    GeometricallyIntegral.isIntegral_of_subsingleton p
  have hP := classicallyProjective_baseChange (IsPullback.of_hasPullback X.hom g) hx.2.2.1
  have hd := curveDim p
  have sm := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨_,_,_,_,_,hg,_⟩ := CurveRR.fibre (K := K) X.hom (trivialLineBundle X.left)
    hI sm hP hd
  have rr := CurveRR.riemannRoch p hP hd A.line
  change genus X.hom = genus p at hg
  change cohomologyDimension p A.line.val 0 = 1 at h0
  change cohomologyDimension p A.line.val 1 = 0 at h1
  rw [h0,h1,← hg] at rr
  change lineBundleDegree p A.line = _
  omega

open SchemeFoundations.LineBundles (pullbackPic pullbackPicClass_comp pullbackPicClass_id
  tensorLineBundle dualLineBundle pullbackLineBundle tensorMap)

lemma abel_of_evaluation {A : Pair e T} {D : Div X T}
    (hd : Evaluation A D) : abel e h D = classOfPair A := by
  obtain ⟨hl,hi,hw⟩ := hd
  let N : LineBundle T.left := ⟨(Scheme.Modules.pushforward (proj X T)).obj A.line.val,hl⟩
  let M := tensorLineBundle (pullbackLineBundle (proj X T) N) (dualLineBundle A.line)
  let v := (Scheme.Modules.pullbackPushforwardAdjunction (proj X T)).counit.app A.line.val
  let s : RegularSection (space X T) :=
    ⟨M,tensorMap v (𝟙 (dual A.line.val)) ≫ (evaluationIso A.line).hom,hi⟩
  let t := Divisor.presentation X h D
  have ht : Defines t (Divisor.effective X D) :=
    (h _).2.1 (Divisor.effective X D) |>.choose_spec
  obtain ⟨j,_⟩ := ((h _).2.2 t s _ _ ht hw).mp rfl
  have eq : picClass t.M = pullbackPic (proj X T) (picClass N) * (picClass A.line)⁻¹ :=
    Quotient.sound (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
      (a := t.M) (b := M) ⟨j⟩
  have frame : pullbackPic (mark e T) (picClass A.line) = 1 :=
    Quotient.sound (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
      (a := pullbackLineBundle (mark e T) A.line) (b := trivialLineBundle _) ⟨A.frame⟩
  have retract : pullbackPic (mark e T) (pullbackPic (proj X T) (picClass N)) = picClass N := by
    exact (pullbackPicClass_comp (mark e T) (proj X T) (picClass N)).symm.trans
      (by rw [mark_proj, pullbackPicClass_id])
  apply PicFunctor.forget_injective
  unfold abel
  rw [PicFunctor.forget_lineClass]
  change (picClass t.M)⁻¹ *
    pullbackPic (proj X T) (pullbackPic (mark e T) (picClass t.M)⁻¹)⁻¹ = picClass A.line
  rw [eq, map_inv (pullbackPic (mark e T)), inv_inv, map_mul, retract, map_inv, frame, inv_one, mul_one, mul_inv_rev,
    inv_inv, mul_assoc, inv_mul_cancel, mul_one]

section Pull
open SchemeFoundations.LineBundles (pullbackSection pullbackUnitIso sectionEquiv restrictSection_comp)
open SchemeFoundations.LineBundleSpecs (unit restrictSection sectionMap)
open private isIso_sectionMap_iff pullbackSection_map pullbackUnitIso_section from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullback_frame from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

variable {Y Z : Scheme.{u}}

lemma frameAt (M : LineBundle Y) (y : Y) :
    ∃ (U : Y.affineOpens) (s : Γ(M.val,U.1)), y ∈ U.1 ∧ IsIso (sectionMap s) := by
  obtain ⟨W,hw,⟨j⟩⟩ := M.property y
  obtain ⟨V,hv,hy,le⟩ := exists_isAffineOpen_mem_and_subset hw
  let b := sectionEquiv M.val W
  have hi : IsIso (sectionMap (b.symm j.inv)) := by
    change IsIso (b (b.symm j.inv))
    rw [Equiv.apply_symm_apply]
    infer_instance
  refine ⟨⟨V,hv⟩, restrictSection (homOfLE le) (b.symm j.inv), hy,
    (isIso_sectionMap_iff _).mpr ?_⟩
  intro R hr
  simp only [restrictSection_comp]
  exact (isIso_sectionMap_iff _).mp hi R (hr.trans le)

def pulled (f : Z ⟶ Y) (s : RegularSection Y) :
    (Scheme.Modules.pullback f).obj s.M.val ⟶ unit Z :=
  (Scheme.Modules.pullback f).map s.eval ≫ (pullbackUnitIso f).hom

lemma span_image {M : Y.Modules} (v : M ⟶ unit Y) (U : Y.Opens) (s : Γ(M,U))
    (hs : Function.Surjective (fun r : Γ(Y,U) => r • s)) (a : Γ(Y,U)) :
    a ∈ Ideal.span (α := Γ(Y,U)) {(v.app U s : Γ(Y,U))} ↔ ∃ m, v.app U m = a := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r • s, ?_⟩
    rw [v.app_smul]
    exact (mul_comm r _).trans hr.symm
  · rintro ⟨m,rfl⟩
    obtain ⟨r,rfl⟩ := hs m
    exact ⟨r, (v.app_smul r s).trans (mul_comm r _)⟩

/-- A local generator pulls back to a generator of the inverse image ideal.
If the latter is Cartier, this generator is regular, even for nonflat maps. -/
lemma local_image (f : Z ⟶ Y) (s : RegularSection Y) (I : EffectiveCartier Y)
    (hs : Defines s I)
    (hi : IsEffectiveCartier (I.val.comap f) ∨ ∀ W, Function.Injective ((pulled f s).app W))
    (W : Z.Opens) (z : Z) (hz : z ∈ W) :
    ∃ V : Z.affineOpens, z ∈ V.1 ∧ V.1 ≤ W ∧ Function.Injective ((pulled f s).app V.1) ∧
      ∀ a : Γ(Z,V.1), a ∈ (I.val.comap f).ideal V ↔ ∃ m, (pulled f s).app V.1 m = a := by
  obtain ⟨U,m,hu,hm⟩ := frameAt s.M (f z)
  obtain ⟨R,hr,hz',le⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ W ⊓ f ⁻¹ᵁ U.1 from ⟨hz,hu⟩)
  let V : Z.affineOpens := ⟨R,hr⟩
  have hR : R ≤ f ⁻¹ᵁ U.1 := le.trans inf_le_right
  let n := restrictSection (homOfLE hR) (pullbackSection f m)
  have hn := (isIso_sectionMap_iff _).mp (pullback_frame f m hm) R hR
  have e : I.val.ideal U = Ideal.span (α := Γ(Y,U.1)) {(s.eval.app U.1 m : Γ(Y,U.1))} := by
    have b : Function.Surjective (fun r : Γ(Y,U.1) => r • m) := by
      simpa [restrictSection] using ((isIso_sectionMap_iff _).mp hm U.1 le_rfl).2
    ext a
    exact (hs U a).trans (span_image s.eval _ m b a).symm
  have eq : (pulled f s).app R n = f.appLE U.1 R hR (s.eval.app U.1 m) := by
    refine (ConcreteCategory.congr_hom
      ((pulled f s).mapPresheaf.naturality (homOfLE hR).op) (pullbackSection f m)).trans ?_
    change Z.presheaf.map _ ((pulled f s).app _ (pullbackSection f m)) = _
    rw [pulled, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      pullbackSection_map, pullbackUnitIso_section]
    rfl
  have ev : (I.val.comap f).ideal V = Ideal.span (α := Γ(Z,R)) {((pulled f s).app R n : Γ(Z,R))} := by
    refine (SchemeFoundations.BlowupOfIdeal.imageIdealSections I.val f U V hR).trans ?_
    rw [e,
      Ideal.map_span, Set.image_singleton, eq]
  refine ⟨V,hz',le.trans inf_le_left,?_,fun a => by rw [ev]; exact span_image _ _ n hn.2 a⟩
  rcases hi with hi|hi
  case inr => exact hi _
  intro a b hab
  obtain ⟨r,rfl⟩ := hn.2 a
  obtain ⟨t,rfl⟩ := hn.2 b
  have reg := DivFamilies.regular_generator hi V _ ev
  have eq' : r = t := by
    apply sub_eq_zero.mp
    apply mem_nonZeroDivisors_iff_right.mp reg
    rw [sub_mul, sub_eq_zero]
    exact ((pulled f s).app_smul r n).symm.trans (hab.trans ((pulled f s).app_smul t n))
  rw [eq']

include h in
lemma pull_defines (f : Z ⟶ Y) (s : RegularSection Y) (I : EffectiveCartier Y)
    (hs : Defines s I) (hi : IsEffectiveCartier (I.val.comap f)) :
    ∃ inj : ∀ W, Function.Injective ((pulled f s).app W),
      Defines ⟨pullbackLineBundle f s.M,pulled f s,inj⟩ ⟨I.val.comap f,hi⟩ := by
  have inj (W : Z.Opens) : Function.Injective ((pulled f s).app W) := by
    choose V hv le hin _ using fun x : W => local_image f s I hs (.inl hi) W x.1 x.2
    let M := (Scheme.Modules.pullback f).obj s.M.val
    have cover : W ≤ ⨆ x, (V x).1 :=
      fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hv ⟨x,hx⟩⟩
    intro a b hab
    apply TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf Z.ringCatSheaf).obj M)
      (fun x => (V x).1) W (fun x => homOfLE (le x)) cover
    intro x
    apply hin x
    have nat := (pulled f s).mapPresheaf.naturality (homOfLE (le x)).op
    exact (ConcreteCategory.congr_hom nat a).trans
      ((congrArg (Z.presheaf.map (homOfLE (le x)).op) hab).trans
        (ConcreteCategory.congr_hom nat b).symm)
  refine ⟨inj,?_⟩
  let t : RegularSection Z := ⟨pullbackLineBundle f s.M,pulled f s,inj⟩
  obtain ⟨J,hj,_⟩ := (h Z).1 t
  have eq : J = ⟨I.val.comap f,hi⟩ := by
    choose V hv _ _ he using fun x : Z => local_image f s I hs (.inl hi) ⊤ x trivial
    apply Subtype.ext
    apply Scheme.IdealSheafData.ext_of_iSup_eq_top V
    · exact top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hv x⟩)
    · intro x
      ext a
      exact (hj _ a).trans (he x a).symm
  exact eq ▸ hj

include h in
lemma effective_of_injective (f : Z ⟶ Y) (s : RegularSection Y) (I : EffectiveCartier Y)
    (hs : Defines s I) (inj : ∀ W, Function.Injective ((pulled f s).app W)) :
    IsEffectiveCartier (I.val.comap f) := by
  let t : RegularSection Z := ⟨pullbackLineBundle f s.M,pulled f s,inj⟩
  obtain ⟨J,hj,_⟩ := (h Z).1 t
  have eq : J.val = I.val.comap f := by
    choose V hv _ _ he using fun x : Z => local_image f s I hs (.inr inj) ⊤ x trivial
    apply Scheme.IdealSheafData.ext_of_iSup_eq_top V
    · exact top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hv x⟩)
    · intro x
      ext a
      exact (hj _ a).trans (he x a).symm
  exact eq ▸ J.property

end Pull

theorem natural : Natural e h := by
  intro U T f D
  let s := Divisor.presentation X h D
  let t := Divisor.presentation X h (Divisor.pull X f D)
  have hs : Defines s (Divisor.effective X D) :=
    ((h _).2.1 (Divisor.effective X D)).choose_spec
  have ht : Defines t (Divisor.effective X (Divisor.pull X f D)) :=
    ((h _).2.1 (Divisor.effective X (Divisor.pull X f D))).choose_spec
  obtain ⟨inj,hw⟩ := pull_defines h (testMap X f) s _ hs (D.property.1 f)
  obtain ⟨j,_⟩ := ((h _).2.2 _ _ _ _ ht hw).mp rfl
  have eq : picClass t.M = pullbackPic (testMap X f) (picClass s.M) :=
    Quotient.sound (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
      (a := t.M) (b := pullbackLineBundle (testMap X f) s.M) ⟨j⟩
  unfold abel
  rw [PicFunctor.pull_lineClass]
  apply PicFunctor.forget_injective
  rw [PicFunctor.forget_lineClass, PicFunctor.forget_lineClass]
  have twistEq : picClass (Divisor.twist X h SchemeFoundations.LineBundles.dualIsLineBundle
      (Divisor.pull X f D)) = picClass (pullbackLineBundle (testMap X f)
        (Divisor.twist X h SchemeFoundations.LineBundles.dualIsLineBundle D)) := by
    change (picClass t.M)⁻¹ = pullbackPic (testMap X f) (picClass s.M)⁻¹
    rw [eq,map_inv]
  rw [twistEq]

section Locus
variable {e}

abbrev test (k R : Type u) [Field k] [CommRing R] [Algebra k R] : SchemeOverRing k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

def Fibre (a : PicRigid e T) {K : Type u} [Field K] [Algebra k K] (g : FieldPoint T K) :=
  ∀ A : Pair e (test k K), classOfPair A = pull g a →
    cohomologyDimension (k := K) (proj X _) A.line.val 0 = 1 ∧
    cohomologyDimension (k := K) (proj X _) A.line.val 1 = 0

lemma fibre_comp (a : PicRigid e T) (f : U ⟶ T) {K : Type u} [Field K] [Algebra k K]
    (g : FieldPoint U K) : Fibre (pull f a) g ↔ Fibre a (g ≫ f) := by
  unfold Fibre
  rw [(PicFunctor.functorial f g a).2]

def PointLocus (a : PicRigid e T) : Prop :=
  ∃ W : T.left.Opens, ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (g : FieldPoint T K) (x : Spec (.of K)), Fibre a g ↔ g.left x ∈ W

lemma open_of_points (a : PicRigid e T) (ho : PointLocus a) : OpenAt a := by
  obtain ⟨W,hw⟩ := ho
  refine ⟨W,?_⟩
  intro U f
  constructor
  · rintro ha _ ⟨y,rfl⟩
    let K := AlgebraicClosure (U.left.residueField y)
    let j := Spec.map (CommRingCat.ofHom (algebraMap (U.left.residueField y) K))
    let g := j ≫ U.left.fromSpecResidueField y
    obtain ⟨φ,hφ⟩ := Spec.map_surjective (g ≫ U.hom)
    let := φ.hom.toAlgebra
    let v : FieldPoint U K := Over.homMk g hφ.symm
    let x := IsLocalRing.closedPoint K
    have eq : v.left x = y := U.left.fromSpecResidueField_apply y (j x)
    rw [← eq]
    exact (hw K (v ≫ f) x).mp ((fibre_comp a f v).mp (ha K v))
  · intro sub K _ _ _ g
    exact (fibre_comp a f g).mpr ((hw K (g ≫ f) (IsLocalRing.closedPoint K)).mpr
      (sub ⟨_,rfl⟩))

lemma points_of_affine (a : PicRigid e T)
    (ho : ∀ (R : Type u) [CommRing R] [Algebra k R] (f : test k R ⟶ T),
      PointLocus (pull f a)) : PointLocus a := by
  let P (y : T.left) := ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (g : FieldPoint T K) (x : Spec (.of K)), g.left x = y → Fibre a g
  let W := TopologicalSpace.Opens.interior {y | P y}
  refine ⟨W,?_⟩
  intro K _ _ _ g x
  refine ⟨fun hg => ?_,fun hx => (show P (g.left x) from interior_subset hx) K g x rfl⟩
  obtain ⟨i,y,hy⟩ := T.left.affineCover.exists_eq (g.left x)
  let j := (T.left.affineCover.X i).isoSpec
  let q := j.inv ≫ T.left.affineCover.f i
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (q ≫ T.hom)
  let := φ.hom.toAlgebra
  let R := Γ(T.left.affineCover.X i, ⊤)
  let f : test k R ⟶ T := Over.homMk q hφ.symm
  have oi : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion q)
  obtain ⟨V,hv⟩ := ho R f
  have liftPoint {L : Type u} [Field L] [Algebra k L] (b : FieldPoint T L)
      (z : Spec (.of L)) (hz : b.left z ∈ Set.range f.left) :
      ∃ c : FieldPoint (test k R) L, c ≫ f = b := by
    have sub : Set.range b.left ⊆ Set.range f.left := by
      rintro _ ⟨w,rfl⟩
      rw [show w = z from Subsingleton.elim (α := ↥(Spec (.of L))) w z]; exact hz
    let r := IsOpenImmersion.lift f.left b.left sub
    have eq : r ≫ f.left = b.left := IsOpenImmersion.lift_fac _ _ _
    exact ⟨Over.homMk r (by rw [← Over.w f,← Category.assoc,eq,Over.w]),
      Over.OverMorphism.ext eq⟩
  have hx : g.left x ∈ Set.range f.left := by
    refine ⟨j.hom y,?_⟩
    change q (j.hom y) = _
    simp [q, ← Scheme.Hom.comp_apply]; exact hy
  obtain ⟨c,hc⟩ := liftPoint g x hx
  have mem : c.left x ∈ V := (hv K c x).mp ((fibre_comp a f c).mpr (hc.symm ▸ hg))
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((f.left ''ᵁ V).isOpen.mem_nhds (show g.left x ∈ f.left ''ᵁ V from
      ⟨c.left x,mem,by rw [← hc]; rfl⟩)) ?_)
  rintro _ ⟨z,hz,rfl⟩ L _ _ _ b w hb
  obtain ⟨d,hd⟩ := liftPoint b w ⟨z,hb.symm⟩
  have eq : d.left w = z := f.left.isOpenEmbedding.injective
    (show (d ≫ f).left w = f.left z by rw [hd]; exact hb)
  rw [← hd,← fibre_comp,hv L d w,eq]
  exact hz

open Specs.GeoVolumeTwo.CurveCoh
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.CoherentBaseChange
variable {R : Type u} [CommRing R] [Algebra k R] {K : Type u} [Field K] [Algebra k K]

lemma residueFactor (f : Spec (.of K) ⟶ Spec (.of R)) (x : Spec (.of K)) :
    ∃ ψ : (f x).asIdeal.ResidueField →+* K,
      Spec.map (CommRingCat.ofHom (algebraMap R (f x).asIdeal.ResidueField) ≫
        CommRingCat.ofHom ψ) = f := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  let I := (Spec.map φ x).asIdeal
  have eq : I = RingHom.ker φ.hom := by
    change Ideal.comap φ.hom x.asIdeal = _
    rw [Ideal.eq_bot_of_prime x.asIdeal, RingHom.ker_eq_comap_bot]
  have hu : I.primeCompl ≤ (IsUnit.submonoid K).comap φ.hom := by
    intro r hr
    exact isUnit_iff_ne_zero.mpr (show φ.hom r ≠ 0 from fun he =>
      (show r ∉ I from hr) (eq.symm ▸ (show r ∈ RingHom.ker φ.hom from he)))
  refine ⟨Ideal.ResidueField.lift I φ.hom eq.le hu, congrArg Spec.map ?_⟩
  ext r
  exact Ideal.ResidueField.lift_algebraMap I φ.hom eq.le hu r

lemma fieldDim (A : Pair e (test k R))
    (hd : Dimensions (A := CommRingCat.of R) (proj X (test k R)) A.line.val)
    [IsAlgClosed K] (g : FieldPoint (test k R) K) (x : Spec (.of K)) (q : ℕ) :
    dim (A := CommRingCat.of R) (proj X (test k R)) A.line.val (g.left x) q =
      cohomologyDimension (k := K) (proj X (test k K)) (pullPair g A).line.val q := by
  let s : PrimeSpectrum R := g.left x
  obtain ⟨ψ,hψ⟩ := residueFactor (R := R) g.left x
  let φ := CommRingCat.ofHom (algebraMap R s.asIdeal.ResidueField)
  let p := pullback.snd X.hom (test k R).hom
  let S : BaseExtension (A := CommRingCat.of R) p (φ ≫ CommRingCat.ofHom ψ) :=
    ⟨space X (test k K),testMap X g,proj X (test k K),by
      rw [show Spec.map (φ ≫ CommRingCat.ofHom ψ) = g.left from hψ]
      exact HilbFunctor.changeSquare X g⟩
  exact hd _ K φ ψ (residueExtension p s) S q

open private lineBundle_quasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration

lemma high [IsAlgClosed K] (hx : Hyp X) (M : LineBundle (space X (test k K)))
    (q : ℕ) (hq : 2 ≤ q) :
    cohomologyDimension (k := K) (proj X (test k K)) M.val q = 0 := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let p := pullback.snd X.hom g
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  have hi := hx.2.2.2
  have hI : IsIntegral (pullback X.hom g) :=
    GeometricallyIntegral.isIntegral_of_subsingleton p
  have hP := classicallyProjective_baseChange (IsPullback.of_hasPullback X.hom g) hx.2.2.1
  have hd := curveDim p
  have sm := SmoothOfRelativeDimension.smooth 1 p
  have : Subsingleton ((baseCohomology (A := CommRingCat.of K) (proj X (test k K)) ⊤ q).obj M.val) := ModuleCat.isZero_iff_subsingleton.mp
    ((SchemeFoundations.CurveRiemannRoch.riemannRoch K _ p hP hd).2.1 M.val
      (lineBundle_quasicoherent M.property) q hq)
  exact Module.finrank_zero_of_subsingleton

lemma fibre_iff [IsAlgClosed K] (hx : Hyp X) (A : Pair e (test k R))
    (hd : Dimensions (A := CommRingCat.of R) (proj X (test k R)) A.line.val)
    (g : FieldPoint (test k R) K) (x : Spec (.of K)) :
    Fibre (classOfPair A) g ↔
      good (A := CommRingCat.of R) (proj X (test k R)) A.line.val 1 (g.left x) := by
  have eq := (PicFunctor.onPairs g A A).1
  constructor
  · intro hf
    obtain ⟨h0,h1⟩ := hf (pullPair g A) eq.symm
    refine ⟨(fieldDim A hd g x 0).trans h0,?_⟩
    intro q hq
    rw [fieldDim A hd g x q]
    by_cases h : q = 1
    · subst q; exact h1
    exact high hx _ q (by omega)
  · intro hg B hb
    obtain ⟨i,_⟩ := (show EquivPair B (pullPair g A) from
      Quotient.exact (s := relation e _) (hb.trans eq))
    have dim_eq (q : ℕ) : cohomologyDimension (k := K) (proj X (test k K)) B.line.val q =
        dim (A := CommRingCat.of R) (proj X (test k R)) A.line.val (g.left x) q := by
      rw [fieldDim A hd g x q]
      exact ((baseCohomology (A := CommRingCat.of K) (proj X (test k K)) ⊤ q).mapIso i).toLinearEquiv.finrank_eq
    exact ⟨(dim_eq 0).trans hg.1,(dim_eq 1).trans (hg.2 1 one_ne_zero)⟩

lemma allGood [IsAlgClosed k] (hx : Hyp X) {R : Type u} [CommRing R] [Algebra k R]
    (A : Pair e (test k R)) (ha : Good (classOfPair A))
    (hd : Dimensions (A := CommRingCat.of R) (proj X (test k R)) A.line.val)
    (s : PrimeSpectrum R) :
    good (A := CommRingCat.of R) (proj X (test k R)) A.line.val 1 s := by
  let Y := (test k R).left
  let F := AlgebraicClosure (Y.residueField s)
  let j := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField s) F))
  let g := j ≫ Y.fromSpecResidueField s
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (g ≫ (test k R).hom)
  let := φ.hom.toAlgebra
  let v : FieldPoint (test k R) F := Over.homMk g hφ.symm
  let z := IsLocalRing.closedPoint F
  have eq : v.left z = s := Y.fromSpecResidueField_apply s (j z)
  exact eq ▸ (fibre_iff hx A hd v z).mp (ha F v)

lemma affine_points [IsAlgClosed k] (hx : Hyp X) (a : PicRigid e (test k R)) :
    PointLocus a := by
  refine Quotient.inductionOn (s := relation e _) a fun A => ?_
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  obtain ⟨_,_,_,_,_,_,ho,_,_,hd⟩ := CurveCoh.curve X ⟨⟨hx.1,hs⟩,hx.2.2.1⟩ hx.2.2.2 R A.line
  exact ⟨⟨_,ho 1⟩,fun K _ _ _ g x => fibre_iff hx A hd g x⟩

theorem locus : Specs.GeoVolumeTwo.PicOpen.locus.{u} := by
  intro k _ _ X hx e T a
  exact ⟨open_of_points a (points_of_affine a fun R _ _ f => affine_points hx _),
    degree e hx⟩

end Locus

def ExistsEvaluation (e : Over.mk (𝟙 _) ⟶ X) : Prop :=
  ∀ (T : SchemeOverRing k) (A : Pair e T), Good (classOfPair A) →
    ∃ D : Div X T, Evaluation A D

def RecoversDivisor (e : Over.mk (𝟙 _) ⟶ X) (h : cartier.{u}) : Prop :=
  ∀ (T : SchemeOverRing k) (A : Pair e T), Good (classOfPair A) →
    ∀ D : Div X T, abel e h D = classOfPair A → Evaluation A D

lemma unique_of_evaluation (hex : ExistsEvaluation e) (hr : RecoversDivisor e h) :
    Unique e h := by
  intro T a
  refine Quotient.inductionOn (s := relation e T) a fun A ha => ?_
  obtain ⟨D,hd⟩ := hex T A ha
  exact ⟨D,abel_of_evaluation e h hd,fun E he => evaluation_unique (hr T A ha E he) hd⟩

theorem chart_of_evaluation
    (hex : ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
      ∀ e : Over.mk (𝟙 _) ⟶ X, ExistsEvaluation e)
    (hr : ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
      ∀ (e : Over.mk (𝟙 _) ⟶ X) (h : cartier.{u}), RecoversDivisor e h) :
    Specs.GeoVolumeTwo.PicOpen.chart.{u} := by
  intro k _ _ X hx e h
  have hu := unique_of_evaluation e h (hex hx e) (hr hx e h)
  obtain ⟨H,_,_,_,_,_,⟨r⟩⟩ := MODA04.represents X hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 (genus X.hom)
  exact ⟨natural e h,fun T A ha => ⟨hu T _ ha,fun D =>
    ⟨hr hx e h T A ha D,abel_of_evaluation e h⟩⟩,H,r,
    representsOpen e h (natural e h) hu H r (locus hx e H _).1⟩

open private euler_congr from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch

section Construction
variable {e}
open SchemeFoundations.LineBundles (dualIsLineBundle pullbackPicClass)
variable (triv : ∀ {K : Type u} [Field K] (b : Pic (Spec (CommRingCat.of K))), b = 1)

include triv in
lemma fibreClass {K : Type u} [Field K] [Algebra k K] (f : FieldPoint T K)
    (A : Pair e T) (N : LineBundle T.left) :
    picClass (dualLineBundle (pullbackLineBundle (testMap X f)
      (tensorLineBundle (pullbackLineBundle (proj X T) N) (dualLineBundle A.line)))) =
    picClass (pullPair f A).line := by
  let r := testMap X f
  have hp : r ≫ proj X T = proj X (test k K) ≫ f.left := pullback.lift_snd _ _ _
  have eq : pullbackPic r (pullbackPic (proj X T) (picClass N)) = 1 := by
    change pullbackPicClass r (pullbackPicClass (proj X T) (picClass N)) = _
    rw [← pullbackPicClass_comp,hp,pullbackPicClass_comp,triv (pullbackPicClass f.left (picClass N))]
    exact map_one (pullbackPic _)
  change (pullbackPic r (pullbackPic (proj X T) (picClass N) * (picClass A.line)⁻¹))⁻¹ =
    pullbackPic r (picClass A.line)
  rw [map_mul,eq,one_mul,map_inv,inv_inv]

include h triv in
lemma length_of_section [IsAlgClosed k] (hx : Hyp X)
    (A : Pair e T) (ha : Good (classOfPair A)) (N : LineBundle T.left)
    (s : RegularSection (space X T))
    (hm : s.M = tensorLineBundle (pullbackLineBundle (proj X T) N) (dualLineBundle A.line))
    (I : EffectiveCartier (space X T)) (hs : Defines s I) (hi : Divisor.Relative X I.val) :
    Divisor.HasDegree X I.val (genus X.hom) := by
  intro K _ _ b
  obtain ⟨φ,rfl⟩ := Spec.map_surjective b
  let := φ.hom.toAlgebra
  intro f
  let p := pullback.snd X.hom (Spec.map φ)
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hr := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  have hg := hx.2.2.2
  have hI := GeometricallyIntegral.isIntegral_of_subsingleton p
  have hc : IsIntegralCurve p := ⟨hI,inferInstance,inferInstance,curveDim p⟩
  obtain ⟨inj,hw⟩ := pull_defines h (testMap X f) s I hs (hi f)
  let t : RegularSection (space X (test k K)) :=
    ⟨pullbackLineBundle (testMap X f) s.M,pulled (testMap X f) s,inj⟩
  have ht := (CurveDegree.sectionLength p hc t _ hw (dualIsLineBundle _ _ t.M.property)).2
  have he : picClass (dualLineBundle t.M) = picClass (pullPair f A).line := by
    change picClass (dualLineBundle (pullbackLineBundle (testMap X f) s.M)) = _
    rw [hm]
    exact fibreClass triv f A N
  obtain ⟨i⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := dualLineBundle t.M) (b := (pullPair f A).line) he
  have de : lineBundleDegree p (dualLineBundle t.M) = lineBundleDegree p (pullPair f A).line :=
    congrArg (fun z : ℤ => z - _) (euler_congr p i)
  have da := degree e hx ha K f (pullPair f A) (PicFunctor.onPairs f A A).1.symm
  exact Int.ofNat_injective (ht.symm.trans (de.trans da))

abbrev direct (A : Pair e T) := (Scheme.Modules.pushforward (proj X T)).obj A.line.val

def functional (A : Pair e T) :
    tensor ((Scheme.Modules.pullback (proj X T)).obj (direct A)) (dual A.line.val) ⟶
      SchemeFoundations.LineBundleSpecs.unit (space X T) :=
  tensorMap ((Scheme.Modules.pullbackPushforwardAdjunction (proj X T)).counit.app A.line.val)
    (𝟙 (dual A.line.val)) ≫ (evaluationIso A.line).hom

def RegularEvaluation (A : Pair e T) : Prop :=
  ∃ (hl : SchemeFoundations.LineBundleSpecs.IsLineBundle (direct A))
    (inj : ∀ W, Function.Injective ((functional A).app W)),
    let M := tensorLineBundle (pullbackLineBundle (proj X T) ⟨direct A,hl⟩) (dualLineBundle A.line)
    let s : RegularSection (space X T) := ⟨M,functional A,inj⟩
    ∀ {U : SchemeOverRing k} (f : U ⟶ T) W,
      Function.Injective ((pulled (testMap X f) s).app W)

include triv h in
lemma construct [IsAlgClosed k] (hx : Hyp X) (A : Pair e T) (ha : Good (classOfPair A))
    (hr : RegularEvaluation A) : ∃ D : Div X T, Evaluation A D := by
  obtain ⟨hl,inj,univ⟩ := hr
  let N : LineBundle T.left := ⟨direct A,hl⟩
  let M := tensorLineBundle (pullbackLineBundle (proj X T) N) (dualLineBundle A.line)
  let s : RegularSection (space X T) := ⟨M,functional A,inj⟩
  obtain ⟨I,hs,_⟩ := (h _).1 s
  have hi : Divisor.Relative X I.val :=
    fun f => effective_of_injective h (testMap X f) s I hs (univ f)
  have hd := length_of_section h triv hx A ha N s rfl I hs hi
  refine ⟨⟨I.val,hi,?_⟩,hl,inj,hs⟩
  intro d eq
  cases eq
  exact hd
end Construction

section DirectImage
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Scheme.Modules
open SchemeFoundations.LineBundleSpecs (IsLineBundle unit)
open private pushforwardRestrictComparison from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
variable {e}

def LineAt {Y : Scheme.{u}} (M : Y.Modules) (y : Y) :=
  ∃ W : Y.Opens, y ∈ W ∧ Nonempty (M.restrict W.ι ≅ unit W.toScheme)

lemma lineAt_of_open {Y Z : Scheme.{u}} (M : Y.Modules) (j : Z ⟶ Y)
    [IsOpenImmersion j] (z : Z) (N : Z.Modules) (i : M.restrict j ≅ N)
    (hn : LineAt N z) : LineAt M (j z) := by
  obtain ⟨W,hw,⟨a⟩⟩ := hn
  let b := j.isoImage W
  refine ⟨j ''ᵁ W,⟨z,hw,rfl⟩,⟨?_⟩⟩
  exact (restrictFunctorCongr (j.isoImage_inv_ι W)).symm.app M ≪≫
    (restrictFunctorComp b.inv (W.ι ≫ j)).app _ ≪≫
    (restrictFunctor b.inv).mapIso ((restrictFunctorComp W.ι j).app _ ≪≫
      (restrictFunctor W.ι).mapIso i ≪≫ a) ≪≫ restrictUnitIso b.inv

lemma directAt (A : Pair e T) (f : U ⟶ T) [IsOpenImmersion f.left] (z : U.left)
    (hn : LineAt (direct (pullPair f A)) z) : LineAt (direct A) (f.left z) := by
  have sq := HilbFunctor.changeSquare X f
  have oi : IsOpenImmersion (Hilb.change X f) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  exact lineAt_of_open (direct A) f.left z _ ((pushforwardRestrictComparison sq.flip).app A.line.val ≪≫
    (pushforward (proj X U)).mapIso ((restrictFunctorIsoPullback _).app _)) hn

lemma direct_affine [IsAlgClosed k] (hx : Hyp X) {R : Type u} [CommRing R] [Algebra k R]
    (A : Pair e (test k R)) (ha : Good (classOfPair A)) :
    IsLineBundle (direct A) := by
  intro s
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  obtain ⟨_,_,_,_,_,_,_,sec,_,hd⟩ := CurveCoh.curve X ⟨⟨hx.1,hs⟩,hx.2.2.1⟩ hx.2.2.2 R A.line
  have hg := allGood hx A ha hd s
  obtain ⟨c,hc,_,_,_,_,hs'⟩ := sec 1 s hg
  let B := Localization.Away c
  let l := CommRingCat.ofHom (algebraMap R B)
  let U : SchemeOverRing k := Over.mk (Spec.map l ≫ (test k R).hom)
  let f : U ⟶ test k R := Over.homMk (Spec.map l) rfl
  have oi : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion (Spec.map l))
  have mem : s ∈ Set.range f.left := by
    change s ∈ Set.range (PrimeSpectrum.comap (algebraMap R B))
    rw [PrimeSpectrum.localization_away_comap_range B c]
    exact hc
  obtain ⟨y,hy⟩ := mem
  let D : BaseExtension (A := CommRingCat.of R) (proj X (test k R)) l :=
    ⟨space X U,testMap X f,proj X U,HilbFunctor.changeSquare X f⟩
  obtain ⟨W,hw,⟨i⟩⟩ := (hs' D).1 y
  change LineAt (direct A) s
  rw [← hy]
  exact directAt A f y ⟨W,hw,⟨i ≪≫
    coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => SheafOfModules.unit W.toScheme.ringCatSheaf)⟩⟩

lemma direct_line [IsAlgClosed k] (hx : Hyp X) (A : Pair e T) (ha : Good (classOfPair A)) :
    IsLineBundle (direct A) := by
  intro x
  obtain ⟨i,y,rfl⟩ := T.left.affineCover.exists_eq x
  let j := (T.left.affineCover.X i).isoSpec
  let q := j.inv ≫ T.left.affineCover.f i
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (q ≫ T.hom)
  let := φ.hom.toAlgebra
  let R := Γ(T.left.affineCover.X i, ⊤)
  let f : test k R ⟶ T := Over.homMk q hφ.symm
  have oi : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion q)
  have he : f.left (j.hom y) = T.left.affineCover.f i y := by
    change q (j.hom y) = _
    simp [q, ← Scheme.Hom.comp_apply]
  have hf := good_pull ha f
  rw [(PicFunctor.onPairs f A A).1] at hf
  change LineAt (direct A) _
  rw [← he]
  exact directAt A f _ (direct_affine hx (pullPair f A) hf _)

end DirectImage
section Inverse
/-- A closed inclusion between finite flat families of equal rank is an
isomorphism. On an affine base it suffices to check the quotient map. -/
lemma rankIso {Y Z S : Scheme.{u}} [IsAffine S] {d : ℕ}
    (p : Y ⟶ S) (q : Z ⟶ S) (a : Z ⟶ Y) (eq : a ≫ p = q)
    (hp : Hilb.Degree p d) (hq : Hilb.Degree q d) (hs : Function.Surjective a.appTop) :
    IsIso a := by
  have := hp.1
  have := hq.1
  have : IsAffine Y := isAffine_of_isAffineHom p
  have : IsAffine Z := isAffine_of_isAffineHom q
  let := p.appTop.hom.toAlgebra
  let := q.appTop.hom.toAlgebra
  let r : Γ(Y,⊤) →ₐ[Γ(S,⊤)] Γ(Z,⊤) :=
    { a.appTop.hom with
      commutes' := fun x => by
        change (p.appTop ≫ a.appTop) x = q.appTop x
        rw [← Scheme.Hom.comp_appTop,eq] }
  obtain ⟨fp,flp,rp⟩ := (HilbFunctor.affineLocal p d).mp hp
  obtain ⟨fq,flq,rq⟩ := (HilbFunctor.affineLocal q d).mp hq
  have bij := Module.bijective_of_surjective_of_rankAtStalk_eq
    (φ := r.toLinearMap) hs (fun m hm => (rp ⟨m,inferInstance⟩).trans (rq _).symm)
  have ha : IsIso a.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr bij
  have he : a = Z.isoSpec.hom ≫ Spec.map a.appTop ≫ Y.isoSpec.inv := by
    rw [← Category.assoc,Scheme.isoSpec_hom_naturality,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [he]
  infer_instance

lemma divEqAffine (hx : Hyp X) [IsAffine T.left] (D E : Div X T) (h : D.val ≤ E.val) : D = E := by
  obtain ⟨a,ha⟩ := (HilbClosed.cuts D.val E.val.subschemeι).mpr (by simpa using h)
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have deg (F : Div X T) := (MODA03.fieldDegreeIff X hx.1 hx.2.1 hp T F.val (genus X.hom)).mpr
    ⟨F.property.1,F.property.2 _ rfl⟩
  have := (deg E).1
  have : IsAffine E.val.subscheme := isAffine_of_isAffineHom (E.val.subschemeι ≫ proj X T)
  have hs : Function.Surjective a.appTop := by
    have := (deg D).1
    have : IsAffine D.val.subscheme := isAffine_of_isAffineHom (D.val.subschemeι ≫ proj X T)
    have : IsClosedImmersion (a ≫ D.val.subschemeι) := by rw [ha]; infer_instance
    have := IsClosedImmersion.of_comp_isClosedImmersion a D.val.subschemeι
    exact (IsClosedImmersion.isAffine_surjective_of_isAffine a).2
  have := rankIso _ _ a (by rw [← Category.assoc,ha]) (deg D) (deg E) hs
  apply Subtype.ext
  simpa using (Scheme.Hom.ker_comp_of_isIso a D.val.subschemeι).symm.trans
    (congrArg Scheme.Hom.ker ha)

lemma divEq [IsAlgClosed k] (hx : Hyp X) (D E : Div X T) (h : D.val ≤ E.val) : D = E := by
  obtain ⟨H,_,_,_,_,_,⟨r⟩⟩ := MODA04.represents X hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 (genus X.hom)
  obtain ⟨a,rfl⟩ := r.homEquiv.surjective D
  obtain ⟨b,rfl⟩ := r.homEquiv.surjective E
  apply congrArg r.homEquiv
  apply Over.OverMorphism.ext
  apply T.left.affineCover.hom_ext
  intro i
  let U : SchemeOverRing k := Over.mk (T.left.affineCover.f i ≫ T.hom)
  let f : U ⟶ T := Over.homMk (T.left.affineCover.f i) rfl
  have : IsAffine U.left := inferInstanceAs (IsAffine (T.left.affineCover.X i))
  have eq : f ≫ a = f ≫ b := by
    apply r.homEquiv.injective
    rw [r.homEquiv_comp,r.homEquiv_comp]
    exact divEqAffine hx (Divisor.pull X f (r.homEquiv a)) (Divisor.pull X f (r.homEquiv b))
      (Scheme.IdealSheafData.comap_mono (Hilb.change X f) h)
  exact congrArg (fun m : U ⟶ H => m.left) eq

open SchemeFoundations.LineBundles (tensorSection tensorMap tensorMap_section tensorUnitLeft
  tensorLineBundle pullbackLineBundle dualLineBundle pullbackPic)
open SchemeFoundations.LineBundleSpecs (restrictSection sectionMap unit)
open private tensorUnitLeft_section tensor_frame tensorSection_smul isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {Y : Scheme.{u}}

lemma subframe {L : Y.Modules} {U W : Y.Opens} {s : Γ(L,U)}
    (hs : IsIso (sectionMap s)) (le : W ≤ U) :
    IsIso (sectionMap (restrictSection (homOfLE le) s)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro V hv
  simp only [SchemeFoundations.LineBundles.restrictSection_comp]
  exact (isIso_sectionMap_iff _).mp hs V (hv.trans le)

lemma pairFrame (L : LineBundle Y) (x : Y) :
    ∃ W : Y.affineOpens, x ∈ W.1 ∧ ∃ (l : Γ(L.val,W.1)) (d : Γ(dual L.val,W.1)),
      (evaluationIso L).hom.app W.1 (tensorSection _ _ W.1 l d) = (1 : Γ(Y,W.1)) := by
  obtain ⟨U,l,hu,hl⟩ := frameAt L x
  obtain ⟨V,d,hv,hd⟩ := frameAt (dualLineBundle L) x
  obtain ⟨W,hw,hx,le⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U.1 ⊓ V.1 from ⟨hu,hv⟩)
  let a := restrictSection (homOfLE (show W ≤ U.1 from le.trans inf_le_left)) l
  let b : Γ(dual L.val,W) := restrictSection (homOfLE (show W ≤ V.1 from le.trans inf_le_right)) d
  have ha : IsIso (sectionMap a) := subframe hl _
  have hb : IsIso (sectionMap b) := subframe hd (le.trans inf_le_right)
  have sur := ((isIso_sectionMap_iff _).mp (tensor_frame ha hb) W le_rfl).2
  obtain ⟨r,hr⟩ := sur ((evaluationIso L).inv.app W (1 : Γ(Y,W)))
  simp only [SchemeFoundations.LineBundles.restrictSection_self] at hr
  refine ⟨⟨W,hw⟩,hx,r • a,b,?_⟩
  change (evaluationIso L).hom.app W (tensorSection L.val (dual L.val) W (r • a) b) = _
  have he := tensorSection_smul W r 1 a b
  rw [one_smul,mul_one] at he
  rw [he,hr,← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,Iso.inv_hom_id]
  rfl

lemma imageLe (M L N : LineBundle Y) (t : M.val ⟶ unit Y) (v : N.val ⟶ L.val)
    (u : tensor M.val L.val ⟶ N.val)
    (eq : u ≫ v = tensorMap t (𝟙 L.val) ≫ (tensorUnitLeft L.val).hom)
    (I J : Y.IdealSheafData)
    (hi : ∀ (W : Y.affineOpens) (a : Γ(Y,W.1)), a ∈ I.ideal W ↔ ∃ m, t.app W.1 m = a)
    (hj : ∀ (W : Y.affineOpens) (a : Γ(Y,W.1)), a ∈ J.ideal W ↔
      ∃ m, (tensorMap v (𝟙 (dual L.val)) ≫ (evaluationIso L).hom).app W.1 m = a) : I ≤ J := by
  choose W hw l d hd using pairFrame L
  refine Scheme.IdealSheafData.le_of_iSup_eq_top W (top_unique fun x _ =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hw x⟩) ?_
  intro x a ha
  obtain ⟨m,rfl⟩ := (hi _ _).mp ha
  let V := (W x).1
  let r : Γ(Y,V) := t.app V m
  let z := tensorSection M.val L.val V m (l x)
  have he : v.app V (u.app V z) = r • l x := by
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,eq]
    simp only [z, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, tensorMap_section,
      Scheme.Modules.Hom.id_app, tensorUnitLeft_section]
    rfl
  apply (hj _ _).mpr
  refine ⟨tensorSection N.val (dual L.val) V (u.app V z) (d x),?_⟩
  have sm := tensorSection_smul V r 1 (l x) (d x)
  rw [one_smul,mul_one] at sm
  rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,tensorMap_section,he,
    Scheme.Modules.Hom.id_app,ConcreteCategory.id_apply,sm,Scheme.Modules.Hom.app_smul,hd]
  exact mul_one r

/-- For a divisor in the given Abel class, its negative twist tensored
with L comes from the base. Adjunction therefore factors its defining
map (tensored with L) through evaluation. -/
lemma inclusion (h : cartier.{u}) {A : Pair e T} {D E : Div X T}
    (he : Evaluation A E) (hd : abel e h D = classOfPair A) : D.val ≤ E.val := by
  let s := Divisor.presentation X h D
  let p := proj X T
  let B := dualLineBundle (pullbackLineBundle (mark e T) (dualLineBundle s.M))
  have cl : picClass A.line = (picClass s.M)⁻¹ * pullbackPic p (picClass B) :=
    congrArg PicFunctor.forgetFrame hd.symm
  have ce : picClass (tensorLineBundle s.M A.line) = picClass (pullbackLineBundle p B) := by
    change picClass s.M * picClass A.line = pullbackPic p (picClass B)
    rw [cl,← mul_assoc,mul_inv_cancel,one_mul]
  obtain ⟨i⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := tensorLineBundle s.M A.line) (b := pullbackLineBundle p B) ce
  let v := tensorMap s.eval (𝟙 A.line.val) ≫ (tensorUnitLeft A.line.val).hom
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  let b := (adj.homEquiv B.val A.line.val) (i.inv ≫ v)
  let u := i.hom ≫ (Scheme.Modules.pullback p).map b
  have eq : u ≫ adj.counit.app A.line.val = v := by
    have q := (adj.homEquiv B.val A.line.val).symm_apply_apply (i.inv ≫ v)
    rw [Adjunction.homEquiv_counit] at q
    exact (Category.assoc ..).trans ((congrArg (i.hom ≫ ·) q).trans (i.hom_inv_id_assoc _))
  obtain ⟨hl,_,hj⟩ := he
  exact imageLe s.M A.line (pullbackLineBundle p ⟨_,hl⟩) s.eval (adj.counit.app A.line.val)
    u eq _ _ ((h _).2.1 (Divisor.effective X D)).choose_spec hj

lemma recovers [IsAlgClosed k] (hx : Hyp X) (e : Over.mk (𝟙 _) ⟶ X)
    (h : cartier.{u}) (hex : ExistsEvaluation e) : RecoversDivisor e h := by
  intro T A ha D hd
  obtain ⟨E,he⟩ := hex T A ha
  exact (divEq hx D E (inclusion e h he hd)).symm ▸ he
end Inverse
section BaseChange
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open SchemeFoundations.HigherImageBaseChangeMap (unadjointed_naturality transitivity openRestriction)
open Scheme.Modules
section BC
variable {Y Z S U W V : Scheme.{u}} {a : Z ⟶ Y} {b : Z ⟶ U} {f : Y ⟶ S} {g : U ⟶ S}
    {c : W ⟶ Z} {d : W ⟶ V} {j : V ⟶ U}

lemma vanish_iso (h : IsPullback a b f g) {L M : Y.Modules} (i : L ≅ M)
    (hz : unadjointed h.w 0 M = 0) : unadjointed h.w 0 L = 0 := by
  have e := unadjointed_naturality h.w 0 i.hom
  rw [hz,comp_zero] at e
  exact (cancel_mono _).mp (e.symm.trans zero_comp.symm)

lemma vanish_paste (h : IsPullback a b f g) (q : IsPullback c d b j) (M : Y.Modules)
    (hz : unadjointed q.w 0 ((Scheme.Modules.pullback a).obj M) = 0) :
    unadjointed (q.paste_horiz h).w 0 M = 0 := by
  have e := transitivity h q 0 M
  dsimp only at e
  rw [hz,Functor.map_zero,zero_comp,comp_zero] at e
  exact e.symm

lemma vanish_open (h : IsPullback a b f g) [IsOpenImmersion g] (q : IsPullback c d b j)
    (M : Y.Modules) (hz : unadjointed (q.paste_horiz h).w 0 M = 0) :
    unadjointed q.w 0 ((Scheme.Modules.pullback a).obj M) = 0 := by
  have e := transitivity h q 0 M
  dsimp only at e
  rw [hz,← Category.assoc] at e
  have e' := (cancel_mono _).mp (e.trans zero_comp.symm)
  let adj := pullbackPushforwardAdjunction g
  have iso := openRestriction h 0 M
  let t := unadjointed q.w 0 ((Scheme.Modules.pullback a).obj M)
  have z : comparisonValueOnSquare h 0 M ≫ t = 0 := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, comparisonValueOnSquare, Equiv.apply_symm_apply]
    rw [Adjunction.homEquiv_unit,Functor.map_zero,comp_zero]
    exact e'
  exact (cancel_epi (comparisonValueOnSquare h 0 M)).mp (z.trans comp_zero.symm)

/-- The direct image of the counit is split epic by the triangle identity.
Naturality would force the comparison to vanish if the counit pulled back to zero. -/
lemma vanish_counit (h : IsPullback a b f g) (M : Y.Modules)
    (hz : (Scheme.Modules.pullback a).map ((pullbackPushforwardAdjunction f).counit.app M) = 0) :
    unadjointed h.w 0 M = 0 := by
  let adj := pullbackPushforwardAdjunction f
  let v := adj.counit.app M
  have hv : Epi ((pushforward f).map v) := by
    have he : adj.unit.app ((pushforward f).obj M) ≫ (pushforward f).map v = 𝟙 _ :=
      adj.right_triangle_components M
    exact epi_of_epi_fac he
  have ep : Epi ((higherDirectImageValue f 0).map v) := by
    have he := (pushforward f).rightDerivedZeroIsoSelf.hom.naturality v
    let i := (pushforward f).rightDerivedZeroIsoSelf
    have heq : (higherDirectImageValue f 0).map v = i.hom.app _ ≫ (pushforward f).map v ≫ i.inv.app _ := by
      rw [← Category.assoc, ← he, Category.assoc, i.hom_inv_id_app, Category.comp_id]; rfl
    rw [heq]
    infer_instance
  have : (higherDirectImageValue b 0).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_iso (pushforward b).rightDerivedZeroIsoSelf.symm
  have eq := unadjointed_naturality h.w 0 v
  change (Scheme.Modules.pullback a).map v = 0 at hz
  rw [hz,Functor.map_zero,Functor.map_zero,comp_zero] at eq
  exact (cancel_epi _).mp (eq.trans comp_zero.symm)

lemma target_zero (h : IsPullback a b f g) (M : Y.Modules)
    (hi : IsIso (comparisonValueOnSquare h 0 M)) (hz : unadjointed h.w 0 M = 0) :
    IsZero ((pushforward b).obj ((Scheme.Modules.pullback a).obj M)) := by
  have he : comparisonValueOnSquare h 0 M = 0 := by
    rw [comparisonValueOnSquare,hz,Adjunction.homEquiv_counit,Functor.map_zero,zero_comp]
  have z : IsZero ((higherDirectImageValue b 0).obj ((Scheme.Modules.pullback a).obj M)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_epi (comparisonValueOnSquare h 0 M)).mp
    rw [Category.comp_id,comp_zero,he]
  exact z.of_iso ((pushforward b).rightDerivedZeroIsoSelf.symm.app _)

end BC
end BaseChange

section Nonzero
open Specs.GeoVolumeTwo.CurveCoh
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open Scheme.Modules
variable {e} {K : Type u} [Field K] [Algebra k K] {R : Type u} [CommRing R] [Algebra k R]

lemma trivialOnPoint {Y : Scheme.{u}} [Subsingleton Y] [Nonempty Y] (L : LineBundle Y) :
    Nonempty (L.val ≅ SchemeFoundations.LineBundleSpecs.unit Y) := by
  obtain ⟨U,s,hy,hs⟩ := frameAt L (Classical.arbitrary Y)
  have eq : U.1 = ⊤ := top_unique (fun y _ => (Subsingleton.elim (Classical.arbitrary Y) y) ▸ hy)
  have ht : ∃ t : Γ(L.val,⊤), IsIso (SchemeFoundations.LineBundleSpecs.sectionMap t) := by
    rw [← eq]
    exact ⟨s,hs⟩
  obtain ⟨t,ht⟩ := ht
  let j := (⊤ : Y.Opens).ι
  let i := Y.topIso.inv
  have h : i ≫ j = 𝟙 Y := Y.topIso.inv_hom_id
  exact ⟨restrictFunctorId.symm.app _ ≪≫ (restrictFunctorCongr h).symm.app _ ≪≫
    (restrictFunctorComp i j).app _ ≪≫ (restrictFunctor i).mapIso
      (asIso (SchemeFoundations.LineBundleSpecs.sectionMap t)).symm ≪≫ restrictUnitIso i⟩

lemma fieldTrivial {F : Type u} [Field F] (b : Pic (Spec (.of F))) : b = 1 := by
  refine Quotient.inductionOn (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) b fun L => ?_
  exact Quotient.sound (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := L) (b := trivialLineBundle _) (trivialOnPoint L)

lemma direct_nonzero [IsAlgClosed k] (hx : Hyp X) (A : Pair e (test k K))
    (ha : Good (classOfPair A)) : ¬IsZero (direct A) := by
  let L : LineBundle (Spec (.of K)) := ⟨direct A,direct_line hx A ha⟩
  obtain ⟨i⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := L) (b := trivialLineBundle _) (fieldTrivial (picClass L))
  intro h0
  let Y := Spec (CommRingCat.of K)
  have hz : IsZero (SchemeFoundations.LineBundleSpecs.unit Y) := h0.of_iso i.symm
  have he := (IsZero.iff_id_eq_zero _).mp hz
  have : Nontrivial Γ(Y,⊤) := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact one_ne_zero (α := Γ(Y,⊤)) (congrArg (fun v : SchemeFoundations.LineBundleSpecs.unit Y ⟶
    SchemeFoundations.LineBundleSpecs.unit Y => v.app ⊤ (1 : Γ(Y,⊤))) he)

/-- Paste the square with the Noetherian stage supplied by CurveCoh.
Vanishing would make an isomorphism to the direct image line zero. -/
lemma affine_nonzero [IsAlgClosed k] (hx : Hyp X) (A : Pair e (test k R))
    (ha : Good (classOfPair A)) (f : FieldPoint (test k R) K) :
    unadjointed (HilbFunctor.changeSquare X f).w 0 A.line.val ≠ 0 := by
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  obtain ⟨_,_,⟨B,_,_,M,⟨i⟩,P,_,_,rfl,univ⟩,_,_,hc,_,_,_,hd⟩ :=
    CurveCoh.curve X ⟨⟨hx.1,hs⟩,hx.2.2.1⟩ hx.2.2.2 R A.line
  let t := CurveCoh.stageExtension X B
  have sq := HilbFunctor.changeSquare X f
  intro hz
  have ht := vanish_iso sq i hz
  have hu := vanish_paste t.cartesian sq M.val ht
  have hi := univ 1 f.left (sq.paste_horiz t.cartesian)
    (fun x => (hc 1 _).mp (allGood hx A ha hd _)) 0
  have z := target_zero _ _ hi hu
  have hf := good_pull ha f
  rw [(PicFunctor.onPairs f A A).1] at hf
  apply direct_nonzero hx (pullPair f A) hf
  apply z.of_iso
  exact (pushforward (proj X (test k K))).mapIso
    ((Scheme.Modules.pullback (testMap X f)).mapIso i.symm ≪≫
      (pullbackComp (testMap X f) t.projection).app M.val)

lemma counit_nonzero [IsAlgClosed k] (hx : Hyp X) (A : Pair e T)
    (ha : Good (classOfPair A)) (g : FieldPoint T K) :
    (Scheme.Modules.pullback (testMap X g)).map
      ((pullbackPushforwardAdjunction (proj X T)).counit.app A.line.val) ≠ 0 := by
  let x := IsLocalRing.closedPoint K
  obtain ⟨i,y,hy⟩ := T.left.affineCover.exists_eq (g.left x)
  let j := (T.left.affineCover.X i).isoSpec
  let q := j.inv ≫ T.left.affineCover.f i
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (q ≫ T.hom)
  let := φ.hom.toAlgebra
  let R := Γ(T.left.affineCover.X i, ⊤)
  let f : test k R ⟶ T := Over.homMk q hφ.symm
  have oi : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion q)
  have sub : Set.range g.left ⊆ Set.range f.left := by
    rintro _ ⟨w,rfl⟩
    rw [show w = x from Subsingleton.elim (α := ↥(Spec (.of K))) w x]
    refine ⟨j.hom y,?_⟩
    change q (j.hom y) = _
    simp [q, ← Scheme.Hom.comp_apply]; exact hy
  let r := IsOpenImmersion.lift f.left g.left sub
  have eq : r ≫ f.left = g.left := IsOpenImmersion.lift_fac _ _ _
  let b : FieldPoint (test k R) K := Over.homMk r
    (by rw [← Over.w f,← Category.assoc,eq,Over.w])
  have hb : b ≫ f = g := Over.OverMorphism.ext eq
  intro hz
  have hf := good_pull ha f
  rw [(PicFunctor.onPairs f A A).1] at hf
  apply affine_nonzero hx (pullPair f A) hf b
  apply vanish_open (HilbFunctor.changeSquare X f) (HilbFunctor.changeSquare X b) A.line.val
  apply vanish_counit ((HilbFunctor.changeSquare X b).paste_horiz (HilbFunctor.changeSquare X f))
  rw [← HilbFunctor.changeComp, hb]
  exact hz

end Nonzero

section Tensor
open SchemeFoundations.LineBundles (tensorSection tensorMap_section pullbackTensorHom
  isIso_pullbackTensorHom)
open SchemeFoundations.LineBundleSpecs (restrictSection sectionMap)
open private pullbackTensorHom_naturality tensor_frame tensorSection_smul isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {Y Z : Scheme.{u}}

lemma cancelRight (L D : LineBundle Y) {M : Y.Modules} (v : M ⟶ L.val)
    (hz : tensorMap v (𝟙 D.val) = 0) : v = 0 := by
  apply Scheme.Modules.hom_ext
  intro W
  ext s
  change v.app W s = 0
  let F : TopCat.Sheaf Ab Y := ⟨L.val.presheaf, L.val.isSheaf⟩
  apply TopCat.Presheaf.section_ext F W
  intro y hy
  obtain ⟨U,l,hu,hl⟩ := frameAt L y
  obtain ⟨V,d,hv,hd⟩ := frameAt D y
  let A := W ⊓ U.1 ⊓ V.1
  have hA : y ∈ A := ⟨⟨hy,hu⟩,hv⟩
  let i : A ⟶ W := homOfLE (inf_le_left.trans inf_le_left)
  let a := restrictSection (homOfLE (show A ≤ U.1 from inf_le_left.trans inf_le_right)) l
  let b := restrictSection (homOfLE (show A ≤ V.1 from inf_le_right)) d
  have ha : IsIso (sectionMap a) := subframe hl _
  have hb : IsIso (sectionMap b) := subframe hd _
  rw [← F.presheaf.germ_res_apply i y hA,← F.presheaf.germ_res_apply i y hA]
  apply congrArg
  change L.val.presheaf.map i.op (v.app W s) = L.val.presheaf.map i.op 0
  rw [map_zero]
  refine (v.mapPresheaf.naturality_apply i.op s).symm.trans ?_
  let m := M.presheaf.map i.op s
  have ht := tensorMap_section v (𝟙 D.val) A m b
  rw [hz,Scheme.Modules.Hom.id_app,ConcreteCategory.id_apply] at ht
  change (0 : Γ(tensor L.val D.val,A)) = tensorSection _ _ _ (v.app A m) b at ht
  have sur := ((isIso_sectionMap_iff _).mp ha A le_rfl).2
  have hin := ((isIso_sectionMap_iff _).mp (tensor_frame ha hb) A le_rfl).1
  simp only [SchemeFoundations.LineBundles.restrictSection_self] at sur hin
  obtain ⟨r,hr⟩ := sur (v.app A m)
  change r • a = v.app A m at hr
  have sm := tensorSection_smul A r 1 a b
  rw [one_smul,mul_one,hr,← ht] at sm
  have er : r = 0 := hin (sm.symm.trans (zero_smul _ _).symm)
  rw [er,zero_smul] at hr
  exact hr.symm

lemma functional_nonzero [IsAlgClosed k] (hx : Hyp X) {e : Over.mk (𝟙 _) ⟶ X}
    (A : Pair e T) (ha : Good (classOfPair A)) {K : Type u} [Field K] [Algebra k K]
    (f : FieldPoint T K) :
    (Scheme.Modules.pullback (testMap X f)).map (functional A) ≠ 0 := by
  intro hz
  let r := testMap X f
  let v := (Scheme.Modules.pullbackPushforwardAdjunction (proj X T)).counit.app A.line.val
  let D := dualLineBundle A.line
  let N := pullbackLineBundle (proj X T) ⟨direct A,direct_line hx A ha⟩
  have z : (Scheme.Modules.pullback r).map (tensorMap v (𝟙 D.val)) = 0 := by
    apply (cancel_mono ((Scheme.Modules.pullback r).map (evaluationIso A.line).hom)).mp
    rw [zero_comp,← Functor.map_comp]
    exact hz
  have he := pullbackTensorHom_naturality r v (𝟙 D.val)
  rw [z,zero_comp,CategoryTheory.Functor.map_id] at he
  have hi : IsIso (pullbackTensorHom r N.val D.val) :=
    isIso_pullbackTensorHom r N.property D.property
  apply counit_nonzero hx A ha f
  apply cancelRight (pullbackLineBundle r A.line) (pullbackLineBundle r D)
  exact (cancel_epi (pullbackTensorHom r N.val D.val)).mp (he.symm.trans comp_zero.symm)

end Tensor

section Reg
open SchemeFoundations.LineBundles (pullbackSection pullbackUnitIso)
open SchemeFoundations.LineBundleSpecs (unit restrictSection sectionMap)
open private isIso_sectionMap_iff pullbackSection_map pullbackUnitIso_section from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullback_frame from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private generator_ne from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperConstants
variable {Y Z : Scheme.{u}}

lemma mapZero {W : Scheme.{u}} (a : Z ⟶ Y) (b : W ⟶ Z) {L M : Y.Modules}
    (v : L ⟶ M) :
    (Scheme.Modules.pullback (b ≫ a)).map v = 0 ↔
      (Scheme.Modules.pullback b).map ((Scheme.Modules.pullback a).map v) = 0 := by
  have he := (Scheme.Modules.pullbackComp b a).hom.naturality v
  rw [← cancel_epi ((Scheme.Modules.pullbackComp b a).hom.app L),← he,comp_zero,
    ← cancel_mono ((Scheme.Modules.pullbackComp b a).hom.app M),zero_comp]
  rfl

lemma germ_regular [IsIntegral Z] (a : Z ⟶ Y) (M : LineBundle Y) (v : M.val ⟶ unit Y)
    (hv : (Scheme.Modules.pullback a).map v ≠ 0)
    {U : Y.Opens} (s : Γ(M.val,U)) (hs : IsIso (sectionMap s)) (z : Z) (hz : a z ∈ U) :
    a.stalkMap z (Y.presheaf.germ U (a z) hz (v.app U s)) ∈
      nonZeroDivisors (Z.presheaf.stalk z) := by
  let w := (Scheme.Modules.pullback a).map v ≫ (pullbackUnitIso a).hom
  have hn : w ≠ 0 := fun h => hv ((cancel_mono (pullbackUnitIso a).hom).mp (h.trans zero_comp.symm))
  have he := generator_ne w hn ⟨z,hz⟩ (pullbackSection a s) (pullback_frame a s hs)
  unfold w at he
  rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
    pullbackSection_map,pullbackUnitIso_section] at he
  rw [Scheme.Hom.germ_stalkMap_apply]
  exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _
    (germ_injective_of_isIntegral Z z (U := a ⁻¹ᵁ U) hz)).mpr he)

def FibreNonzero (M : LineBundle (space X T)) (v : M.val ⟶ unit (space X T)) : Prop :=
  ∀ (K : Type u) [Field K] (b : Spec (.of K) ⟶ Spec (.of k)) (f : Over.mk b ⟶ T),
    (Scheme.Modules.pullback (testMap X f)).map v ≠ 0

lemma nonzeroOnFibre {M : LineBundle (space X T)} {v : M.val ⟶ unit (space X T)}
    (hv : FibreNonzero M v) (t : T.left) :
    (Scheme.Modules.pullback ((proj X T).fiberι t)).map v ≠ 0 := by
  let u := T.left.fromSpecResidueField t
  let f : Over.mk (u ≫ T.hom) ⟶ T := Over.homMk u rfl
  have sq := HilbFunctor.changeSquare X f
  intro hz
  apply hv _ _ f
  have eq : sq.isoPullback.hom ≫ (proj X T).fiberι t = testMap X f := sq.isoPullback_hom_fst
  rw [← eq, mapZero, hz, Functor.map_zero]

/-- Over each point the local equation is regular on the integral fibre.
MOD-A03 lifts regularity to each stalk over an arbitrary test scheme. -/
lemma frame_regular (hx : Hyp X) (M : LineBundle (space X T)) (v : M.val ⟶ unit (space X T))
    (hv : FibreNonzero M v) (V : (space X T).Opens) (m : Γ(M.val,V))
    (hm : IsIso (sectionMap m)) : (v.app V m : Γ(space X T,V)) ∈
      nonZeroDivisors Γ(space X T,V) := by
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  have hi := hx.2.2.2
  let p := proj X T
  apply mem_nonZeroDivisors_iff_left.mpr
  intro b hb
  apply TopCat.Presheaf.section_ext (space X T).sheaf V b 0
  intro x hx'
  obtain ⟨t,z,rfl⟩ : ∃ t, ∃ z, p.fiberι t z = x := ⟨_,_,p.fiberι_asFiber x⟩
  let a := (space X T).presheaf.germ V (p.fiberι t z) hx'
  have hg : GeometricallyIntegral p := inferInstanceAs
    (GeometricallyIntegral (pullback.snd X.hom T.hom))
  have hr := germ_regular (p.fiberι t) M v (nonzeroOnFibre hv t) m hm z hx'
  have he := MODA03.regularQuotient ((p.fiberι t).stalkMap z).hom (a (v.app V m)) hr
  rw [ MODA03.fibreKer] at he
  change a b = a 0
  rw [map_zero]
  apply (MODA03.equation X hs T (p.fiberι t z) (a (v.app V m)) he).1.right_eq_zero_of_smul
  change a (v.app V m) * a b = 0
  rw [← map_mul,hb,map_zero]

lemma section_inj (hx : Hyp X) (M : LineBundle (space X T)) (v : M.val ⟶ unit (space X T))
    (hv : FibreNonzero M v) (V : (space X T).Opens) : Function.Injective (v.app V) := by
  intro a b eq
  let F : TopCat.Sheaf Ab (space X T) := ⟨M.val.presheaf,M.val.isSheaf⟩
  apply TopCat.Presheaf.section_ext F V
  intro x hx'
  obtain ⟨U,m,hu,hm⟩ := frameAt M x
  let W := V ⊓ U.1
  have hw : x ∈ W := ⟨hx',hu⟩
  let i : W ⟶ V := homOfLE inf_le_left
  let n := restrictSection (homOfLE (show W ≤ U.1 from inf_le_right)) m
  have hn : IsIso (sectionMap n) := subframe hm _
  have reg := frame_regular hx M v hv W n hn
  have inj : Function.Injective (v.app W) := by
    have sur := ((isIso_sectionMap_iff _).mp hn W le_rfl).2
    simp only [SchemeFoundations.LineBundles.restrictSection_self] at sur
    intro s t hst
    obtain ⟨r,rfl⟩ := sur s
    obtain ⟨q,rfl⟩ := sur t
    have er : r = q := by
      apply sub_eq_zero.mp
      apply mem_nonZeroDivisors_iff_right.mp reg
      rw [sub_mul,sub_eq_zero]
      exact (v.app_smul r n).symm.trans (hst.trans (v.app_smul q n))
    rw [er]
  rw [← F.presheaf.germ_res_apply i x hw,← F.presheaf.germ_res_apply i x hw]
  apply congrArg
  apply inj
  exact (v.mapPresheaf.naturality_apply i.op a).trans
    ((congrArg ((space X T).presheaf.map i.op) eq).trans (v.mapPresheaf.naturality_apply i.op b).symm)

lemma after_change (s : RegularSection (space X T)) (hv : FibreNonzero s.M s.eval)
    (f : U ⟶ T) : FibreNonzero (pullbackLineBundle (testMap X f) s.M) (pulled (testMap X f) s) := by
  intro K _ b g hz
  apply hv K b (g ≫ f)
  have he : testMap X (g ≫ f) = testMap X g ≫ testMap X f := HilbFunctor.changeComp X f g
  rw [he,mapZero]
  unfold pulled at hz
  rw [Functor.map_comp] at hz
  exact (cancel_mono _).mp (hz.trans zero_comp.symm)

lemma regular_eval [IsAlgClosed k] (hx : Hyp X) {e : Over.mk (𝟙 _) ⟶ X}
    (A : Pair e T) (ha : Good (classOfPair A)) : RegularEvaluation A := by
  let hl := direct_line hx A ha
  let N : LineBundle T.left := ⟨direct A,hl⟩
  let M := tensorLineBundle (pullbackLineBundle (proj X T) N) (dualLineBundle A.line)
  have hn : FibreNonzero M (functional A) := by
    intro K _ b
    obtain ⟨φ,rfl⟩ := Spec.map_surjective b
    let := φ.hom.toAlgebra
    exact fun f => functional_nonzero hx A ha (K := K) f
  let inj := section_inj hx M (functional A) hn
  let s : RegularSection (space X T) := ⟨M,functional A,inj⟩
  exact ⟨hl,inj,fun f => section_inj hx _ _ (after_change s hn f)⟩

end Reg

theorem exists_evaluation [IsAlgClosed k] (hx : Hyp X) (e : Over.mk (𝟙 _) ⟶ X) :
    ExistsEvaluation e := by
  intro T A ha
  exact construct LineMaps.cartier fieldTrivial hx A ha (regular_eval hx A ha)

theorem chart : Specs.GeoVolumeTwo.PicOpen.chart.{u} :=
  chart_of_evaluation (fun hx e => exists_evaluation hx e)
    (fun hx e h => recovers hx e h (exists_evaluation hx e))

end GeoVolumeTwo.PicOpen
