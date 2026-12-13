import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicGeometricComponents
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicInseparable
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProjectiveFieldDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesFlatLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbCharts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicArithmetic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbFunctor
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProjectiveFieldDescent
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesFlatLocal
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring

/-!
## Arithmetic Picard components (MOD09, paper.tex 2915–2959)

We implement descent of the finite orbits by a Hilbert scheme quotient.
For the projective model Y over the separable subfield, the scheme of
lifts of a family to Y is clopen in the product with that subfield's
spectrum, hence finite locally free. For the universal family on Y it
is the equivalence relation of equality of Picard classes. This gives
a classifying map from Y to the Hilbert scheme of Y over k. Cut out the
closed locus of families which are the orbit of every one of their
members. The resulting scheme Q is covered faithfully flatly by Y.
The universal class descends to Q and its incidence loci remain clopen.
The field-valued description identifies Q with one whole Galois orbit.
Finally we take the disjoint union of distinct such Q and transfer the
tensor law to the representing scheme.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Opposite
open GeoVolumeTwo.Rigid GeoVolumeTwo.PicDeformation GeoVolumeTwo.TranslationKernel
universe u
noncomputable section
namespace GeoVolumeTwo.PicArithmetic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {A D X : SchemeOverRing k} [GrpObj A]

/-- Transport tensor product to the representing scheme on the full slice. -/
lemma tensorGroup (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (R : Representation (groupUnit A) X) :
    ∃ _ : GrpObj X, ∀ T (x y : T ⟶ X),
      R.classify T (x * y) = product (R.classify T x) (R.classify T y) := by
  obtain ⟨G,_,mul,_,_,_,_,nat,_⟩ := groups (groupUnit A)
  let := G
  let F : (SchemeOverRing k)ᵒᵖ ⥤ GrpCat.{u+1} := {
    obj := fun T => GrpCat.of (P A T.unop)
    map := fun f => GrpCat.ofHom (⟨⟨pull f.unop,(nat f.unop).1⟩,(nat f.unop).2⟩ :
      P A _ →* P A _)
    map_id := by
      intro T
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro a
      obtain ⟨x,rfl⟩ := (R.classify T.unop).surjective a
      exact (R.natural (𝟙 _) x).symm.trans (by rw [Category.id_comp]; rfl)
    map_comp := by
      intro T U V f g
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro a
      obtain ⟨x,rfl⟩ := (R.classify T.unop).surjective a
      change pull (g.unop ≫ f.unop) _ = pull g.unop (pull f.unop _)
      rw [← R.natural, ← R.natural, ← R.natural, Category.assoc] }
  let rep : (F ⋙ forget _).RepresentableBy X := {
    homEquiv := R.classify _
    homEquiv_comp := R.natural }
  let := GrpObj.ofRepresentableBy X F rep
  refine ⟨inferInstance, fun T x y => ?_⟩
  change R.classify T (lift x y ≫ (R.classify _).symm
    (R.classify _ (fst X X) * R.classify _ (snd X X))) = _
  rw [R.natural, Equiv.apply_symm_apply, (nat _).2, ← R.natural, ← R.natural,
    lift_fst, lift_snd, mul]

lemma monHomOfPoints [GrpObj D] [GrpObj X] (e : D ⟶ X)
    (h : ∀ T (b c : T ⟶ D), (b * c) ≫ e = (b ≫ e) * (c ≫ e)) : IsMonHom e := by
  constructor
  · have h1 := h (𝟙_ (SchemeOverRing k)) 1 1
    rw [_root_.one_mul] at h1
    have H : (1 : 𝟙_ (SchemeOverRing k) ⟶ D) ≫ e = 1 := by
      apply mul_left_cancel (a := (1 : 𝟙_ (SchemeOverRing k) ⟶ D) ≫ e)
      rw [← h1,_root_.mul_one]
    simpa [Hom.one_def] using H
  · simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, ← lift_map] using
      h _ (fst D D) (snd D D)

/-- The incidence scheme for the universal class is canonically D. -/
lemma identityComponent [GrpObj D] [GrpObj X] [GeometricallyIrreducible D.hom]
    (R : Representation (groupUnit A) X)
    (mul : ∀ T (x y : T ⟶ X), R.classify T (x * y) = product (R.classify T x) (R.classify T y))
    (j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T)
    (hn : ∀ (T U : SchemeOverRing k) (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b))
    (hm : ∀ T b c, j T (b * c) = product (j T b) (j T c))
    (loc : ∃ (Z : SchemeOverRing k) (i : Z ⟶ X) (d : Z ⟶ D),
      IsClosedImmersion i.left ∧ IsOpenImmersion i.left ∧
      ∀ (U : SchemeOverRing k) (f : U ⟶ X) (b : U ⟶ D),
        (∃ l : U ⟶ Z, l ≫ i = f ∧ l ≫ d = b) ↔ pull f (R.classify X (𝟙 X)) = j U b) :
    ∃ e : D ⟶ X, IsMonHom e ∧ IsOpenImmersion e.left ∧ IsClosedImmersion e.left ∧
      (∀ T (b : T ⟶ D), R.classify T (b ≫ e) = j T b) ∧
      Set.range e.left = connectedComponent ((groupUnit X).left (IsLocalRing.closedPoint k)) := by
  let e := (R.classify D).symm (j D (𝟙 D))
  have E (T) (b : T ⟶ D) : R.classify T (b ≫ e) = j T b := by
    rw [R.natural,show R.classify D e = _ from (R.classify D).apply_symm_apply _,← hn,
      Category.comp_id]
  have he : IsMonHom e := monHomOfPoints e fun T b c => by
    apply (R.classify T).injective
    rw [E,hm,mul,E,E]
  obtain ⟨Z,i,d,hc,ho,H⟩ := loc
  simp only [← R.natural,Category.comp_id] at H
  obtain ⟨l,hl,hd⟩ := (H D e (𝟙 D)).mpr ((R.classify D).apply_symm_apply _)
  have di : d ≫ e = i := (R.classify Z).injective <| (E Z d).trans
    ((H Z i d).mp ⟨𝟙 Z,Category.id_comp _,Category.id_comp _⟩).symm
  have dl : d ≫ l = 𝟙 Z := by
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    exact congrArg Over.Hom.left (show (d ≫ l) ≫ i = (𝟙 Z) ≫ i by
      rw [Category.assoc,hl,di,Category.id_comp])
  let iso : D ≅ Z := ⟨l,d,hd,dl⟩
  have : IsIso l.left := ((Over.forget _).mapIso iso).isIso_hom
  have op : IsOpenImmersion e.left := by rw [← hl]; exact inferInstanceAs (IsOpenImmersion (l.left ≫ i.left))
  have cl : IsClosedImmersion e.left := by rw [← hl]; exact inferInstanceAs (IsClosedImmersion (l.left ≫ i.left))
  refine ⟨e,he,op,cl,E,?_⟩
  have : IrreducibleSpace D.left := GeometricallyIrreducible.irreducibleSpace_of_subsingleton D.hom
  have h : IsClopen (Set.range e.left) :=
    ⟨e.left.isClosedMap.isClosed_range,e.left.isOpenMap.isOpen_range⟩
  have mem : (groupUnit X).left (IsLocalRing.closedPoint k) ∈ Set.range e.left := by
    refine ⟨(groupUnit D).left (IsLocalRing.closedPoint k),?_⟩
    exact congrArg (fun f : 𝟙_ (SchemeOverRing k) ⟶ X => f.left (IsLocalRing.closedPoint k))
      (IsMonHom.one_hom e)
  exact Set.Subset.antisymm ((isConnected_range e.left.continuous).subset_connectedComponent mem)
    (h.connectedComponent_subset mem)

open MorphismProperty
private abbrev Cover : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact

/-- Descent for the diagonal uses closed-immersion detection, including
surjectivity of the defining algebra maps. -/
lemma properDescent (det : Specs.GeoVolumeTwo.DesFlatLocal.detected.{u,0} @IsClosedImmersion)
    {B S Y : Scheme.{u}} (p : Y ⟶ S) (f : B ⟶ S) (hf : Cover f)
    (h : IsProper (pullback.snd p f)) : IsProper p := by
  have : DescendsAlong @IsClosedImmersion Cover.{u} := by
    apply DescendsAlong.mk'
    intro U V W a b _ ha hb
    obtain ⟨⟨hs,ht⟩,hq⟩ := ha
    have cov : Presieve.ofArrows (fun _ : PUnit.{1} => U) (fun _ => a) ∈
        Scheme.fpqcPrecoverage W := by
      rw [Presieve.ofArrows_pUnit]
      exact a.singleton_mem_fpqcPrecoverage
    apply (det _ cov b (𝟙 W)).mpr
    intro _
    have e : pullback.fst (𝟙 W) a = pullback.snd (𝟙 W) a ≫ a := by
      simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 W) (g := a))
    apply (congrArg (fun t : pullback (𝟙 W) a ⟶ W => IsClosedImmersion (pullback.snd b t)) e).mpr
    have sq := (IsPullback.of_hasPullback (pullback.snd b a) (pullback.snd (𝟙 W) a)).paste_horiz
      (IsPullback.of_hasPullback b a)
    rw [← cancel_left_of_respectsIso (P := @IsClosedImmersion) sq.isoPullback.hom, sq.isoPullback_hom_snd]
    have : IsClosedImmersion (pullback.snd b a) := by
      rw [← cancel_left_of_respectsIso (P := @IsClosedImmersion) (pullbackSymmetry a b).hom]
      simp only [pullbackSymmetry_hom_comp_snd]
      exact hb
    infer_instance
  have : DescendsAlong @IsProper Cover.{u} := by
    rw [isProper_eq, IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
    infer_instance
  exact of_pullback_snd_of_descendsAlong (P := @IsProper) (Q := Cover) hf h

open Specs.GeoVolumeTwo.FiniteNorm (scalars)
open SchemeFoundations.LineBundleSpecs

lemma projectiveDescent (det : Specs.GeoVolumeTwo.DesFlatLocal.detected.{u,0} @IsClosedImmersion)
    (proj : Specs.GeoVolumeTwo.ProjectiveFieldDescent.descent.{u})
    (K : Type u) [Field K] [Algebra k K] [Module.Finite k K]
    (h : IsProper (pullback.snd X.hom (scalars k K))) :
    letI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.hom (scalars k K))
    ∀ L : LineBundle (pullback X.hom (scalars k K)), IsAmple L →
      IsProper X.hom ∧ ClassicallyProjective X.hom := by
  have ff : Flat (scalars k K) ∧ Surjective (scalars k K) :=
    (flat_and_surjective_SpecMap_iff _).mpr
      (show (algebraMap k K).FaithfullyFlat from RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hp := properDescent det X.hom (scalars k K) ⟨⟨ff.2,ff.1⟩,inferInstance⟩ h
  intro L a
  exact ⟨hp,proj k K (.inl inferInstance) X.hom L a⟩

/-- Semilinear automorphisms need only act on the underlying scheme.
Intersect the conjugate affine opens around the orbit.
 -/
lemma invariantAffine {G : Type u} [Group G] [Finite G]
    (finiteSubset : Specs.GeoVolumeTwo.FiniteSupportOpens.finiteSubset.{u})
    [IsProper X.hom] (proj : ClassicallyProjective X.hom)
    (a : G → (X.left ≅ X.left))
    (mul : ∀ g h, (a g).hom ≫ (a h).hom = (a (g * h)).hom) (x : X.left) :
    ∃ V : X.left.affineOpens, x ∈ V.1 ∧ ∀ g, (a g).hom ⁻¹ᵁ V.1 = V.1 := by
  have : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
  obtain ⟨U,hU⟩ := finiteSubset X proj _ (Set.finite_range fun g => (a g).hom x)
  let W := fun g => (a g).hom ⁻¹ᵁ U.1
  have aff : IsAffineOpen (⨅ g, W g) :=
    IsAffineOpen.iInf fun g => U.2.preimage (a g).hom
  have mem (y : X.left) : y ∈ (⨅ g, W g) ↔ ∀ g, (a g).hom y ∈ U.1 := by
    change y ∈ ((⨅ g, W g : X.left.Opens) : Set X.left) ↔ _
    rw [TopologicalSpace.Opens.coe_iInf,Set.mem_iInter]
    rfl
  refine ⟨⟨_,aff⟩,(mem x).mpr fun g => hU ⟨g,rfl⟩,fun g => ?_⟩
  ext y
  change (a g).hom y ∈ (⨅ h, W h) ↔ y ∈ (⨅ h, W h)
  rw [mem,mem]
  have eq (h : G) : (a h).hom ((a g).hom y) = (a (g*h)).hom y :=
    congrArg (fun f : X.left ⟶ X.left => f y) (mul g h)
  simp only [eq]
  exact ((Equiv.mulLeft g).surjective.forall (p := fun h => (a h).hom y ∈ U.1)).symm

section
variable {Y B S : SchemeOverRing k}

lemma productSquare (c : Y ⟶ D) (d : Y ⟶ B)
    (univ : ∀ (T : SchemeOverRing k) (b : T ⟶ D) (t : T ⟶ B),
      ∃! y : T ⟶ Y, y ≫ c = b ∧ y ≫ d = t) :
    IsPullback c.left d.left D.hom B.hom := by
  refine IsPullback.mk' ((Over.w c).trans (Over.w d).symm) ?_ ?_
  · intro W x y h h'
    let T : SchemeOverRing k := Over.mk (x ≫ Y.hom)
    let u : T ⟶ Y := Over.homMk x
    let v : T ⟶ Y := Over.homMk y (by
      change y ≫ Y.hom = x ≫ Y.hom
      rw [← Over.w c,← Category.assoc,← h,Category.assoc])
    exact congrArg Over.Hom.left ((univ T (u ≫ c) (u ≫ d)).unique (y₁ := u) (y₂ := v)
      ⟨rfl,rfl⟩ ⟨Over.OverMorphism.ext h.symm,Over.OverMorphism.ext h'.symm⟩)
  · intro W x y h
    obtain ⟨z,⟨e,f⟩,_⟩ := univ (Over.mk (y ≫ B.hom)) (Over.homMk x h) (Over.homMk y)
    exact ⟨z.left,congrArg Over.Hom.left e,congrArg Over.Hom.left f⟩

/-- After extending the scalars of a descended component to a field of
definition, the translation parameter identifies it with the base change of D. -/
lemma translateSquare (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u})
    (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T)
    (hi : ∀ T, Function.Injective (j T))
    (hn : ∀ (T U : SchemeOverRing k) (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b))
    (s : X ⟶ S) (p : B ⟶ S) (M : P A X) (a : P A B)
    (hu : ∀ (T : SchemeOverRing k) (x y : T ⟶ X), x ≫ s = y ≫ s →
      pull x M = pull y M → x = y)
    (mem : ∀ (T : SchemeOverRing k) (t : T ⟶ B) (N : P A T),
      (∃ x : T ⟶ X, x ≫ s = t ≫ p ∧ pull x M = N) ↔
        ∃ b : T ⟶ D, N = product (pull t a) (j T b)) :
    ∃ c : pullback s.left p.left ⟶ D.left,
      IsPullback c (pullback.snd s.left p.left) D.hom B.hom := by
  obtain ⟨G,_,mul,_,_,_,_,nat,_⟩ := groups (groupUnit A)
  let := G
  let r := pullback.fst s.left p.left
  let d := pullback.snd s.left p.left
  let V : SchemeOverRing k := Over.mk (d ≫ B.hom)
  let v : V ⟶ B := Over.homMk d
  let u : V ⟶ X := Over.homMk r (by
    change r ≫ X.hom = d ≫ B.hom
    rw [← Over.w s,← Over.w p,← Category.assoc,← Category.assoc,pullback.condition])
  have sq : u ≫ s = v ≫ p := Over.OverMorphism.ext pullback.condition
  obtain ⟨c,hc⟩ := (mem V v (pull u M)).mp ⟨u,sq,rfl⟩
  rw [← mul] at hc
  have form {T : SchemeOverRing k} (y : T ⟶ V) :
      pull (y ≫ u) M = pull (y ≫ v) a * j T (y ≫ c) := by
    rw [(law ..).2,hc,(nat y).2,(law v y a).2,hn]
  refine ⟨c.left,productSquare c v ?_⟩
  intro T b t
  obtain ⟨x,e,h⟩ := (mem T t _).mpr ⟨b,rfl⟩
  rw [← mul] at h
  have w : x.left ≫ s.left = t.left ≫ p.left := congrArg Over.Hom.left e
  let l : T ⟶ V := Over.homMk (pullback.lift x.left t.left w) (by
    change _ ≫ pullback.snd _ _ ≫ B.hom = _
    rw [pullback.lift_snd_assoc,CategoryTheory.Over.w])
  have lu : l ≫ u = x := Over.OverMorphism.ext (pullback.lift_fst ..)
  have lv : l ≫ v = t := Over.OverMorphism.ext (pullback.lift_snd ..)
  refine ⟨l,⟨hi T (mul_left_cancel (a := pull t a) ?_),lv⟩,?_⟩
  · rw [← h,← lu,form,lv]
  · rintro y ⟨yc,yv⟩
    have yu : y ≫ u = x := hu T _ _
      (by rw [Category.assoc,sq,← Category.assoc,yv,e]) (by rw [form,yv,yc,h])
    apply Over.OverMorphism.ext
    exact pullback.hom_ext (congrArg Over.Hom.left (yu.trans lu.symm))
      (congrArg Over.Hom.left (yv.trans lv.symm))
end

/-- Projectivity over the intermediate field K. The extension E may have
arbitrary inseparable degree. Its finiteness over k makes the projection
to D finite, so one can pull an ample line back along it. -/
lemma componentProjective
    (charts : Specs.GeoVolumeTwo.LineMaps.projective.{u})
    (converse : Specs.GeoVolumeTwo.Ample.converse.{u})
    (finite : Specs.GeoVolumeTwo.Ample.finite.{u})
    (det : Specs.GeoVolumeTwo.DesFlatLocal.detected.{u,0} @IsClosedImmersion)
    (proj : Specs.GeoVolumeTwo.ProjectiveFieldDescent.descent.{u})
    [IsProper D.hom] (hd : ClassicallyProjective D.hom)
    {K E : Type u} [Field K] [Field E] [Algebra k E] [Algebra K E]
    [Module.Finite k E] [Module.Finite K E]
    (s : X.left ⟶ Spec (CommRingCat.of K))
    (c : pullback s (scalars K E) ⟶ D.left)
    (sq : IsPullback c (pullback.snd s (scalars K E)) D.hom (scalars k E)) :
    IsProper s ∧ ClassicallyProjective s := by
  have hp := MorphismProperty.of_isPullback (P := @IsProper) sq (inferInstanceAs (IsProper D.hom))
  have hf : IsFinite (scalars k E) := (IsFinite.SpecMap_iff _).mpr
    (show (algebraMap k E).Finite from RingHom.finite_algebraMap.mpr inferInstance)
  have : IsFinite c := MorphismProperty.of_isPullback (P := @IsFinite) sq.flip hf
  obtain ⟨n,i,hi,he⟩ := hd
  let := QuasiCompact.compactSpace_of_compactSpace D.hom
  obtain ⟨C⟩ := charts.1 (Spec (CommRingCat.of k)) n
  obtain ⟨q,hq,_⟩ := charts.2.1 _ n C
  have ha := converse D.hom (SchemeFoundations.LineBundles.pullbackLineBundle i q.line)
    ⟨n,C,q,Over.homMk i he,hq,hi,⟨Iso.refl _⟩⟩
  obtain ⟨L,_,hL,_⟩ := finite.1 c _ ha
  exact projectiveDescent (X := Over.mk s) det proj E hp L hL

open PicInseparable (sepMap Descends)

/-- Keep the universal class and its clopen incidence criterion on the
projective model over the maximal separable subextension. -/
lemma projectiveModel
    (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u})
    (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (charts : Specs.GeoVolumeTwo.LineMaps.projective.{u})
    (converse : Specs.GeoVolumeTwo.Ample.converse.{u})
    (finite : Specs.GeoVolumeTwo.Ample.finite.{u})
    (det : Specs.GeoVolumeTwo.DesFlatLocal.detected.{u,0} @IsClosedImmersion)
    (proj : Specs.GeoVolumeTwo.ProjectiveFieldDescent.descent.{u})
    [IsProper D.hom] (hd : ClassicallyProjective D.hom)
    (j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T)
    (hi : ∀ T, Function.Injective (j T))
    (hn : ∀ (T U : SchemeOverRing k) (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b))
    {E : Type u} [Field E] [Algebra k E] [Module.Finite k E]
    (a : P A (test k E)) (model : Descends j (sepMap k E) a) :
    ∃ (Y : SchemeOverRing k) (s : Y ⟶ test k (separableClosure k E)) (M : P A Y),
      IsProper s.left ∧ ClassicallyProjective s.left ∧
      (∀ (T : SchemeOverRing k) (x y : T ⟶ Y), x ≫ s = y ≫ s →
        pull x M = pull y M → x = y) ∧
      (∀ (T : SchemeOverRing k) (t : T ⟶ test k (separableClosure k E)) (N : P A T),
        ∃ (Z : SchemeOverRing k) (r : Z ⟶ T), IsOpenImmersion r.left ∧
          IsClosedImmersion r.left ∧ ∀ (U : SchemeOverRing k) (f : U ⟶ T),
            (∃ l, l ≫ r = f) ↔ ∃ x : U ⟶ Y, x ≫ s = f ≫ t ∧ pull x M = pull f N) ∧
      ∀ (T : SchemeOverRing k) (t : T ⟶ test k E) (N : P A T),
        (∃ x : T ⟶ Y, x ≫ s = t ≫ sepMap k E ∧ pull x M = N) ↔
          ∃ b : T ⟶ D, N = product (pull t a) (j T b) := by
  obtain ⟨Y,s,M,hu,hc,mem⟩ := model
  obtain ⟨c,hs⟩ := translateSquare law groups j hi hn s (sepMap k E) M a hu mem
  have : Module.Finite (separableClosure k E) E :=
    Module.Finite.of_restrictScalars_finite k (separableClosure k E) E
  obtain ⟨hp,hj⟩ := componentProjective (X := Y) (K := separableClosure k E) (E := E)
    charts converse finite det proj hd s.left c hs
  exact ⟨Y,s,M,hp,hj,hu,hc,mem⟩

section
variable {F K : Type u} [Field F] [Field K] [Algebra k F] [Algebra k K]
  [Algebra K F] [IsScalarTower k K F] [IsAlgClosed K]

lemma arrowComp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T] (f : R →ₐ[k] S) (g : S →ₐ[k] T) :
    arrow g ≫ arrow f = arrow (g.comp f) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- Inside F, adjoin the finite set of coefficients to K. The resulting
integral K-scheme has a rational specialization even if the original
finite type k-algebra has no k-point. -/
lemma specialize (K : Type u) [Field K] [Algebra k K] [Algebra K F] [IsScalarTower k K F]
    [IsAlgClosed K] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (g : test k F ⟶ test k B) :
    ∃ (T : SchemeOverRing k) (_ : PreconnectedSpace T.left) (w : T ⟶ test k B)
      (t : T ⟶ test k K) (r : test k K ⟶ T) (f : test k F ⟶ T),
      r ≫ t = 𝟙 _ ∧ f ≫ t = arrow (IsScalarTower.toAlgHom k K F) ∧ f ≫ w = g := by
  obtain ⟨φ,hφ⟩ := Spec.map_surjective g.left
  have eq := CategoryTheory.Over.w g
  rw [← hφ] at eq
  change Spec.map φ ≫ Spec.map _ = Spec.map _ at eq
  rw [← Spec.map_comp] at eq
  let q : B →ₐ[k] F := ⟨φ.hom,fun x =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective eq)) x⟩
  have fg : q.range.FG := by
    rw [← Algebra.map_top]
    exact Subalgebra.FG.map _ Algebra.FiniteType.out
  obtain ⟨s,hs⟩ := fg
  let R := Algebra.adjoin K (↑s : Set F)
  have le : q.range ≤ R.restrictScalars k := by
    rw [← hs]
    exact Algebra.adjoin_le (fun _ h => Algebra.subset_adjoin h)
  let w : B →ₐ[k] R := q.codRestrict (R.restrictScalars k) fun x => le ⟨x,rfl⟩
  have : Algebra.FiniteType K R := R.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset _)
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  let r : R →ₐ[K] K := (IsAlgClosed.lift : (R ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)
  let t := IsScalarTower.toAlgHom k K R
  let f := R.val.restrictScalars k
  refine ⟨test k R,inferInstanceAs (PreconnectedSpace (PrimeSpectrum R)),arrow w,arrow t,
    arrow (r.restrictScalars k),arrow f,?_,?_,?_⟩
  · rw [arrowComp]
    apply Over.OverMorphism.ext
    change Spec.map _ = 𝟙 _
    rw [← Spec.map_id]
    congr 1
    ext x
    exact r.commutes x
  · rw [arrowComp]
    rfl
  · rw [arrowComp]
    exact Over.OverMorphism.ext hφ

/-- The specialization computes the coset of the generic class because
the incidence locus for their difference is clopen on a connected scheme. -/
lemma geometricCover
    (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u})
    (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T) [GrpObj D]
    (hm : ∀ T b c, j T (b * c) = product (j T b) (j T c))
    (loc : ∀ (T : SchemeOverRing k) (N : P A T),
      ∃ (Z : SchemeOverRing k) (i : Z ⟶ T) (d : Z ⟶ D),
        IsClosedImmersion i.left ∧ IsOpenImmersion i.left ∧
        ∀ (U : SchemeOverRing k) (f : U ⟶ T) (b : U ⟶ D),
          (∃ l : U ⟶ Z, l ≫ i = f ∧ l ≫ d = b) ↔ pull f N = j U b)
    (N : P A (test k F))
    (spread : ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B)
        (_ : Algebra.FiniteType k B) (g : test k F ⟶ test k B) (M : P A (test k B)), pull g M = N)
    (K : Type u) [Field K] [Algebra k K] [Algebra K F] [IsScalarTower k K F] [IsAlgClosed K] :
    ∃ (a : P A (test k K)) (b : test k F ⟶ D),
      N = product (pull (arrow (IsScalarTower.toAlgHom k K F)) a) (j _ b) := by
  obtain ⟨B,_,_,_,_,g,M,rfl⟩ := spread
  obtain ⟨T,_,w,t,r,f,rt,ft,fw⟩ := specialize K g
  obtain ⟨G,_,mul,_,_,_,_,nat,_⟩ := groups (groupUnit A)
  let := G
  have one (U) : j U 1 = 1 := by
    apply mul_left_cancel (a := j U 1)
    rw [mul,← hm,_root_.one_mul,_root_.mul_one]
  let a := pull r (pull w M)
  let L := pull w M / pull t a
  have form {V : SchemeOverRing k} (x : V ⟶ T) :
      pull x L = pull (x ≫ w) M / pull (x ≫ t) a := by
    let p : P A T →* P A V := ⟨⟨pull x,(nat x).1⟩,(nat x).2⟩
    rw [(law w x M).2,(law t x a).2]
    exact map_div p _ _
  obtain ⟨Z,i,d,hc,ho,H⟩ := loc T L
  have hr : pull r L = j _ 1 := by
    rw [form,rt,(law (𝟙 _) (𝟙 _) a).1,(law w r M).2,one]
    exact div_self' a
  obtain ⟨l,_,_⟩ := (H _ r 1).mpr hr
  have h : IsClopen (Set.range i.left) :=
    ⟨i.left.isClosedMap.isClosed_range,i.left.isOpenMap.isOpen_range⟩
  have sub : Set.range f.left ⊆ Set.range i.left := by
    rw [h.eq_univ ⟨_,l.left (IsLocalRing.closedPoint K),rfl⟩]
    exact Set.subset_univ _
  let z : test k F ⟶ Z := Over.homMk (IsOpenImmersion.lift i.left f.left sub) (by
    rw [← CategoryTheory.Over.w i,← Category.assoc,IsOpenImmersion.lift_fac,CategoryTheory.Over.w])
  have hz := (H _ f (z ≫ d)).mp ⟨z,Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..),rfl⟩
  rw [form,fw,ft,div_eq_iff_eq_mul,_root_.mul_comm, mul] at hz
  exact ⟨a,z ≫ d,hz⟩

end

/-- Once the orbit representation has been glued, its group structure
and connected identity component are forced by the universal property. -/
lemma finish (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (polar : Specs.GeoVolumeTwo.PolarOpen.result.{u})
    [GrpObj D] (hA : IsAbelianVariety A) (q : A ⟶ D) (hq : Flat q.left)
    (hs : Surjective q.left) (hp : IsProper D.hom) (hg : GeometricallyIrreducible D.hom)
    (hd : schemeDimension D.left = schemeDimension A.left)
    (j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T)
    (hi : ∀ T, Function.Injective (j T)) (h1 : ∀ T, j T 1 = neutral A T)
    (hn : ∀ (T U : SchemeOverRing k) (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b))
    (hm : ∀ T b c, j T (b * c) = product (j T b) (j T c))
    (R : Representation (groupUnit A) X) (cov : OrbitCover j R) :
    ∃ _ : GrpObj X,
      (∀ T (x y : T ⟶ X), R.classify T (x * y) = product (R.classify T x) (R.classify T y)) ∧
      OrbitCover j R ∧
      ∃ e : D ⟶ X, IsMonHom e ∧ IsOpenImmersion e.left ∧ IsClosedImmersion e.left ∧
        (∀ T (b : T ⟶ D), R.classify T (b ≫ e) = j T b) ∧
        Set.range e.left = connectedComponent ((groupUnit X).left (IsLocalRing.closedPoint k)) := by
  obtain ⟨G,mul⟩ := tensorGroup groups R
  exact ⟨G,mul,cov,identityComponent R mul j hn hm
    (polar A D hA q hq hs hp hg hd j hi h1 hn hm X (R.classify X (𝟙 X))).1⟩

end GeoVolumeTwo.PicArithmetic

namespace GeoVolumeTwo.PicArithmetic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace QuotientScheme
open Hilb
variable {B : Scheme.{u}} {Y H T V : Over B} {d : ℕ} {L : Laws Y d}

abbrev first (I : Family Y d T) := I.val.subschemeι ≫ pullback.fst Y.hom T.hom
abbrev second (I : Family Y d T) := I.val.subschemeι ≫ Hilb.proj Y T

def Member (I : Family Y d T) {W : Scheme.{u}} (x : W ⟶ Y.left) (t : W ⟶ T.left) : Prop :=
  ∃ a : W ⟶ I.val.subscheme, a ≫ first I = x ∧ a ≫ second I = t

lemma triangle (I : Family Y d T) : first I ≫ Y.hom = second I ≫ T.hom := by
  simp only [first,second,Hilb.proj,Category.assoc,pullback.condition]

lemma joint (I : Family Y d T) {W : Scheme.{u}} (a b : W ⟶ I.val.subscheme)
    (h : a ≫ first I = b ≫ first I) (e : a ≫ second I = b ≫ second I) : a = b := by
  apply (cancel_mono I.val.subschemeι).mp
  apply pullback.hom_ext <;> rw [Category.assoc,Category.assoc]
  · exact h
  · exact e

lemma family_le (I J : Family Y d T) (h : Member J (first I) (second I)) :
    J.val ≤ I.val := by
  obtain ⟨a,h,e⟩ := h
  have eq : a ≫ J.val.subschemeι = I.val.subschemeι := by
    apply pullback.hom_ext <;> rw [Category.assoc]
    · exact h
    · exact e
  have hh := Scheme.Hom.le_ker_comp a J.val.subschemeι
  rwa [eq,J.val.ker_subschemeι,I.val.ker_subschemeι] at hh

variable (r : (presheaf Y d L).RepresentableBy H)
abbrev chart (f : T ⟶ H) : Family Y d T := r.homEquiv f
abbrev allPoints : Family Y d H := chart r (𝟙 H)

lemma fiberSquare (f : T ⟶ H) :
    ∃ a, IsPullback a (second (chart r f)) (second (allPoints r)) f.left ∧
      a ≫ first (allPoints r) = first (chart r f) := by
  let I := allPoints r
  have eq : (chart r f).val = inverseIdeal Y f I.val :=
    HilbFunctor.classifies Y d L H r T f
  obtain ⟨a,sq⟩ := HilbFunctor.kerSquare I.val.subschemeι (change Y f)
  change IsPullback a (inverseIdeal Y f I.val).subschemeι _ _ at sq
  unfold second first
  rw [eq]
  refine ⟨a,sq.paste_vert (HilbFunctor.changeSquare Y f),?_⟩
  change a ≫ I.val.subschemeι ≫ _ = _
  rw [← Category.assoc,sq.w]
  simp only [Category.assoc,Hilb.change,pullback.lift_fst]

lemma fiberMember (f : T ⟶ H) {W : Scheme.{u}} (x : W ⟶ Y.left) (t : W ⟶ T.left) :
    Member (chart r f) x t ↔ Member (allPoints r) x (t ≫ f.left) := by
  obtain ⟨a,sq,ha⟩ := fiberSquare r f
  constructor
  · rintro ⟨b,rfl,rfl⟩
    exact ⟨b ≫ a,by rw [Category.assoc,ha],by rw [Category.assoc,sq.w,Category.assoc b (second _)]⟩
  · rintro ⟨b,rfl,h⟩
    exact ⟨sq.lift b t h,by rw [← ha,← Category.assoc,sq.lift_fst],sq.lift_snd ..⟩

lemma chartExt (f g : T ⟶ H)
    (h : ∀ (W : Scheme.{u}) (x : W ⟶ Y.left) (t : W ⟶ T.left),
      Member (allPoints r) x (t ≫ f.left) ↔ Member (allPoints r) x (t ≫ g.left)) :
    f = g := by
  apply r.homEquiv.injective
  apply Subtype.ext
  change (chart r f).val = (chart r g).val
  simp only [← fiberMember] at h
  exact le_antisymm (family_le _ _ ((h ..).mpr ⟨𝟙 _,Category.id_comp _,Category.id_comp _⟩))
    (family_le _ _ ((h ..).mp ⟨𝟙 _,Category.id_comp _,Category.id_comp _⟩))

/-- A family is an orbit if it is the orbit of each of its members. -/
def IsOrbit (m : Y ⟶ H) {W : Scheme.{u}} (f : W ⟶ H.left) : Prop :=
  ∀ (U : Scheme.{u}) (x : U ⟶ Y.left) (t : U ⟶ W),
    Member (allPoints r) x (t ≫ f) → x ≫ m.left = t ≫ f

lemma orbitLocus (factor : Specs.GeoVolumeTwo.HilbClosed.factorization.{u})
    [IsSeparated H.hom] (m : Y ⟶ H) :
    ∃ (Q : Over B) (j : Q ⟶ H), IsClosedImmersion j.left ∧
      ∀ (T : Over B) (f : T ⟶ H), (∃ l, l ≫ j = f) ↔ IsOrbit r m f.left := by
  let I := allPoints r
  let p := second I
  let u := first I ≫ m.left
  let a := pullback.lift u p (show u ≫ H.hom = p ≫ H.hom by
    unfold u; rw [Category.assoc,Over.w,triangle])
  obtain ⟨hf,ht,hl,_⟩ := (show Degree p d from I.property)
  obtain ⟨J,hJ⟩ := factor p a (pullback.diagonal H.hom)
  let Q : Over B := Over.mk (J.subschemeι ≫ H.hom)
  let j : Q ⟶ H := Over.homMk J.subschemeι
  refine ⟨Q,j,inferInstanceAs (IsClosedImmersion J.subschemeι),fun T f => ?_⟩
  have eq : (∃ l, l ≫ j = f) ↔ ∃ l, l ≫ J.subschemeι = f.left := by
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨l.left,rfl⟩
    · rintro ⟨l,hl⟩
      exact ⟨Over.homMk l (by change l ≫ J.subschemeι ≫ H.hom = _
                              rw [← Category.assoc,hl,Over.w]),Over.OverMorphism.ext hl⟩
  rw [eq,hJ]
  constructor
  · rintro ⟨b,hb⟩ U x t ⟨z,rfl,hz⟩
    let w := pullback.lift z t (show z ≫ p = t ≫ f.left from hz)
    have he : (w ≫ b) ≫ pullback.diagonal H.hom = z ≫ a := by
      rw [Category.assoc,hb,← Category.assoc,pullback.lift_fst]
    have h₁ := congrArg (fun g => g ≫ pullback.fst H.hom H.hom) he
    have h₂ := congrArg (fun g => g ≫ pullback.snd H.hom H.hom) he
    simp only [Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id,
      a,pullback.lift_fst,pullback.lift_snd] at h₁ h₂
    rw [Category.assoc]
    exact h₁.symm.trans (h₂.trans hz)
  · intro h
    let b := pullback.fst p f.left
    let t := pullback.snd p f.left
    have e : b ≫ p = t ≫ f.left := pullback.condition
    have h' := h _ (b ≫ first I) t ⟨b,rfl,e⟩
    refine ⟨b ≫ p,?_⟩
    apply pullback.hom_ext
    · simp only [Category.assoc,pullback.diagonal_fst,Category.comp_id,a,pullback.lift_fst]
      rw [e,← h',Category.assoc]
    · simp only [Category.assoc,pullback.diagonal_snd,Category.comp_id,a,pullback.lift_snd]; rfl

lemma incidenceSquare {Q : Over B} {j : Q ⟶ H} {q : Y ⟶ Q}
    (hj : IsOrbit r (q ≫ j) j.left) [Mono j.left]
    (hx : Member (allPoints r) (𝟙 Y.left) (q ≫ j).left) :
    Degree q.left d := by
  obtain ⟨b,hb,he⟩ := hx
  let I := allPoints r
  have sq : IsPullback b q.left (second I) j.left := by
    refine IsPullback.mk' he ?_ ?_
    · intro W x y h _
      simpa only [Category.assoc,hb,Category.comp_id] using
        congrArg (fun z => z ≫ first (allPoints r)) h
    · intro W a t e
      have w : (a ≫ first I) ≫ q.left = t := by
        rw [← cancel_mono j.left,Category.assoc]
        exact hj _ _ t ⟨a,rfl,e⟩
      refine ⟨a ≫ first I,joint I _ _ ?_ ?_,w⟩
      · rw [Category.assoc,hb,Category.comp_id]
      · rw [Category.assoc,he,Over.comp_left,← Category.assoc,w,e]
  exact HilbFunctor.pullDegree sq I.property

include r in
/-- The classifying map of a finite locally free equivalence relation
factors through the closed scheme of orbits. Its pullback of the universal
incidence scheme is the original scheme, so the quotient map is faithfully flat. -/
lemma quotient [IsSeparated H.hom]
    (factor : Specs.GeoVolumeTwo.HilbClosed.factorization.{u})
    (I : Family Y d Y) (hd : 0 < d)
    (refl : ∀ (W : Scheme.{u}) (x : W ⟶ Y.left), Member I x x)
    (same : ∀ (W : Scheme.{u}) (x y : W ⟶ Y.left), Member I x y →
      ∀ (Z : Scheme.{u}) (z : Z ⟶ Y.left) (f : Z ⟶ W),
        Member I z (f ≫ x) ↔ Member I z (f ≫ y)) :
    ∃ (Q : Over B) (q : Y ⟶ Q), Degree q.left d ∧ Surjective q.left ∧
      ∀ (W : Scheme.{u}) (x y : W ⟶ Y.left), Member I x y ↔ x ≫ q.left = y ≫ q.left := by
  obtain ⟨m,em⟩ := r.homEquiv.surjective I
  change chart r m = I at em
  have mem (W : Scheme.{u}) (x y : W ⟶ Y.left) :
      Member I x y ↔ Member (allPoints r) x (y ≫ m.left) := by
    rw [← fiberMember,em]
  have eq (W : Scheme.{u}) (x y : W ⟶ Y.left) :
      Member I x y ↔ x ≫ m.left = y ≫ m.left := by
    constructor
    · intro h
      obtain ⟨b,e,g⟩ := h
      have w : x ≫ Y.hom = y ≫ Y.hom := by
        rw [← e,← g,Category.assoc b (first I),Category.assoc b (second I),triangle]
      let U : Over B := Over.mk (y ≫ Y.hom)
      let l : U ⟶ Y := Over.homMk x w
      let t : U ⟶ Y := Over.homMk y
      apply congrArg Over.Hom.left (show l ≫ m = t ≫ m from ?_)
      apply chartExt r
      intro Z z f
      change Member _ z (f ≫ x ≫ m.left) ↔ Member _ z (f ≫ y ≫ m.left)
      rw [← Category.assoc,← Category.assoc,← mem,← mem]
      exact same W x y ⟨b,e,g⟩ Z z f
    · intro h
      rw [mem,← h,← mem]
      exact refl W x
  obtain ⟨Q,j,hj,loc⟩ := orbitLocus r factor m
  have hm : IsOrbit r m m.left := fun W x t h => (eq W x t).mp ((mem W x t).mpr h)
  obtain ⟨q,rfl⟩ := (loc Y m).mpr hm
  have HJ := (loc Q j).mp ⟨𝟙 _,Category.id_comp _⟩
  have hx := (mem _ _ _).mp (refl _ (𝟙 _))
  rw [Category.id_comp] at hx
  have deg := incidenceSquare r (q := q) (j := j) HJ hx
  refine ⟨Q,q,deg,?_,fun W x y => ?_⟩
  · obtain ⟨hf,ht,hl,hr⟩ := deg
    exact q.left.one_le_finrank_iff_surjective.mp fun x => by rw [hr]; exact hd
  · rw [eq,Over.comp_left,← Category.assoc,← Category.assoc,cancel_mono]
end QuotientScheme

variable {k : Type u} [Field k] {A D X : SchemeOverRing k} [GrpObj A]

section
variable {Y S T Z : SchemeOverRing k}
variable (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u})

/-- The scheme of lifts of a family to the model Y over a finite field.
Forgetting the field parameter is finite locally free, possibly of rank zero. -/
structure Lifts (M : P A Y) (N : P A T) (z : Z ⟶ T) (x : Z ⟶ Y) : Prop where
  finite : IsFinite z.left
  flat : Flat z.left
  lfp : LocallyOfFinitePresentation z.left
  agrees : pull x M = pull z N
  lift : ∀ (U : SchemeOverRing k) (b : U ⟶ Y) (f : U ⟶ T), pull b M = pull f N →
    ∃! a : U ⟶ Z, a ≫ x = b ∧ a ≫ z = f

def Atlas (M : P A Y) : Prop :=
  ∀ (T : SchemeOverRing k) (N : P A T), ∃ (Z : SchemeOverRing k) (z : Z ⟶ T) (x : Z ⟶ Y),
    Lifts M N z x

include law in
lemma atlasOfModel [IsFinite S.hom] [Flat S.hom] [LocallyOfFinitePresentation S.hom]
    (s : Y ⟶ S) (M : P A Y)
    (hu : ∀ (T : SchemeOverRing k) (x y : T ⟶ Y), x ≫ s = y ≫ s →
        pull x M = pull y M → x = y)
    (hc : ∀ (T : SchemeOverRing k) (t : T ⟶ S) (N : P A T),
        ∃ (Z : SchemeOverRing k) (r : Z ⟶ T), IsOpenImmersion r.left ∧
          IsClosedImmersion r.left ∧ ∀ (U : SchemeOverRing k) (f : U ⟶ T),
            (∃ l, l ≫ r = f) ↔ ∃ x : U ⟶ Y, x ≫ s = f ≫ t ∧ pull x M = pull f N) :
    Atlas M := by
  intro T N
  let p := fst S T
  let q := snd S T
  obtain ⟨Z,r,ho,hc',H⟩ := hc _ p (pull q N)
  obtain ⟨x,hx,e⟩ := (H Z r).mp ⟨𝟙 _,Category.id_comp _⟩
  rw [← (law ..).2] at e
  have : IsFinite q.left := inferInstanceAs (IsFinite (pullback.snd S.hom T.hom))
  have : Flat q.left := inferInstanceAs (Flat (pullback.snd S.hom T.hom))
  have : LocallyOfFinitePresentation q.left :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd S.hom T.hom))
  refine ⟨Z,r ≫ q,x,⟨?_,?_,?_,e,?_⟩⟩
  · rw [Over.comp_left]; infer_instance
  · rw [Over.comp_left]; infer_instance
  · rw [Over.comp_left]; infer_instance
  intro U b f h
  let w := lift (b ≫ s) f
  have wp : w ≫ p = b ≫ s := lift_fst ..
  have wq : w ≫ q = f := lift_snd ..
  obtain ⟨a,ha⟩ := (H U w).mpr ⟨b,wp.symm,by rw [← (law ..).2,wq,h]⟩
  refine ⟨a,⟨hu U _ _ ?_ ?_,by rw [← Category.assoc,ha,wq]⟩,?_⟩
  · rw [Category.assoc,hx,← Category.assoc,ha,wp]
  · rw [(law ..).2,e,← (law ..).2,← Category.assoc,ha,wq,h]
  · rintro l ⟨lb,lf⟩
    have : Mono r := Over.mono_of_mono_left r
    rw [← cancel_mono r,ha]
    apply CartesianMonoidalCategory.hom_ext
    · change (l ≫ r) ≫ p = w ≫ p
      rw [Category.assoc,← hx,← Category.assoc,lb,wp]
    · change (l ≫ r) ≫ q = w ≫ q
      rw [Category.assoc,lf,wq]

open QuotientScheme

include law in
lemma graphMono {M : P A Y} {N : P A T} {z : Z ⟶ T} {x : Z ⟶ Y}
    (h : Lifts M N z x) : Mono (pullback.lift x.left z.left
      (show x.left ≫ Y.hom = z.left ≫ T.hom by rw [Over.w,Over.w])) := by
  constructor
  intro W a b e
  have ea : a ≫ x.left = b ≫ x.left := by
    simpa only [Category.assoc,pullback.lift_fst] using
      congrArg (fun t => t ≫ pullback.fst Y.hom T.hom) e
  have eb : a ≫ z.left = b ≫ z.left := by
    simpa only [Category.assoc,pullback.lift_snd] using
      congrArg (fun t => t ≫ pullback.snd Y.hom T.hom) e
  let U : SchemeOverRing k := Over.mk (a ≫ Z.hom)
  let u : U ⟶ Z := Over.homMk a
  let v : U ⟶ Z := Over.homMk b (by
    change b ≫ Z.hom = a ≫ Z.hom
    rw [← Over.w x,← Category.assoc,← ea,Category.assoc])
  have ee : pull (u ≫ x) M = pull (u ≫ z) N := by
    rw [(law ..).2,(law ..).2,h.agrees]
  exact congrArg Over.Hom.left ((h.lift U _ _ ee).unique (y₁ := u) (y₂ := v)
    ⟨rfl,rfl⟩ ⟨Over.OverMorphism.ext ea.symm,Over.OverMorphism.ext eb.symm⟩)

include law in
lemma relationFamily [IsSeparated Y.hom] [ConnectedSpace Y.left]
    (M : P A Y) (atlas : Atlas M) :
    ∃ (d : ℕ) (I : Hilb.Family Y d Y), 0 < d ∧
      ∀ (T : SchemeOverRing k) (x y : T ⟶ Y), Member I x.left y.left ↔ pull x M = pull y M := by
  obtain ⟨W,z,x,h⟩ := atlas Y M
  let i := pullback.lift x.left z.left (show x.left ≫ Y.hom = z.left ≫ Y.hom by rw [Over.w,Over.w])
  have hz := h.finite
  have ht := h.flat
  have hl := h.lfp
  have hi : IsFinite (i ≫ Hilb.proj Y Y) := by
    unfold i Hilb.proj
    rw [pullback.lift_snd]
    exact hz
  have : IsClosedImmersion i := (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨IsFinite.of_comp _ (Hilb.proj Y Y),graphMono law h⟩
  obtain ⟨l,⟨_,el⟩,_⟩ := h.lift Y (𝟙 Y) (𝟙 Y) rfl
  let y := Classical.arbitrary Y.left
  let d := z.left.finrank y
  have sur : Surjective z.left := ⟨fun a => ⟨l.left a,by
    rw [← Scheme.Hom.comp_apply,← Over.comp_left,el];rfl⟩⟩
  have hd : 0 < d := z.left.one_le_finrank_iff_surjective.mpr sur y
  have deg : Hilb.Degree z.left d :=
    ⟨hz,ht,hl,fun a => z.left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace a y⟩
  let p := i.imageι ≫ Hilb.proj Y Y
  have fac : i.toImage ≫ p = z.left := by
    rw [show p = i.imageι ≫ Hilb.proj Y Y from rfl,← Category.assoc,Scheme.Hom.toImage_imageι]
    exact pullback.lift_snd ..
  have sq : IsPullback (inv i.toImage) p z.left (𝟙 Y.left) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id,← fac,IsIso.inv_hom_id_assoc]⟩
  let I : Hilb.Family Y d Y := ⟨i.ker,HilbFunctor.pullDegree sq deg⟩
  have a : i.toImage ≫ first I = x.left := by
    change i.toImage ≫ i.imageι ≫ _ = _
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact pullback.lift_fst ..
  have b : i.toImage ≫ second I = z.left := fac
  refine ⟨d,I,hd,fun T u v => ⟨?_,?_⟩⟩
  · rintro ⟨e,eu,ev⟩
    let f := e ≫ inv i.toImage
    have fx : f ≫ x.left = u.left := by
      rw [← a,show f = e ≫ inv i.toImage from rfl,Category.assoc,IsIso.inv_hom_id_assoc,eu]
    have fz : f ≫ z.left = v.left := by
      rw [← b,show f = e ≫ inv i.toImage from rfl,Category.assoc,IsIso.inv_hom_id_assoc,ev]
    let g : T ⟶ W := Over.homMk f (by rw [← Over.w x,← Category.assoc,fx,Over.w])
    rw [← show g ≫ x = u from Over.OverMorphism.ext fx,
        ← show g ≫ z = v from Over.OverMorphism.ext fz,(law ..).2,(law ..).2,h.agrees]
  · intro e
    obtain ⟨g,⟨gu,gv⟩,_⟩ := h.lift T u v e
    exact ⟨g.left ≫ i.toImage,by rw [Category.assoc,a,← Over.comp_left,gu],
      by rw [Category.assoc,b,← Over.comp_left,gv]⟩

include law in
lemma orbitQuotient [IsSeparated Y.hom] [ConnectedSpace Y.left]
    (laws : Specs.GeoVolumeTwo.HilbFunctor.laws.{u})
    (hilb : Specs.GeoVolumeTwo.HilbCharts.represents.{u})
    (factor : Specs.GeoVolumeTwo.HilbClosed.factorization.{u})
    (hy : ClassicallyProjective Y.hom) (M : P A Y) (atlas : Atlas M) :
    ∃ (Q : SchemeOverRing k) (q : Y ⟶ Q), IsFinite q.left ∧ Flat q.left ∧ Surjective q.left ∧
      ∀ (T : SchemeOverRing k) (x y : T ⟶ Y), pull x M = pull y M ↔ x ≫ q = y ≫ q := by
  obtain ⟨d,I,hd,H⟩ := relationFamily law M atlas
  obtain ⟨B,_,sep,_,_,r,_⟩ := hilb Y hy d (laws Y d)
  have refl (W : Scheme.{u}) (x : W ⟶ Y.left) : Member I x x :=
    (H (Over.mk (x ≫ Y.hom)) (Over.homMk x) (Over.homMk x)).mpr rfl
  have same (W : Scheme.{u}) (x y : W ⟶ Y.left) (h : Member I x y)
      (Z : Scheme.{u}) (z : Z ⟶ Y.left) (f : Z ⟶ W) :
      Member I z (f ≫ x) ↔ Member I z (f ≫ y) := by
    have base {V : Scheme.{u}} {u v : V ⟶ Y.left} (e : Member I u v) :
        u ≫ Y.hom = v ≫ Y.hom := by
      obtain ⟨a,rfl,rfl⟩ := e
      rw [Category.assoc a (first I),Category.assoc a (second I),triangle]
    let U : SchemeOverRing k := Over.mk (y ≫ Y.hom)
    let a : U ⟶ Y := Over.homMk x (base h)
    let b : U ⟶ Y := Over.homMk y
    let T : SchemeOverRing k := Over.mk (f ≫ U.hom)
    let g : T ⟶ U := Over.homMk f
    have eq : pull (g ≫ a) M = pull (g ≫ b) M := by
      rw [(law ..).2,(law ..).2,(H U a b).mp h]
    have step (l m : T ⟶ Y) (e : pull l M = pull m M) (hl : Member I z l.left) :
        Member I z m.left := by
      let w : T ⟶ Y := Over.homMk z ((base hl).trans (Over.w l))
      exact (H T w m).mpr (((H T w l).mp hl).trans e)
    exact ⟨step _ _ eq,step _ _ eq.symm⟩
  obtain ⟨Q,q,deg,sur,rel⟩ := quotient r factor I hd refl same
  exact ⟨Q,q,deg.1,deg.2.1,sur,fun T x y =>
    (H T x y).symm.trans ((rel ..).trans ⟨fun e => Over.OverMorphism.ext e,
      fun e => congrArg Over.Hom.left e⟩)⟩

/-- A finite flat cover on which the class has a representative in Y. -/
def Local (M : P A Y) (N : P A T) : Prop :=
  ∃ (W : SchemeOverRing k) (f : W ⟶ T) (b : W ⟶ Y),
    IsFinite f.left ∧ Flat f.left ∧ Surjective f.left ∧ pull b M = pull f N

lemma baseCover {U : SchemeOverRing k} (z : Z ⟶ T) (g : U ⟶ T)
    [IsFinite z.left] [Flat z.left] (sub : Set.range g.left ⊆ Set.range z.left) :
    ∃ (W : SchemeOverRing k) (p : W ⟶ U) (b : W ⟶ Z),
      IsFinite p.left ∧ Flat p.left ∧ Surjective p.left ∧ b ≫ z = p ≫ g := by
  let b := pullback.fst z.left g.left
  let p := pullback.snd z.left g.left
  let W : SchemeOverRing k := Over.mk (p ≫ U.hom)
  have e : b ≫ z.left = p ≫ g.left := pullback.condition
  let l : W ⟶ Z := Over.homMk b (by
    change b ≫ Z.hom = p ≫ U.hom
    rw [← Over.w z,← Category.assoc,e,Category.assoc,Over.w])
  have sur : Surjective p := by
    constructor
    intro u
    obtain ⟨v,hv⟩ := sub ⟨u,rfl⟩
    obtain ⟨w,_,hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := z.left) (g := g.left) v u hv
    exact ⟨w,hw⟩
  exact ⟨W,Over.homMk p rfl,l,inferInstanceAs (IsFinite p),inferInstanceAs (Flat p),sur,
    Over.OverMorphism.ext e⟩

include law in
lemma localRange {M : P A Y} {N : P A T} {z : Z ⟶ T} {x : Z ⟶ Y}
    (h : Lifts M N z x) {U : SchemeOverRing k} (g : U ⟶ T) :
    Local M (pull g N) ↔ Set.range g.left ⊆ Set.range z.left := by
  constructor
  · rintro ⟨W,p,b,_,_,hs,he⟩ _ ⟨u,rfl⟩
    rw [← (law ..).2] at he
    obtain ⟨a,⟨_,ha⟩,_⟩ := h.lift W b (p ≫ g) he
    obtain ⟨w,rfl⟩ := p.left.surjective u
    exact ⟨a.left w,congrArg (fun f : W ⟶ T => f.left w) ha⟩
  · intro sub
    have := h.finite
    have := h.flat
    obtain ⟨W,p,b,hf,ht,hs,e⟩ := baseCover z g sub
    exact ⟨W,p,b ≫ x,hf,ht,hs,by rw [(law ..).2,h.agrees,← (law ..).2,e,(law ..).2]⟩

variable (desc : Specs.GeoVolumeTwo.RigidPic.descent.{u,0}) (hA : IsAbelianVariety A)
include desc hA in
lemma descendAlong {W : SchemeOverRing k} (f : W ⟶ T)
    [IsFinite f.left] [Flat f.left] [Surjective f.left] (a : P A W)
    (co : ∀ (V : SchemeOverRing k) (u v : V ⟶ W), u ≫ f = v ≫ f → pull u a = pull v a) :
    ∃! b : P A T, pull f b = a := by
  have := hA.1
  have := hA.2
  have cov : Presieve.ofArrows (fun _ : Unit => W.left) (fun _ => f.left) ∈
      Scheme.fpqcPrecoverage T.left := by
    rw [Presieve.ofArrows_pUnit]
    exact f.left.singleton_mem_fpqcPrecoverage
  obtain ⟨b,hb,ub⟩ := desc (groupUnit A) (U := fun _ : Unit => W) (fun _ => f)
    cov (fun _ => a) (fun _ _ => co)
  exact ⟨b,hb (),fun y e => ub y fun _ => e⟩

variable {Q : SchemeOverRing k} {q : Y ⟶ Q} {M : P A Y} {L : P A Q}

include law in
lemma quotientInjective [IsFinite q.left] [Flat q.left] [Surjective q.left]
    (rel : ∀ (T : SchemeOverRing k) (x y : T ⟶ Y), pull x M = pull y M ↔ x ≫ q = y ≫ q)
    (e : pull q L = M) (T : SchemeOverRing k) : Function.Injective (fun x : T ⟶ Q => pull x L) := by
  intro x y h
  change pull x L = pull y L at h
  have cover (V : SchemeOverRing k) (z : V ⟶ Q) :=
    baseCover q z (fun {a} _ => q.left.surjective a)
  obtain ⟨U,f,u,_,_,_,eu⟩ := cover T x
  obtain ⟨V,g,v,_,_,_,ev⟩ := cover U (f ≫ y)
  have hh : pull (g ≫ u) M = pull v M := by
    rw [← e,← (law ..).2,← (law ..).2,Category.assoc,eu,ev,(law (f ≫ x) g L).2,
      (law (f ≫ y) g L).2,(law x f L).2,(law y f L).2,h]
  have eq := (rel _ _ _).mp hh
  rw [Category.assoc,eu,ev] at eq
  apply Over.OverMorphism.ext
  apply (cancel_epi f.left).mp
  apply (cancel_epi g.left).mp
  exact congrArg Over.Hom.left eq

include law desc hA in
lemma localClass [IsFinite q.left] [Flat q.left] [Surjective q.left]
    (rel : ∀ (T : SchemeOverRing k) (x y : T ⟶ Y), pull x M = pull y M ↔ x ≫ q = y ≫ q)
    (e : pull q L = M) (N : P A T) :
    Local M N ↔ ∃ x : T ⟶ Q, pull x L = N := by
  constructor
  · rintro ⟨W,f,b,hf,ht,hs,h⟩
    have co {V : Scheme.{u}} (a c : V ⟶ W.left) (eq : a ≫ f.left = c ≫ f.left) :
        a ≫ (b ≫ q).left = c ≫ (b ≫ q).left := by
      let U : SchemeOverRing k := Over.mk (a ≫ W.hom)
      let u : U ⟶ W := Over.homMk a
      let v : U ⟶ W := Over.homMk c (by
        change c ≫ W.hom = a ≫ W.hom
        rw [← Over.w f,← Category.assoc,← eq,Category.assoc])
      have uv : u ≫ f = v ≫ f := Over.OverMorphism.ext eq
      have w := (rel U (u ≫ b) (v ≫ b)).mp (by
        rw [(law ..).2,(law ..).2,h,← (law ..).2,← (law ..).2,uv])
      simp only [Category.assoc] at w
      exact congrArg Over.Hom.left w
    let y := EffectiveEpi.desc f.left (b ≫ q).left co
    have hy : f.left ≫ y = (b ≫ q).left := EffectiveEpi.fac ..
    let x : T ⟶ Q := Over.homMk y ((cancel_epi f.left).mp (by
      rw [← Category.assoc,hy,Over.w,Over.w]))
    have fx : f ≫ x = b ≫ q := Over.OverMorphism.ext hy
    refine ⟨x,(descendAlong desc hA f (pull f N) ?_).unique ?_ rfl⟩
    · intro V a c eq
      rw [← (law ..).2,← (law ..).2,eq]
    · rw [← (law ..).2,fx,(law ..).2,e,h]
  · rintro ⟨x,rfl⟩
    obtain ⟨W,f,b,hf,ht,hs,h⟩ := baseCover q x (fun {a} _ => q.left.surjective a)
    exact ⟨W,f,b,hf,ht,hs,by rw [← e,← (law ..).2,h,(law ..).2]⟩

/-- A single arithmetic orbit as a clopen subfunctor. -/
structure Piece (A : SchemeOverRing k) [GrpObj A] where
  space : SchemeOverRing k
  cls : P A space
  connected : ConnectedSpace space.left
  inj : ∀ T, Function.Injective (fun f : T ⟶ space => pull f cls)
  locus : ∀ (T : SchemeOverRing k) (N : P A T),
    ∃ (Z : SchemeOverRing k) (i : Z ⟶ T), IsOpenImmersion i.left ∧ IsClosedImmersion i.left ∧
      ∀ (U : SchemeOverRing k) (f : U ⟶ T),
        Set.range f.left ⊆ Set.range i.left ↔ ∃ b : U ⟶ space, pull b cls = pull f N

include law desc hA in
lemma descendPiece [ConnectedSpace Y.left] [IsFinite q.left] [Flat q.left] [Surjective q.left]
    (atlas : Atlas M)
    (rel : ∀ (T : SchemeOverRing k) (x y : T ⟶ Y), pull x M = pull y M ↔ x ≫ q = y ≫ q) :
    ∃ C : Piece A, ∀ T (N : P A T), Local M N ↔ ∃ x : T ⟶ C.space, pull x C.cls = N := by
  obtain ⟨L,hL,_⟩ := descendAlong desc hA q M (fun T x y => (rel T x y).mpr)
  have conn := Function.Surjective.connectedSpace q.left.surjective q.left.continuous
  refine ⟨⟨Q,L,conn,quotientInjective law rel hL,?_⟩,fun T N => localClass law desc hA rel hL N⟩
  intro T N
  obtain ⟨Z,z,x,h⟩ := atlas T N
  have := h.finite
  have := h.flat
  have := h.lfp
  let U : T.left.Opens := ⟨Set.range z.left,z.left.isOpenMap.isOpen_range⟩
  let V : SchemeOverRing k := Over.mk (U.ι ≫ T.hom)
  let i : V ⟶ T := Over.homMk U.ι
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion U.ι)
  have ei : Set.range i.left = Set.range z.left := U.range_ι
  refine ⟨V,i,hi,.of_isPreimmersion _ (ei.symm ▸ z.left.isClosedMap.isClosed_range),?_⟩
  intro W f
  rw [ei,← localRange law h,localClass law desc hA rel hL]

include law in
lemma localField {F : Type u} [Field F] [Algebra k F] [IsAlgClosed F]
    (N : P A (test k F)) : Local M N ↔ ∃ b : test k F ⟶ Y, pull b M = N := by
  constructor
  · rintro ⟨W,f,b,hf,_,hs,h⟩
    have : CompactSpace (test k F).left := inferInstanceAs (CompactSpace (PrimeSpectrum F))
    have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace f.left
    have : Nonempty W.left := ⟨(hs.surj (IsLocalRing.closedPoint F)).choose⟩
    obtain ⟨x,_,hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := W.left))
    let r := pointOfClosedPoint (K := F) f.left x hx
    have e : r ≫ f.left = 𝟙 (test k F).left := pointOfClosedPoint_comp f.left x hx
    let a : test k F ⟶ W := Over.homMk r (by rw [← Over.w f,← Category.assoc,e,Category.id_comp])
    have af : a ≫ f = 𝟙 _ := Over.OverMorphism.ext e
    exact ⟨a ≫ b,by rw [(law ..).2,h,← (law ..).2,af,(law (𝟙 _) (𝟙 _) N).1]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨_,𝟙 _,b,by rw [Over.id_left]; infer_instance,by rw [Over.id_left]; infer_instance,
      by rw [Over.id_left]; infer_instance, (law (𝟙 _) (𝟙 _) _).1.symm⟩
end

open PicInseparable (sepMap Descends)
section
variable {E F : Type u} [Field E] [Algebra k E] [Field F] [Algebra k F]

lemma fieldArrow (f : test k F ⟶ test k E) :
    ∃ a : E →ₐ[k] F, arrow a = f := by
  obtain ⟨φ,hφ⟩ := Spec.map_surjective f.left
  have eq := Over.w f
  rw [← hφ] at eq
  change Spec.map φ ≫ Spec.map _ = Spec.map _ at eq
  rw [← Spec.map_comp] at eq
  exact ⟨⟨φ.hom,fun x =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective eq)) x⟩,
    Over.OverMorphism.ext hφ⟩

set_option synthInstance.maxHeartbeats 200000 in
lemma extendPoint [Module.Finite k E] [IsAlgClosed F]
    (t : test k F ⟶ test k (separableClosure k E)) :
    ∃ σ : E →ₐ[k] F, arrow σ ≫ sepMap k E = t := by
  obtain ⟨φ,rfl⟩ := fieldArrow t
  let K := separableClosure k E
  let := φ.toRingHom.toAlgebra
  have : Module.Finite K E := Module.Finite.of_restrictScalars_finite k K E
  let σ : E →ₐ[K] F := IsAlgClosed.lift
  refine ⟨σ.restrictScalars k,?_⟩
  unfold sepMap
  rw [arrowComp]
  congr 1
  ext a
  exact σ.commutes a

lemma absoluteProjective
    (charts : Specs.GeoVolumeTwo.LineMaps.projective.{u})
    (converse : Specs.GeoVolumeTwo.Ample.converse.{u})
    (emb : Specs.GeoVolumeTwo.Ample.embedding.{u})
    [Module.Finite k E] (s : X ⟶ test k E) [IsProper s.left]
    (h : ClassicallyProjective s.left) :
    IsProper X.hom ∧ ClassicallyProjective X.hom := by
  have fin : IsFinite (test k E).hom := (IsFinite.SpecMap_iff _).mpr
    (show (algebraMap k E).Finite from RingHom.finite_algebraMap.mpr inferInstance)
  have prop : IsProper X.hom := by rw [← Over.w s]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨n,i,hi,he⟩ := h
  obtain ⟨C⟩ := charts.1 (Spec (CommRingCat.of E)) n
  obtain ⟨q,hq,_⟩ := charts.2.1 _ n C
  have ha := converse (S := Spec (CommRingCat.of E)) s.left
    (SchemeFoundations.LineBundles.pullbackLineBundle i q.line)
    ⟨n,C,q,Over.homMk i he,hq,hi,⟨Iso.refl _⟩⟩
  exact ⟨prop,(emb X.hom _ ha).2 prop⟩

lemma connectedModel [GeometricallyIrreducible D.hom]
    (s : X ⟶ test k (separableClosure k E))
    (c : pullback s.left (sepMap k E).left ⟶ D.left)
    (sq : IsPullback c (pullback.snd s.left (sepMap k E).left) D.hom (test k E).hom) :
    ConnectedSpace X.left := by
  have g := MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) sq
    (inferInstanceAs (GeometricallyIrreducible D.hom))
  have : Subsingleton (test k E).left := inferInstanceAs (Subsingleton (PrimeSpectrum E))
  have : Nonempty (test k E).left := ⟨IsLocalRing.closedPoint E⟩
  have : IrreducibleSpace (pullback s.left (sepMap k E).left : Scheme.{u}) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (pullback.snd s.left (sepMap k E).left)
  have : Subsingleton (test k (separableClosure k E)).left := inferInstanceAs (Subsingleton (PrimeSpectrum (separableClosure k E)))
  have sur : Surjective (sepMap k E).left :=
    ⟨fun x => ⟨IsLocalRing.closedPoint E,Subsingleton.elim _ _⟩⟩
  let f := pullback.fst s.left (sepMap k E).left
  have : Surjective f := MorphismProperty.pullback_fst (P := @Surjective) _ _ sur
  exact Function.Surjective.connectedSpace f.surjective f.continuous
end

structure Inputs : Prop where
  law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u}
  groups : Specs.GeoVolumeTwo.RigidPic.groups.{u}
  charts : Specs.GeoVolumeTwo.LineMaps.projective.{u}
  converse : Specs.GeoVolumeTwo.Ample.converse.{u}
  emb : Specs.GeoVolumeTwo.Ample.embedding.{u}
  finite : Specs.GeoVolumeTwo.Ample.finite.{u}
  det : Specs.GeoVolumeTwo.DesFlatLocal.detected.{u,0} @IsClosedImmersion
  proj : Specs.GeoVolumeTwo.ProjectiveFieldDescent.descent.{u}
  laws : Specs.GeoVolumeTwo.HilbFunctor.laws.{u}
  hilb : Specs.GeoVolumeTwo.HilbCharts.represents.{u}
  factor : Specs.GeoVolumeTwo.HilbClosed.factorization.{u}
  desc : Specs.GeoVolumeTwo.RigidPic.descent.{u,0}
  big : Specs.GeoVolumeTwo.RigidPic.descent.{u,u}
  ins : Specs.GeoVolumeTwo.PicInseparable.result.{u}
  polar : Specs.GeoVolumeTwo.PolarOpen.result.{u}
  smooth : Specs.GeoVolumeTwo.DualSmooth.result.{u}

abbrev Param (A D : SchemeOverRing k) [GrpObj A] :=
  ∀ T : SchemeOverRing k, (T ⟶ D) → P A T

def Models (j : Param A D) (C : Piece A)
    {E : Type u} [Field E] [Algebra k E] (a : P A (test k E)) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] (N : P A (test k F)),
    (∃ y : test k F ⟶ C.space, pull y C.cls = N) ↔
      ∃ (σ : E →ₐ[k] F) (b : test k F ⟶ D), N = product (pull (arrow σ) a) (j _ b)

lemma arithmeticPiece (h : Inputs.{u}) (hA : IsAbelianVariety A)
    [GeometricallyIrreducible D.hom] [IsProper D.hom] (hd : ClassicallyProjective D.hom)
    (j : Param A D) (hi : ∀ T, Function.Injective (j T))
    (hn : ∀ (T U : SchemeOverRing k) (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b))
    {E : Type u} [Field E] [Algebra k E] [Module.Finite k E]
    (a : P A (test k E)) (model : Descends j (sepMap k E) a) :
    ∃ C : Piece A, Models j C a := by
  obtain ⟨Y,s,M,hp,hj,hu,hc,mem⟩ := projectiveModel h.law h.groups h.charts h.converse
    h.finite h.det h.proj hd j hi hn a model
  obtain ⟨c,sq⟩ := translateSquare h.law h.groups j hi hn s (sepMap k E) M a hu mem
  have conn := connectedModel (D := D) s c sq
  obtain ⟨prop,pr⟩ := absoluteProjective h.charts h.converse h.emb s hj
  let K := separableClosure k E
  have fin : IsFinite (test k K).hom := (IsFinite.SpecMap_iff _).mpr
    (show (algebraMap k K).Finite from RingHom.finite_algebraMap.mpr inferInstance)
  have flat : Flat (test k K).hom := (flat_and_surjective_SpecMap_iff _).mpr
    (show (algebraMap k K).FaithfullyFlat from RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) |>.1
  have atY := atlasOfModel h.law s M hu hc
  obtain ⟨Q,q,hf,ht,hs,rel⟩ := orbitQuotient h.law h.laws h.hilb h.factor pr M atY
  obtain ⟨C,H⟩ := descendPiece h.law h.desc hA atY rel
  refine ⟨C,?_⟩
  intro F _ _ _ N
  rw [← H,localField h.law]
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨σ,e⟩ := extendPoint (b ≫ s)
    exact ⟨σ,(mem _ (arrow σ) _).mp ⟨b,e.symm,rfl⟩⟩
  · rintro ⟨σ,t,he⟩
    obtain ⟨b,_,eb⟩ := (mem _ (arrow σ) N).mpr ⟨t,he⟩
    exact ⟨b,eb⟩

section
variable {I : Type u} {T U : SchemeOverRing k}

def Piece.image (C : Piece A) (T : SchemeOverRing k) : Set (P A T) :=
  Set.range (fun f : T ⟶ C.space => pull f C.cls)

lemma contained
    (C D : Piece A) [Nonempty T.left] (x : T ⟶ C.space) (y : T ⟶ D.space)
    (e : pull x C.cls = pull y D.cls) : ∀ U, C.image U ⊆ D.image U := by
  obtain ⟨Z,i,op,cl,loc⟩ := D.locus C.space C.cls
  have sub := (loc T x).mpr ⟨y,e.symm⟩
  have hc : IsClopen (Set.range i.left) :=
    ⟨i.left.isClosedMap.isClosed_range,i.left.isOpenMap.isOpen_range⟩
  have := C.connected
  have eq := hc.eq_univ ((Set.range_nonempty x.left).mono sub)
  rintro U _ ⟨a,rfl⟩
  exact (loc U a).mp (by rw [eq]; exact Set.subset_univ _)

def FullOrbit (j : Param A D) (C : Piece A) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Module.Finite k E)
      (a : P A (test k E)), Models j C a

def Covers (C : I → Piece A) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] (N : P A (test k F)),
    ∃ c, N ∈ (C c).image _

structure Tools (A : SchemeOverRing k) [GrpObj A] : Prop where
  glue : ∀ {I : Type u} {T X : SchemeOverRing k} {Z : I → SchemeOverRing k}
    (r : ∀ c, Z c ⟶ T), (∀ c, IsOpenImmersion (r c).left) →
    (∀ x : T.left, ∃ c, x ∈ Set.range (r c).left) →
    ∀ g : ∀ c, Z c ⟶ X,
    (∀ c d (V : SchemeOverRing k) (p : V ⟶ Z c) (q : V ⟶ Z d),
      p ≫ r c = q ≫ r d → p ≫ g c = q ≫ g d) →
    ∃ f : T ⟶ X, ∀ c, r c ≫ f = g c
  sep : ∀ {I : Type u} {T : SchemeOverRing k} {Z : I → SchemeOverRing k}
    (r : ∀ c, Z c ⟶ T), (∀ c, IsOpenImmersion (r c).left) →
    (∀ x : T.left, ∃ c, x ∈ Set.range (r c).left) →
    ∀ a b : P A T, (∀ c, pull (r c) a = pull (r c) b) → a = b
  points : ∀ (T : SchemeOverRing k) (x : T.left),
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (f : test k K ⟶ T), x ∈ Set.range f.left
  spread : ∀ (F : Type u) [Field F] [Algebra k F] (N : P A (test k F)),
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B)
      (_ : Algebra.FiniteType k B) (g : test k F ⟶ test k B) (M : P A (test k B)), pull g M = N

lemma disjointUnion (C : I → Piece A) :
    ∃ (X : SchemeOverRing k) (i : ∀ c, (C c).space ⟶ X),
      (∀ c, IsOpenImmersion (i c).left ∧ IsClosedImmersion (i c).left) ∧
      (∀ c d, c ≠ d → Disjoint (Set.range (i c).left) (Set.range (i d).left)) ∧
      ∀ x : X.left, ∃ c, x ∈ Set.range (i c).left := by
  let F := fun c => (C c).space.left
  let X : SchemeOverRing k := Over.mk (Sigma.desc (f := F) fun c => (C c).space.hom)
  let i (c) : (C c).space ⟶ X := Over.homMk (Sigma.ι F c) (Sigma.ι_comp_desc _ _)
  have op (c) : IsOpenImmersion (i c).left := inferInstanceAs (IsOpenImmersion (Sigma.ι F c))
  have dis (c d : I) (e : c ≠ d) : Disjoint (Set.range (i c).left) (Set.range (i d).left) :=
    TopologicalSpace.Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι F c d e)
  have cov (x : X.left) : ∃ c, x ∈ Set.range (i c).left :=
    ⟨(sigmaOpenCover F).idx x,(sigmaOpenCover F).covers x⟩
  refine ⟨X,i,fun c => ⟨op c,.of_isPreimmersion _ ?_⟩,dis,cov⟩
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨d,hd⟩ := cov x
  have ne : d ≠ c := by rintro rfl; exact hx hd
  exact ⟨_,fun _ h => Set.disjoint_left.mp (dis d c ne) h,
    (i d).left.isOpenMap.isOpen_range,hd⟩

variable (C : I → Piece A) (i : ∀ c, (C c).space ⟶ X)
    (op : ∀ c, IsOpenImmersion (i c).left)
    (cov : ∀ x : X.left, ∃ c, x ∈ Set.range (i c).left)

include op cov in
lemma localExt (f g h : T ⟶ X)
    (test : ∀ (V : SchemeOverRing k) (p : V ⟶ T) c (b : V ⟶ (C c).space),
      p ≫ f = b ≫ i c → p ≫ g = p ≫ h) : g = h := by
  let W : X.left.OpenCover := .mkOfCovers I (fun c => (C c).space.left) (fun c => (i c).left) cov op
  apply Over.OverMorphism.ext
  apply Scheme.Cover.hom_ext (W.pullback₁ f.left)
  intro c
  let p := (W.pullback₁ f.left).f c
  let b := W.pullbackHom f.left c
  have e : b ≫ (i c).left = p ≫ f.left := W.pullbackHom_map _ _
  let V : SchemeOverRing k := Over.mk (p ≫ T.hom)
  let t : V ⟶ (C c).space := Over.homMk b (by
    change b ≫ (C c).space.hom = p ≫ T.hom
    rw [← Over.w (i c),← Category.assoc,e,Category.assoc,Over.w])
  exact congrArg Over.Hom.left (test V (Over.homMk p) c t (Over.OverMorphism.ext e.symm))

variable (dis : ∀ c d, c ≠ d → Disjoint (Set.range (i c).left) (Set.range (i d).left))
    (distinct : Function.Injective (fun c => (C c).image))
    (all : Covers C)
    (tools : Tools A) (h : Inputs.{u})

include op cov dis tools h in
lemma universalClass (hA : IsAbelianVariety A) :
    ∃ a : P A X, ∀ c T (b : T ⟶ (C c).space), pull (b ≫ i c) a = pull b (C c).cls := by
  have := hA.1
  have := hA.2
  let W : X.left.OpenCover := .mkOfCovers I (fun c => (C c).space.left) (fun c => (i c).left) cov op
  obtain ⟨a,e,_⟩ := h.big (groupUnit A) i
    (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ W.mem₀) (fun c => (C c).cls) (by
      intro c d V p q eq
      by_cases he : c = d
      · subst d
        have := op c
        have : Mono (i c) := Over.mono_of_mono_left _
        rw [(cancel_mono _).mp eq]
      · have empty : IsEmpty V.left := ⟨fun x => Set.disjoint_left.mp (dis c d he)
          (show (i c).left (p.left x) ∈ Set.range (i c).left from ⟨_,rfl⟩)
          ⟨q.left x,congrArg (fun f : V ⟶ X => f.left x) eq.symm⟩⟩
        exact tools.sep (I := PEmpty.{u+1}) (Z := fun _ => V) (fun _ => 𝟙 V)
          (fun c => nomatch c) (fun x => isEmptyElim x) _ _ (fun c => nomatch c))
  exact ⟨a,fun c T b => by rw [(h.law ..).2,e]⟩

include distinct in
lemma sameMap (c d : I) (x : T ⟶ (C c).space) (y : T ⟶ (C d).space)
    (e : pull x (C c).cls = pull y (C d).cls) : x ≫ i c = y ≫ i d := by
  cases isEmpty_or_nonempty T.left with
  | inl => exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
  | inr =>
    have eq : c = d := distinct (funext fun U => Set.Subset.antisymm
      (contained _ _ x y e U) (contained _ _ y x e.symm U))
    subst d
    rw [(C c).inj T e]

include op cov distinct all tools h in
lemma gluePieces (a : P A X)
    (ha : ∀ c T (b : T ⟶ (C c).space), pull (b ≫ i c) a = pull b (C c).cls) :
    ∃ R : Representation (groupUnit A) X, ∀ c T (b : T ⟶ (C c).space),
      R.classify T (b ≫ i c) = pull b (C c).cls := by
  have bij (T : SchemeOverRing k) : Function.Bijective (fun f : T ⟶ X => pull f a) := by
    constructor
    · intro f g e
      change pull f a = pull g a at e
      apply localExt C i op cov f
      intro V p c b hb
      apply localExt C i op cov (p ≫ g)
      intro W t d u hu
      rw [hb,← Category.assoc,hu]
      apply sameMap C i distinct
      rw [← ha,← ha,Category.assoc,← hb,← hu,(h.law ..).2,(h.law (p ≫ g) t a).2,
        (h.law f p a).2,(h.law g p a).2,e]
    · intro N
      choose Z r ho hc loc using fun c => (C c).locus T N
      have cover (x : T.left) : ∃ c, x ∈ Set.range (r c).left := by
        obtain ⟨F,_,_,_,f,hf⟩ := tools.points T x
        obtain ⟨c,mem⟩ := all F (pull f N)
        exact ⟨c,(loc c _ f).mpr mem hf⟩
      choose b hb using fun c => (loc c _ (r c)).mp Set.Subset.rfl
      obtain ⟨f,hf⟩ := tools.glue r ho cover (fun c => b c ≫ i c) (by
        intro c d V x y e
        rw [← Category.assoc,← Category.assoc]
        apply sameMap C i distinct
        rw [(h.law ..).2,(h.law ..).2,hb,hb,← (h.law ..).2,← (h.law ..).2,e])
      refine ⟨f,tools.sep r ho cover _ N ?_⟩
      intro c
      change pull (r c) (pull f a) = _
      rw [← (h.law ..).2,hf,ha,hb]
  refine ⟨⟨Quotient.out (s := relation _ _) a,fun T => Equiv.ofBijective _ (bij T),
    fun f g => (h.law g f a).2,?_⟩,ha⟩
  exact (h.law (𝟙 X) (𝟙 X) a).1.trans (Quotient.out_eq _).symm

include distinct all tools h in
lemma representOrbits (hA : IsAbelianVariety A) (j : Param A D)
    (full : ∀ c, FullOrbit j (C c)) :
    ∃ (X : SchemeOverRing k) (R : Representation (groupUnit A) X), OrbitCover j R := by
  obtain ⟨X,i,imm,dis,cov⟩ := disjointUnion C
  have op := fun c => (imm c).1
  obtain ⟨a,ha⟩ := universalClass C i op cov dis tools h hA
  obtain ⟨R,hr⟩ := gluePieces C i op cov distinct all tools h a ha
  refine ⟨X,R,I,fun c => (C c).space,i,imm,dis,cov,?_⟩
  intro c
  obtain ⟨E,_,_,fin,b,m⟩ := full c
  refine ⟨E,inferInstance,inferInstance,fin,b,?_⟩
  intro F _ _ _ x
  rw [← m]
  exact exists_congr fun y => by rw [← hr,R.classify _ |>.injective.eq_iff]
end

/-- Pass from the classes over one fixed algebraic closure to a small set
of distinct arithmetic orbits. -/
lemma selectOrbits {B : Type (u+1)} [Small.{u} B] (C : B → Piece A) :
    ∃ (I : Type u) (a : I → B), Function.Injective (fun c => (C (a c)).image) ∧
      ∀ b, ∃ c, (C b).image = (C (a c)).image := by
  let f := fun b => (C b).image
  let R := Set.range f
  have : Small.{u} R := small_of_surjective (f := Set.rangeFactorization f) Set.rangeFactorization_surjective
  let e := equivShrink.{u} R
  let a (c : Shrink.{u} R) := (e.symm c).property.choose
  have ha (c) : f (a c) = (e.symm c).val := (e.symm c).property.choose_spec
  refine ⟨_,a,fun i j h => e.symm.injective (Subtype.ext ((ha i).symm.trans (h.trans (ha j)))),
    fun b => ⟨e ⟨f b,b,rfl⟩,?_⟩⟩
  change f b = f (a _)
  rw [ha,Equiv.symm_apply_apply]

lemma assemble (h : Inputs.{u})
    (data : ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A],
      IsAbelianVariety A → Tools A)
    (size : ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A] (T : SchemeOverRing k),
      Small.{u} (P A T)) :
    Specs.GeoVolumeTwo.PicArithmetic.result.{u} := by
  intro k _ A D _ _ hA q hq hs hp hg hd j hi h1 hn hm
  let K := AlgebraicClosure k
  have := size A (test k K)
  have pr := (h.smooth A D hA q hq hs hp hg hd j hi h1 hn).2.2.1
  have single (z : P A (test k K)) : ∃ C : Piece A, FullOrbit j C ∧
      ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] (f : K →ₐ[k] F)
        (b : test k F ⟶ D), product (pull (arrow f) z) (j _ b) ∈ C.image _ := by
    obtain ⟨E,_,_,fin,i,a,e,model⟩ := h.ins A D hA q hq hs hp hg hd j hi h1 hn hm K z
    obtain ⟨C,m⟩ := arithmeticPiece h hA pr j hi hn a model
    refine ⟨C,⟨E,inferInstance,inferInstance,fin,a,m⟩,?_⟩
    intro F _ _ _ f b
    apply (m F _).mpr
    exact ⟨f.comp i,b,by rw [← arrowComp,(h.law ..).2,e]⟩
  choose C full hit using single
  obtain ⟨I,a,distinct,cover⟩ := selectOrbits C
  have tools := data A hA
  have covers : Covers (fun c => C (a c)) := by
    intro F _ _ _ N
    let f : K →ₐ[k] F := IsAlgClosed.lift
    let := f.toRingHom.toAlgebra
    obtain ⟨z,b,e⟩ := geometricCover h.law h.groups j hm
      (fun T L => (h.polar A D hA q hq hs hp hg hd j hi h1 hn hm T L).1)
      N (tools.spread F N) K
    obtain ⟨c,hc⟩ := cover z
    refine ⟨c,?_⟩
    rw [← hc,e]
    exact hit z F (IsScalarTower.toAlgHom k K F) b
  obtain ⟨X,R,hr⟩ := representOrbits (fun c => C (a c)) distinct covers tools h hA j
    (fun c => full (a c))
  exact ⟨X,R,finish h.groups h.polar hA q hq hs hp hg hd j hi h1 hn hm R hr⟩


/-- Encode representatives on an arbitrary test, in particular the spectrum
of the fixed algebraic closure. The frame at the origin contributes no
additional cardinality, by the frame correction in PicFunctor.sameClass. -/
lemma smallClasses (A : SchemeOverRing k) [GrpObj A] (T : SchemeOverRing k) :
    Small.{u} (P A T) := by
  let rep := fun z : P A T => Quotient.out (s := relation (groupUnit A) T) z
  have code (z : P A T) := PicComponents.hasCode (rep z).line
  let enc := fun z => (code z).choose
  apply small_of_injective (f := enc)
  intro x y e
  have hx : PicComponents.Records (rep x).line (enc y) := by
    rw [← e]
    exact (code x).choose_spec
  obtain ⟨cov,a,ha⟩ := hx
  obtain ⟨_,b,hb⟩ := (code y).choose_spec
  obtain ⟨iso⟩ := a.iso b cov (ha.trans hb.symm)
  have hx' : classOfPair (rep x) = x := Quotient.out_eq _
  have hy' : classOfPair (rep y) = y := Quotient.out_eq _
  exact hx'.symm.trans ((PicFunctor.sameClass iso).trans hy')

lemma toolsOfAV (A : SchemeOverRing k) [GrpObj A] (hA : IsAbelianVariety A) : Tools A where
  glue := by
    intro I T X Z r op cov g co
    exact PicComponents.glueOver r op cov g co
  sep := by
    intro I T Z r op cov a b eq
    exact PicComponents.separate PicFunctor.functorial RigidPic.descent hA r op cov a b eq
  points := PolarOpen.geometricCover
  spread := PicComponents.spreadField RigidPic.groups A hA

theorem result : Specs.GeoVolumeTwo.PicArithmetic.result.{u} := by
  exact assemble ⟨PicFunctor.functorial,RigidPic.groups,LineMaps.projective,Ample.converse,
    Ample.embedding,Ample.finite,DesFlatLocal.properties.2.1,ProjectiveFieldDescent.descent,
    HilbFunctor.laws,HilbCharts.represents,HilbClosed.factorization,RigidPic.descent,
    RigidPic.descent,PicInseparable.result,PolarOpen.result,DualSmooth.result⟩
    toolsOfAV smallClasses

end GeoVolumeTwo.PicArithmetic
