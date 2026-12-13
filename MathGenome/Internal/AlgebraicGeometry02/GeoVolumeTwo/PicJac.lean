import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicJac
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicCurve
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD01
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.PicOpen Specs.GeoVolumeTwo.PicCurve
open Specs.GeoVolumeTwo.PicJac
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace GeoVolumeTwo.PicJac
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {k : Type u} [Field k] {X P D J T U : SchemeOverRing k}
  {e : Over.mk (𝟙 _) ⟶ X}

/-- Restrict the classifying equivalence along postcomposition of test schemes. -/
lemma extension (R : Representation e P) (j : J ⟶ P) (hj : Stratum R 0 j)
    (K : Type u) [Field K] [Algebra k K] : Extension R j K := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let A := Over.mapPullbackAdj b
  refine ⟨fun T => (A.homEquiv T P).symm.trans (R.classify _), ?_, ?_, ?_⟩
  · intro T f
    simp only [Equiv.trans_apply, ← R.identity, ← R.natural, Category.comp_id]
    rfl
  · intro V T g f
    exact (congrArg (R.classify _) (A.homEquiv_naturality_left_symm g f)).trans (R.natural _ _)
  · intro T f
    rw [Equiv.trans_apply, hj.2.2.2.2]
    constructor
    · rintro ⟨g,hg⟩
      refine ⟨A.homEquiv T J g, ?_⟩
      exact (A.homEquiv_naturality_right g j).symm.trans
        ((congrArg (A.homEquiv T P) hg).trans (Equiv.apply_symm_apply _ _))
    · rintro ⟨g,rfl⟩
      exact ⟨_,(A.homEquiv_naturality_right_symm g j).symm⟩

section
variable {S B : Scheme.{u}} {G : Over S} [GrpObj G]

/-- Exhibit the scheme-theoretic kernel as a pullback in the slice. -/
lemma kernelSquare (f : G ⟶ G) :
    ∃ (i : groupKernel f ⟶ G) (p : groupKernel f ⟶ 𝟙_ (Over S)),
      IsPullback i p f (groupUnit G) := by
  let i : groupKernel f ⟶ G := Over.homMk (pullback.fst f.left (groupUnit G).left)
    (by change _ = pullback.snd _ _ ≫ _
        rw [← Over.w f, ← Category.assoc, pullback.condition, Category.assoc, Over.w])
  let p : groupKernel f ⟶ 𝟙_ (Over S) := Over.homMk (pullback.snd f.left (groupUnit G).left) rfl
  refine ⟨i,p,?_⟩
  apply IsPullback.of_map_of_faithful (Over.forget S)
  exact IsPullback.of_hasPullback f.left (groupUnit G).left

lemma kernelChange (b : B ⟶ S) (n : ℤ) (G : Over S) [GrpObj G] :
    let F := baseChange b
    let : GrpObj (F.obj G) := changeGroup G b
    Nonempty (F.obj (groupKernel (intMultiplication G n)) ≅
      groupKernel (intMultiplication (F.obj G) n)) := by
  let F := baseChange b
  let : GrpObj (F.obj G) := changeGroup G b
  let E := (Functor.Monoidal.εIso F).symm
  obtain ⟨i,p,h⟩ := kernelSquare (intMultiplication G n)
  obtain ⟨i',p',h'⟩ := kernelSquare (intMultiplication (F.obj G) n)
  have he : F.map (intMultiplication G n) = intMultiplication (F.obj G) n := by
    unfold intMultiplication
    exact (map_zpow (F.homMonoidHom (X := G) (M := G)) (𝟙 G) n).trans
      (congrArg (fun z : F.obj G ⟶ F.obj G => z ^ n) (F.map_id G))
  have hu : F.map (groupUnit G) = E.hom ≫ groupUnit (F.obj G) := by
    rw [← E.inv_comp_eq]
    rfl
  have hF : IsPullback (F.map i) (F.map p ≫ E.hom)
      (intMultiplication (F.obj G) n) (groupUnit (F.obj G)) :=
    (h.map F).of_iso (Iso.refl _) (Iso.refl _) E (Iso.refl _)
      (by simp) (by simp) (by simpa using he) (by simpa using hu)
  exact ⟨hF.isoIsPullback _ _ h'⟩
end

theorem kernels : Specs.GeoVolumeTwo.PicJac.kernels.{u} := by
  intro k K _ _ _ _ _ J _ n
  exact kernelChange _ n J

open Opposite

/-- Transport the subgroup laws through the representing equivalence. -/
lemma subgroupObject {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {Y Z : C} [GrpObj Y] (j : Z ⟶ Y) [Mono j]
    (H : ∀ T : C, Subgroup (T ⟶ Y))
    (h : ∀ T (f : T ⟶ Y), f ∈ H T ↔ ∃ g : T ⟶ Z, g ≫ j = f) :
    ∃ _ : GrpObj Z, IsMonHom j := by
  let F : Cᵒᵖ ⥤ GrpCat :=
    { obj := fun T => GrpCat.of (H T.unop)
      map := fun {T U} a => GrpCat.ofHom
        { toFun := fun f => ⟨a.unop ≫ f.val, by
            obtain ⟨g,hg⟩ := (h _ _).mp f.property
            exact (h _ _).mpr ⟨a.unop ≫ g, by rw [Category.assoc,hg]⟩⟩
          map_one' := Subtype.ext (MonObj.comp_one _)
          map_mul' := fun f g => Subtype.ext (MonObj.comp_mul _ _ _) }
      map_id := by
        intro T
        exact GrpCat.hom_ext (MonoidHom.ext fun f => Subtype.ext (Category.id_comp _))
      map_comp := by
        intro T U V a b
        exact GrpCat.hom_ext (MonoidHom.ext fun f => Subtype.ext (Category.assoc _ _ _)) }
  let r : (F ⋙ forget _).RepresentableBy Z :=
    { homEquiv := fun {T} => Equiv.ofBijective
        (fun g : T ⟶ Z => (⟨g ≫ j,(h _ _).mpr ⟨g,rfl⟩⟩ : H T))
        ⟨fun _ _ eq => (cancel_mono j).mp (congrArg Subtype.val eq), fun f => by
          obtain ⟨g,hg⟩ := (h _ _).mp f.property
          exact ⟨g,Subtype.ext hg⟩⟩
      homEquiv_comp := fun a g => Subtype.ext (Category.assoc a g j) }
  let := GrpObj.ofRepresentableBy Z F r
  refine ⟨inferInstance,?_⟩
  have ho : η[Z] ≫ j = (1 : 𝟙_ C ⟶ Y) := by
    exact congrArg (fun z : H (𝟙_ C) => z.val) (r.homEquiv'.apply_symm_apply 1)
  constructor
  · exact ho.trans (by simp [Hom.one_def])
  · have eq : μ[Z] ≫ j = (fst Z Z ≫ j) * (snd Z Z ≫ j) :=
      congrArg (fun z : H (Z ⊗ Z) => z.val)
        (r.homEquiv'.apply_symm_apply (r.homEquiv' (fst Z Z) * r.homEquiv' (snd Z Z)))
    rw [eq, Hom.mul_def]
    congr 1
    ext <;> simp

lemma stratumMono {R : Representation e P} {d : ℤ} {j : J ⟶ P}
    (hj : Stratum R d j) : Mono j := by
  have := hj.1
  exact ⟨fun f g h => Over.OverMorphism.ext ((cancel_mono j.left).mp
    (congrArg (fun z => z.left) h))⟩

/-- Restrict a natural translation to the two represented degree loci. -/
lemma shift (R : Representation e P) {d : ℤ} {j : J ⟶ P} {i : D ⟶ P}
    (hj : Stratum R 0 j) (hi : Stratum R d i) (L : LineBundle X.left)
    (hb : ∀ T : SchemeOverRing k, Function.Bijective (fun a : PicRigid e T => translate a L))
    (hn : ∀ {T U : SchemeOverRing k} (a : PicRigid e T) (f : U ⟶ T),
      pull f (translate a L) = translate (pull f a) L)
    (hd : ∀ {T : SchemeOverRing k} (a : PicRigid e T),
      OfDegree (translate a L) d ↔ OfDegree a 0) :
    ∃ t : J ≅ D, ∀ (T : SchemeOverRing k) (f : T ⟶ J),
      R.classify T (f ≫ t.hom ≫ i) = translate (R.classify T (f ≫ j)) L := by
  have := stratumMono hj
  have := stratumMono hi
  let a := translate (R.classify J j) L
  have ha : OfDegree a d := (hd _).mpr ((hj.2.2.2.2 J j).mpr ⟨𝟙 _,Category.id_comp _⟩)
  obtain ⟨t,ht⟩ := (hi.2.2.2.2 J ((R.classify J).symm a)).mp (by simpa using ha)
  have eq (T : SchemeOverRing k) (f : T ⟶ J) :
      R.classify T (f ≫ t ≫ i) = translate (R.classify T (f ≫ j)) L := by
    rw [ht,R.natural,Equiv.apply_symm_apply, R.natural]
    exact hn _ _
  obtain ⟨b,hb'⟩ := (hb D).2 (R.classify D i)
  change translate b L = _ at hb'
  have hbd := (hd b).mp (hb'.symm ▸
    ((hi.2.2.2.2 D i).mpr ⟨𝟙 _, Category.id_comp _⟩) : OfDegree (translate b L) d)
  obtain ⟨s,hs⟩ := (hj.2.2.2.2 D ((R.classify D).symm b)).mp (by simpa using hbd)
  have st : s ≫ t = 𝟙 D := by
    apply (cancel_mono i).mp
    apply (R.classify D).injective
    rw [Category.assoc,eq,hs,Equiv.apply_symm_apply,hb',Category.id_comp]
  have ts : t ≫ s = 𝟙 J := by
    apply (cancel_mono j).mp
    apply (R.classify J).injective
    apply (hb J).1
    change translate _ _ = translate _ _
    rw [← eq, ← eq, Category.assoc, ← Category.assoc s, st, Category.id_comp,Category.id_comp]
  exact ⟨⟨t,s,ts,st⟩,eq⟩

open SchemeFoundations.LineBundles (pullbackLineBundle dualLineBundle dualIsLineBundle
  tensorLineBundle pullbackSection pullbackUnitIso)
open SchemeFoundations.LineBundleSpecs (unit sectionMap)
open Specs.GeoVolumeTwo.LineMaps
open private globalSectionsIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves
open private pullbackSection_map pullbackUnitIso_section from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private generator_ne from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperConstants

lemma functional_exists {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) (L : LineBundle Y)
    (hp : 0 < cohomologyDimension p L.val 0) :
    ∃ v : (dualLineBundle L).val ⟶ unit Y, v ≠ 0 := by
  have h : Nontrivial ((baseCohomology p ⊤ 0).obj L.val) := by
    by_contra! hz
    exact hp.ne' Module.finrank_zero_of_subsingleton
  obtain ⟨⟨i⟩,_⟩ := LineMaps.dualSections Y L
  let M := dualLineBundle L
  have h' : Nontrivial Γ(dual M.val, ⊤) := by
    have e := (baseCohomology p ⊤ 0).mapIso i.symm ≪≫ globalSectionsIso p (dual M.val)
    exact e.toLinearEquiv.symm.toEquiv.nontrivial
  obtain ⟨s,hs⟩ := exists_ne (asSection M.val 0)
  obtain ⟨v,rfl⟩ := (LineMaps.dualSections Y M).2.2 s
  exact ⟨v,fun h => hs (congrArg _ h)⟩

lemma pull_nonzero {Y Z : Scheme.{u}} [IsIntegral Y] (r : Z ⟶ Y) [Surjective r]
    [QuasiCompact r] {M : Y.Modules} (v : M ⟶ unit Y) (hv : v ≠ 0)
    {W : Y.Opens} (hw : (W : Set Y).Nonempty) (s : Γ(M,W)) (hs : IsIso (sectionMap s)) :
    (Scheme.Modules.pullback r).map v ≠ 0 := by
  have := IsSchemeTheoreticallyDominant.of_isDominant r
  intro hz
  apply generator_ne v hv hw s hs
  apply r.app_injective W
  rw [map_zero]
  have he := pullbackUnitIso_section r W (v.app W s)
  rw [← he, ← pullbackSection_map, hz]
  exact map_zero _

open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.GeoVolumeTwo.CurveCoh
variable {K : Type u} [Field K] [Algebra k K]
abbrev pt (k K : Type u) [Field k] [Field K] [Algebra k K] : SchemeOverRing k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- Compare the identity field test with an arbitrary field extension. -/
lemma dim_change (A : Pair e (pt k K))
    (hd : Dimensions (A := CommRingCat.of K) (proj X (pt k K)) A.line.val)
    {E : Type u} [Field E] [Algebra k E] (f : FieldPoint (pt k K) E) :
    cohomologyDimension (k := K) (proj X (pt k K)) A.line.val 0 =
    cohomologyDimension (k := E) (proj X (pt k E)) (pullPair f A).line.val 0 := by
  let p := pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  obtain ⟨ψ,hψ⟩ := Spec.map_surjective (show Spec (.of E) ⟶ Spec (.of K) from f.left)
  let C : BaseExtension (A := CommRingCat.of K) p (𝟙 _) :=
    ⟨_,𝟙 _,p,by rw [Spec.map_id]; exact IsPullback.id_horiz p⟩
  let B : BaseExtension (A := CommRingCat.of K) p (𝟙 _ ≫ CommRingCat.ofHom ψ.hom) :=
    ⟨_,testMap X f,proj X (pt k E),by
      rw [Category.id_comp,show Spec.map (CommRingCat.ofHom ψ.hom) = f.left from hψ]
      exact HilbFunctor.changeSquare X f⟩
  exact ((baseCohomology (A := CommRingCat.of K) p ⊤ 0).mapIso
    ((Scheme.Modules.pullbackId _).symm.app A.line.val)).toLinearEquiv.finrank_eq.trans
      (hd K E (𝟙 _) ψ.hom C B 0)

lemma image_properties [IsAlgClosed k] {H : SchemeOverRing k}
    (a : H ⟶ D) [IsProper H.hom] [GeometricallyIntegral H.hom] [IsSeparated P.hom]
    {R : Representation e P} {i : D ⟶ P} {d : ℤ} (hi : Stratum R d i)
    (lift : ∀ (E : Type u) [Field E] [Algebra k E] (y : FieldPoint D E),
      ∃ x : FieldPoint H E, x ≫ a = y) :
    Surjective a.left ∧ IsProper a.left ∧ LocallyOfFiniteType D.hom ∧
    QuasiCompact D.hom ∧ IsProper D.hom ∧ GeometricallyIntegral D.hom := by
  have sur : Surjective a.left := by
    apply DivCover.surj_of_points
    intro E _ _ b
    obtain ⟨φ,rfl⟩ := Spec.map_surjective b
    let := φ.hom.toAlgebra
    exact lift E
  have := hi.2.1
  have sep : IsSeparated D.hom := by rw [← Over.w i]; infer_instance
  have hc : IsProper (a.left ≫ D.hom) := by rw [Over.w]; infer_instance
  have ha := IsProper.of_comp a.left D.hom
  obtain ⟨hu,hir⟩ := DivCover.descend a
  have := hi.2.2.1
  have sm := SmoothOfRelativeDimension.smooth (genus X.hom) D.hom
  have proper : IsProper D.hom := ⟨⟩
  refine ⟨sur,ha,inferInstance,inferInstance,proper,?_⟩
  have dom (x : D.left) : IsDomain (D.left.presheaf.stalk x) := by
    have := (Local.regular D).mp sm x
    exact AdvCommAlg.Normality.regularLocal_isDomain _
  have : IsReduced D.left := isReduced_of_isReduced_stalk D.left
  have := SchemeFoundations.PerfectFieldReduction.geometrically_reduced_of_perfect_field k D.hom
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible D.hom

abbrev Divs (X : SchemeOverRing k) (d : ℕ) (T : SchemeOverRing k) :=
  Divisor.Family X (some d) T

def bundleClass (e : Over.mk (𝟙 _) ⟶ X) (h : cartier.{u}) {d : ℕ} (Z : Divs X d T) :=
  lineClass e T (Divisor.twist X h dualIsLineBundle Z)

/-- Evaluate on the universal divisor, then use naturality on all tests. -/
lemma induce (R : Representation e P) {d : ℕ} {i : D ⟶ P} (hi : Stratum R d i)
    (h : cartier.{u}) {H : SchemeOverRing k}
    (r : (Divisor.presheaf X (some d)).RepresentableBy H)
    (nat : ∀ {T U : SchemeOverRing k} (f : U ⟶ T) (Z : Divs X d T),
      bundleClass e h (Divisor.pull X f Z) = pull f (bundleClass e h Z))
    (deg : ∀ (Z : Divs X d H), OfDegree (bundleClass e h Z) d)
    (sur : ∀ (E : Type u) [Field E] [Algebra k E] (z : PicRigid e (pt k E)),
      OfDegree z d → ∃ Z : Divs X d (pt k E), bundleClass e h Z = z) :
    ∃ a : H ⟶ D, (∀ (T : SchemeOverRing k) (f : T ⟶ H),
      R.classify T (f ≫ a ≫ i) = bundleClass e h (r.homEquiv f)) ∧
      ∀ (E : Type u) [Field E] [Algebra k E] (y : FieldPoint D E),
        ∃ x : FieldPoint H E, x ≫ a = y := by
  let Z : Divs X d H := r.homEquiv (𝟙 H)
  let b := (R.classify H).symm (bundleClass e h Z)
  have hb : R.classify H b = bundleClass e h Z := Equiv.apply_symm_apply _ _
  obtain ⟨a,ha⟩ := (hi.2.2.2.2 H b).mp (by rw [hb]; exact deg Z)
  have eq (T : SchemeOverRing k) (f : T ⟶ H) :
      R.classify T (f ≫ a ≫ i) = bundleClass e h (r.homEquiv f) := by
    rw [ha,R.natural,hb,← nat]
    have he : r.homEquiv f = Divisor.pull X f Z :=
      (congrArg r.homEquiv (Category.comp_id f).symm).trans (r.homEquiv_comp f (𝟙 H))
    rw [he]
  refine ⟨a,eq,?_⟩
  intro E _ _ y
  obtain ⟨Y,hY⟩ := sur E (R.classify _ (y ≫ i)) ((hi.2.2.2.2 _ _).mpr ⟨y,rfl⟩)
  have := stratumMono hi
  refine ⟨r.homEquiv.symm Y,(cancel_mono i).mp ((R.classify _).injective ?_)⟩
  rw [Category.assoc,eq,Equiv.apply_symm_apply,hY]

open _root_.GeoVolumeTwo.PicFunctor (forgetFrame forget_injective forget_lineClass)
open SchemeFoundations.LineBundles (pullbackPic)
open SchemeFoundations.ProjectiveMorphismCalculus

lemma presentation_class (e : Over.mk (𝟙 _) ⟶ X) (h : cartier.{u})
    {d : ℕ} (Z : Divs X d T) (s : RegularSection (space X T))
    (hs : Defines s (Divisor.effective X Z)) :
    bundleClass e h Z = lineClass e T (dualLineBundle s.M) := by
  let t := Divisor.presentation X h Z
  have ht : Defines t (Divisor.effective X Z) := ((h _).2.1 _).choose_spec
  obtain ⟨i,_⟩ := ((h _).2.2 _ _ _ _ ht hs).mp rfl
  have eq : picClass t.M = picClass s.M :=
    Quotient.sound (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
      (a := t.M) (b := s.M) ⟨i⟩
  apply forget_injective
  change forgetFrame (lineClass e T (dualLineBundle t.M)) = _
  rw [forget_lineClass,forget_lineClass,
    show picClass (dualLineBundle t.M) = picClass (dualLineBundle s.M) from congrArg Inv.inv eq]

lemma natural (e : Over.mk (𝟙 _) ⟶ X) (h : cartier.{u})
    {d : ℕ} (f : U ⟶ T) (Z : Divs X d T) :
    bundleClass e h (Divisor.pull X f Z) = pull f (bundleClass e h Z) := by
  let s := Divisor.presentation X h Z
  have hs : Defines s (Divisor.effective X Z) := ((h _).2.1 _).choose_spec
  obtain ⟨inj,ht⟩ := PicOpen.pull_defines h (testMap X f) s _ hs (Z.property.1 f)
  let t : RegularSection (space X U) :=
    ⟨pullbackLineBundle (testMap X f) s.M,PicOpen.pulled (testMap X f) s,inj⟩
  rw [presentation_class e h (Divisor.pull X f Z) t ht,presentation_class e h Z s hs,PicFunctor.pull_lineClass]
  have eq : picClass (dualLineBundle t.M) =
      picClass (pullbackLineBundle (testMap X f) (dualLineBundle s.M)) :=
    (map_inv (pullbackPic (testMap X f)) (picClass s.M)).symm
  apply forget_injective
  rw [forget_lineClass,forget_lineClass,eq]

lemma field_forget (e : Over.mk (𝟙 _) ⟶ X) (M : LineBundle (space X (pt k K))) :
    forgetFrame (lineClass e (pt k K) M) = picClass M := by
  exact PicCurve.forget_field PicOpen.fieldTrivial (K := K) e M

lemma integralCurve [IsAlgClosed K] (hx : Hyp X) :
    IsIntegralCurve (k := K) (proj X (pt k K)) := by
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  have hg := hx.2.2.2
  let p := pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  have hi := GeometricallyIntegral.isIntegral_of_subsingleton p
  have dim := PicOpen.curveDim p
  exact ⟨hi,inferInstanceAs (LocallyOfFiniteType p),inferInstanceAs (QuasiCompact p),
    dim⟩

lemma nonzero_fibres (hx : Hyp X) (M : LineBundle (space X (pt k K)))
    (v : M.val ⟶ unit _) (hv : v ≠ 0) : PicOpen.FibreNonzero M v := by
  have hg := hx.2.2.2
  have hi : IsIntegral (space X (pt k K)) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  let y := Classical.arbitrary (space X (pt k K))
  obtain ⟨W,s,hy,hs⟩ := PicOpen.frameAt M y
  intro E _ b f
  have sur : Surjective f.left := ⟨fun x => ⟨IsLocalRing.closedPoint E,Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
  have qc : QuasiCompact f.left := inferInstanceAs
    (QuasiCompact (show Spec (.of E) ⟶ Spec (.of K) from f.left))
  have : Surjective (testMap X f) :=
    MorphismProperty.of_isPullback (P := @Surjective) (HilbFunctor.changeSquare X f).flip sur
  have : QuasiCompact (testMap X f) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (HilbFunctor.changeSquare X f).flip qc
  exact pull_nonzero _ v hv ⟨y,hy⟩ s hs

/-- Riemann–Roch gives positivity on the geometric fibre. The perfect model compares its dimension with the original field. -/
lemma positive [IsAlgClosed k] (hx : Hyp X) (d : ℕ) (hd : genus X.hom ≤ d)
    (A : Pair e (pt k K)) (ha : OfDegree (classOfPair A) d) :
    0 < cohomologyDimension (k := K) (proj X (pt k K)) A.line.val 0 := by
  let E := AlgebraicClosure K
  let g := Spec.map (CommRingCat.ofHom (algebraMap K E))
  let b := Spec.map (CommRingCat.ofHom (algebraMap k E))
  let f : FieldPoint (pt k K) E := Over.homMk g (by
    change g ≫ Spec.map _ = b
    unfold g b
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k K E).symm))
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  obtain ⟨_,_,_,_,_,_,_,_,_,dims⟩ := CurveCoh.curve X ⟨⟨hx.1,hs⟩,hx.2.2.1⟩ hx.2.2.2 K A.line
  rw [dim_change A dims f]
  let p := pullback.snd X.hom b
  have hi := hx.2.2.2
  have hI := GeometricallyIntegral.isIntegral_of_subsingleton p
  have hP := classicallyProjective_baseChange (IsPullback.of_hasPullback X.hom b) hx.2.2.1
  have dim := PicOpen.curveDim p
  have sm := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨_,_,_,_,_,hg,_⟩ := CurveRR.fibre (K := E) X.hom
    (SchemeFoundations.LineBundles.trivialLineBundle X.left) hI sm hP dim
  have rr := CurveRR.riemannRoch p hP dim (pullPair f A).line
  have he := ha E f (pullPair f A) (PicFunctor.onPairs f A A).1.symm
  change lineBundleDegree p (pullPair f A).line = _ at he
  change genus X.hom = genus p at hg
  rw [he,← hg] at rr
  change 0 < cohomologyDimension p (pullPair f A).line.val 0
  omega

open private euler_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch

def degPic (X : SchemeOverRing k) (K : Type u) [Field K] [Algebra k K] :
    Pic (space X (pt k K)) → ℤ :=
  Quotient.lift (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (lineBundleDegree (k := K) (proj X (pt k K))) (by
      rintro M N ⟨i⟩
      exact congrArg (fun z : ℤ => z - _) (euler_congr (k := K) (proj X (pt k K)) i))

lemma degree_test (a : PicRigid e T) (d : ℤ) :
    OfDegree a d ↔ ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra k E]
      (f : FieldPoint T E), degPic X E (forgetFrame (pull f a)) = d := by
  constructor
  · intro ha E _ _ _ f
    let A : Pair e (pt k E) := Quotient.out (s := relation e _) (pull f a)
    have he : classOfPair A = pull f a := Quotient.out_eq (s := relation e _) _
    rw [← he]
    exact ha E f A he
  · intro h E _ _ _ f A he
    have z := h E f
    rw [← he] at z
    exact z

lemma deg_add [IsAlgClosed K] (hx : Hyp X) (a b : Pic (space X (pt k K))) :
    degPic X K (a * b) = degPic X K a + degPic X K b := by
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  let p := pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  refine Quotient.inductionOn₂ (s₁ := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (s₂ := SchemeFoundations.LineBundleSpecs.lineBundleIso _) a b fun M N => ?_
  exact CurveDegree.additive p (integralCurve hx) M N (tensorLineBundle M N).property

/-- For a universally regular section the geometric length equals the degree of the dual of the source line. -/
lemma length_test (hx : Hyp X) (e : Over.mk (𝟙 _) ⟶ X) (h : cartier.{u})
    (s : RegularSection (space X T)) (I : EffectiveCartier (space X T)) (hs : Defines s I)
    (hi : Divisor.Relative X I.val) (d : ℕ) :
    OfDegree (lineClass e T (dualLineBundle s.M)) d ↔ Divisor.HasDegree X I.val d := by
  rw [degree_test]
  have he (E : Type u) [Field E] [IsAlgClosed E] [Algebra k E] (f : FieldPoint T E) :
      degPic X E (forgetFrame (pull f (lineClass e T (dualLineBundle s.M)))) =
        (cohomologyDimension (k := E)
          ((Divisor.inverse X f I.val).subschemeι ≫ proj X (pt k E))
          (unit (Divisor.inverse X f I.val).subscheme) 0 : ℤ) := by
    have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
    let p := pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap k E)))
    obtain ⟨inj,hw⟩ := PicOpen.pull_defines h (testMap X f) s I hs (hi f)
    let t : RegularSection (space X (pt k E)) :=
      ⟨pullbackLineBundle (testMap X f) s.M,PicOpen.pulled (testMap X f) s,inj⟩
    have eq : picClass (pullbackLineBundle (testMap X f) (dualLineBundle s.M)) =
        picClass (dualLineBundle t.M) := map_inv (pullbackPic (testMap X f)) (picClass s.M)
    rw [PicFunctor.pull_lineClass,field_forget (K := E),eq]
    exact (CurveDegree.sectionLength p (integralCurve hx) t _ hw
      (dualIsLineBundle _ _ t.M.property)).2
  constructor
  · intro ha E _ _ b
    obtain ⟨φ,rfl⟩ := Spec.map_surjective b
    let := φ.hom.toAlgebra
    intro f
    exact Int.ofNat_injective ((he E f).symm.trans (ha E f))
  · intro ha E _ _ _ f
    exact (he E f).trans (congrArg Nat.cast (ha E _ f))

lemma divisor_degree (hx : Hyp X) (e : Over.mk (𝟙 _) ⟶ X) (h : cartier.{u})
    {d : ℕ} (Z : Divs X d T) : OfDegree (bundleClass e h Z) d := by
  let s := Divisor.presentation X h Z
  have hs : Defines s (Divisor.effective X Z) := ((h _).2.1 _).choose_spec
  rw [presentation_class e h Z s hs]
  exact (length_test hx e h s _ hs Z.property.1 d).mpr (Z.property.2 d rfl)

/-- A nonzero section over the given field yields an effective relative Cartier divisor even on nonreduced test schemes. -/
lemma divisor_exists [IsAlgClosed k] (hx : Hyp X) (e : Over.mk (𝟙 _) ⟶ X)
    (h : cartier.{u}) (d : ℕ) (hd : genus X.hom ≤ d) (z : PicRigid e (pt k K))
    (hz : OfDegree z d) : ∃ Z : Divs X d (pt k K), bundleClass e h Z = z := by
  let A : Pair e (pt k K) := Quotient.out (s := relation e _) z
  have ha : classOfPair A = z := Quotient.out_eq (s := relation e _) z
  have pos := positive hx d hd A (ha.symm ▸ hz)
  obtain ⟨v,hv⟩ := functional_exists (k := K) (proj X (pt k K)) A.line pos
  let M := dualLineBundle A.line
  have hn := nonzero_fibres hx M v hv
  let s : RegularSection (space X (pt k K)) := ⟨M,v,PicOpen.section_inj hx M v hn⟩
  obtain ⟨I,hs,_⟩ := (h _).1 s
  have hi : Divisor.Relative X I.val := fun f =>
    PicOpen.effective_of_injective h (testMap X f) s I hs
      (PicOpen.section_inj hx _ _ (PicOpen.after_change s hn f))
  have he : lineClass e (pt k K) (dualLineBundle s.M) = z := by
    apply forget_injective
    rw [field_forget (K := K),← ha]
    exact inv_inv (picClass A.line)
  have len := (length_test hx e h s I hs hi d).mp (by rw [he]; exact hz)
  let Z : Divs X d (pt k K) := ⟨I.val,hi,by intro n eq; cases eq; exact len⟩
  exact ⟨Z,(presentation_class e h Z s hs).trans he⟩

theorem abelMap : Specs.GeoVolumeTwo.PicJac.abelMap.{u} := by
  intro k _ _ X P D hx e R sep d hd i hi h
  obtain ⟨H,_,_,hp,hg,_,⟨r⟩⟩ := MODA04.represents X hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 d
  obtain ⟨a,eq,sur⟩ := induce R hi h r (fun f Z => natural e h f Z)
    (divisor_degree hx e h) (fun E _ _ => divisor_exists (K := E) hx e h d hd)
  exact ⟨H,r,a,hp,hg,eq,sur,image_properties a hi sur⟩

lemma shift_degree (hx : Hyp X) (a : PicRigid e T) (L : LineBundle X.left)
    (hn : ∀ {U : SchemeOverRing k} (f : U ⟶ T), pull f (translate a L) = translate (pull f a) L) :
    OfDegree (translate a L) (lineBundleDegree X.hom L) ↔ OfDegree a 0 := by
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  rw [degree_test,degree_test]
  have test (E : Type u) [Field E] [IsAlgClosed E] [Algebra k E] (f : FieldPoint T E) :
      degPic X E (forgetFrame (pull f (translate a L))) =
        degPic X E (forgetFrame (pull f a)) + lineBundleDegree X.hom L := by
    let M := pullbackLineBundle (pullback.fst X.hom (pt k E).hom) L
    rw [show pull f (translate a L) = translate (pull f a) L from
      hn f]
    unfold translate
    rw [PicFunctor.forget_product,field_forget (K := E),deg_add hx]
    exact congrArg (_ + ·) (CurveDegree.fieldExtension (K := E) X.hom L M.property)
  constructor
  · intro h E _ _ _ f
    have he := h E f
    rw [test] at he
    exact add_right_cancel (he.trans (_root_.zero_add _).symm)
  · intro h E _ _ _ f
    rw [test,h E f,_root_.zero_add]

/-- The degree-zero condition cuts out a subgroup on every test scheme. -/
lemma zeroGroup [GrpObj P] (hx : Hyp X) (R : Representation e P)
    (mul : ∀ (T : SchemeOverRing k) (f g : T ⟶ P),
      R.classify T (f * g) = product (R.classify T f) (R.classify T g))
    {j : J ⟶ P} (hj : Stratum R 0 j) : ∃ _ : GrpObj J, IsMonHom j := by
  let δ {T : SchemeOverRing k} (f : T ⟶ P) (E : Type u) [Field E] [Algebra k E]
      (x : FieldPoint T E) := degPic X E (forgetFrame (pull x (R.classify T f)))
  have add {T : SchemeOverRing k} (f g : T ⟶ P) (E : Type u)
      [Field E] [IsAlgClosed E] [Algebra k E] (x : FieldPoint T E) :
      δ (f * g) E x = δ f E x + δ g E x := by
    unfold δ
    rw [mul,PicFunctor.pull_product,PicFunctor.forget_product,deg_add hx]
  have one (T : SchemeOverRing k) : OfDegree (R.classify T 1) 0 := by
    rw [degree_test]
    intro E _ _ _ x
    have h := add (1 : T ⟶ P) 1 E x
    rw [_root_.one_mul] at h
    change δ (1 : T ⟶ P) E x = 0
    omega
  let H (T : SchemeOverRing k) : Subgroup (T ⟶ P) :=
    { carrier := {f | OfDegree (R.classify T f) 0}
      one_mem' := one T
      mul_mem' := by
        intro f g hf hg
        apply (degree_test _ _).mpr
        intro E _ _ _ x
        exact (add f g E x).trans (by
          rw [show δ f E x = 0 from (degree_test _ _).mp hf E x,
              show δ g E x = 0 from (degree_test _ _).mp hg E x, add_zero])
      inv_mem' := by
        intro f hf
        apply (degree_test _ _).mpr
        intro E _ _ _ x
        have h := add f f⁻¹ E x
        rw [mul_inv_cancel,show δ (1 : T ⟶ P) E x = 0 from (degree_test _ _).mp (one T) E x,
          show δ f E x = 0 from (degree_test _ _).mp hf E x,zero_add] at h
        exact h.symm }
  have := stratumMono hj
  exact subgroupObject j H hj.2.2.2.2

lemma component [GrpObj P] [GrpObj J] {R : Representation e P}
    {j : J ⟶ P} [IsMonHom j] (hj : Stratum R 0 j) [ConnectedSpace J.left]
    (x : (𝟙_ (SchemeOverRing k)).left) :
    Set.range j.left = connectedComponent ((groupUnit P).left x) := by
  have := hj.1
  have := hj.2.1
  have hc : IsClopen (Set.range j.left) :=
    ⟨j.left.isClosedMap.isClosed_range,j.left.isOpenMap.isOpen_range⟩
  have hm : (groupUnit P).left x ∈ Set.range j.left := by
    refine ⟨(groupUnit J).left x,?_⟩
    change (groupUnit J ≫ j).left x = _
    rw [show groupUnit J ≫ j = groupUnit P from IsMonHom.one_hom j]
  exact Set.Subset.antisymm ((isConnected_range j.left.continuous).subset_connectedComponent hm)
    (hc.connectedComponent_subset hm)

lemma geometry [GrpObj J] (t : J ≅ D) [IsProper D.hom] [GeometricallyIntegral D.hom] :
    IsAbelianVariety J := by
  have : IsIso t.hom.left := inferInstanceAs (IsIso ((Over.forget _).map t.hom))
  constructor
  · rw [← Over.w t.hom]
    infer_instance
  · rw [← Over.w t.hom, MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIntegral)]
    infer_instance

open private asNormalProperCurve cartierPoint cartierPoint_degree coheight_of_closedPoint
  cartierDegree_eq_cycleDegree from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves

/-- Construct the particular translate O(dP) using the marked rational point. -/
lemma markedTwist [IsAlgClosed k] (hx : Hyp X) (e : Over.mk (𝟙 _) ⟶ X) (d : ℤ) :
    ∃ L : LineBundle X.left, lineBundleDegree X.hom L = d := by
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  have hi := hx.2.2.2
  have hI := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have sm := hx.2.1
  let C := asNormalProperCurve X.hom (PicOpen.curveDim X.hom)
  let x : C.scheme := e.left (IsLocalRing.closedPoint k)
  have he : IsClosedImmersion e.left := isClosedImmersion_of_comp_eq_id X.hom _ (Over.w e)
  have hc : IsClosed ({x} : Set C.scheme) := by
    have eq : Set.range e.left = ({x} : Set X.left) := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact congrArg e.left (Subsingleton.elim (α := PrimeSpectrum k) z (IsLocalRing.closedPoint k))
      · rintro rfl
        exact ⟨_,rfl⟩
    exact eq ▸ e.left.isClosedMap.isClosed_range
  let h := coheight_of_closedPoint C hc
  let Q := cartierPoint C x h
  have hq : cartierDegree C.structureMap Q = 1 := cartierPoint_degree C x h
  refine ⟨PicFieldTwists.bundle C (d • Q),
    (CurveDegree.normalComparison C _ (d • Q) (Iso.refl _)).trans ?_⟩
  unfold cartierDegree at *
  rw [cartierDegree_eq_cycleDegree] at hq ⊢
  rw [map_zsmul,map_zsmul,hq,smul_eq_mul,_root_.mul_one]

theorem jacobian : Specs.GeoVolumeTwo.PicJac.jacobian.{u} := by
  intro k _ _ X hx e
  obtain ⟨P,G,R,mul,_,sep,_,strata⟩ := PicCurve.represents hx e
  obtain ⟨J,j,hj⟩ := strata 0
  obtain ⟨Gj,hmon⟩ := zeroGroup hx R mul hj
  have sh (d : ℕ) (D : SchemeOverRing k) (i : D ⟶ P)
      (hi : Stratum R d i) (L : LineBundle X.left) (hl : lineBundleDegree X.hom L = d) :
      ∃ t : J ≅ D, ∀ (T : SchemeOverRing k) (f : T ⟶ J),
        R.classify T (f ≫ t.hom ≫ i) = translate (R.classify T (f ≫ j)) L := by
    refine shift R hj hi L (fun T => PicAtlasGlue.translate_bijective RigidPic.groups e T L)
      (fun a f => PicCurve.pull_translate a L f) ?_
    intro T a
    rw [← hl]
    exact shift_degree hx a L (PicCurve.pull_translate a L)
  let g := genus X.hom
  obtain ⟨D,i,hi⟩ := strata g
  obtain ⟨L,hl⟩ := markedTwist hx e g
  obtain ⟨t,_⟩ := sh g D i hi L hl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hp,hg⟩ := abelMap hx R sep g le_rfl i hi LineMaps.cartier
  have av := geometry t
  have hgJ := av.2
  have hI := GeometricallyIntegral.isIntegral_of_subsingleton J.hom
  obtain ⟨sm,comm,pr⟩ := MOD01.structureTheorem J av
  exact ⟨P,G,R,mul,sep,strata,J,Gj,j,hmon,hj,inferInstance,component hj,av,sm,comm,pr,
    fun d _ => sh d,fun K _ _ _ => extension R j hj K⟩

end GeoVolumeTwo.PicJac
