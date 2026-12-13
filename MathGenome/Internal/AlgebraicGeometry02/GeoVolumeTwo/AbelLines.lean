import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BundleLinearSections
import Mathlib.RingTheory.OrzechProperty
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperConstants
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatHigherImageBaseChange
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.AbelLines
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProjBundle
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveRR

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.AbelLines Specs.GeoVolumeTwo.PicCurve
open Specs.GeoVolumeTwo.PicOpen (Hyp)
open Specs.GeoVolumeTwo.ProjBundle Specs.GeoVolumeTwo.LineMaps
open SchemeFoundations.ProjectiveMorphismCalculus
open SchemeFoundations.LineBundles (trivialLineBundle)
open Specs.GeoVolumeTwo.CurveCoh
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Scheme.Modules
open private pushforwardRestrictComparison from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations

universe u
noncomputable section
namespace GeoVolumeTwo.AbelLines
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {X : SchemeOverRing k}
  {e : Over.mk (𝟙 _) ⟶ X} {S T : SchemeOverRing k} {d : ℕ}

lemma degreePull (A : Pair e S) (ha : OfDegree (classOfPair A) d) (f : T ⟶ S) :
    OfDegree (classOfPair (pullPair f A)) d := by
  rw [← (PicFunctor.onPairs f A A).1]
  intro K _ _ _ g B hB
  exact ha K (g ≫ f) B (hB.trans (PicFunctor.functorial f g _).2.symm)

open PicOpen (test)

lemma geometric (hx : Hyp X) (large : Large X d) {K : Type u} [Field K] [IsAlgClosed K]
    [Algebra k K] (L : LineBundle (space X (test k K)))
    (hd : lineBundleDegree (k := K) (proj X (test k K)) L = d) :
    cohomologyDimension (k := K) (proj X (test k K)) L.val 0 = d + 1 - genus X.hom ∧
    ∀ q : ℕ, q ≠ 0 → cohomologyDimension (k := K) (proj X (test k K)) L.val q = 0 := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let p := pullback.snd X.hom g
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  have hi := hx.2.2.2
  have hI : IsIntegral (pullback X.hom g) :=
    GeometricallyIntegral.isIntegral_of_subsingleton p
  have hP := classicallyProjective_baseChange (IsPullback.of_hasPullback X.hom g) hx.2.2.1
  have dimY := PicOpen.curveDim p
  have sm := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨_,_,_,_,_,hg,_⟩ := CurveRR.fibre (K := K) X.hom (trivialLineBundle X.left)
    hI sm hP dimY
  change genus X.hom = genus p at hg
  change lineBundleDegree p L = d at hd
  unfold Large at large
  have hv := CurveRR.vanishing p hP dimY L (by omega)
  have h1 : cohomologyDimension p L.val 1 = 0 := Module.finrank_zero_of_subsingleton
  constructor
  · have rr := CurveRR.riemannRoch p hP dimY L
    change cohomologyDimension p L.val 0 = _
    omega
  · intro q hq
    by_cases h : q = 1
    · subst q
      exact h1
    exact PicOpen.high hx L q (by omega)

variable [IsAlgClosed k] {R : Type u} [CommRing R] [Algebra k R]

lemma goodAt (hx : Hyp X) (large : Large X d) (A : Pair e (test k R))
    (ha : OfDegree (classOfPair A) d)
    (hd : Dimensions (A := CommRingCat.of R) (proj X (test k R)) A.line.val)
    (s : PrimeSpectrum R) :
    good (A := CommRingCat.of R) (proj X (test k R)) A.line.val (d + 1 - genus X.hom) s := by
  let F := s.asIdeal.ResidueField
  let K := AlgebraicClosure F
  let u := Spec.map (CommRingCat.ofHom (algebraMap F K))
  let v := Spec.map (CommRingCat.ofHom (algebraMap R F))
  obtain ⟨φ,hφ⟩ := Spec.map_surjective ((u ≫ v) ≫ (test k R).hom)
  let := φ.hom.toAlgebra
  let g : FieldPoint (test k R) K := Over.homMk (u ≫ v) hφ.symm
  let x := IsLocalRing.closedPoint K
  have hg : g.left x = s := by
    have hm : v (u x) ∈ Set.range (PrimeSpectrum.comap (algebraMap R F)) := ⟨u x,rfl⟩
    rw [PrimeSpectrum.residueField_comap] at hm
    exact hm
  have h := geometric hx large (pullPair g A).line
    (ha K g _ (PicFunctor.onPairs g A A).1.symm)
  rw [← hg]
  exact ⟨(PicOpen.fieldDim A hd g x 0).trans h.1,
    fun q hq => (PicOpen.fieldDim A hd g x q).trans (h.2 q hq)⟩

def RankAt {Y : Scheme.{u}} (M : Y.Modules) (r : ℕ) (x : Y) :=
  ∃ W : Y.Opens, x ∈ W ∧ Nonempty (M.restrict W.ι ≅ Free W.toScheme r)

lemma rankOpen (A : Pair e S) (f : T ⟶ S) [IsOpenImmersion f.left] (z : T.left)
    {r : ℕ} (hn : RankAt (V (pullPair f A)) r z) : RankAt (V A) r (f.left z) := by
  have sq := HilbFunctor.changeSquare X f
  have oi : IsOpenImmersion (Hilb.change X f) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  let i : (V A).restrict f.left ≅ V (pullPair f A) :=
    (pushforwardRestrictComparison sq.flip).app A.line.val ≪≫
    (pushforward (proj X T)).mapIso ((restrictFunctorIsoPullback _).app _)
  obtain ⟨W,hw,⟨a⟩⟩ := hn
  let b := f.left.isoImage W
  refine ⟨f.left ''ᵁ W,⟨z,hw,rfl⟩,⟨?_⟩⟩
  exact (restrictFunctorCongr (f.left.isoImage_inv_ι W)).symm.app (V A) ≪≫
    (restrictFunctorComp b.inv (W.ι ≫ f.left)).app _ ≪≫
    (restrictFunctor b.inv).mapIso ((restrictFunctorComp W.ι f.left).app _ ≪≫
      (restrictFunctor W.ι).mapIso i ≪≫ a) ≪≫
    (restrictFunctorIsoPullback b.inv).app _ ≪≫
    SheafOfModules.pullbackObjFreeIso b.inv.toRingCatSheafHom (ULift.{u} (Fin r))

lemma affineRank (hx : Hyp X) (large : Large X d) (A : Pair e (test k R))
    (ha : OfDegree (classOfPair A) d) :
    IsLocallyFreeOfRank (V A) (d + 1 - genus X.hom) := by
  intro s
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  obtain ⟨_,_,_,_,_,_,_,sec,_,hd⟩ := CurveCoh.curve X ⟨⟨hx.1,hs⟩,hx.2.2.1⟩ hx.2.2.2 R A.line
  obtain ⟨c,hc,_,_,_,_,hs'⟩ := sec _ s (goodAt hx large A ha hd s)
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
  change RankAt (V A) _ s
  rw [← hy]
  exact rankOpen A f y ((hs' D).1 y)

lemma rank (hx : Hyp X) (large : Large X d) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d) :
    IsLocallyFreeOfRank (V A) (d + 1 - genus X.hom) := by
  intro x
  obtain ⟨i,y,rfl⟩ := S.left.affineCover.exists_eq x
  let j := (S.left.affineCover.X i).isoSpec
  let q := j.inv ≫ S.left.affineCover.f i
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (q ≫ S.hom)
  let := φ.hom.toAlgebra
  let B := Γ(S.left.affineCover.X i, ⊤)
  let f : test k B ⟶ S := Over.homMk q hφ.symm
  have oi : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion q)
  have he : f.left (j.hom y) = S.left.affineCover.f i y := by
    change q (j.hom y) = _
    simp [q, ← Scheme.Hom.comp_apply]
  change RankAt (V A) _ _
  rw [← he]
  exact rankOpen A f _ (affineRank hx large (pullPair f A) (degreePull A ha f) _)

open Specs.SchemeFoundations.HigherImageBaseChangeMap (comparisonValueOnSquare)
open Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open SchemeFoundations.HigherImageBaseChangeMap (transitivity openRestriction)
open private comparisonPaste isIsoOfOpenPullbacks from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatHigherImageBaseChange

lemma transportBC {Y Z U W : Scheme.{u}} {a a' : Z ⟶ Y} {b : Z ⟶ W}
    {p : Y ⟶ U} {g g' : W ⟶ U} (ea : a = a') (eg : g = g')
    (h : IsPullback a b p g) (h' : IsPullback a' b p g') (q : ℕ) (M : Y.Modules)
    (hi : IsIso (comparisonValueOnSquare h q M)) :
    IsIso (comparisonValueOnSquare h' q M) := by
  subst a' g'
  exact hi

lemma affineBC (hx : Hyp X) (large : Large X d) (A : Pair e (test k R))
    (ha : OfDegree (classOfPair A) d) (f : T ⟶ test k R) (q : ℕ) :
    IsIso (comparisonValueOnSquare (HilbFunctor.changeSquare X f) q A.line.val) := by
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  obtain ⟨_,_,⟨B,_,_,M,⟨i⟩,P,_,_,rfl,univ⟩,_,_,hc,_,_,_,hd⟩ :=
    CurveCoh.curve X ⟨⟨hx.1,hs⟩,hx.2.2.1⟩ hx.2.2.2 R A.line
  let t := CurveCoh.stageExtension X B
  have sq := HilbFunctor.changeSquare X f
  have hg := fun s => (hc _ s).mp (goodAt hx large A ha hd s)
  have hi := univ _ f.left (sq.paste_horiz t.cartesian) (fun x => hg _) q
  have ht : IsIso (comparisonValueOnSquare t.cartesian q M.val) := by
    have he : IsPullback t.projection t.structureMap
        (pullback.snd X.hom (Specs.GeoVolumeTwo.MODA02.baseMap B))
        (𝟙 _ ≫ Spec.map (CommRingCat.ofHom B.val.toRingHom)) := by
      rw [Category.id_comp]
      exact t.cartesian
    have h := univ _ (𝟙 _) he hg q
    exact transportBC rfl (Category.id_comp _) he t.cartesian q M.val h
  rw [comparisonPaste transitivity t.cartesian sq, isIso_comp_left_iff,
    isIso_comp_left_iff, isIso_comp_right_iff] at hi
  have h := SchemeFoundations.HigherImageBaseChangeMap.naturality sq q i.hom
  unfold SchemeFoundations.HigherImageBaseChangeMap.comparison at h
  have hi' : IsIso (comparisonValueOnSquare sq q
      ((modulePullback (Specs.GeoVolumeTwo.MODA02.change X B)).obj M.val)) := hi
  have h' := (isIso_comp_left_iff _ _).mp
    (show IsIso ((modulePullback f.left).map ((higherDirectImageValue _ q).map i.hom) ≫
      comparisonValueOnSquare sq q A.line.val) by
        rw [h]
        infer_instance)
  exact h'

lemma higherBC (hx : Hyp X) (large : Large X d) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d) (f : T ⟶ S) (q : ℕ) :
    IsIso (comparisonValueOnSquare (HilbFunctor.changeSquare X f) q A.line.val) := by
  apply isIsoOfOpenPullbacks
  intro x
  obtain ⟨i,y,hy⟩ := S.left.affineCover.exists_eq (f.left x)
  let j := (S.left.affineCover.X i).isoSpec
  let a := j.inv ≫ S.left.affineCover.f i
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (a ≫ S.hom)
  let := φ.hom.toAlgebra
  let B := Γ(S.left.affineCover.X i, ⊤)
  let g : test k B ⟶ S := Over.homMk a hφ.symm
  have oi : IsOpenImmersion g.left := inferInstanceAs (IsOpenImmersion a)
  let W := f.left ⁻¹ᵁ g.left.opensRange
  have hxW : x ∈ W := by
    refine ⟨j.hom y,?_⟩
    change a (j.hom y) = _
    simp [a, ← Scheme.Hom.comp_apply, hy]
  let U : SchemeOverRing k := Over.mk (W.ι ≫ T.hom)
  let r : U ⟶ T := Over.homMk W.ι rfl
  have oir : IsOpenImmersion r.left := inferInstanceAs (IsOpenImmersion W.ι)
  have sub : Set.range (r.left ≫ f.left) ⊆ Set.range g.left := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  let b : U ⟶ test k B := Over.homMk (IsOpenImmersion.lift g.left _ sub)
    (by rw [← Over.w g,← Category.assoc,IsOpenImmersion.lift_fac,Category.assoc,Over.w,Over.w])
  have hb : b ≫ g = r ≫ f := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨U.left,r.left,oir,⟨⟨x,hxW⟩,rfl⟩,?_⟩
  have hs := HilbFunctor.changeSquare X g
  have ht := HilbFunctor.changeSquare X b
  have hf := HilbFunctor.changeSquare X f
  have hr := HilbFunctor.changeSquare X r
  have hi := affineBC hx large (pullPair g A) (degreePull A ha g) b q
  have hi' : IsIso (comparisonValueOnSquare ht q
      ((Scheme.Modules.pullback (Hilb.change X g)).obj A.line.val)) := hi
  have ho := openRestriction hs q A.line.val
  have hp : IsIso (comparisonValueOnSquare (ht.paste_horiz hs) q A.line.val) := by
    rw [comparisonPaste transitivity hs ht]
    infer_instance
  have hp' : IsIso (comparisonValueOnSquare (hr.paste_horiz hf) q A.line.val) := by
    exact transportBC (by rw [← HilbFunctor.changeComp, hb, HilbFunctor.changeComp])
      (congrArg Over.Hom.left hb) _ _ q _ hp
  have hh := openRestriction hr q ((modulePullback (Hilb.change X f)).obj A.line.val)
  rw [comparisonPaste transitivity hf hr, isIso_comp_left_iff,
    isIso_comp_right_iff] at hp'
  exact hp'

open private local_unit_isIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private pullbackUnitIso_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.LineBundles (pullbackUnitIso pullbackSection)
open SchemeFoundations.LineBundleSpecs (unit)

lemma unitFree (hx : Hyp X) (S : SchemeOverRing k) (r : ℕ) :
    IsIso ((pullbackPushforwardAdjunction (proj X S)).unit.app (Free S.left r)) := by
  let p := proj X S
  let a := pullbackPushforwardAdjunction p
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hi := hx.2.2.2
  have hc : IsIso p.c := ProperConstants.universal X.hom S.hom
  have hu : IsIso (a.unit.app (unit S.left)) := by
    rw [← isIso_comp_right_iff _ ((pushforward p).map (pullbackUnitIso p).hom)]
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro W
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have eq : (fun x : Γ(S.left,W) => (pullbackUnitIso p).hom.app (p ⁻¹ᵁ W)
        (pullbackSection (M := unit S.left) p x)) = (fun x => p.app W x) :=
      funext (fun x => pullbackUnitIso_section p W x)
    have hw : IsIso (p.app W) := inferInstanceAs (IsIso (p.c.app (Opposite.op W)))
    exact (congrArg Function.Bijective eq).mpr (ConcreteCategory.bijective_of_isIso (p.app W))
  let I := ULift.{u} (Fin r)
  let K := Discrete.functor (fun _ : I => unit S.left)
  have wi : IsIso (Functor.whiskerLeft K a.unit) :=
    by
      have : ∀ j, IsIso ((Functor.whiskerLeft K a.unit).app j) := fun _ => hu
      exact NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit K a.unit
    (SheafOfModules.freeCofan I) (SheafOfModules.isColimitFreeCofan I)

lemma unitBundle (hx : Hyp X) (S : SchemeOverRing k) (E : S.left.Modules)
    (he : IsFiniteLocallyFree E) :
    IsIso ((pullbackPushforwardAdjunction (proj X S)).unit.app E) := by
  apply isIsoOfOpenPullbacks
  intro x
  obtain ⟨U,hxU,r,⟨a⟩⟩ := he x
  let T : SchemeOverRing k := Over.mk (U.ι ≫ S.hom)
  let f : T ⟶ S := Over.homMk U.ι rfl
  have oi : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion U.ι)
  have sq := HilbFunctor.changeSquare X f
  have oj : IsOpenImmersion (Hilb.change X f) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  refine ⟨T.left,f.left,oi,⟨⟨x,hxU⟩,rfl⟩,local_unit_isIso sq.flip E ?_⟩
  let i := ((restrictFunctorIsoPullback U.ι).app E).symm ≪≫ a
  let adj := pullbackPushforwardAdjunction (proj X T)
  have hi := unitFree hx T r
  have eq := adj.unit.naturality i.hom
  have hi' : IsIso (adj.unit.app (SheafOfModules.free (R := U.toScheme.ringCatSheaf)
      (ULift.{u} (Fin r)))) := hi
  exact IsIso.of_isIso_fac_right eq.symm

open private assemble_surj assemble inc from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BundleLinearSections

def onOpen {Y : Scheme.{u}} {M N : Y.Modules} (f : M ⟶ N) (U : Y.Opens) :
    Γ(M,U) →ₗ[Γ(Y,U)] Γ(N,U) where
  toFun := f.app U
  map_add' := map_add (f.app U).hom
  map_smul' := fun a x => f.app_smul a x

lemma finiteFreeSections {Y : Scheme.{u}} (n : ℕ) (U : Y.Opens) :
    Module.Finite Γ(Y,U) Γ(Free Y (n+1),U) := by
  let l : (Fin (n+1) → Γ(Y,U)) →ₗ[Γ(Y,U)] Γ(Free Y (n+1),U) :=
    ∑ i : Fin (n+1), (onOpen (inc Y i) U).comp (LinearMap.proj i)
  apply Module.Finite.of_surjective l
  intro s
  obtain ⟨a,ha⟩ := assemble_surj n U s
  refine ⟨a,?_⟩
  simpa only [l, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    assemble, onOpen, LinearMap.coe_mk, AddHom.coe_mk] using! ha

lemma hopf {Y : Scheme.{u}} {E : Y.Modules} {r : ℕ} (he : IsLocallyFreeOfRank E (r+1))
    (v : E ⟶ E) [IsSplitEpi v] : IsIso v := by
  apply isIsoOfOpenPullbacks
  intro x
  obtain ⟨U,hx,⟨a⟩⟩ := he x
  refine ⟨_,U.ι,inferInstance,⟨⟨x,hx⟩,rfl⟩,?_⟩
  let i := ((restrictFunctorIsoPullback U.ι).app E).symm ≪≫ a
  let w := i.inv ≫ (modulePullback U.ι).map v ≫ i.hom
  have hw : IsSplitEpi w := by unfold w; infer_instance
  have hi : IsIso w := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro W
    have h := finiteFreeSections r W
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    apply OrzechProperty.bijective_of_surjective_endomorphism (onOpen w W)
    intro s
    exact ⟨(section_ w).app W s, congrArg (fun t => t.app W s) (IsSplitEpi.id w)⟩
  unfold w at hi
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at hi
  exact hi

lemma splitRight {C : Type*} [Category* C] {L M N : C} (a : L ⟶ M) (b : M ⟶ N)
    (h : IsSplitEpi (a ≫ b)) : IsSplitEpi b :=
  IsSplitEpi.mk' ⟨section_ (a ≫ b) ≫ a, by rw [Category.assoc, IsSplitEpi.id]⟩

lemma splitChange {Y Z B D : Scheme.{u}} {p : Y ⟶ B} {a : Z ⟶ Y} {b : Z ⟶ D}
    {g : D ⟶ B} (sq : IsPullback a b p g) (M : Y.Modules)
    (hi : IsIso (comparisonValueOnSquare sq 0 M)) :
    IsSplitEpi ((pushforward b).map ((modulePullback a).map
      ((pullbackPushforwardAdjunction p).counit.app M))) := by
  let adj := pullbackPushforwardAdjunction p
  let v := adj.counit.app M
  have hv : IsSplitEpi ((pushforward p).map v) :=
    IsSplitEpi.mk' ⟨adj.unit.app _, adj.right_triangle_components M⟩
  have transfer {X S : Scheme.{u}} (p : X ⟶ S) {L N : X.Modules} (i : L ⟶ N) :
      IsSplitEpi ((pushforward p).map i) ↔ IsSplitEpi ((higherDirectImageValue p 0).map i) := by
    let e := (pushforward p).rightDerivedZeroIsoSelf
    constructor
    · intro h
      have eq : (higherDirectImageValue p 0).map i = e.hom.app L ≫
          (pushforward p).map i ≫ e.inv.app N := by
        rw [← Category.assoc, ← e.hom.naturality, Category.assoc, e.hom_inv_id_app, Category.comp_id]
        rfl
      rw [eq]
      infer_instance
    · intro h
      have eq : (pushforward p).map i = e.inv.app L ≫
          (higherDirectImageValue p 0).map i ≫ e.hom.app N := by
        exact (e.inv.naturality_assoc i (e.hom.app N)).symm.trans
          (by rw [e.inv_hom_id_app, Category.comp_id]) |>.symm
      rw [eq]
      infer_instance
  have hv' := (transfer p v).mp hv
  apply (transfer b _).mpr
  have eq := SchemeFoundations.HigherImageBaseChangeMap.naturality sq 0 v
  unfold SchemeFoundations.HigherImageBaseChangeMap.comparison at eq
  apply splitRight (comparisonValueOnSquare sq 0 _)
  erw [← eq]
  change IsSplitEpi ((Scheme.Modules.pullback g).map ((higherDirectImageValue p 0).map v) ≫
    comparisonValueOnSquare sq 0 M)
  infer_instance

lemma finiteOfRank {Y : Scheme.{u}} {E : Y.Modules} {r : ℕ} (he : IsLocallyFreeOfRank E r) :
    IsFiniteLocallyFree E := by
  intro x
  obtain ⟨U,hx,i⟩ := he x
  exact ⟨U,hx,r,i⟩

theorem sections : Specs.GeoVolumeTwo.AbelLines.sections.{u} := by
  intro k _ _ X hx e S A d large ha
  refine ⟨rank hx large A ha,?_⟩
  intro T f
  let sq := HilbFunctor.changeSquare X f
  have hi := higherBC hx large A ha f 0
  let i : (modulePullback f.left).obj (V A) ≅ V (pullPair f A) :=
    (modulePullback f.left).mapIso ((pushforward (proj X S)).rightDerivedZeroIsoSelf.symm.app _) ≪≫
    asIso (comparisonValueOnSquare sq 0 A.line.val) ≪≫
    (pushforward (proj X T)).rightDerivedZeroIsoSelf.app _
  have hr := rank hx large (pullPair f A) (degreePull A ha f)
  have hp : d + 1 - genus X.hom = (d - genus X.hom) + 1 := by unfold Large at large; omega
  rw [hp] at hr
  have he : IsFiniteLocallyFree ((modulePullback f.left).obj (V A)) := by
    intro x
    obtain ⟨W,hw,n,⟨b⟩⟩ := finiteOfRank hr x
    exact ⟨W,hw,n,⟨(restrictFunctor W.ι).mapIso i ≪≫ b⟩⟩
  have hu := unitBundle hx T _ he
  have hs := splitChange sq A.line.val hi
  have hs' : IsSplitEpi ((pushforward (proj X T)).map
      ((modulePullback (testMap X f)).map
        ((pullbackPushforwardAdjunction (proj X S)).counit.app A.line.val))) := hs
  have hc : IsSplitEpi (comparison A f) := by
    unfold comparison evaluate
    rw [Adjunction.homEquiv_unit]
    simp only [Functor.map_comp]
    infer_instance
  have h := hopf hr (i.inv ≫ comparison A f)
  exact IsIso.of_isIso_comp_left i.inv _

open SchemeFoundations.LineBundles (dualLineBundle pullbackLineBundle dualIsLineBundle
  tensorLineBundle tensorMap pullbackPic pullbackPicClass_comp pullbackPicClass_id tensorSymmetry)
open private tensorRight tensorRightComp tensorRightCongr tensorRightUnit from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness

variable {Y : Scheme.{u}}

def twistEquivalence (L : LineBundle Y) : Y.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (tensorRight (dual L.val)) (tensorRight L.val)
    (tensorRightComp _ _ ≪≫ tensorRightCongr (tensorSymmetry _ _ ≪≫ evaluationIso L) ≪≫
      tensorRightUnit _).symm
    (tensorRightComp _ _ ≪≫ tensorRightCongr (evaluationIso L) ≪≫ tensorRightUnit _)

def equation (L N : LineBundle Y) (v : N.val ⟶ L.val) :
    (tensorLineBundle N (dualLineBundle L)).val ⟶ unit Y :=
  (twistEquivalence L).functor.map v ≫ (evaluationIso L).hom

def Presents (L N : LineBundle Y) (v : N.val ⟶ L.val) (D : EffectiveCartier Y) : Prop :=
  ∃ hi : ∀ W, Function.Injective ((equation L N v).app W),
    Defines ⟨tensorLineBundle N (dualLineBundle L),equation L N v,hi⟩ D

lemma presentsIso (h : cartier.{u}) (L N : LineBundle Y) (v : N.val ⟶ L.val)
    (s : RegularSection Y) (D : EffectiveCartier Y) (hs : Defines s D) :
    Presents L N v D ↔ ∃ i : (twistEquivalence L).functor.obj N.val ≅ s.M.val,
      i.hom ≫ s.eval = equation L N v := by
  constructor
  · rintro ⟨inj,hd⟩
    exact ((h _).2.2 _ _ _ _ hd hs).mp rfl
  · rintro ⟨i,hi⟩
    have inj (W : Y.Opens) : Function.Injective ((equation L N v).app W) := by
      rw [← hi]
      exact (s.inj W).comp (ConcreteCategory.bijective_of_isIso (i.hom.app W)).1
    refine ⟨inj,fun U a => (hs U a).trans ?_⟩
    constructor
    · rintro ⟨m,rfl⟩
      refine ⟨i.inv.app U.1 m,?_⟩
      change (i.inv ≫ equation L N v).app U.1 m = _
      rw [← hi,Iso.inv_hom_id_assoc]
    · rintro ⟨m,hm⟩
      refine ⟨i.hom.app U.1 m,?_⟩
      change (i.hom ≫ s.eval).app U.1 m = _
      rw [hi]
      exact hm

lemma presentationUnique (h : cartier.{u}) (L N N' : LineBundle Y)
    (v : N.val ⟶ L.val) (v' : N'.val ⟶ L.val) (D : EffectiveCartier Y)
    (hv : Presents L N v D) (hv' : Presents L N' v' D) :
    ∃ i : N.val ≅ N'.val, i.hom ≫ v' = v := by
  obtain ⟨hi,hd⟩ := hv'
  obtain ⟨j,hj⟩ := (presentsIso h L N v _ _ hd).mp hv
  let F := (twistEquivalence L).functor
  let i := F.preimageIso (X := N.val) (Y := N'.val) j
  refine ⟨i,F.map_injective ?_⟩
  rw [Functor.map_comp, show F.map i.hom = j.hom from F.map_preimage _]
  apply (cancel_mono (evaluationIso L).hom).mp
  rw [Category.assoc]
  exact hj

lemma presentationExists (h : cartier.{u}) (A : Pair e T)
    (D : Divisor.Family X (some d) T)
    (hd : lineClass e T (Divisor.twist X h dualIsLineBundle D) = classOfPair A) :
    ∃ (N : LineBundle T.left) (v : (modulePullback (proj X T)).obj N.val ⟶ A.line.val),
      Presents A.line (pullbackLineBundle (proj X T) N) v (Divisor.effective X D) := by
  let s := Divisor.presentation X h D
  let P := pullbackLineBundle (mark e T) (Divisor.twist X h dualIsLineBundle D)
  let N := dualLineBundle P
  let B := pullbackLineBundle (proj X T) N
  let F := (twistEquivalence A.line).functor
  have eq := congrArg PicFunctor.forgetFrame hd
  rw [PicFunctor.forget_lineClass] at eq
  change (picClass s.M)⁻¹ * picClass B = picClass A.line at eq
  have he : picClass (tensorLineBundle B (dualLineBundle A.line)) = picClass s.M := by
    change picClass B * (picClass A.line)⁻¹ = _
    rw [← eq, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  obtain ⟨j⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := tensorLineBundle B (dualLineBundle A.line)) (b := s.M) he
  let t : F.obj B.val ⟶ F.obj A.line.val := j.hom ≫ s.eval ≫ (evaluationIso A.line).inv
  refine ⟨N,F.preimage t,(presentsIso h A.line B _ s _ (DivFamilies.canonical X h D)).mpr ⟨j,?_⟩⟩
  change _ = F.map (F.preimage t) ≫ _
  rw [Functor.map_preimage]
  simp [t]

lemma presentationClass (h : cartier.{u}) (A : Pair e T) (N : LineBundle T.left)
    (v : (modulePullback (proj X T)).obj N.val ⟶ A.line.val)
    (D : Divisor.Family X (some d) T)
    (hv : Presents A.line (pullbackLineBundle (proj X T) N) v (Divisor.effective X D)) :
    lineClass e T (Divisor.twist X h dualIsLineBundle D) = classOfPair A := by
  let s := Divisor.presentation X h D
  let B := pullbackLineBundle (proj X T) N
  obtain ⟨j,_⟩ := (presentsIso h A.line B v s _ (DivFamilies.canonical X h D)).mp hv
  have he : picClass s.M = pullbackPic (proj X T) (picClass N) * (picClass A.line)⁻¹ :=
    Quotient.sound (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
      (a := s.M) (b := tensorLineBundle B (dualLineBundle A.line)) ⟨j.symm⟩
  have frame : pullbackPic (mark e T) (picClass A.line) = 1 :=
    Quotient.sound (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
      (a := pullbackLineBundle (mark e T) A.line) (b := trivialLineBundle _) ⟨A.frame⟩
  have retract : pullbackPic (mark e T) (pullbackPic (proj X T) (picClass N)) = picClass N :=
    (pullbackPicClass_comp (mark e T) (proj X T) (picClass N)).symm.trans
      (by rw [mark_proj, pullbackPicClass_id])
  apply PicFunctor.forget_injective
  rw [PicFunctor.forget_lineClass]
  change (picClass s.M)⁻¹ *
    pullbackPic (proj X T) (pullbackPic (mark e T) (picClass s.M)⁻¹)⁻¹ = picClass A.line
  rw [he, map_inv (pullbackPic (mark e T)), inv_inv, map_mul, retract, map_inv, frame, inv_one,
    mul_one, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

open private euler_congr from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch

lemma existsDivisor (hx : Hyp X) (h : cartier.{u}) (A : Pair e T)
    (ha : OfDegree (classOfPair A) d) (N : LineBundle T.left)
    (v : (modulePullback (proj X T)).obj N.val ⟶ A.line.val)
    (hv : PicOpen.FibreNonzero
      (tensorLineBundle (pullbackLineBundle (proj X T) N) (dualLineBundle A.line))
      (equation A.line (pullbackLineBundle (proj X T) N) v)) :
    ∃ D : Divisor.Family X (some d) T,
      Presents A.line (pullbackLineBundle (proj X T) N) v (Divisor.effective X D) := by
  let M := tensorLineBundle (pullbackLineBundle (proj X T) N) (dualLineBundle A.line)
  let w := equation A.line (pullbackLineBundle (proj X T) N) v
  let s : RegularSection (space X T) := ⟨M,w,PicOpen.section_inj hx M w hv⟩
  obtain ⟨I,hs,_⟩ := (h _).1 s
  have hi : Divisor.Relative X I.val := by
    intro U f
    exact PicOpen.effective_of_injective h (testMap X f) s I hs
      (PicOpen.section_inj hx _ _ (PicOpen.after_change s hv f))
  refine ⟨⟨I.val,hi,?_⟩,s.inj,hs⟩
  intro n hn
  cases hn
  intro K _ _ b
  obtain ⟨φ,rfl⟩ := Spec.map_surjective b
  let := φ.hom.toAlgebra
  intro f
  let p := pullback.snd X.hom (Spec.map φ)
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hr := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  have hg := hx.2.2.2
  have hI := GeometricallyIntegral.isIntegral_of_subsingleton p
  have hc : IsIntegralCurve p := ⟨hI,inferInstance,inferInstance,PicOpen.curveDim p⟩
  obtain ⟨inj,hw⟩ := PicOpen.pull_defines h (testMap X f) s I hs (hi f)
  let t : RegularSection (space X (test k K)) :=
    ⟨pullbackLineBundle (testMap X f) s.M,PicOpen.pulled (testMap X f) s,inj⟩
  have ht := (CurveDegree.sectionLength p hc t _ hw (dualIsLineBundle _ _ t.M.property)).2
  have he : picClass (dualLineBundle t.M) = picClass (pullPair f A).line :=
    PicOpen.fibreClass PicOpen.fieldTrivial f A N
  obtain ⟨i⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := dualLineBundle t.M) (b := (pullPair f A).line) he
  have de : lineBundleDegree p (dualLineBundle t.M) = lineBundleDegree p (pullPair f A).line :=
    congrArg (fun z : ℤ => z - _) (euler_congr p i)
  exact Int.ofNat_injective (ht.symm.trans (de.trans (ha K f _ (PicFunctor.onPairs f A A).1.symm)))

lemma lineFinite (L : LineBundle Y) : IsFiniteLocallyFree L.val := by
  intro x
  obtain ⟨U,hx,⟨a⟩⟩ := L.property x
  exact ⟨U,hx,1,⟨a ≪≫ (coproductUniqueIso
    (fun _ : ULift.{u} (Fin 1) => SheafOfModules.unit U.toScheme.ringCatSheaf)).symm⟩⟩

lemma fromBase (hx : Hyp X) (T : SchemeOverRing k) (L N : LineBundle T.left)
    (j : (modulePullback (proj X T)).obj L.val ≅ (modulePullback (proj X T)).obj N.val) :
    ∃ i : L.val ≅ N.val, (modulePullback (proj X T)).map i.hom = j.hom := by
  let p := proj X T
  let a := pullbackPushforwardAdjunction p
  have hl : IsIso (a.unit.app L.val) := unitBundle hx T _ (lineFinite L)
  have hn : IsIso (a.unit.app N.val) := unitBundle hx T _ (lineFinite N)
  let i := asIso (a.unit.app L.val) ≪≫ (pushforward p).mapIso j ≪≫ (asIso (a.unit.app N.val)).symm
  refine ⟨i,(a.homEquiv _ _).injective ?_⟩
  change a.homEquiv _ _ ((Scheme.Modules.pullback p).map i.hom) = _
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  change a.unit.app L.val ≫ (Scheme.Modules.pullback p ⋙ pushforward p).map i.hom = _
  rw [← a.unit.naturality]
  change i.hom ≫ a.unit.app N.val = _
  simp [i]

lemma cutsUnique (hx : Hyp X) (h : cartier.{u}) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d) (large : Large X d)
    (R : Over S.left) (B C : SubLine ((modulePullback R.hom).obj (V A)))
    (D : Divisor.Family X (some d) (base (S := S) R))
    (hb : Cuts A R B D) (hc : Cuts A R C D) :
    ∃ i : B.L.val ≅ C.L.val, i.hom ≫ C.i = B.i := by
  let f := arrow (S := S) R
  let T := base (S := S) R
  let p := proj X T
  let P := pullPair f A
  obtain ⟨j,hj⟩ := presentationUnique h P.line (pullbackLineBundle p B.L)
    (pullbackLineBundle p C.L) ((modulePullback p).map B.i ≫ evaluate A f)
    ((modulePullback p).map C.i ≫ evaluate A f) (Divisor.effective X D) hb hc
  obtain ⟨i,hi⟩ := fromBase hx T B.L C.L j
  have iso := (sections hx A d large ha).2 f
  refine ⟨i,(cancel_mono (comparison A f)).mp ?_⟩
  unfold comparison
  rw [← Adjunction.homEquiv_naturality_left,← Adjunction.homEquiv_naturality_left,
    Functor.map_comp,Category.assoc]
  erw [hi,hj]

open SchemeFoundations.LineBundles (dualLineBundle pullbackLineBundle dualIsLineBundle tensorLineBundle tensorMap pullbackUnitIso)
open SchemeFoundations.LineBundleSpecs (unit)
local notation "pb" => Scheme.Modules.pullback
section Splitting
open SchemeFoundations.LineBundleSpecs (unit)
open SchemeFoundations.LineBundles (pullbackLineBundle pullbackUnitIso)
open private scale scale_comp scale_unit scale_pull coeff res from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
open private resolution inc from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BundleLinearSections
variable {Y Z : Scheme.{u}} {M N : Y.Modules}

lemma splitIso {C : Type*} [Category* C] {A B D E : C} (i : A ≅ B) (j : D ≅ E)
    (v : A ⟶ D) (w : B ⟶ E) (he : v ≫ j.hom = i.hom ≫ w) (hs : IsSplitMono w) :
    IsSplitMono v := by
  rw [show v = i.hom ≫ w ≫ j.inv by rw [← Category.assoc,← he,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]]
  infer_instance

lemma mapSplit (f : Z ⟶ Y) (v : M ⟶ N) (h : IsSplitMono v) :
    IsSplitMono ((pb f).map v) := by infer_instance

def Around (v : M ⟶ N) (x : Y) : Prop :=
  ∃ (Z : Scheme.{u}) (f : Z ⟶ Y), IsOpenImmersion f ∧ x ∈ Set.range f ∧
    IsSplitMono ((pb f).map v)

lemma aroundOfOpen (v : M ⟶ N) (f : Z ⟶ Y) [IsOpenImmersion f] (z : Z)
    (h : Around ((pb f).map v) z) : Around v (f z) := by
  obtain ⟨W,g,_,⟨w,rfl⟩,hs⟩ := h
  exact ⟨W,g ≫ f,inferInstance,⟨w,rfl⟩,
    splitIso ((pullbackComp g f).symm.app M) ((pullbackComp g f).symm.app N) _ _
      ((pullbackComp g f).inv.naturality v) hs⟩

lemma restrictOfAround (v : M ⟶ N) (x : Y) (h : Around v x) :
    ∃ U : Y.Opens, x ∈ U ∧ IsSplitMono ((restrictFunctor U.ι).map v) := by
  obtain ⟨W,g,_,hx,hs⟩ := h
  let U := g.opensRange
  let f := IsOpenImmersion.lift g U.ι (by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl)
  have eq : f ≫ g = U.ι := IsOpenImmersion.lift_fac _ _ _
  let a := restrictFunctorIsoPullback U.ι ≪≫ pullbackCongr eq.symm ≪≫ (pullbackComp f g).symm
  exact ⟨U,hx,splitIso (a.app _) (a.app _) _ _ (a.hom.naturality v) (mapSplit f _ hs)⟩

lemma scalarAround (i : unit Y ⟶ unit Y) {K : Type u} [Field K] (g : Spec (.of K) ⟶ Y)
    (x : Spec (.of K)) (hi : (pb g).map i ≠ 0) :
    ∃ U : Y.Opens, g x ∈ U ∧ IsIso ((pb U.ι).map i) := by
  let a := coeff i
  let U := Y.basicOpen a
  have hn : g.appTop a ≠ 0 := by
    intro hz
    apply hi
    rw [← scale_unit i,scale_pull,show g.appTop (coeff i) = 0 from hz]
    apply Scheme.Modules.hom_ext
    intro V
    ext s
    change res V 0 • s = 0
    rw [map_zero,zero_smul]
  have hm : g x ∈ U := by
    change x ∈ g ⁻¹ᵁ Y.basicOpen a
    rw [Scheme.preimage_basicOpen_top]
    have h : IsUnit (g.appTop a) :=
      (isUnit_map_iff (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv _).mp
        (isUnit_iff_ne_zero.mpr (by simpa using hn))
    rw [Scheme.basicOpen_of_isUnit _ h]
    trivial
  refine ⟨U,hm,?_⟩
  have hu : IsUnit (U.ι.appTop a) := by
    apply U.toScheme.toRingedSpace.isUnit_of_isUnit_germ
    intro z hz
    apply (Scheme.mem_basicOpen _ _ _ hz).mp
    rw [← Scheme.preimage_basicOpen_top]
    exact z.property
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  rw [← scale_unit i,scale_pull]
  exact ⟨scale _ b,scale_comp _ _ _ ((mul_comm _ _).trans hb),scale_comp _ _ _ hb⟩

variable {K : Type u} [Field K]

lemma freeAround (v : M ⟶ N) (a : M ≅ unit Y) {n : ℕ} (b : N ≅ Free Y (n+1))
    (g : Spec (.of K) ⟶ Y) (x : Spec (.of K)) (hv : (pb g).map v ≠ 0) :
    Around v (g x) := by
  have ex : ∃ j : N ⟶ unit Y, (pb g).map (a.inv ≫ v ≫ j) ≠ 0 := by
    by_contra! hn
    apply hv
    apply (cancel_epi ((pb g).map a.inv)).mp
    apply (cancel_mono ((pb g).map b.hom)).mp
    rw [comp_zero,zero_comp,← Functor.map_comp,← Functor.map_comp,Category.assoc]
    generalize he : a.inv ≫ v ≫ b.hom = w
    rw [← Category.comp_id w,← resolution Y n,Preadditive.comp_sum,Functor.map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [← he,Category.assoc,Category.assoc,← Category.assoc b.hom,
      ← Category.assoc v,← Category.assoc,Functor.map_comp,hn,zero_comp]
  obtain ⟨j,hj⟩ := ex
  obtain ⟨U,hu,hi⟩ := scalarAround _ g x hj
  rw [Functor.map_comp,Functor.map_comp,isIso_comp_left_iff] at hi
  exact ⟨_,U.ι,inferInstance,⟨⟨g x,hu⟩,rfl⟩,IsSplitMono.mk'
    ⟨(pb U.ι).map j ≫ inv ((pb U.ι).map v ≫ (pb U.ι).map j),
      by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩

lemma descendAround (v : M ⟶ N) (g : Spec (.of K) ⟶ Y) (x : Spec (.of K))
    (hv : (pb g).map v ≠ 0) (U : Y.Opens) (hu : g x ∈ U)
    (h : ∀ f : Spec (.of K) ⟶ U.toScheme, (pb f).map ((pb U.ι).map v) ≠ 0 →
      Around ((pb U.ι).map v) (f x)) : Around v (g x) := by
  have sub : Set.range g ⊆ Set.range U.ι := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z x]
    exact ⟨⟨g x,hu⟩,rfl⟩
  let f := IsOpenImmersion.lift U.ι g sub
  have he : f ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  have hn : (pb f).map ((pb U.ι).map v) ≠ 0 := by
    rw [Ne,← PicOpen.mapZero,he]
    exact hv
  rw [← he]
  exact aroundOfOpen v U.ι (f x) (h f hn)

lemma splitAt (L : LineBundle Y) {n : ℕ} (he : IsLocallyFreeOfRank N (n+1))
    (v : L.val ⟶ N) (g : Spec (.of K) ⟶ Y) (x : Spec (.of K)) (hv : (pb g).map v ≠ 0) :
    Around v (g x) := by
  obtain ⟨U,hu,⟨b⟩⟩ := he (g x)
  apply descendAround v g x hv U hu
  intro f hf
  let L' := pullbackLineBundle U.ι L
  obtain ⟨W,hw,⟨a⟩⟩ := L'.property (f x)
  apply descendAround _ f x hf W hw
  intro r hr
  let i := ((restrictFunctorIsoPullback W.ι).app L'.val).symm ≪≫ a
  let j := ((restrictFunctorIsoPullback U.ι).app N).symm ≪≫ b
  exact freeAround _ i ((pb W.ι).mapIso j ≪≫
    SheafOfModules.pullbackObjFreeIso W.ι.toRingCatSheafHom _) r x hr

lemma splitNonzero (B : SubLine N) (g : Spec (.of K) ⟶ Y) : (pb g).map B.i ≠ 0 := by
  let x := IsLocalRing.closedPoint K
  obtain ⟨U,hu,h⟩ := B.split (g x)
  have sub : Set.range g ⊆ Set.range U.ι := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z x]
    exact ⟨⟨g x,hu⟩,rfl⟩
  let f := IsOpenImmersion.lift U.ι g sub
  have he : f ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  let a := restrictFunctorIsoPullback U.ι
  have hj : IsSplitMono ((pb U.ι).map B.i) :=
    splitIso (a.symm.app _) (a.symm.app _) _ _ (a.inv.naturality B.i) h
  have hv : IsSplitMono ((pb g).map B.i) := by
    rw [← he]
    exact splitIso ((pullbackComp f U.ι).symm.app _) ((pullbackComp f U.ι).symm.app _)
      _ _ ((pullbackComp f U.ι).inv.naturality B.i) (mapSplit f _ hj)
  intro hz
  let Z := Spec (.of K)
  obtain ⟨i⟩ := PicOpen.trivialOnPoint (pullbackLineBundle g B.L)
  have eq : 𝟙 ((pb g).obj B.L.val) = 0 := by
    apply (cancel_mono ((pb g).map B.i)).mp
    rw [zero_comp,Category.id_comp,hz]
  have ez : 𝟙 (unit Z) = 0 := by
    rw [← i.inv_hom_id,← Category.id_comp i.hom,show 𝟙 (pullbackLineBundle g B.L).val = 0 from eq,zero_comp,comp_zero]
  have : Nontrivial Γ(Z,⊤) := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact one_ne_zero (α := Γ(Z,⊤)) (congrArg (fun v : unit Z ⟶ unit Z =>
    v.app ⊤ (1 : Γ(Z,⊤))) ez)

end Splitting

def squareNat (X : SchemeOverRing k) (f : T ⟶ S) :
    pb f.left ⋙ pb (proj X T) ≅ pb (proj X S) ⋙ pb (testMap X f) :=
  pullbackComp (proj X T) f.left ≪≫
    pullbackCongr (show testMap X f ≫ proj X S = proj X T ≫ f.left from
      pullback.lift_snd _ _ _).symm ≪≫ (pullbackComp (testMap X f) (proj X S)).symm

lemma zeroTest (hx : Hyp X) (large : Large X d) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d) (f : T ⟶ S)
    {N : S.left.Modules} (v : (pb (proj X S)).obj N ⟶ A.line.val) :
    (pb (testMap X f)).map v = 0 ↔
      (pb f.left).map ((pullbackPushforwardAdjunction (proj X S)).homEquiv _ _ v) = 0 := by
  let t := testMap X f
  let p := proj X S
  let q := proj X T
  let a := pullbackPushforwardAdjunction p
  let b := pullbackPushforwardAdjunction q
  let i := a.homEquiv _ _ v
  let j := (pb f.left).map i
  have hi : (pb p).map i ≫ a.counit.app A.line.val = v := by
    exact (a.homEquiv _ _).symm_apply_apply v
  have he : (pb q).map j ≫ evaluate A f =
      (squareNat X f).hom.app N ≫ (pb t).map v := by
    change (pb f.left ⋙ pb q).map i ≫ (squareNat X f).hom.app _ ≫
      (pb t).map (a.counit.app A.line.val) = _
    rw [← Category.assoc,(squareNat X f).hom.naturality,Category.assoc]
    change _ ≫ (pb t).map ((pb p).map i) ≫ _ = _
    rw [← Functor.map_comp,hi]
  have iso := (sections hx A d large ha).2 f
  change (pb t).map v = 0 ↔ j = 0
  rw [← cancel_epi ((squareNat X f).hom.app N),comp_zero,← he,
    ← cancel_mono (comparison A f),zero_comp]
  unfold comparison
  rw [← Adjunction.homEquiv_naturality_left]
  have hz : b.homEquiv ((pb f.left).obj N) (pullPair f A).line.val 0 = 0 := by
    rw [Adjunction.homEquiv_unit,Functor.map_zero,comp_zero]
  exact ((b.homEquiv _ _).injective.eq_iff' hz).symm

open private pullbackTensorHom_naturality from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.LineBundles (pullbackTensorHom isIso_pullbackTensorHom tensor_hom_ext
  tensorMap_section)

lemma equationZero {Y Z : Scheme.{u}} (L N : LineBundle Y) (v : N.val ⟶ L.val) (f : Z ⟶ Y) :
    (pb f).map (equation L N v) = 0 ↔ (pb f).map v = 0 := by
  let D := dualLineBundle L
  have h := pullbackTensorHom_naturality f v (𝟙 D.val)
  rw [CategoryTheory.Functor.map_id] at h
  have hs := isIso_pullbackTensorHom f N.property D.property
  have ht := isIso_pullbackTensorHom f L.property D.property
  change (pb f).map (tensorMap v (𝟙 D.val) ≫ (evaluationIso L).hom) = 0 ↔ _
  rw [Functor.map_comp]
  suffices h : (pb f).map (tensorMap v (𝟙 D.val)) = 0 ↔ (pb f).map v = 0 by
    exact Iff.trans ⟨fun hz => (cancel_mono _).mp (hz.trans zero_comp.symm),fun hz => by rw [hz,zero_comp]⟩ h
  constructor
  · intro hz
    apply PicOpen.cancelRight (pullbackLineBundle f L) (pullbackLineBundle f D)
    apply (cancel_epi (pullbackTensorHom f N.val D.val)).mp
    erw [← h,comp_zero,hz,zero_comp]
  · intro hz
    apply (cancel_mono (pullbackTensorHom f L.val D.val)).mp
    rw [h,hz,zero_comp]
    have zz : tensorMap (0 : (pb f).obj N.val ⟶ (pb f).obj L.val)
        (𝟙 ((pb f).obj D.val)) = 0 := by
      exact (twistEquivalence (pullbackLineBundle f D)).inverse.map_zero _ _
    rw [zz,comp_zero]

variable {Q R : Over S.left}

def induced (A : Pair e S) (R : Over S.left) {N : R.left.Modules}
    (i : N ⟶ (pb R.hom).obj (V A)) :=
  (pb (proj X (base (S := S) R))).map i ≫ evaluate A (arrow (S := S) R)

lemma inducedAdj (A : Pair e S) (R : Over S.left) {N : R.left.Modules}
    (i : N ⟶ (pb R.hom).obj (V A)) :
    (pullbackPushforwardAdjunction (proj X (base (S := S) R))).homEquiv _ _ (induced A R i) =
    i ≫ comparison A (arrow (S := S) R) := by
  exact Adjunction.homEquiv_naturality_left _ _ _

lemma inducedZero (hx : Hyp X) (large : Large X d) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d) (R : Over S.left) (N : LineBundle R.left)
    (i : N.val ⟶ (pb R.hom).obj (V A)) {U : SchemeOverRing k}
    (g : U ⟶ base (S := S) R) :
    (pb (testMap X g)).map
      (equation (pullPair (arrow (S := S) R) A).line
        (pullbackLineBundle (proj X (base (S := S) R)) N) (induced A R i)) = 0 ↔
    (pb g.left).map i = 0 := by
  let f := arrow (S := S) R
  have hi := (sections hx A d large ha).2 f
  rw [equationZero, zeroTest hx large (pullPair f A) (degreePull A ha f) g,
    inducedAdj,Functor.map_comp]
  exact ⟨fun hz => (cancel_mono _).mp (hz.trans zero_comp.symm),
    fun hz => by rw [hz,zero_comp]⟩

lemma existsCuts (hx : Hyp X) (h : cartier.{u}) (large : Large X d) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d) (R : Over S.left)
    (B : SubLine ((pb R.hom).obj (V A))) :
    ∃! D : Fibre h A d R, Cuts A R B D.val := by
  let f := arrow (S := S) R
  let P := pullPair f A
  let v := induced A R B.i
  obtain ⟨D,hd⟩ := existsDivisor hx h P (degreePull A ha f) B.L v (by
    intro K _ b g hz
    exact splitNonzero B g.left ((inducedZero hx large A ha R B.L B.i g).mp hz))
  refine ⟨⟨D,presentationClass h P B.L v D hd⟩,hd,?_⟩
  intro E he
  obtain ⟨_,hs⟩ := hd
  obtain ⟨_,ht⟩ := he
  apply Subtype.ext
  apply Subtype.ext
  ext W a
  exact (ht W a).trans (hs W a).symm

lemma nonzeroLine {Z : Scheme.{u}} (L : LineBundle Z) {K : Type u} [Field K]
    (f : Spec (.of K) ⟶ Z) (h : 𝟙 L.val = 0) : False := by
  have he := congrArg (pb f).map h
  rw [CategoryTheory.Functor.map_id,Functor.map_zero] at he
  let Y := Spec (.of K)
  obtain ⟨i⟩ := PicOpen.trivialOnPoint (pullbackLineBundle f L)
  have ez : 𝟙 (unit Y) = 0 := by
    rw [← i.inv_hom_id,← Category.id_comp i.hom,show 𝟙 (pullbackLineBundle f L).val = 0 from he,
      zero_comp,comp_zero]
  have : Nontrivial Γ(Y,⊤) := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact one_ne_zero (α := Γ(Y,⊤)) (congrArg (fun v : unit Y ⟶ unit Y =>
    v.app ⊤ (1 : Γ(Y,⊤))) ez)

lemma pullNonzero (h : cartier.{u}) (e : Over.mk (𝟙 _) ⟶ X)
    {K : Type u} [Field K] (b : Spec (.of K) ⟶ Spec (.of k)) (f : Over.mk b ⟶ T)
    (D : Divisor.Family X (some d) T) (s : RegularSection (space X T))
    (hs : Defines s (Divisor.effective X D)) :
    (pb (testMap X f)).map s.eval ≠ 0 := by
  intro hz
  obtain ⟨inj,_⟩ := PicOpen.pull_defines h (testMap X f) s _ hs (D.property.1 f)
  have he : PicOpen.pulled (testMap X f) s = 0 := by
    unfold PicOpen.pulled
    rw [hz,zero_comp]
  apply nonzeroLine (pullbackLineBundle (testMap X f) s.M) (mark e (Over.mk b))
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  apply inj W
  rw [he]
  rfl

lemma onTestRank (hx : Hyp X) (large : Large X d) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d) (R : Over S.left) :
    IsLocallyFreeOfRank ((pb R.hom).obj (V A)) (d - genus X.hom + 1) := by
  let f := arrow (S := S) R
  have hi := (sections hx A d large ha).2 f
  have hr := rank hx large (pullPair f A) (degreePull A ha f)
  rw [show d + 1 - genus X.hom = d - genus X.hom + 1 by unfold Large at large; omega] at hr
  intro x
  obtain ⟨U,hu,⟨i⟩⟩ := hr x
  exact ⟨U,hu,⟨(restrictFunctor U.ι).mapIso (asIso (comparison A f)) ≪≫ i⟩⟩

lemma existsLine (hx : Hyp X) (h : cartier.{u}) (large : Large X d) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d) (R : Over S.left) (D : Fibre h A d R) :
    ∃ B : SubLine ((pb R.hom).obj (V A)), Cuts A R B D.val := by
  let f := arrow (S := S) R
  let P := pullPair f A
  let T := base (S := S) R
  let p := proj X T
  let a := pullbackPushforwardAdjunction p
  obtain ⟨N,v,hv⟩ := presentationExists h P D.val D.property
  have iso := (sections hx A d large ha).2 f
  let i := a.homEquiv _ _ v ≫ inv (comparison A f)
  have he : induced A R i = v := by
    apply (a.homEquiv _ _).injective
    rw [inducedAdj]
    exact Category.assoc _ _ _ |>.trans (by rw [IsIso.inv_hom_id,Category.comp_id])
  have hh : Presents P.line (pullbackLineBundle p N) (induced A R i) (Divisor.effective X D.val) :=
    he.symm ▸ hv
  refine ⟨⟨N,i,?_⟩,hh⟩
  intro x
  let g := R.left.fromSpecResidueField x
  let b := g ≫ T.hom
  let r : Over.mk b ⟶ T := Over.homMk g rfl
  let z := IsLocalRing.closedPoint (R.left.residueField x)
  have hn : (pb g).map i ≠ 0 := by
    intro hz
    obtain ⟨inj,hs⟩ := hh
    exact pullNonzero h e b r D.val _ hs ((inducedZero hx large A ha R N i r).mpr hz)
  apply restrictOfAround
  exact (R.left.fromSpecResidueField_apply x z) ▸ splitAt N (onTestRank hx large A ha R) i g z hn

section Coherence
variable {Y : Scheme.{u}} {P R Q : Over Y} (E : Y.Modules)

def resMap {N : P.left.Modules} (v : N ⟶ (pb P.hom).obj E) (g : R ⟶ P) :=
  (pb g.left).map v ≫ (triangle E g).inv

lemma triangleComp (i : Q ⟶ R) (g : R ⟶ P) :
    (triangle E i).hom ≫ (pb i.left).map (triangle E g).hom ≫
      (pullbackComp i.left g.left).hom.app ((pb P.hom).obj E) =
    (triangle E (i ≫ g)).hom := BundleDescent.triComp E i g

lemma resComp {N : P.left.Modules} (v : N ⟶ (pb P.hom).obj E) (i : Q ⟶ R) (g : R ⟶ P) :
    resMap E (resMap E v g) i =
      (pullbackComp i.left g.left).hom.app N ≫ resMap E v (i ≫ g) := by
  apply (cancel_mono (triangle E (i ≫ g)).hom).mp
  unfold resMap
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
  rw [← triangleComp]
  simp only [Iso.inv_hom_id_assoc,← Functor.map_comp_assoc,Iso.inv_hom_id,
    CategoryTheory.Functor.map_id,Category.id_comp]
  exact (pullbackComp i.left g.left).hom.naturality v

def extMap {L : P.left.Modules} (v : (pb P.hom).obj E ⟶ L) (g : R ⟶ P) :=
  (triangle E g).hom ≫ (pb g.left).map v

lemma extComp {L : P.left.Modules} (v : (pb P.hom).obj E ⟶ L) (i : Q ⟶ R) (g : R ⟶ P) :
    extMap E (extMap E v g) i ≫ (pullbackComp i.left g.left).hom.app L =
      extMap E v (i ≫ g) := by
  unfold extMap
  rw [← triangleComp,Functor.map_comp]
  simp only [Category.assoc]
  erw [(pullbackComp i.left g.left).hom.naturality v]
  rfl

lemma commutes {D : Over Y} (p : D ⟶ R) (a : D ⟶ Q) (f : Q ⟶ P) (q : R ⟶ P)
    (w : a ≫ f = p ≫ q) {L : P.left.Modules} (v : L ⟶ (pb P.hom).obj E) :
    ∃ j : (pb a.left).obj ((pb f.left).obj L) ≅ (pb p.left).obj ((pb q.left).obj L),
      resMap E (resMap E v f) a = j.hom ≫ resMap E (resMap E v q) p := by
  refine ⟨(pullbackComp a.left f.left).app L ≪≫
    (pullbackCongr (congrArg Over.Hom.left w)).app L ≪≫
    (pullbackComp p.left q.left).symm.app L,?_⟩
  rw [resComp,resComp,Iso.trans_hom,Iso.trans_hom,Category.assoc,Category.assoc]
  simp only [Iso.app_hom,Iso.symm_hom,Iso.app_inv,Category.assoc,Iso.inv_hom_id_app_assoc]
  have aux {i j : D ⟶ P} (h : i = j) :
      resMap E v i = (pullbackCongr (congrArg Over.Hom.left h)).hom.app L ≫ resMap E v j := by
    subst j
    simp [pullbackCongr]
  rw [aux w]
end Coherence

section PullSections
open private extendUnit scale scale_unit scale_nat coeff from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
open SchemeFoundations.LineBundles (pullbackPic)
variable {Y Z : Scheme.{u}}

lemma transported (h : cartier.{u}) (L N : LineBundle Z) (v : N.val ⟶ L.val)
    (s : RegularSection Z) (I : EffectiveCartier Z) (hs : Defines s I)
    {M : Z.Modules} (a : M ≅ unit Z) (r : s.M.val ⟶ M)
    (j : (twistEquivalence L).functor.obj N.val ≅ s.M.val)
    (l : (twistEquivalence L).functor.obj L.val ≅ M)
    (eq : j.hom ≫ r = (twistEquivalence L).functor.map v ≫ l.hom)
    (hw : s.eval = r ≫ a.hom) : Presents L N v I := by
  let u := (l ≪≫ a).symm ≪≫ evaluationIso L
  refine (presentsIso h L N v s I hs).mpr ⟨j ≪≫ extendUnit (𝟙 Z) s.M.val u,?_⟩
  have he : (extendUnit (𝟙 Z) s.M.val u).hom ≫ s.eval = s.eval ≫ u.hom := by
    change scale s.M.val ((𝟙 Z : Z ⟶ Z).appTop (coeff u.hom)) ≫ _ = _
    rw [Scheme.Hom.id_appTop,CommRingCat.id_apply,scale_nat,scale_unit]
  rw [Iso.trans_hom,Category.assoc,he,hw,← Category.assoc,← Category.assoc,eq]
  simp [u,equation]

lemma pullPresentation (h : cartier.{u}) (L N : LineBundle Y) (v : N.val ⟶ L.val)
    (I : EffectiveCartier Y) (hv : Presents L N v I) (f : Z ⟶ Y)
    (J : EffectiveCartier Z) (hj : J.val = I.val.comap f)
    (L' N' : LineBundle Z) (w : N'.val ⟶ L'.val)
    (n : N'.val ≅ (pb f).obj N.val) (l : L'.val ≅ (pb f).obj L.val)
    (eq : w ≫ l.hom = n.hom ≫ (pb f).map v) : Presents L' N' w J := by
  let D := dualLineBundle L
  let D' := pullbackLineBundle f D
  let F := (twistEquivalence D').inverse
  have hd : picClass (dualLineBundle L') = picClass D' := by
    have he : picClass L' = pullbackPic f (picClass L) :=
      Quotient.sound (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
        (a := L') (b := pullbackLineBundle f L) ⟨l⟩
    change (picClass L')⁻¹ = pullbackPic f (picClass L)⁻¹
    rw [he,map_inv]
  obtain ⟨i⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := dualLineBundle L') (b := D') hd
  let c : (twistEquivalence L').functor ≅ F := tensorRightCongr i
  obtain ⟨inj,hw⟩ := hv
  let t : RegularSection Y := ⟨tensorLineBundle N D,equation L N v,inj⟩
  obtain ⟨hj',hs⟩ := PicOpen.pull_defines h f t I hw (hj ▸ J.property)
  let s : RegularSection Z := ⟨pullbackLineBundle f t.M,PicOpen.pulled f t,hj'⟩
  have hs' : Defines s J := by
    have he : J = (⟨I.val.comap f,hj ▸ J.property⟩ : EffectiveCartier Z) := Subtype.ext hj
    rw [he]
    exact hs
  let a := (pb f).mapIso (evaluationIso L) ≪≫ pullbackUnitIso f
  let r := (pb f).map (tensorMap v (𝟙 D.val))
  refine transported h L' N' w s J hs' a r
    (c.app _ ≪≫ F.mapIso n ≪≫ (tensorComparison f N D).symm)
    (c.app _ ≪≫ F.mapIso l ≪≫ (tensorComparison f L D).symm) ?_ ?_
  · have key : (tensorComparison f N D).inv ≫ r =
        F.map ((pb f).map v) ≫ (tensorComparison f L D).inv := by
      apply (cancel_epi (tensorComparison f N D).hom).mp
      apply (cancel_mono (tensorComparison f L D).hom).mp
      simp only [Iso.hom_inv_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
      have hh := pullbackTensorHom_naturality f v (𝟙 D.val)
      rw [CategoryTheory.Functor.map_id] at hh
      exact hh
    simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Iso.app_hom,Category.assoc]
    rw [key,← Functor.map_comp_assoc,← eq,Functor.map_comp,Category.assoc,c.hom.naturality_assoc]
  · change (pb f).map (tensorMap v (𝟙 D.val) ≫ (evaluationIso L).hom) ≫ _ = _
    rw [Functor.map_comp,Category.assoc]
    rfl
end PullSections

abbrev ambient (X S : SchemeOverRing k) (R : Over S.left) : Over S.left :=
  Over.mk (proj X (base (S := S) R) ≫ R.hom)

abbrev vertical (X S : SchemeOverRing k) (R : Over S.left) : ambient X S R ⟶ R :=
  Over.homMk (proj X (base (S := S) R)) rfl

abbrev horizontal (X S : SchemeOverRing k) (R : Over S.left) :
    ambient X S R ⟶ Over.mk (proj X S) :=
  Over.homMk (testMap X (arrow (S := S) R)) (pullback.lift_snd _ _ _)

abbrev underlying (g : Q ⟶ R) : base (S := S) Q ⟶ base (S := S) R :=
  Over.homMk g.left (by simp [base, ← Category.assoc])

abbrev onCurve (X : SchemeOverRing k) (g : Q ⟶ R) : ambient X S Q ⟶ ambient X S R :=
  Over.homMk (testMap X (underlying (S := S) g)) (by
    change _ ≫ (proj X (base (S := S) R) ≫ R.hom) = proj X (base (S := S) Q) ≫ Q.hom
    rw [← Category.assoc,show testMap X (underlying (S := S) g) ≫ proj X _ =
      proj X (base (S := S) Q) ≫ g.left from pullback.lift_snd _ _ _,Category.assoc,Over.w])

lemma inducedFormula (A : Pair e S) {N : R.left.Modules} (i : N ⟶ (pb R.hom).obj (V A)) :
    induced A R i = resMap (V A) i (vertical X S R) ≫
      extMap (P := Over.mk (proj X S)) (L := A.line.val) (V A) ((pullbackPushforwardAdjunction (proj X S)).counit.app A.line.val)
        (horizontal X S R) := by
  unfold resMap extMap induced
  rw [Category.assoc]
  simp only [triangle, Iso.trans_inv, Iso.trans_hom, Iso.app_inv, Iso.app_hom, Iso.symm_inv,
    Iso.symm_hom,Category.assoc]
  have he : (pullbackCongr (Over.w (vertical X S R)).symm).inv.app (V A) = 𝟙 _ := rfl
  rw [he,Category.id_comp]
  rfl

def Matches {Y : Scheme.{u}} {E : Y.Modules} {P R : Over Y}
    (B : SubLine ((pb P.hom).obj E)) (g : R ⟶ P) (N : SubLine ((pb R.hom).obj E)) :=
  ∃ i : (pb g.left).obj B.L.val ≅ N.L.val, (pb g.left).map B.i = i.hom ≫ N.i ≫ (triangle E g).hom

lemma matchesRes {Y : Scheme.{u}} {E : Y.Modules} {P R : Over Y}
    (B : SubLine ((pb P.hom).obj E)) (g : R ⟶ P) (N : SubLine ((pb R.hom).obj E)) :
    Matches B g N ↔ ∃ i : N.L.val ≅ (pb g.left).obj B.L.val,
      N.i = i.hom ≫ resMap E B.i g := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i.symm,?_⟩
    simp [resMap,hi]
  · rintro ⟨i,hi⟩
    refine ⟨i.symm,?_⟩
    rw [hi]
    simp [resMap]

lemma pullCuts (h : cartier.{u}) (A : Pair e S) (g : Q ⟶ R)
    (B : SubLine ((pb R.hom).obj (V A))) (N : SubLine ((pb Q.hom).obj (V A)))
    (hm : Matches B g N) (D : Divisor.Family X (some d) (base (S := S) R))
    (hd : Cuts A R B D) : Cuts A Q N (Divisor.pull X (underlying (S := S) g) D) := by
  let a := vertical X S Q
  let b := vertical X S R
  let t := onCurve X (S := S) g
  let r := horizontal X S R
  let q := horizontal X S Q
  let E := V A
  let v := (pullbackPushforwardAdjunction (proj X S)).counit.app A.line.val
  have hw : a ≫ g = t ≫ b := Over.OverMorphism.ext (pullback.lift_snd _ _ _).symm
  have ht : t ≫ r = q := by
    apply Over.OverMorphism.ext
    change Hilb.change X (underlying (S := S) g) ≫ Hilb.change X (arrow (S := S) R) = _
    rw [← HilbFunctor.changeComp]
    have he : underlying (S := S) g ≫ arrow (S := S) R = arrow (S := S) Q :=
      Over.OverMorphism.ext (Over.w g)
    rw [he]
    rfl
  obtain ⟨i,hi⟩ := (matchesRes _ _ _).mp hm
  obtain ⟨j,hj⟩ := commutes E t a g b hw B.i
  let n := (pb a.left).mapIso i ≪≫ j
  have hn : resMap E N.i a = n.hom ≫ (pb t.left).map (resMap E B.i b) ≫
      (triangle E t).inv := by
    change resMap E N.i a = n.hom ≫ resMap E (resMap E B.i b) t
    rw [hi]
    simpa only [resMap,Functor.map_comp,n,Iso.trans_hom,Functor.mapIso_hom,Category.assoc]
      using congrArg ((pb a.left).map i.hom ≫ ·) hj
  let l := (pullbackCongr (congrArg Over.Hom.left ht.symm)).app A.line.val ≪≫
      (pullbackComp t.left r.left).symm.app A.line.val
  have hl : extMap (P := Over.mk (proj X S)) (L := A.line.val) E v q ≫ l.hom = (triangle E t).hom ≫ (pb t.left).map (extMap (P := Over.mk (proj X S)) (L := A.line.val) E v r) := by
    have aux (z : ambient X S Q ⟶ Over.mk (proj X S)) (w : t ≫ r = z) :
        extMap (P := Over.mk (proj X S)) (L := A.line.val) E v z ≫ (pullbackCongr (congrArg Over.Hom.left w.symm)).hom.app A.line.val =
          extMap (P := Over.mk (proj X S)) (L := A.line.val) E v (t ≫ r) := by
      subst z
      simp [pullbackCongr]
    rw [Iso.trans_hom,Iso.app_hom,← Category.assoc,aux q ht,← extComp (P := Over.mk (proj X S)) (L := A.line.val) E v t r]
    simp [extMap]
  apply pullPresentation h (pullPair (arrow (S := S) R) A).line (pullbackLineBundle b.left B.L)
    (induced A R B.i) (Divisor.effective X D) hd t.left _ rfl
    (pullPair (arrow (S := S) Q) A).line (pullbackLineBundle a.left N.L)
    (induced A Q N.i) n l
  rw [inducedFormula,inducedFormula,Functor.map_comp,Category.assoc,hl,hn]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rfl

lemma cutsIso (h : cartier.{u}) (A : Pair e S) (R : Over S.left)
    (B C : SubLine ((pb R.hom).obj (V A))) (i : B.L.val ≅ C.L.val) (he : i.hom ≫ C.i = B.i)
    (D : Fibre h A d R) (hc : Cuts A R C D.val) : Cuts A R B D.val := by
  let f := arrow (S := S) R
  let p := proj X (base (S := S) R)
  let L := (pullPair f A).line
  let F := (twistEquivalence L).functor
  let s := Divisor.presentation X h D.val
  have hs := DivFamilies.canonical X h D.val
  obtain ⟨j,hj⟩ := (presentsIso h L (pullbackLineBundle p C.L) (induced A R C.i)
    s _ hs).mp hc
  refine (presentsIso h L (pullbackLineBundle p B.L) (induced A R B.i) s _ hs).mpr
    ⟨F.mapIso ((pb p).mapIso i) ≪≫ j,?_⟩
  rw [Iso.trans_hom,Category.assoc,hj,Functor.mapIso_hom,Functor.mapIso_hom]
  change F.map _ ≫ F.map _ ≫ _ = F.map _ ≫ _
  rw [← Functor.map_comp_assoc]
  have eq : (pb p).map i.hom ≫ induced A R C.i = induced A R B.i := by
    unfold induced
    rw [← he,Functor.map_comp,Category.assoc]
  rw [eq]

lemma matchExists (hx : Hyp X) (large : Large X d) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d)
    (B : SubLine ((pb R.hom).obj (V A))) (g : Q ⟶ R) :
    ∃ N : SubLine ((pb Q.hom).obj (V A)), Matches B g N := by
  let L := pullbackLineBundle g.left B.L
  let i := resMap (V A) B.i g
  refine ⟨⟨L,i,?_⟩,(matchesRes _ _ _).mpr ⟨Iso.refl _,(Category.id_comp _).symm⟩⟩
  intro x
  let f := Q.left.fromSpecResidueField x
  let z := IsLocalRing.closedPoint (Q.left.residueField x)
  have hn : (pb f).map i ≠ 0 := by
    intro hz
    apply splitNonzero B (f ≫ g.left)
    rw [PicOpen.mapZero]
    unfold i resMap at hz
    rw [Functor.map_comp] at hz
    exact (cancel_mono _).mp (hz.trans zero_comp.symm)
  apply restrictOfAround
  exact (Q.left.fromSpecResidueField_apply x z) ▸ splitAt L (onTestRank hx large A ha Q) i f z hn

lemma matchComp {Y : Scheme.{u}} {E : Y.Modules} {P R Q : Over Y}
    {B : SubLine ((pb P.hom).obj E)} {N : SubLine ((pb R.hom).obj E)}
    {M : SubLine ((pb Q.hom).obj E)} {g : R ⟶ P} {f : Q ⟶ R}
    (hg : Matches B g N) (hf : Matches N f M) : Matches B (f ≫ g) M := by
  obtain ⟨i,hi⟩ := (matchesRes _ _ _).mp hg
  obtain ⟨j,hj⟩ := (matchesRes _ _ _).mp hf
  refine (matchesRes _ _ _).mpr ⟨j ≪≫ (pb f.left).mapIso i ≪≫ (pullbackComp f.left g.left).app _,?_⟩
  rw [hj,hi]
  simpa only [resMap,Functor.map_comp,Iso.trans_hom,Iso.app_hom,Functor.mapIso_hom,Category.assoc]
    using congrArg (fun k => j.hom ≫ (pb f.left).map i.hom ≫ k) (resComp E B.i f g)

lemma pointCorrespondence (hx : Hyp X) (h : cartier.{u}) (large : Large X d) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d) (M : Model (dual (V A)))
    (B : SubLine ((pb M.space.hom).obj (V A))) (hb : ClassifiesSub B) (R : Over S.left) :
    ∃ c : (R ⟶ M.space) ≃ Fibre h A d R,
      ∀ (g : R ⟶ M.space) (N : SubLine ((pb R.hom).obj (V A))),
        Cuts A R N (c g).val ↔ Matches B g N := by
  have ex (g : R ⟶ M.space) : ∃ D : Fibre h A d R,
      ∀ N : SubLine ((pb R.hom).obj (V A)), Cuts A R N D.val ↔ Matches B g N := by
    obtain ⟨N,hn⟩ := matchExists hx large A ha B g
    obtain ⟨D,hd,_⟩ := existsCuts hx h large A ha R N
    obtain ⟨i,hi⟩ := (matchesRes _ _ _).mp hn
    refine ⟨D,fun C => ?_⟩
    rw [matchesRes]
    constructor
    · intro hc
      obtain ⟨j,hj⟩ := cutsUnique hx h A ha large R C N D.val hc hd
      exact ⟨j ≪≫ i,by rw [← hj,hi,Iso.trans_hom,Category.assoc]⟩
    · rintro ⟨j,hj⟩
      exact cutsIso h A R C N (j ≪≫ i.symm)
        (by rw [Iso.trans_hom,Iso.symm_hom,Category.assoc,hi,Iso.inv_hom_id_assoc,← hj]) D hd
  choose c hc using ex
  have bij : Function.Bijective c := by
    constructor
    · intro f g he
      obtain ⟨N,hn⟩ := matchExists hx large A ha B f
      have hs := (hc f N).mpr hn
      rw [he] at hs
      exact (hb R N).unique hn ((hc g N).mp hs)
    · intro D
      obtain ⟨N,hn⟩ := existsLine hx h large A ha R D
      obtain ⟨g,hg,_⟩ := hb R N
      exact ⟨g,(existsCuts hx h large A ha R N).unique ((hc g N).mpr hg) hn⟩
  exact ⟨Equiv.ofBijective c bij,hc⟩

lemma identifies (hx : Hyp X) (h : cartier.{u}) (large : Large X d) (A : Pair e S)
    (ha : OfDegree (classOfPair A) d) (M : Model (dual (V A))) : Identifies h A d M := by
  have hf := finiteOfRank (rank hx large A ha)
  obtain ⟨B,ht,hb⟩ := (ProjBundle.sublines _ hf).2 M
  choose c hc using pointCorrespondence hx h large A ha M B hb
  refine ⟨B,ht,hb,c,hc,?_⟩
  intro R Q f g
  obtain ⟨N,hn⟩ := matchExists hx large A ha B g
  obtain ⟨L,hl⟩ := matchExists hx large A ha N f
  have hd := (hc Q (f ≫ g) L).mpr (matchComp hn hl)
  have he := pullCuts h A f N L hl (c R g).val ((hc R g N).mpr hn)
  obtain ⟨_,hs⟩ := hd
  obtain ⟨_,hr⟩ := he
  apply Subtype.ext
  ext W a
  exact (hs W a).trans (hr W a).symm

theorem bundle : Specs.GeoVolumeTwo.AbelLines.bundle.{u} := by
  intro k _ _ X hx e P R h d large S i hi A
  rw [PicFunctor.classify_eq_pull] at hi
  have ha : OfDegree (classOfPair A) d := hi
  have hf := finiteOfRank (rank hx large A ha)
  refine ⟨ProjBundle.existence _ (ProjBundle.sublines _ hf).1,identifies hx h large A ha,?_⟩
  rintro rfl Q D
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  exact HilbCharts.zeroUnique ((MODA04.familyEquiv X hs hp 0 (base (S := S) Q)).symm D.val)

end GeoVolumeTwo.AbelLines
