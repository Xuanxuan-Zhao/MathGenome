import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicFieldTwists
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveRR
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace
open GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.PicOpen
open SchemeFoundations SchemeFoundations.ProjectiveMorphismCalculus
open SchemeFoundations.Specs.IntegralCurves (NormalProperCurve)
open SchemeFoundations.LineBundles (pullbackLineBundle pullbackPic pullbackPicClass_id)
universe u
noncomputable section
namespace GeoVolumeTwo.PicFieldTwists
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open private asNormalProperCurve cartierPoint cartierPoint_degree coheight_of_closedPoint
  cartierDegree_sub globalSectionsIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves
variable {k : Type u} [Field k] [IsAlgClosed k]

open private fractionalModel fractionalModelIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
open private liftPointSection toWeil_sub_point ord_nonneg_of_inStalk
  fractionalSections_finite sectionsOver cartierDegree_eq_cycleDegree from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves
open private point_coefficient closed_of_coheight_one coheight_genericPoint from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
open SchemeFoundations.DivisorSpecs (fractionalValue weilCoefficient WeilDiv)

variable (C : NormalProperCurve k)

omit [IsAlgClosed k] in
lemma outside (D : WeilDiv C.scheme) :
    ∃ x : C.scheme, coheight x = 1 ∧ weilCoefficient D x = 0 := by
  classical
  let : JacobsonSpace C.scheme := LocallyOfFiniteType.jacobsonSpace C.structureMap
  have hc : IsClosed (Function.support D.val) := by
    simpa only [Set.biUnion_of_singleton] using D.val.finite_support.isClosed_biUnion
      (f := fun x => ({x} : Set C.scheme)) fun x hx =>
        closed_of_coheight_one C (D.property hx)
  have hn : (Function.support D.val)ᶜ.Nonempty := by
    refine ⟨genericPoint C.scheme,fun h => ?_⟩
    have he : coheight (genericPoint C.scheme) = 1 := D.property h
    rw [coheight_genericPoint] at he
    exact zero_ne_one he
  obtain ⟨x,hx,cl⟩ := nonempty_inter_closedPoints hn hc.isOpen_compl.isLocallyClosed
  exact ⟨x,coheight_of_closedPoint C cl,not_not.mp hx⟩

lemma degrees (d : ℤ) : ∃ D : CartierDiv C.scheme, cartierDegree C.structureMap D = d := by
  obtain ⟨x,hx,_⟩ := outside C 0
  let P := cartierPoint C x hx
  have h : cartierDegree C.structureMap P = 1 := cartierPoint_degree C x hx
  refine ⟨d • P,?_⟩
  unfold cartierDegree at *
  rw [cartierDegree_eq_cycleDegree] at h ⊢
  rw [map_zsmul, map_zsmul, h, smul_eq_mul, mul_one]

abbrev frac (D : CartierDiv C.scheme) := sectionsOver C.structureMap (fractionalModel D) ⊤

omit [IsAlgClosed k] in
/-- Choose a point outside the support of the divisor of a nonzero fractional
section. The inclusion after subtracting this point misses that section. -/
lemma drop (D : CartierDiv C.scheme) (h : 0 < cohomologyDimension C.structureMap (associatedModule D) 0) :
    ∃ x : C.scheme, ∃ hx : coheight x = 1,
      cohomologyDimension C.structureMap (associatedModule (D - cartierPoint C x hx)) 0 <
        cohomologyDimension C.structureMap (associatedModule D) 0 := by
  classical
  have eq (E : CartierDiv C.scheme) : cohomologyDimension C.structureMap (associatedModule E) 0 =
      Module.finrank k (frac C E) :=
    (((baseCohomology C.structureMap ⊤ 0).mapIso (fractionalModelIso E)).symm ≪≫
      globalSectionsIso C.structureMap (fractionalModel E)).toLinearEquiv.finrank_eq
  let : Module.Finite k (frac C D) := fractionalSections_finite C D
  rw [eq] at h
  let := Module.finrank_pos_iff.mp h
  obtain ⟨s,hs⟩ := exists_ne (0 : frac C D)
  let z : (⊤ : C.scheme.Opens) := ⟨genericPoint C.scheme,trivial⟩
  let a := fractionalValue s z
  have same (y : (⊤ : C.scheme.Opens)) : fractionalValue s y = a := by
    have hi : PreirreducibleSpace (⊤ : C.scheme.Opens) :=
      (⊤ : C.scheme.Opens).isOpen.isOpenEmbedding_subtypeVal.preirreducibleSpace
    have hl : IsLocallyConstant (fun w => fractionalValue s w) := s.val.property
    exact hl.apply_eq_of_isPreconnected hi.isPreirreducible_univ.isPreconnected
      (Set.mem_univ y) (Set.mem_univ z)
  have ha : a ≠ 0 := fun e => hs (Subtype.ext (Subtype.ext (funext fun y => (same y).trans e)))
  let b := Units.mk0 a ha
  obtain ⟨x,hx,hzero⟩ := outside C (CartierWeilComparison.toWeil C.scheme D +
    CartierAndWeilDivisors.principalWeil C.scheme (Additive.ofMul b))
  refine ⟨x,hx,?_⟩
  rw [eq,eq]
  let E := D - cartierPoint C x hx
  have he := toWeil_sub_point C D x hx
  let i : frac C E →ₗ[k] frac C D :=
    { toFun := liftPointSection C x hx he
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hi : Function.Injective i := fun _ _ hab =>
    Subtype.ext (congrArg (fun t : frac C D => t.val) hab)
  have ns : ¬ Function.Surjective i := by
    intro sur
    obtain ⟨t,ht⟩ := sur s
    obtain ⟨U,hU,g,hg⟩ := CartierAndWeilDivisors.exists_equation E x
    obtain ⟨r,hr⟩ := t.property ⟨x,trivial⟩ g (hg ⟨x,hU⟩).symm
    change fractionalValue (i t) ⟨x,trivial⟩ = (↑g⁻¹ : C.scheme.functionField) * _ at hr
    rw [ht,same] at hr
    have ho := ord_nonneg_of_inStalk x (mul_ne_zero g.ne_zero ha) (by
      refine ⟨r,?_⟩
      rw [hr, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul])
    rw [Scheme.ord_mul g.ne_zero ha] at ho
    change weilCoefficient (CartierWeilComparison.toWeil C.scheme D) x +
      weilCoefficient (CartierAndWeilDivisors.principalWeil C.scheme (Additive.ofMul b)) x = 0 at hzero
    rw [he,CartierAndWeilDivisors.principalWeil_apply] at hzero
    change weilCoefficient (CartierWeilComparison.toWeil C.scheme E) x +
      weilCoefficient _ x + Scheme.ord a x = 0 at hzero
    rw [CartierWeilComparison.toWeil_equation hg ⟨x,hU⟩,point_coefficient,ite_eq_left rfl] at hzero
    change Scheme.ord g.val x + 1 + Scheme.ord a x = 0 at hzero
    omega
  rw [← LinearMap.finrank_range_of_inj hi]
  exact Submodule.finrank_lt (mt LinearMap.range_eq_top.mp ns)

def bundle (D : CartierDiv C.scheme) : LineBundle C.scheme :=
  ⟨_,CartierAndWeilDivisors.associatedLine C.scheme D⟩

omit [IsAlgClosed k] in
lemma index (a : Pic C.scheme) : ∃ D : CartierDiv C.scheme, picClass (bundle C D) = a := by
  refine Quotient.inductionOn (s := LineBundleSpecs.lineBundleIso _) a fun M => ?_
  obtain ⟨D,hD⟩ := CartierPicard.representsLineBundles C.scheme M
  exact ⟨D,Quotient.sound hD⟩

/-- Minimize the positive section count among nonspecial divisors.
Riemann–Roch forces the drop at a point to be exactly one. -/
lemma exists_regular [Smooth C.structureMap] (hp : ClassicallyProjective C.structureMap) :
    ∃ L : LineBundle C.scheme, cohomologyDimension C.structureMap L.val 0 = 1 ∧
      cohomologyDimension C.structureMap L.val 1 = 0 := by
  classical
  let p := C.structureMap
  let H (D : CartierDiv C.scheme) (i : ℕ) := cohomologyDimension p (associatedModule D) i
  have hd := C.isCurve.2.2.2
  have formula (D : CartierDiv C.scheme) :
      (H D 0 : ℤ) - H D 1 = cartierDegree p D + 1 - (genus p : ℤ) := by
    rw [← CurveDegree.normalComparison C (bundle C D) D (Iso.refl _)]
    exact CurveRR.riemannRoch C.structureMap hp hd (bundle C D)
  let P (n : ℕ) := ∃ D, H D 0 = n ∧ 0 < n ∧ H D 1 = 0
  have ex : ∃ n, P n := by
    obtain ⟨D,hD⟩ := degrees C (2 * genus p : ℤ)
    change cartierDegree p D = _ at hD
    have big : 2 * (genus p : ℤ) - 2 < lineBundleDegree p (bundle C D) := by
      rw [CurveDegree.normalComparison C _ D (Iso.refl _),hD]
      omega
    have : Subsingleton ((baseCohomology p ⊤ 1).obj (associatedModule D)) :=
      CurveRR.vanishing C.structureMap hp hd (bundle C D) big
    have hz : H D 1 = 0 := Module.finrank_zero_of_subsingleton
    have f := formula D
    exact ⟨_,D,rfl,by omega,hz⟩
  obtain ⟨D,hD,pos,hz⟩ := Nat.find_spec ex
  refine ⟨bundle C D,?_,hz⟩
  change H D 0 = 1
  by_contra hn
  obtain ⟨x,hx,hl⟩ := drop C D (show 0 < H D 0 by omega)
  let E := D - cartierPoint C x hx
  change H E 0 < H D 0 at hl
  have d : cartierDegree p E = cartierDegree p D - 1 :=
    (cartierDegree_sub C D _).trans (congrArg (_ - ·) (cartierPoint_degree C x hx))
  have fd := formula D
  have fe := formula E
  exact Nat.find_min ex (show H E 0 < Nat.find ex by omega) ⟨E,rfl,by omega,by omega⟩
open Specs.GeoVolumeTwo.MODA02
variable {K : Type u} [Field K] [Algebra k K]

abbrev stage (k R : Type u) [Field k] [CommRing R] [Algebra k R] : SchemeOverRing k :=
  Over.mk (baseMap R)

def gen (A : Subalgebra k K) : stage k K ⟶ stage k A :=
  Over.homMk (inclusion A) (by change inclusion A ≫ baseMap (k := k) A = baseMap (k := k) K; rw [inclusion,baseMap,baseMap,← Spec.map_comp]; rfl)

lemma pointOf (A : Subalgebra k K) (hf : A.FG) :
    Nonempty (Over.mk (𝟙 (Spec (.of k))) ⟶ stage k A) := by
  have := A.fg_iff_finiteType.mp hf
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (↑A)
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let i : k ≃ₐ[k] (A ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId _ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let f : A →ₐ[k] k := i.symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ k m)
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) ?_⟩
  change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 _
  rw [← Spec.map_comp,← Spec.map_id]
  congr 1
  ext x
  exact f.commutes x

omit [IsAlgClosed k] in
lemma generic_mem (A : Subalgebra k K) (W : (stage k A).left.Opens)
    (y : (stage k A).left) (hy : y ∈ W) :
    Set.range (gen A).left ⊆ (W : Set (stage k A).left) := by
  rintro _ ⟨x,rfl⟩
  suffices h : (gen A).left x ⤳ y from h.mem_open W.isOpen hy
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  intro a ha
  change (a : K) ∈ (show PrimeSpectrum K from x).asIdeal at ha
  change PrimeSpectrum K at x
  rw [Ideal.eq_bot_of_prime x.asIdeal,Ideal.mem_bot] at ha
  rw [show a = 0 from Subtype.ext ha]
  exact zero_mem _

variable {X T U : SchemeOverRing k} {e : Over.mk (𝟙 _) ⟶ X}

abbrev first (X T : SchemeOverRing k) : space X T ⟶ X.left :=
  pullback.fst X.hom T.hom

omit [IsAlgClosed k] in
lemma first_comp (f : U ⟶ T) (a : Pic X.left) :
    pullbackPic (testMap X f) (pullbackPic (first X T) a) = pullbackPic (first X U) a := by
  rw [ MODA02.pb_comp,show testMap X f ≫ first X T = first X U from pullback.lift_fst ..]

abbrev origin (k : Type u) [Field k] : SchemeOverRing k := Over.mk (𝟙 (Spec (.of k)))

omit [IsAlgClosed k] in
lemma first_surj (a : Pic (space X (origin k))) :
    ∃ b : Pic X.left, pullbackPic (first X (origin k)) b = a := by
  let f := first X (origin k)
  have : IsIso f := inferInstanceAs (IsIso (pullback.fst X.hom (𝟙 _)))
  refine ⟨pullbackPic (inv f) a,?_⟩
  change pullbackPic f _ = _
  rw [ MODA02.pb_comp, IsIso.hom_inv_id]
  exact pullbackPicClass_id _ _

omit [IsAlgClosed k] in
lemma genMap (A : Subalgebra k K) : testMap X (gen A) = change X A := by
  apply pullback.hom_ext <;> simp [testMap,gen,proj,change]

open PicFunctor (forgetFrame forget_pull forget_product forget_lineClass forget_injective)
open private lineBundle_quasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
open SchemeFoundations.ProjectiveMorphismCalculus

omit [IsAlgClosed k] in
lemma good_origin (hx : Hyp X) (a : PicRigid e (origin k)) (G : LineBundle X.left)
    (h0 : cohomologyDimension X.hom G.val 0 = 1)
    (h1 : cohomologyDimension X.hom G.val 1 = 0)
    (ha : forgetFrame a = pullbackPic (first X (origin k)) (picClass G)) : Good a := by
  intro F _ _ _ f A hA
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have he : picClass A.line = picClass (pullbackLineBundle (first X (stage k F)) G) := by
    change forgetFrame (classOfPair A) = _
    rw [hA,forget_pull,ha]
    exact first_comp (X := X) f (picClass G)
  obtain ⟨i⟩ := (MODA02.class_iff _ _).mp he
  have dim (q : ℕ) : cohomologyDimension (k := F) (proj X (stage k F)) A.line.val q =
      cohomologyDimension X.hom G.val q :=
    ((baseCohomology (A := CommRingCat.of F) (proj X (stage k F)) ⊤ q).mapIso i).toLinearEquiv.finrank_eq.trans
      (CurveDegree.dimensionExtension (K := F) X.hom G.val (lineBundle_quasicoherent G.property) q)
  exact ⟨(dim 0).trans h0,(dim 1).trans h1⟩

def translated (e : Over.mk (𝟙 _) ⟶ X) (M : LineBundle (space X T)) (L : LineBundle X.left) :=
  product (lineClass e T M) (lineClass e T (pullbackLineBundle (first X T) L))

omit [IsAlgClosed k] in
lemma pull_translated (f : U ⟶ T) (M : LineBundle (space X T)) (N : LineBundle (space X U))
    (L : LineBundle X.left) (h : picClass (pullbackLineBundle (testMap X f) M) = picClass N) :
    pull (e := e) f (translated e M L) = translated e N L := by
  unfold translated
  rw [PicFunctor.pull_product,PicFunctor.pull_lineClass,PicFunctor.pull_lineClass]
  have he : picClass (pullbackLineBundle (testMap X f) (pullbackLineBundle (first X T) L)) =
      picClass (pullbackLineBundle (first X U) L) := first_comp (X := X) f (picClass L)
  apply forget_injective
  rw [forget_product,forget_product,forget_lineClass,forget_lineClass,forget_lineClass,
    forget_lineClass,h,he]

omit [IsAlgClosed k] in
lemma forget_origin
    (M : LineBundle (space X (origin k))) :
    forgetFrame (lineClass e (origin k) M) = picClass M := by
  rw [forget_lineClass, PicOpen.fieldTrivial (LineBundles.pullbackPicClass (mark e (origin k)) (picClass M)),
    inv_one,show LineBundles.pullbackPicClass (proj X (origin k)) 1 = 1 from
      map_one (pullbackPic _),mul_one]

/-- Descend to a finite type subalgebra, cancel the special fibre at a
rational point and twist it to G. The open good locus then contains the
generic point, so the same twist works over K. -/
lemma cover (hx : Hyp X) (e : Over.mk (𝟙 _) ⟶ X)
    (G : LineBundle X.left)
    (h0 : cohomologyDimension X.hom G.val 0 = 1)
    (h1 : cohomologyDimension X.hom G.val 1 = 0)
    {I : Type u} (L : I → LineBundle X.left)
    (rep : ∀ a : Pic X.left, ∃ i, picClass (L i) = a)
    (M : LineBundle (space X (stage k K))) :
    ∃ i, Good (translated e M (L i)) := by
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  obtain ⟨A,hf,N,hN⟩ := MODA02.descent k K X M
  obtain ⟨s⟩ := pointOf A hf
  let J := pullbackLineBundle (testMap X s) N
  obtain ⟨b,hb⟩ := first_surj (X := X) ((picClass J)⁻¹ * pullbackPic (first X (origin k)) (picClass G))
  obtain ⟨i,hi⟩ := rep b
  let a := translated e (T := stage k A) N (L i)
  have good : Good (pull s a) := by
    rw [show pull s a = translated e (T := origin k) J (L i) from
      pull_translated s N J (L i) rfl]
    apply good_origin hx _ G h0 h1
    unfold translated
    rw [forget_product,forget_origin,forget_origin]
    change picClass J * pullbackPic (first X (origin k)) (picClass (L i)) = _
    rw [hi,hb,mul_inv_cancel_left]
  obtain ⟨W,hw⟩ := (PicOpen.locus hx e _ a).1
  have hg : Good (pull (gen A) a) := (hw _).mpr
    (generic_mem A W _ ((hw s).mp good ⟨IsLocalRing.closedPoint k,rfl⟩))
  have he : picClass (pullbackLineBundle (testMap X (gen A)) N) = picClass M := by
    rw [genMap]
    exact Quotient.sound hN
  exact ⟨i,(pull_translated (e := e) (gen A) N M (L i) he) ▸
    (show Good (pull (gen A) (translated e N (L i))) from hg)⟩

theorem twists :
    Specs.GeoVolumeTwo.PicFieldTwists.twists.{u} := by
  intro k _ _ X hx e
  have hp := isProper_of_classicallyProjective X.hom hx.2.2.1
  have hs := MODA03.fieldCurve X.hom hx.1 hx.2.1 hp
  have hi := hx.2.2.2
  have hI := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have sm := hx.2.1
  let C := asNormalProperCurve X.hom (PicOpen.curveDim X.hom)
  have : Smooth C.structureMap := sm
  obtain ⟨G,h0,h1⟩ := exists_regular C hx.2.2.1
  constructor
  · refine ⟨CartierDiv C.scheme,bundle C,?_⟩
    intro K _ _ B M
    exact cover hx e G h0 h1 (bundle C) (index C) (K := K) M
  · intro d
    obtain ⟨D,hD⟩ := degrees C d
    exact ⟨bundle C D,(CurveDegree.normalComparison C _ D (Iso.refl _)).trans hD⟩

end GeoVolumeTwo.PicFieldTwists
