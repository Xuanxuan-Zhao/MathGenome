import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.TwistedFundamentalClass
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.CompactLocalDetection
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientedCoverManifold
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientationSheetExactSequences
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.TwistedLocalGenerator
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open P202Specs.SingularChains (ordinaryFunctor homology)
open Top03Specs.OrientationSheetExactSequences
open Top03Specs.OrientedCoverManifold (LiftsGenerator)
open Top03Specs.TwistedLocalGenerator
open Top03Specs.TwistedFundamentalClass

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

namespace Top03.TwistedFundamentalClass

open private signedSheetAt sheetInjOn from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientedCoverManifold

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}

def fundamentalClass_conditional :
    Top03Specs.TwistedFundamentalClass.Expected.fundamentalClassType.{u} :=
  Top03Specs.TwistedFundamentalClass.Expected.fundamentalClassValue.{u}

theorem dataExist_conditional
    (hAbsolute : Top03Specs.OrientationSheetExactSequences.Expected.absolute.{u}) :
    Top03Specs.TwistedFundamentalClass.Expected.dataExist.{u} := by
  intro n M _ _ _ A
  obtain ⟨D⟩ := hAbsolute A
  obtain ⟨A', hA', _⟩ := Top03.OrientedCoverManifold.manifold A
  obtain ⟨o, ho, _⟩ := Top03.OrientedCoverManifold.orientation A D.projectionContinuous A' hA'
  exact ⟨D, A', hA', o, ho⟩

private theorem homology_comp_apply {K L N : Chains.{u}} (f : K ⟶ L) (g : L ⟶ N)
    (j : ℤ) (a : K.homology j) :
    (homologyMap g j).hom ((homologyMap f j).hom a) =
      (homologyMap (f ≫ g) j).hom a := by
  rw [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

private theorem project_relative_apply {P Q : Pair.{u}} (f : P ⟶ Q) (j : ℤ)
    (a : homology ℤ ℤ P.space j) :
    ((relativeHomologyFunctor ℤ ℤ j).map f).hom
        ((homologyMap (projection (ordinaryFunctor ℤ ℤ) P) j).hom a) =
      (homologyMap ((ordinaryFunctor ℤ ℤ).map f.map ≫
        projection (ordinaryFunctor ℤ ℤ) Q) j).hom a := by
  change (homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) f) j).hom
      ((homologyMap (projection (ordinaryFunctor ℤ ℤ) P) j).hom a) = _
  rw [homology_comp_apply, projection_map]

private theorem ordinaryLocalValues_apply {X : Type u} [TopologicalSpace X] (n : ℕ)
    (a : homology ℤ ℤ (TopCat.of X) (n : ℤ)) (x : (Set.univ : Set X)) :
    ordinaryLocalValues n a x =
      (homologyMap (projection (ordinaryFunctor ℤ ℤ) (localPair X x.val)) (n : ℤ)).hom a := by
  change ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (pointMap x.property)).hom
    ((homologyMap (projection (ordinaryFunctor ℤ ℤ) (supportedPair X Set.univ))
      (n : ℤ)).hom a) = _
  rw [project_relative_apply]
  change (homologyMap ((ordinaryFunctor ℤ ℤ).map (𝟙 (TopCat.of X)) ≫
    projection (ordinaryFunctor ℤ ℤ) (localPair X x.val)) (n : ℤ)).hom a = _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

private theorem exists_ordinaryClass [CompactSpace M] {A' : Manifold n (IntegralCover A)}
    (o : Orientation ℤ A') :
    ∃ a : CoverHomology A (n : ℤ),
      ∀ z : (Set.univ : Set (IntegralCover A)),
        ordinaryLocalValues (X := IntegralCover A) n a z = o.val z.val := by
  letI : CompactSpace (IntegralCover A) := Top03.OrientedCoverManifold.compact A
  have h := P202.CompactOrientation.ordinaryFundamentalClass.{0,u} ℤ n
    (IntegralCover A) A' o (isCompact_univ : IsCompact (Set.univ : Set (IntegralCover A)))
  rcases h.2 with ⟨a, ha, _⟩
  exact ⟨a, fun z => ha z.val z.property⟩

private theorem ordinaryClass_normalized [CompactSpace M] {A' : Manifold n (IntegralCover A)}
    (o : Orientation ℤ A') :
    ∀ z, ordinaryLocalValues n (ordinaryClass (A := A) o) z = o.val z.val := by
  obtain ⟨a, ha⟩ := exists_ordinaryClass (A := A) o
  let f := ordinaryLocalValues (X := IntegralCover A) n
  let b (z : (Set.univ : Set (IntegralCover A))) : LocalGroup ℤ (IntegralCover A) z.val n :=
    o.val z.val
  have hInv : f (Function.invFun f b) = b := Function.invFun_eq ⟨a, funext ha⟩
  intro z
  exact congrFun hInv z

private theorem restrict_coverRestriction (x : M) (g : IntegralFiber A x)
    (a : CoverHomology A (n : ℤ)) :
    restrict (A := A) x g (coverRestriction A x a) =
      ordinaryLocalValues n a ⟨lift (A := A) x g, Set.mem_univ _⟩ := by
  rw [ordinaryLocalValues_apply]
  change ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (restrictionPair x g)).hom
    ((homologyMap (projection (ordinaryFunctor ℤ ℤ) (coverPair A (deleted x)))
      (n : ℤ)).hom a) = _
  rw [project_relative_apply]
  change (homologyMap ((ordinaryFunctor ℤ ℤ).map (𝟙 (coverSpace A)) ≫
    projection (ordinaryFunctor ℤ ℤ) (localPair (IntegralCover A) (lift (A := A) x g)))
      (n : ℤ)).hom a = _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

private theorem project_coverRestriction (D : AbsoluteData A) (x : M)
    (a : CoverHomology A (n : ℤ)) :
    project D.projectionContinuous x (coverRestriction A x a) =
      ordinaryLocalValues n ((homologyMap D.maps.p (n : ℤ)).hom a) ⟨x, Set.mem_univ _⟩ := by
  rw [ordinaryLocalValues_apply]
  change ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (projectionPair D.projectionContinuous x)).hom
    ((homologyMap (projection (ordinaryFunctor ℤ ℤ) (coverPair A (deleted x)))
      (n : ℤ)).hom a) = _
  rw [project_relative_apply]
  let p := projection (ordinaryFunctor ℤ ℤ) (localPair M x)
  have hp : (ordinaryFunctor ℤ ℤ).map (projectionPair D.projectionContinuous x).map =
      D.maps.p := D.projection_eq.symm
  calc
    _ = (homologyMap (D.maps.p ≫ p) (n : ℤ)).hom a :=
      congrArg (fun (f : _ ⟶ _) => (homologyMap (f ≫ p) (n : ℤ)).hom a) hp
    _ = _ := (homology_comp_apply D.maps.p p (n : ℤ) a).symm

private theorem generatorExists (A : Manifold n M) (x : M) : Nonempty (IntegralFiber A x) := by
  obtain ⟨e⟩ := (P202.LocalOrientation.localHomology ℤ n M A x n).1 rfl
  obtain ⟨g, hg⟩ := P202.LocalOrientation.exists_generator ℤ e
  exact ⟨⟨g, hg⟩⟩

private theorem comparison_tautological (D : AbsoluteData A)
    {A' : Manifold n (IntegralCover A)} (o : Orientation ℤ A')
    (ho : LiftsGenerator A D.projectionContinuous o.val) (x : M) (g : IntegralFiber A x)
    (c : LiftLocal (A := A) x g ≃ₗ[ℤ] LocalGroup ℤ M x n)
    (hc : IsLocalComparison D.projectionContinuous x g c) :
    c (o.val (lift (A := A) x g)) = g.val := by
  obtain ⟨B, b, hb, e, he, hz⟩ := signedSheetAt D.projectionContinuous (lift (A := A) x g)
  let hi := sheetInjOn he
  obtain ⟨a, ha, hpa⟩ := ho B b hb e he hi ⟨lift (A := A) x g, hz⟩
  exact (congrArg c ha.symm).trans ((hc B b hb e he hi hz a).trans hpa)

private theorem projection_ordinaryClass_zero [CompactSpace M] [ConnectedSpace M]
    (hCoordinates : Top03Specs.TwistedLocalGenerator.Expected.coordinates.{u})
    (D : AbsoluteData A) {A' : Manifold n (IntegralCover A)} (o : Orientation ℤ A')
    (ho : LiftsGenerator A D.projectionContinuous o.val) :
    (homologyMap D.maps.p (n : ℤ)).hom (ordinaryClass (A := A) o) = 0 := by
  apply (P202.CompactOrientation.absoluteToSupported_bijective ℤ (M := M) n).1
  apply Top03.CompactLocalDetection.localDetection n M A Set.univ isCompact_univ
  funext x
  change ordinaryLocalValues n ((homologyMap D.maps.p (n : ℤ)).hom
      (ordinaryClass (A := A) o)) x = ordinaryLocalValues n 0 x
  have hzero : ordinaryLocalValues n (0 : homology ℤ ℤ (TopCat.of M) (n : ℤ)) x = 0 := by
    rw [ordinaryLocalValues_apply, map_zero]
  rw [hzero, ← project_coverRestriction D]
  obtain ⟨g⟩ := generatorExists A x.val
  obtain ⟨C⟩ := hCoordinates A D.projectionContinuous x.val g
  rw [C.projects, C.restricts]
  change C.positive (restrict _ _ _) + C.negative (restrict _ _ _) = 0
  rw [restrict_coverRestriction, restrict_coverRestriction, ordinaryClass_normalized,
    ordinaryClass_normalized, comparison_tautological D o ho _ _ _ C.positiveComparison,
    comparison_tautological D o ho _ _ _ C.negativeComparison]
  exact add_neg_cancel g.val

private theorem ordinary_aboveDimension {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (B : Manifold n X) (j : ℤ) (hj : (n : ℤ) < j) :
    IsZero (homology ℤ ℤ (TopCat.of X) j) := by
  let P := supportedPair X (Set.univ : Set X)
  letI : IsEmpty P.sub := ⟨fun x => x.property (Set.mem_univ _)⟩
  exact (Top03.CompactLocalDetection.aboveDimension n X B Set.univ isCompact_univ j hj).of_iso
    (P202.LocalOrientation.emptySubspaceHomologyIso ℤ P j)

private theorem first_shortExact {O E B : Chains.{u}} (D : SheetMaps O E B) (h : D.Split) :
    D.first.ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact D.first
    (fun j => (h j).1.some.shortExact)

theorem fundamental_conditional
    (hCoordinates : Top03Specs.TwistedLocalGenerator.Expected.coordinates.{u}) :
    Top03Specs.TwistedFundamentalClass.Expected.fundamental.{u} := by
  intro n M _ _ _ A D A' o _ ho
  have hp := projection_ordinaryClass_zero hCoordinates D o ho
  have hS := first_shortExact D.maps D.split
  have hpre : ∃ a, signedInclusion D (n : ℤ) a = ordinaryClass (A := A) o :=
    (ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₂ (n : ℤ)) _ hp
  have hclass : signedInclusion D (n : ℤ) (fundamentalClass D o) =
      ordinaryClass (A := A) o :=
    Function.invFun_eq hpre
  refine ⟨ordinaryClass_normalized o, hp, hclass, fun a ha => ?_⟩
  have hNext := ordinary_aboveDimension A ((n : ℤ) + 1) (lt_add_one _)
  have hrel : (ComplexShape.down ℤ).Rel ((n : ℤ) + 1) (n : ℤ) := by simp
  have hi : Function.Injective (signedInclusion D (n : ℤ)) :=
    (ModuleCat.mono_iff_injective _).mp
      ((hS.homology_exact₁ _ _ hrel).mono_g (hNext.eq_zero_of_src _))
  exact hi (ha.trans hclass.symm)

theorem localNormalization_conditional
    (hCoordinates : Top03Specs.TwistedLocalGenerator.Expected.coordinates.{u})
    (hKernel : Top03Specs.TwistedLocalGenerator.Expected.kernel.{u})
    (hGenerator : Top03Specs.TwistedLocalGenerator.Expected.generator.{u}) :
    Top03Specs.TwistedFundamentalClass.Expected.localNormalization.{u} := by
  intro n M _ _ _ A D A' o hA' ho x R
  have hClass := (fundamental_conditional hCoordinates D o hA' ho).2.2.1
  have hCommutes :
      inject R (twistedRestriction A x (fundamentalClass D o)) =
        coverRestriction A x (ordinaryClass (A := A) o) := by
    rw [← hClass]
    let oRestrict := Top03Specs.LocalSingular.chainProjection (basePair (deleted x)) (orientation A)
    let eRestrict := projection (ordinaryFunctor ℤ ℤ) (coverPair A (deleted x))
    calc
      _ = (homologyMap (oRestrict ≫ R.maps.i) (n : ℤ)).hom (fundamentalClass D o) :=
        homology_comp_apply oRestrict R.maps.i _ _
      _ = (homologyMap (D.maps.i ≫ eRestrict) (n : ℤ)).hom (fundamentalClass D o) :=
        congrArg (fun (f : Top03Specs.LocalSingular.chains (orientation A) ⟶
            ordinary ℤ ℤ (coverPair A (deleted x))) =>
          (homologyMap f (n : ℤ)).hom (fundamentalClass D o))
          R.quotient.1.symm
      _ = _ := (homology_comp_apply D.maps.i eRestrict _ _).symm
  have hCanonical : IsCanonical R o.val (twistedRestriction A x (fundamentalClass D o)) := by
    intro g
    rw [hCommutes, restrict_coverRestriction, ordinaryClass_normalized]
  obtain ⟨g⟩ := generatorExists A x
  obtain ⟨C⟩ := hCoordinates A D.projectionContinuous x g
  obtain ⟨K⟩ := hKernel D x R g C
  exact ⟨hCanonical, ((hGenerator D R o ho g C K).2 _ hCanonical).1⟩

theorem aboveDimension_conditional
    (hAbsolute : Top03Specs.OrientationSheetExactSequences.Expected.absolute.{u}) :
    Top03Specs.TwistedFundamentalClass.Expected.aboveDimension.{u} := by
  intro n M _ _ _ A j hj
  obtain ⟨D⟩ := hAbsolute A
  obtain ⟨A', _, _⟩ := Top03.OrientedCoverManifold.manifold A
  letI := Top03.OrientedCoverManifold.compact A
  have hBase := ordinary_aboveDimension A (j + 1) (hj.trans (lt_add_one _))
  have hCover := ordinary_aboveDimension A' j hj
  have hS := first_shortExact D.maps D.split
  have hrel : (ComplexShape.down ℤ).Rel (j + 1) j := by simp
  exact (hS.homology_exact₁ _ _ hrel).isZero_X₂ (hBase.eq_of_src _ _) (hCover.eq_of_tgt _ _)

end Top03.TwistedFundamentalClass

universe v8_closure_29b0d9fb00c93a96_u0
theorem _root_.«Top03».«TwistedFundamentalClass».«aboveDimension» : _root_.«Top03Specs».«TwistedFundamentalClass».«Expected».«aboveDimension».{v8_closure_29b0d9fb00c93a96_u0} :=
  @_root_.«Top03».«TwistedFundamentalClass».«aboveDimension_conditional».{v8_closure_29b0d9fb00c93a96_u0} (@_root_.«Top03».«OrientationSheetExactSequences».«absolute».{v8_closure_29b0d9fb00c93a96_u0})
theorem _root_.«Top03».«TwistedFundamentalClass».«dataExist» : _root_.«Top03Specs».«TwistedFundamentalClass».«Expected».«dataExist».{v8_closure_29b0d9fb00c93a96_u0} :=
  @_root_.«Top03».«TwistedFundamentalClass».«dataExist_conditional».{v8_closure_29b0d9fb00c93a96_u0} (@_root_.«Top03».«OrientationSheetExactSequences».«absolute».{v8_closure_29b0d9fb00c93a96_u0})
theorem _root_.«Top03».«TwistedFundamentalClass».«fundamental» : _root_.«Top03Specs».«TwistedFundamentalClass».«Expected».«fundamental».{v8_closure_29b0d9fb00c93a96_u0} :=
  @_root_.«Top03».«TwistedFundamentalClass».«fundamental_conditional».{v8_closure_29b0d9fb00c93a96_u0} (@_root_.«Top03».«TwistedLocalGenerator».«coordinates».{v8_closure_29b0d9fb00c93a96_u0})
def _root_.«Top03».«TwistedFundamentalClass».«fundamentalClass» : _root_.«Top03Specs».«TwistedFundamentalClass».«Expected».«fundamentalClassType».{v8_closure_29b0d9fb00c93a96_u0} :=
  @_root_.«Top03».«TwistedFundamentalClass».«fundamentalClass_conditional».{v8_closure_29b0d9fb00c93a96_u0}
theorem _root_.«Top03».«TwistedFundamentalClass».«localNormalization» : _root_.«Top03Specs».«TwistedFundamentalClass».«Expected».«localNormalization».{v8_closure_29b0d9fb00c93a96_u0} :=
  @_root_.«Top03».«TwistedFundamentalClass».«localNormalization_conditional».{v8_closure_29b0d9fb00c93a96_u0} (@_root_.«Top03».«TwistedLocalGenerator».«coordinates».{v8_closure_29b0d9fb00c93a96_u0}) (@_root_.«Top03».«TwistedLocalGenerator».«kernel».{v8_closure_29b0d9fb00c93a96_u0}) (@_root_.«Top03».«TwistedLocalGenerator».«generator».{v8_closure_29b0d9fb00c93a96_u0})
