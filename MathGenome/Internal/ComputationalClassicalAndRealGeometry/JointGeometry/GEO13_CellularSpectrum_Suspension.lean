import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum_Suspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConeGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.ChainLongExactSequence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Order.ProjIcc

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped unitInterval Simplicial
open JointGeometry.Spectra.Specs
open JointGeometry.Homology.Specs (reducedChains reducedH reducedHomologyFunctor)
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.GoodPairQuotient
open P202.PrismHomotopy

universe u v

namespace JointGeometry.CellularSpectrum.Suspension

open JointGeometry.CellularSpectrum.Suspension.Specs
open JointGeometry.SpaceCofibers.Specs.ConeGeometry
open JointGeometry.SpaceCofibers.ConeGeometry (coneContractible coneBaseHomeomorph
  coneQuotientHomeomorph coneGoodPair coneBaseHomeomorph_apply coneQuotientHomeomorph_apply)

variable (R : Type v) [CommRing R]

open Opposite MonoidalCategory Functor.LaxMonoidal in
private theorem simplicialPrism_natural
    {A B C D : TopCat.{u}} {f₀ f₁ : A ⟶ B} {g₀ g₁ : C ⟶ D}
    (H : TopCat.Homotopy f₀ f₁) (K : TopCat.Homotopy g₀ g₁)
    (a : A ⟶ C) (b : B ⟶ D) (h : (a ▷ TopCat.I) ≫ K.h = H.h ≫ b)
    (n : ℕ) (j : Fin (n+1)) :
    (TopCat.toSSet.map a).app (op ⦋n⦌) ≫ K.toSSet.toSimplicialObjectHomotopy.h j =
      H.toSSet.toSimplicialObjectHomotopy.h j ≫ (TopCat.toSSet.map b).app (op ⦋n+1⦌) := by
  have square : (TopCat.toSSet.map a ▷ _) ≫ K.toSSet.h =
      H.toSSet.h ≫ TopCat.toSSet.map b := by
    dsimp [TopCat.Homotopy.toSSet]
    rw [← whisker_exchange_assoc, μ_natural_left_assoc, ← TopCat.toSSet.map_comp, h,
      TopCat.toSSet.map_comp]
    simp only [Category.assoc]
  ext x
  change ((SSet.yonedaEquiv.symm ((TopCat.toSSet.map a).app _ x) ▷ _ ≫ K.toSSet.h).app _ _) =
    (((SSet.yonedaEquiv.symm x ▷ _ ≫ H.toSSet.h) ≫ TopCat.toSSet.map b).app _ _)
  rw [← SSet.yonedaEquiv_symm_comp, comp_whiskerRight, Category.assoc, square, Category.assoc]

open MonoidalCategory in
private theorem reducedPrism_natural
    {A B C D : TopCat.{u}} {f₀ f₁ : A ⟶ B} {g₀ g₁ : C ⟶ D}
    (H : TopCat.Homotopy f₀ f₁) (K : TopCat.Homotopy g₀ g₁)
    (a : A ⟶ C) (b : B ⟶ D) (h : (a ▷ TopCat.I) ≫ K.h = H.h ≫ b) (i j : ℤ) :
    ((reducedChains R).map a).f i ≫ (reducedPrism R R K).hom i j =
      (reducedPrism R R H).hom i j ≫ ((reducedChains R).map b).f j := by
  apply extendPrism_natural
  intro m n
  cases m with
  | zero => cases n <;> simp [augmentedPrism]
  | succ m =>
    cases n with
    | zero => simp [augmentedPrism]
    | succ n =>
      simp only [augmentedPrism]
      change (chainMap R R a).f m ≫ (chainPrism R R K).hom m n =
        (chainPrism R R H).hom m n ≫ (chainMap R R b).f n
      by_cases e : m + 1 = n
      · subst n
        simp only [chainPrism, Homotopy.symm_hom,
          CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy,
          CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
          neg_neg, Preadditive.comp_sum, Preadditive.sum_comp,
          Preadditive.comp_zsmul, Preadditive.zsmul_comp]
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        simpa [chainMap, chainFunctor, CategoryTheory.SimplicialObject.Homotopy.whiskerRight]
          using congrArg ((finsuppFunctor R R).map) (simplicialPrism_natural H K a b h m k)
      · rw [(chainPrism R R K).zero m n (by simpa using e),
          (chainPrism R R H).zero m n (by simpa using e)]
        simp

theorem prismPostcomposition : Specs.prismPostcomposition.{u,v} := by
  intro R _ X Y Z f g d
  have h := reducedPrism_natural R (cylinder f) (cylinder (g.comp f))
    (𝟙 X.space) (basedArrow g) (by ext p; rfl) d (d + 1)
  rw [show (reducedChains R).map (𝟙 X.space) = 𝟙 _ from (reducedChains R).map_id _,
    id_f, Category.id_comp] at h
  exact h

theorem stageComparison : Specs.stageComparison.{u,v} := by
  intro R _ E n k s _
  rw [← prismPostcomposition R (BasedMap.id _) (E.structureMap n)]
  have h : (E.structureMap n).comp (BasedMap.id _) = E.structureMap n := rfl
  rw [h]
  let P := reducedPrism R R (cylinder (E.structureMap n))
  change P.hom (k+n) ((k+n)+1) =
    P.hom (k+n) (k + ((n+1 : ℕ) : ℤ)) ≫ eqToHom _
  have transport {a b : ℤ} (e : a = b) :
      P.hom (k+n) b = P.hom (k+n) a ≫
        eqToHom (congrArg (chain R (E.stage (n+1))).X e) := by
    subst b
    simp
  exact transport (by omega)


private abbrev Cx := ChainComplex (ModuleCat.{max u v} R) ℤ

private def cycle {K : Cx.{u,v} R} {d j : ℤ} (hj : d - 1 = j)
    (z : K.X d) (hz : K.d d j z = 0) : K.cycles d :=
  K.cyclesMk z j (by simpa using hj) hz

private theorem cycle_inclusion {K : Cx.{u,v} R} {d j : ℤ} (hj : d - 1 = j)
    (z : K.X d) (hz : K.d d j z = 0) : K.iCycles d (cycle R hj z hz) = z := by
  exact K.i_cyclesMk z j (by simpa using hj) hz

private theorem cycle_map {K L : Cx.{u,v} R} (f : K ⟶ L) {d j : ℤ} (hj : d - 1 = j)
    (z : K.X d) (hz : K.d d j z = 0) (hw : L.d d j (f.f d z) = 0) :
    cyclesMap f d (cycle R hj z hz) = cycle R hj (f.f d z) hw := by
  apply (ModuleCat.mono_iff_injective (L.iCycles d)).mp inferInstance
  rw [cycle_inclusion]
  have h := ConcreteCategory.congr_hom (cyclesMap_i f d) (cycle R hj z hz)
  exact h.trans (congrArg (f.f d) (cycle_inclusion R hj z hz))

private theorem class_map {K L : Cx.{u,v} R} (f : K ⟶ L) {d j : ℤ} (hj : d - 1 = j)
    (z : K.X d) (hz : K.d d j z = 0) (hw : L.d d j (f.f d z) = 0) :
    homologyMap f d (K.homologyπ d (cycle R hj z hz)) =
      L.homologyπ d (cycle R hj (f.f d z) hw) := by
  exact (ConcreteCategory.congr_hom (homologyπ_naturality f d) _).trans
    (congrArg (L.homologyπ d) (cycle_map R f hj z hz hw))

private theorem d_map {K L : Cx.{u,v} R} (f : K ⟶ L) {d j : ℤ} (z : K.X d)
    (hz : K.d d j z = 0) : L.d d j (f.f d z) = 0 := by
  simpa only [ModuleCat.comp_apply, hz, map_zero] using ConcreteCategory.congr_hom (f.comm d j) z

/-- On a cycle in the regraded stage, the stabilized transition is the
positive suspension isomorphism followed by the structure map on homology. -/
theorem stageTransition_on_class (E : Spectrum.{u}) (n : ℕ) (k : ℤ)
    (s : reducedH R (E.stage n).space (k+n) ⟶
      reducedH R (suspension (E.stage n)).space (k+n+1))
    (hs : Realizes R s) (z : (chain R (E.stage n)).X (k+n))
    (hz : (chain R (E.stage n)).d (k+n) (k+n-1) z = 0) :
    let K := chain R (E.stage (n+1))
    let w := (eqToHom (congrArg K.X
      (show k + ((n+1 : ℕ) : ℤ) = k+n+1 by omega)))
        ((JointGeometry.StableChains.Specs.stageTransition R E n).f k z)
    ∃ hw : K.d (k+n+1) (k+n) w = 0,
      homologyMapOf R (E.structureMap n) (k+n+1) (s (classOf R (k+n) z hz)) =
        K.homologyπ (k+n+1) (K.cyclesMk w (k+n) (by simp) hw) := by
  let d := k + (n : ℤ)
  let y := prism R (BasedMap.id (suspension (E.stage n))) d z
  let F := (reducedChains R).map (basedArrow (E.structureMap n))
  have e := ConcreteCategory.congr_hom (stageComparison R E n k s hs) z
  obtain ⟨hy,he⟩ := hs z hz
  let K := chain R (E.stage (n+1))
  let w := (eqToHom (congrArg K.X
    (show k + ((n+1 : ℕ) : ℤ) = k+n+1 by omega)))
      ((JointGeometry.StableChains.Specs.stageTransition R E n).f k z)
  change F.f (d+1) y = w at e
  have hF := d_map R F y hy
  have hw : K.d (d+1) d w = 0 := e ▸ hF
  refine ⟨hw, ?_⟩
  have hidx : (d+1)-1 = d := by omega
  change homologyMap F (d+1) (s (classOf R d z hz)) =
    K.homologyπ (d+1) (cycle R hidx w hw)
  rw [he]
  refine (class_map R F hidx y hy hF).trans ?_
  congr 1
  apply (ModuleCat.mono_iff_injective (K.iCycles (d+1))).mp inferInstance
  rw [cycle_inclusion, cycle_inclusion]
  exact e

private theorem homology_hom_ext {K : Cx.{u,v} R} {d : ℤ} {M : ModuleCat.{max u v} R}
    {f g : K.homology d ⟶ M}
    (h : ∀ (z : K.X d) (hz : K.d d (d-1) z = 0),
      f (K.homologyπ d (cycle R rfl z hz)) = g (K.homologyπ d (cycle R rfl z hz))) : f = g := by
  apply (cancel_epi (K.homologyπ d)).mp
  ext x
  let z := K.iCycles d x
  have hz : K.d d (d-1) z = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d d (d-1)) x
  have hx : cycle R rfl z hz = x := by
    apply (ModuleCat.mono_iff_injective (K.iCycles d)).mp inferInstance
    exact cycle_inclusion R rfl z hz
  simpa only [ModuleCat.comp_apply, hx] using h z hz

private theorem prism_boundary {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (d : ℤ)
    (z : ((reducedChains R).obj X).X d)
    (hz : ((reducedChains R).obj X).d d (d - 1) z = 0) :
    ((reducedChains R).obj Y).d (d+1) d ((reducedPrism R R H).hom d (d+1) z) =
      ((reducedChains R).map g).f d z - ((reducedChains R).map f).f d z := by
  have h := (reducedPrism R R H).comm d
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel d (d-1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (d+1) d by simp)] at h
  have hz' := ConcreteCategory.congr_hom h z
  change ((reducedChains R).map g).f d z =
    _ + _ + ((reducedChains R).map f).f d z at hz'
  change ((reducedChains R).map g).f d z =
    (((reducedChains R).obj X).d d (d - 1) ≫ (reducedPrism R R H).hom (d-1) d) z +
      (((reducedPrism R R H).hom d (d+1)) ≫ ((reducedChains R).obj Y).d (d+1) d) z +
      ((reducedChains R).map f).f d z at hz'
  apply eq_sub_of_add_eq
  simpa only [ModuleCat.comp_apply, hz, map_zero, zero_add, add_zero]
    using hz'.symm

private def coneCylinder (X : BasedSpace.{u}) :
    TopCat.Homotopy (basedArrow (BasedMap.const X (reducedCone X))) (basedArrow (coneBase X)) where
  toFun := coneMk X
  continuous_toFun := (coneMk X).continuous
  map_zero_left _ := coneMk_eq_point (Or.inl rfl)
  map_one_left _ := rfl

private def conePairSequence (X : BasedSpace.{u}) :=
  P202Specs.RelativeSingularChains.sequence (reducedFunctor R R) (conePair X)

private theorem conePairExact (X : BasedSpace.{u}) :
    P202Specs.ChainLES.DegreewiseShortExact (conePairSequence R X) :=
  P202.RelativeSingularChains.reduced_short_exact R R (conePair X)

private def coneConnecting (X : BasedSpace.{u}) (d : ℤ) :
    reducedRelativeHomology R R (conePair X) (d+1) ≅ reducedHomology R R (conePair X).sub d := by
  letI : ContractibleSpace (conePair X).space := coneContractible X
  exact (shortExact_of_degreewise_shortExact _ (conePairExact R X)).δIso (d+1) d (by simp)
    (P202.PrismHomotopy.contractible R R _ _) (P202.PrismHomotopy.contractible R R _ _)

private def quotientHomologyIso (D : Data.{u}) (n : ℕ) :
    reducedRelativeHomology R R D.pair n ≅ reducedHomology R R (quotientSpace D.pair) n := by
  letI := P202.GoodPairQuotient.reduced_relative_quotient_isIso_conditional
    P202.Excision.isomorphism P202.Excision.naturality R D n
  letI := P202.GoodPairQuotient.quotient_reduced_projection_isIso R D.pair D.nonempty n
  exact asIso (homologyMap (relativeMap (reducedFunctor R R) (quotientPairMap D.pair)) (n : ℤ)) ≪≫
    (asIso (homologyMap (projection (reducedFunctor R R) (quotientPair D.pair)) (n : ℤ))).symm

private theorem quotientHomologyIso_projection (D : Data.{u}) (n : ℕ) :
    (quotientHomologyIso R D n).hom ≫
      homologyMap (projection (reducedFunctor R R) (quotientPair D.pair)) (n : ℤ) =
    homologyMap (relativeMap (reducedFunctor R R) (quotientPairMap D.pair)) (n : ℤ) := by
  simp [quotientHomologyIso]

private theorem prism_precomposition {X Y : BasedSpace.{u}} (f : BasedMap X Y) (d : ℤ) :
    ((reducedChains R).map (basedArrow f)).f d ≫
      prism R (BasedMap.id (suspension Y)) d = prism R (suspMap f) d := by
  have h := reducedPrism_natural R (cylinder (suspMap f))
    (cylinder (BasedMap.id (suspension Y))) (basedArrow f) (𝟙 _) (by ext p; rfl) d (d+1)
  rw [show (reducedChains R).map (𝟙 (suspension Y).space) = 𝟙 _ from
    (reducedChains R).map_id _, id_f, Category.comp_id] at h
  exact h

theorem suspensionNaturality : Specs.suspensionNaturality.{u,v} := by
  intro R _ X Y f d s t hs ht
  apply homology_hom_ext R
  intro z hz
  let fC := (reducedChains R).map (basedArrow f)
  let sfC := (reducedChains R).map (basedArrow (suspMap f))
  obtain ⟨hw, hsw⟩ := hs z hz
  obtain ⟨hw', htw⟩ := ht (fC.f d z) (d_map R fC z hz)
  change t (homologyMap fC d _) = homologyMap sfC (d+1) (s _)
  rw [class_map R fC rfl z hz (d_map R fC z hz)]
  change t (classOf R d _ _) = homologyMap sfC (d+1) (s (classOf R d z hz))
  rw [htw, hsw]
  have hi : d + 1 - 1 = d := by omega
  let w := prism R (BasedMap.id (suspension X)) d z
  change (chain R (suspension Y)).homologyπ _ (cycle R hi _ hw') =
    homologyMap sfC (d+1) ((chain R (suspension X)).homologyπ _ (cycle R hi w hw))
  rw [class_map R sfC hi w hw (d_map R sfC w hw)]
  congr 1
  apply (ModuleCat.mono_iff_injective ((chain R (suspension Y)).iCycles (d+1))).mp inferInstance
  rw [cycle_inclusion, cycle_inclusion]
  exact ConcreteCategory.congr_hom ((prism_precomposition R f d).trans
    (prismPostcomposition R (BasedMap.id (suspension X)) (suspMap f) d)) z


private def quotientHomologyIsoAt (D : Data.{u}) (j : ℤ) (hj : 0 ≤ j) :
    reducedRelativeHomology R R D.pair j ≅ reducedHomology R R (quotientSpace D.pair) j := by
  cases j with
  | ofNat n => exact quotientHomologyIso R D n
  | negSucc n => omega

private theorem quotientHomologyIsoAt_projection (D : Data.{u}) (j : ℤ) (hj : 0 ≤ j) :
    (quotientHomologyIsoAt R D j hj).hom ≫
      homologyMap (projection (reducedFunctor R R) (quotientPair D.pair)) j =
    homologyMap (relativeMap (reducedFunctor R R) (quotientPairMap D.pair)) j := by
  cases j with
  | ofNat n => exact quotientHomologyIso_projection R D n
  | negSucc n => omega

private def coneVertex (X : BasedSpace.{u}) : (conePair X).sub :=
  ⟨coneBase X X.point, X.point, rfl⟩

private def coneBaseConstant (X : BasedSpace.{u}) : X.space ⟶ (conePair X).sub :=
  TopCat.ofHom (ContinuousMap.const _ (coneVertex X))

private theorem coneBaseConstant_homology (X : BasedSpace.{u}) (d : ℤ) :
    homologyMap ((reducedFunctor R R).map (coneBaseConstant X)) d = 0 := by
  let P := TopCat.of (PUnit.{u+1})
  let f : X.space ⟶ P := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let g : P ⟶ (conePair X).sub := TopCat.ofHom (ContinuousMap.const _ (coneVertex X))
  have h : f ≫ g = coneBaseConstant X := rfl
  rw [← h, Functor.map_comp, homologyMap_comp]
  have hP : IsZero (reducedHomology R R P d) := P202.PrismHomotopy.contractible R R P d
  rw [hP.eq_of_tgt (homologyMap ((reducedFunctor R R).map f) d) 0, zero_comp]

private theorem cone_prism_lift (X : BasedSpace.{u}) [T1Space X] (d : ℤ)
    (z : (chain R X).X d) (hz : (chain R X).d d (d-1) z = 0) :
    let S := conePairSequence R X
    let e := (reducedFunctor R R).map (TopCat.isoOfHomeo (X := X.space) (Y := (conePair X).sub) (coneBaseHomeomorph X)).hom
    let c := (reducedPrism R R (coneCylinder X)).hom d (d+1) z
    let x := e.f d z - ((reducedFunctor R R).map (coneBaseConstant X)).f d z
    S.f.f d x = S.X₂.d (d+1) d c := by
  dsimp only
  let F := reducedFunctor R R
  let a := (TopCat.isoOfHomeo (X := X.space) (Y := (conePair X).sub) (coneBaseHomeomorph X)).hom
  let b := coneBaseConstant X
  let i := (conePair X).inclusion
  have h₁ : a ≫ i = basedArrow (coneBase X) := rfl
  have h₀ : b ≫ i = basedArrow (BasedMap.const X (reducedCone X)) := by
    ext p
    exact (coneBase X).point_eq
  have h := prism_boundary R (coneCylinder X) d z hz
  change (F.map i).f d ((F.map a).f d z - (F.map b).f d z) = _
  refine Eq.trans ?_ h.symm
  rw [map_sub]
  have hA := (F.map_comp a i).symm.trans (congrArg F.map h₁)
  have hB := (F.map_comp b i).symm.trans (congrArg F.map h₀)
  exact congrArg₂ Sub.sub (ConcreteCategory.congr_hom (congrArg (fun f => f.f d) hA) z)
    (ConcreteCategory.congr_hom (congrArg (fun f => f.f d) hB) z)

private theorem quotient_prism_lift (X : BasedSpace.{u}) (d : ℤ) :
    (reducedPrism R R (coneCylinder X)).hom d (d+1) ≫
      ((reducedFunctor R R).map
        (quotientProjection (conePair X) ≫ (TopCat.isoOfHomeo (coneQuotientHomeomorph X)).hom)).f
          (d+1) =
      prism R (BasedMap.id (suspension X)) d := by
  let q := quotientProjection (conePair X) ≫ (TopCat.isoOfHomeo (coneQuotientHomeomorph X)).hom
  have h := reducedPrism_natural R (coneCylinder X) (cylinder (BasedMap.id (suspension X)))
    (𝟙 X.space) q (by
      ext p
      change suspMk X (TopCat.I.homeomorph p.2) p.1 =
        coneQuotientHomeomorph X (quotientProjection (conePair X) (coneMk X (_, _)))
      rw [coneQuotientHomeomorph_apply]
      rfl) d (d+1)
  rw [show (reducedChains R).map (𝟙 X.space) = 𝟙 _ from (reducedChains R).map_id _,
    id_f, Category.id_comp] at h
  exact h.symm

private def coneQuotientComparison (X : BasedSpace.{u}) (D : Data.{u})
    (hD : D.pair = conePair X) (j : ℤ) (hj : 0 ≤ j) :
    reducedRelativeHomology R R (conePair X) j ≅
      reducedHomology R R (quotientSpace (conePair X)) j :=
  eqToIso (congrArg (fun P => reducedRelativeHomology R R P j) hD.symm) ≪≫
    quotientHomologyIsoAt R D j hj ≪≫
    eqToIso (congrArg (fun P => reducedHomology R R (quotientSpace P) j) hD)

private theorem coneQuotientComparison_projection (X : BasedSpace.{u}) (D : Data.{u})
    (hD : D.pair = conePair X) (j : ℤ) (hj : 0 ≤ j) :
    (coneQuotientComparison R X D hD j hj).hom ≫
      homologyMap (projection (reducedFunctor R R) (quotientPair (conePair X))) j =
    homologyMap (relativeMap (reducedFunctor R R) (quotientPairMap (conePair X))) j := by
  rcases D with ⟨P, data⟩
  change P = conePair X at hD
  subst P
  simpa [coneQuotientComparison] using quotientHomologyIsoAt_projection R _ j hj

private theorem quotient_on_lift (X : BasedSpace.{u}) (D : Data.{u})
    (hD : D.pair = conePair X) (d : ℤ) (hd : 0 ≤ d+1)
    (c : ((conePairSequence R X).X₂).X (d+1))
    (hy : (conePairSequence R X).X₃.d (d+1) d ((conePairSequence R X).g.f (d+1) c) = 0)
    (hw : ((reducedFunctor R R).obj (quotientSpace (conePair X))).d (d+1) d
      (((reducedFunctor R R).map (quotientProjection (conePair X))).f (d+1) c) = 0) :
    (coneQuotientComparison R X D hD (d+1) hd).hom
      ((conePairSequence R X).X₃.homologyπ (d+1) (cycle R (by omega) _ hy)) =
    ((reducedFunctor R R).obj (quotientSpace (conePair X))).homologyπ (d+1)
      (cycle R (by omega) _ hw) := by
  let F := reducedFunctor R R
  let P := conePair X
  let S := conePairSequence R X
  let p := projection F (quotientPair P)
  let r := relativeMap F (quotientPairMap P)
  let e := coneQuotientComparison R X D hD (d+1) hd
  have hi : d+1-1=d := by omega
  have hn : P.subspace.Nonempty := ⟨coneBase X X.point, X.point, rfl⟩
  haveI : IsIso (homologyMap p (d+1)) :=
    P202.GoodPairQuotient.quotient_reduced_projection_isIso R P hn (d+1)
  apply (ModuleCat.mono_iff_injective (homologyMap p (d+1))).mp inferInstance
  change (e.hom ≫ homologyMap p (d+1)) (S.X₃.homologyπ (d+1) (cycle R hi _ hy)) =
    homologyMap p (d+1) ((F.obj (quotientSpace P)).homologyπ (d+1) (cycle R hi _ hw))
  rw [coneQuotientComparison_projection]
  erw [class_map R r hi _ hy (d_map R r _ hy), class_map R p hi _ hw (d_map R p _ hw)]
  congr 1
  apply (ModuleCat.mono_iff_injective ((relativeComplex F (quotientPair P)).iCycles (d+1))).mp inferInstance
  rw [cycle_inclusion, cycle_inclusion]
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.f (d+1))
    (projection_map F (quotientPairMap P))) c

private theorem suspensionIsoAt (X : BasedSpace.{u}) [T1Space X] (D : Data.{u})
    (hD : D.pair = conePair X) (d : ℤ) (hd : 0 ≤ d+1) :
    ∃ s : reducedH R X.space d ≅ reducedH R (suspension X).space (d+1),
      Realizes R s.hom := by
  let F := reducedFunctor R R
  let b : X.space ≅ (conePair X).sub := TopCat.isoOfHomeo (coneBaseHomeomorph X)
  let q := (TopCat.isoOfHomeo (coneQuotientHomeomorph X))
  let H := fun j => homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℤ) j
  let S := conePairSequence R X
  let δ := coneConnecting R X d
  let e := coneQuotientComparison R X D hD (d+1) hd
  let s := (H d).mapIso (F.mapIso b) ≪≫ δ.symm ≪≫ e ≪≫ (H (d+1)).mapIso (F.mapIso q)
  refine ⟨s, ?_⟩
  intro z hz
  have hi : d + 1 - 1 = d := by omega
  let c := (reducedPrism R R (coneCylinder X)).hom d (d+1) z
  let x := (F.map b.hom).f d z - (F.map (coneBaseConstant X)).f d z
  have hx := cone_prism_lift R X d z hz
  change S.f.f d x = S.X₂.d (d+1) d c at hx
  have hxc : S.X₁.d d (d-1) x = 0 := by
    change (F.obj (conePair X).sub).d d (d-1) x = 0
    simp only [x, map_sub, d_map R (F.map b.hom) z hz,
      d_map R (F.map (coneBaseConstant X)) z hz, sub_zero]
  let y := S.g.f (d+1) c
  have hy : S.X₃.d (d+1) d y = 0 := by
    change S.X₃.d (d+1) d (S.g.f (d+1) c) = 0
    rw [← ModuleCat.comp_apply, S.g.comm, ModuleCat.comp_apply, ← hx, ← ModuleCat.comp_apply]
    rw [show S.f.f d ≫ S.g.f d = 0 by
      have h := congrArg (fun f => f.f d) S.zero
      exact h]
    rfl
  have hδ : δ.hom (S.X₃.homologyπ _ (cycle R hi y hy)) =
      S.X₁.homologyπ _ (cycle R rfl x hxc) :=
    P202.ChainLES.lift_formula S (conePairExact R X) (d+1) d (by simp)
      y hy c rfl x hx (by
        change S.X₁.d d ((ComplexShape.down ℤ).next d) x = 0
        rw [show (ComplexShape.down ℤ).next d = d-1 by simp]
        exact hxc)
  have hc : S.X₁.homologyπ d (cycle R rfl x hxc) =
      homologyMap (F.map b.hom) d (classOf R d z hz) := by
    let z₁ := cycle R rfl ((F.map b.hom).f d z) (d_map R (F.map b.hom) z hz)
    let z₀ := cycle R rfl ((F.map (coneBaseConstant X)).f d z)
      (d_map R (F.map (coneBaseConstant X)) z hz)
    have hcycles : cycle R rfl x hxc = z₁ - z₀ := by
      apply (ModuleCat.mono_iff_injective (S.X₁.iCycles d)).mp inferInstance
      rw [map_sub, cycle_inclusion]
      change x = _ - _
      rw [show S.X₁.iCycles d z₁ = _ from cycle_inclusion R rfl _ _,
        show S.X₁.iCycles d z₀ = _ from cycle_inclusion R rfl _ _]
    have hz₁ := class_map R (F.map b.hom) rfl z hz (d_map R (F.map b.hom) z hz)
    have hz₀ := class_map R (F.map (coneBaseConstant X)) rfl z hz
      (d_map R (F.map (coneBaseConstant X)) z hz)
    rw [coneBaseConstant_homology R X d] at hz₀
    rw [hcycles, map_sub]
    change (F.obj (conePair X).sub).homologyπ d z₁ -
      (F.obj (conePair X).sub).homologyπ d z₀ = _
    change (0 : reducedH R X.space d ⟶ _ ) (classOf R d z hz) =
      (F.obj (conePair X).sub).homologyπ d z₀ at hz₀
    have hz₀' : (F.obj (conePair X).sub).homologyπ d z₀ = 0 := hz₀.symm
    rw [hz₀', sub_zero]
    exact hz₁.symm
  have hinv : δ.inv (homologyMap (F.map b.hom) d (classOf R d z hz)) =
      S.X₃.homologyπ _ (cycle R hi y hy) := by
    rw [← hc, ← hδ, ← ModuleCat.comp_apply, δ.hom_inv_id]
    rfl
  have hw : (chain R (suspension X)).d (d+1) d
      (prism R (BasedMap.id (suspension X)) d z) = 0 := by
    rw [prism_boundary R (cylinder (BasedMap.id (suspension X))) d z hz, sub_self]
  refine ⟨hw, ?_⟩
  change homologyMap (F.map q.hom) (d+1)
      (e.hom (δ.inv (homologyMap (F.map b.hom) d (classOf R d z hz)))) = _
  rw [hinv]
  let v := F.map (quotientProjection (conePair X))
  let w := v.f (d+1) c
  have hv : (F.obj (quotientSpace (conePair X))).d (d+1) d w = 0 := by
    have h := prism_boundary R (coneCylinder X) d z hz
    have hmap := ConcreteCategory.congr_hom (v.comm (d+1) d) c
    change (F.obj (quotientSpace (conePair X))).d (d+1) d w =
      v.f d (S.X₂.d (d+1) d c) at hmap
    change S.X₂.d (d+1) d c =
      (F.map (basedArrow (coneBase X))).f d z -
        (F.map (basedArrow (BasedMap.const X (reducedCone X)))).f d z at h
    have he : basedArrow (coneBase X) ≫ quotientProjection (conePair X) =
        basedArrow (BasedMap.const X (reducedCone X)) ≫ quotientProjection (conePair X) := by
      ext a
      exact Quotient.sound (Or.inr ⟨⟨a,rfl⟩, ⟨X.point,(coneBase X).point_eq⟩⟩)
    have hey := ((F.map_comp (basedArrow (coneBase X)) (quotientProjection (conePair X))).symm.trans
      (congrArg F.map he)).trans
      (F.map_comp (basedArrow (BasedMap.const X (reducedCone X))) (quotientProjection (conePair X)))
    rw [hmap, h, map_sub]
    exact sub_eq_zero.mpr (ConcreteCategory.congr_hom (congrArg (fun f => f.f d) hey) z)
  rw [quotient_on_lift R X D hD d hd c hy hv,
    class_map R (F.map q.hom) hi w hv (d_map R (F.map q.hom) w hv)]
  congr 1
  apply (ModuleCat.mono_iff_injective ((chain R (suspension X)).iCycles (d+1))).mp inferInstance
  change (chain R (suspension X)).iCycles (d+1) (cycle R hi _ _) =
    (chain R (suspension X)).iCycles (d+1) (cycle R hi _ hw)
  rw [cycle_inclusion, cycle_inclusion]
  have hh := ConcreteCategory.congr_hom (quotient_prism_lift R X d) z
  rw [F.map_comp, comp_f] at hh
  exact hh

private theorem negativeReduced (X : BasedSpace.{u}) (d : ℤ) (h : d < 0) :
    IsZero (reducedH R X.space d) := by
  by_cases e : d = -1
  · subst d
    letI : Nonempty X.space := ⟨X.point⟩
    exact P202.SingularDegreeZero.nonemptyReducedMinusOne R R X.space
  · exact (P202.SingularChains.reduced_below_minus_one R R X.space d (by omega)).2

theorem suspensionIso : Specs.suspensionIso.{u,v} := by
  intro R _ X _ D hD d
  by_cases hd : 0 ≤ d+1
  · exact suspensionIsoAt R X D hD d hd
  let hX := negativeReduced R X d (by omega)
  let hY := negativeReduced R (suspension X) (d+1) (by omega)
  refine ⟨hX.iso hY, fun z hz => ?_⟩
  have hw : (chain R (suspension X)).d (d+1) d
      (prism R (BasedMap.id (suspension X)) d z) = 0 := by
    rw [prism_boundary R (cylinder (BasedMap.id (suspension X))) d z hz, sub_self]
  letI := ModuleCat.isZero_iff_subsingleton.mp hY
  exact ⟨hw, Subsingleton.elim _ _⟩

theorem cwSuspensionIso : Specs.cwSuspensionIso.{u,v} := by
  intro R _ X d
  letI : T2Space X.toBasedSpace := X.hausdorff
  exact suspensionIso R X.toBasedSpace (coneGoodPair (JointGeometry.SpaceCofibers.basedCellular X)) rfl d


open Set in
theorem cwGoodBasepoint : Specs.cwGoodBasepoint.{u} := by
  intro X
  let A := JointGeometry.SpaceCofibers.basedCellular X
  letI := A.cellular
  obtain ⟨B, hB⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex
    A.point A.vertex
  obtain ⟨W, ho, hsub, H, h₀, h₁, hfix⟩ := P202.Topology.subcomplexNeighborhood B
  refine ⟨{
    pair := basepointPair X.toBasedSpace
    nonempty := singleton_nonempty _
    closed := by
      change IsClosed ({A.point} : Set A.toBasedSpace)
      rw [← hB]
      exact P202.Topology.subcomplexClosed B
    neighborhood := W
    open_neighborhood := ho
    subset_neighborhood := by
      change ({A.point} : Set A.toBasedSpace) ⊆ W
      rw [← hB]
      exact hsub
    deformation := H.comp ⟨Prod.swap, continuous_swap⟩
    at_zero := h₀
    at_one := fun x => by
      change (H (x,1)).val ∈ ({A.point} : Set A.toBasedSpace)
      rw [← hB]
      exact h₁ x
    fixes := fun t x hx => hfix x t (by
      rw [hB]
      exact hx)
  }, rfl⟩

open Set in
private structure LocalContraction (X : BasedSpace.{u}) where
  neighborhood : Set X
  isOpen : IsOpen neighborhood
  contains : X.point ∈ neighborhood
  deform : C(I × neighborhood, neighborhood)
  start : ∀ x, deform (0,x) = x
  finish : ∀ x, (deform (1,x)).val = X.point
  fixed : ∀ t, deform (t,⟨X.point,contains⟩) = ⟨X.point,contains⟩

open Set in
private theorem LocalContraction.goodBasepoint {X : BasedSpace.{u}}
    (L : LocalContraction X) (hc : IsClosed ({X.point} : Set X)) : HasGoodBasepoint X :=
  ⟨{
    pair := basepointPair X
    nonempty := singleton_nonempty _
    closed := hc
    neighborhood := L.neighborhood
    open_neighborhood := L.isOpen
    subset_neighborhood := singleton_subset_iff.mpr L.contains
    deformation := L.deform
    at_zero := L.start
    at_one := L.finish
    fixes := fun t x hx => by
      have he : x = ⟨X.point,L.contains⟩ := Subtype.ext hx
      rw [he, L.fixed]
  }, rfl⟩

open Set in
private theorem localContraction_exists {X : BasedSpace.{u}} (hX : HasGoodBasepoint X) :
    Nonempty (LocalContraction X) := by
  obtain ⟨D, hD⟩ := hX
  rcases D with ⟨P, hn, hcl, U, ho, hsub, H, h₀, h₁, hfix⟩
  change P = basepointPair X at hD
  subst P
  exact ⟨⟨U, ho, hsub (mem_singleton _), H, h₀, h₁, fun t => hfix t _ (mem_singleton _)⟩⟩

open Set in
private def loopNeighborhood {X : BasedSpace.{u}} (U : Set X) : Set (loopSpace X) :=
  {p | ∀ t : I, (show Path X.point X.point from p) t ∈ U}

open Set in
private theorem loopNeighborhood_open {X : BasedSpace.{u}} {U : Set X} (hU : IsOpen U) :
    IsOpen (loopNeighborhood U) := by
  let f : loopSpace X → C(I, X) := fun p => (show Path X.point X.point from p).toContinuousMap
  have hf : Continuous f := by exact continuous_induced_dom
  have hpre := (ContinuousMap.isOpen_setOfPred_mapsTo (K := (univ : Set I)) isCompact_univ hU).preimage hf
  convert hpre using 1
  ext p
  exact ⟨fun hp t _ => hp t, fun hp t => hp (mem_univ t)⟩

open Set in
private theorem isClosed_loopPoint (X : BasedSpace.{u}) (h : IsClosed ({X.point} : Set X)) :
    IsClosed ({(loopSpace X).point} : Set (loopSpace X)) := by
  let ev (t : I) : loopSpace X → X := fun p => (show Path X.point X.point from p) t
  have he (t : I) : Continuous (ev t) := by
    exact (show Continuous (fun q : Path X.point X.point × I => q.1 q.2) from
      continuous_eval).comp (continuous_id.prodMk continuous_const)
  have heq : ({(loopSpace X).point} : Set (loopSpace X)) =
      ⋂ t : I, ev t ⁻¹' {X.point} := by
    ext p
    simp only [mem_singleton_iff, mem_iInter, mem_preimage]
    exact ⟨fun e t => by subst p; rfl, fun e => Path.ext (funext e)⟩
  rw [heq]
  exact isClosed_iInter (fun t => h.preimage (he t))

open Set in
private def loopContraction {X : BasedSpace.{u}} (U : Set X)
    (ho : IsOpen U) (hp : X.point ∈ U)
    (H : C(I × U, U))
    (h₀ : ∀ x, H (0,x) = x) (h₁ : ∀ x, (H (1,x)).val = X.point)
    (hfix : ∀ t, H (t,⟨X.point,hp⟩) = ⟨X.point,hp⟩) :
    LocalContraction (loopSpace X) := by
  let L := loopSpace X
  let W := loopNeighborhood U
  let w₀ : W := ⟨L.point, fun _ => hp⟩
  let ev (z : W × I) : U :=
    ⟨(show Path X.point X.point from z.1.val) z.2, z.1.property z.2⟩
  have hev : Continuous ev := by
    apply Continuous.subtype_mk
    exact (show Continuous (fun q : Path X.point X.point × I => q.1 q.2) from
      continuous_eval).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let value (t : I) (p : W) (s : I) : U := H (t, ev (p,s))
  have hv : Continuous (fun z : (I × W) × I => value z.1.1 z.1.2 z.2) :=
    H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (hev.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hv₀ (p : W) : ev (p,0) = ⟨X.point,hp⟩ :=
    Subtype.ext (show Path X.point X.point from p.val).source
  have hv₁ (p : W) : ev (p,1) = ⟨X.point,hp⟩ :=
    Subtype.ext (show Path X.point X.point from p.val).target
  let valMap : C((I × W) × I, X) := ⟨_, continuous_subtype_val.comp hv⟩
  let path (z : I × W) : Path X.point X.point :=
    ⟨valMap.curry z, congrArg Subtype.val ((congrArg (fun x => H (z.1,x)) (hv₀ z.2)).trans (hfix z.1)),
      congrArg Subtype.val ((congrArg (fun x => H (z.1,x)) (hv₁ z.2)).trans (hfix z.1))⟩
  have hpath : Continuous path := continuous_induced_rng.mpr valMap.curry.continuous
  let deform : C(I × W, W) := ⟨fun z => ⟨path z, fun s => (value z.1 z.2 s).property⟩,
    hpath.subtype_mk _⟩
  refine {
    neighborhood := W
    isOpen := loopNeighborhood_open ho
    contains := w₀.property
    deform := deform
    start := ?_
    finish := ?_
    fixed := ?_
  }
  · intro p
    exact Subtype.ext (Path.ext (funext fun s => congrArg Subtype.val (h₀ (ev (p,s)))))
  · intro p
    exact Path.ext (funext fun s => h₁ (ev (p,s)))
  · intro t
    exact Subtype.ext (Path.ext (funext fun _ => congrArg Subtype.val (hfix t)))

open Set in
theorem loopGoodBasepoint : Specs.loopGoodBasepoint.{u} := by
  intro X hX
  obtain ⟨D, hD⟩ := hX
  rcases D with ⟨P, hn, hcl, U, ho, hsub, H, h₀, h₁, hfix⟩
  change P = basepointPair X at hD
  subst P
  exact (loopContraction U ho (hsub (mem_singleton _)) H h₀ h₁
    (fun t => hfix t _ (mem_singleton _))).goodBasepoint (isClosed_loopPoint X hcl)

/-- Every stage of the loop tower has the actual compact-open basepoint
neighborhood deformation inherited pointwise from the CW vertex. -/
theorem iteratedLoops_goodBasepoint (X : BasedCW.{u}) (n : ℕ) :
    HasGoodBasepoint (iteratedLoops X.toBasedSpace n) := by
  induction n with
  | zero => exact cwGoodBasepoint X
  | succ n ih => exact loopGoodBasepoint _ ih


/-- Neighborhood deformation data with a global homotopy and a continuous
function detecting both the point and the region contracted by time one. -/
structure BasepointNDR (X : BasedSpace.{u}) where
  height : C(X, I)
  deform : C(I × X, X)
  height_zero : ∀ x, height x = 0 ↔ x = X.point
  start : ∀ x, deform (0,x) = x
  fixed : ∀ t, deform (t,X.point) = X.point
  finish : ∀ x, height x < 1 → deform (1,x) = X.point

private def cwVertexRetraction (X : BasedCW.{u}) :
    let A := X.toBasedSpace
    let T := Set.ofPred (fun p : I × A => p.1 = 0 ∨ p.2 = A.point)
    {r : C(I × A, T) // ∀ (p : I × A) (hp : p ∈ T), r p = ⟨p,hp⟩} := by
  let A := JointGeometry.SpaceCofibers.basedCellular X
  letI := A.cellular
  let T := Set.ofPred (fun p : I × A.toBasedSpace => p.1 = 0 ∨ p.2 = A.point)
  let f : C(A.toBasedSpace,T) := ⟨fun x => ⟨(0,x),Or.inl rfl⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let V := P202.Topology.CellularApproximation.exists_vertexSubcomplex A.point A.vertex
  let B := V.choose
  have hB := V.choose_spec
  have hp (a : B) : a.val = A.point := by
    exact (congrArg (fun S : Set A.toBasedSpace => a.val ∈ S) hB).mp a.property
  let i := P202Specs.Topology.HomotopyExtension.subcomplexInclusion B
  let g : C(B,T) := ContinuousMap.const _ ⟨(1,A.point),Or.inr rfl⟩
  let h : (f.comp i).Homotopy g := {
    toFun := fun p => ⟨(p.1,A.point),Or.inr rfl⟩
    continuous_toFun := (continuous_fst.prodMk continuous_const).subtype_mk _
    map_zero_left := fun a => Subtype.ext (Prod.ext rfl (hp a).symm)
    map_one_left := fun _ => rfl }
  let e := P202.Topology.cwHomotopyExtensionSelf A.toBasedSpace T B f g h
  let H := e.choose_spec.choose
  have hH := e.choose_spec.choose_spec
  refine ⟨H.toContinuousMap, ?_⟩
  rintro ⟨t,x⟩ (ht | hx)
  · change t = 0 at ht
    subst t
    exact H.apply_zero x
  · change x = X.point at hx
    subst x
    let a : B := ⟨A.point, hB.symm ▸ Set.mem_singleton _⟩
    exact hH t a

def cwBasepointNDR (X : BasedCW.{u}) : BasepointNDR X.toBasedSpace := by
  let A := X.toBasedSpace
  let r := (cwVertexRetraction X).val
  have hr := (cwVertexRetraction X).property
  let defect : C(A × I, ℝ) :=
    ⟨fun p => (p.2 : ℝ) - ((r (p.2,p.1)).val.1 : ℝ),
      (continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp (r.continuous.comp continuous_swap))))⟩
  let height : C(A,I) := ⟨fun x => ⟨‖defect.curry x‖, norm_nonneg _, by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro t
    change |(t : ℝ) - ((r (t,x)).val.1 : ℝ)| ≤ 1
    exact abs_le.mpr ⟨by linarith [t.2.1,(r (t,x)).val.1.2.2],
      by linarith [t.2.2,(r (t,x)).val.1.2.1]⟩⟩,
    (continuous_norm.comp defect.curry.continuous).subtype_mk _⟩
  refine ⟨height, ⟨fun p => (r p).val.2,
    continuous_snd.comp (continuous_subtype_val.comp r.continuous)⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      by_contra hne
      have hnorm : ‖defect.curry x‖ = 0 := congrArg Subtype.val hx
      have htime (t : I) : (r (t,x)).val.1 = t := by
        have h := (defect.curry x).norm_coe_le_norm t
        rw [hnorm, norm_le_zero_iff] at h
        exact Subtype.ext (sub_eq_zero.mp h).symm
      have hvert (t : I) (ht : t ≠ 0) : (r (t,x)).val.2 = A.point :=
        (r (t,x)).property.resolve_left (by rwa [htime])
      let hcont : C(I,A) := ⟨fun t => (r (t,x)).val.2,
        continuous_snd.comp (continuous_subtype_val.comp (r.continuous.comp
          (continuous_id.prodMk continuous_const)))⟩
      letI : T2Space A := X.hausdorff
      have hclosed : IsClosed (hcont ⁻¹' {A.point}) := isClosed_singleton.preimage hcont.continuous
      have hsub : Set.Ioc (0 : I) 1 ⊆ hcont ⁻¹' {A.point} :=
        fun t ht => hvert t (ne_of_gt ht.1)
      have hm : (0 : I) ∈ closure (Set.Ioc (0 : I) 1) := by
        rw [closure_Ioc (by
          intro eq
          have hh := congrArg Subtype.val eq
          norm_num at hh : (0 : I) ≠ 1)]
        exact ⟨le_rfl, by change (0 : ℝ) ≤ 1; norm_num⟩
      have ht := closure_minimal hsub hclosed hm
      change (r (0,x)).val.2 = A.point at ht
      exact hne ((congrArg (fun p => p.val.2) (hr (0,x) (Or.inl rfl))).symm.trans ht)
    · rintro rfl
      apply Subtype.ext
      change ‖defect.curry A.point‖ = 0
      rw [norm_eq_zero]
      ext t
      change (t : ℝ) - ((r (t,A.point)).val.1 : ℝ) = 0
      rw [hr (t,A.point) (Or.inr rfl)]
      exact sub_self _
  · intro x
    exact congrArg (fun p => p.val.2) (hr (0,x) (Or.inl rfl))
  · intro t
    exact congrArg (fun p => p.val.2) (hr (t,A.point) (Or.inr rfl))
  · intro x hx
    apply (r (1,x)).property.resolve_left
    intro e
    have hv := (defect.curry x).norm_coe_le_norm 1
    change |(1 : ℝ) - ((r (1,x)).val.1 : ℝ)| ≤ ‖defect.curry x‖ at hv
    rw [e] at hv
    norm_num at hv
    exact (not_lt_of_ge hv) hx


/-- The compact-open loop space inherits global basepoint deformation data.
Compactness of the interval makes the supremum height attain its maximum. -/
def BasepointNDR.loops {X : BasedSpace.{u}} (D : BasepointNDR X) :
    BasepointNDR (loopSpace X) := by
  let L := loopSpace X
  let ev : C(L × I, X) := ⟨fun p => (show Path X.point X.point from p.1) p.2,
    (show Continuous (fun p : Path X.point X.point × I => p.1 p.2) from continuous_eval)⟩
  let hval : C(L × I, ℝ) :=
    ⟨fun p => (D.height (ev p) : ℝ),
      continuous_subtype_val.comp (D.height.continuous.comp ev.continuous)⟩
  let height : C(L,I) := ⟨fun p => ⟨‖hval.curry p‖, norm_nonneg _, by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro t
    change |(D.height (ev (p,t)) : ℝ)| ≤ 1
    rw [abs_of_nonneg (D.height (ev (p,t))).2.1]
    exact (D.height (ev (p,t))).2.2⟩,
    (continuous_norm.comp hval.curry.continuous).subtype_mk _⟩
  let F : C((I × L) × I, X) := ⟨fun p => D.deform (p.1.1, ev (p.1.2,p.2)),
    D.deform.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (ev.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
  let H (p : I × L) : Path X.point X.point := ⟨F.curry p,
    (congrArg (fun x => D.deform (p.1,x)) (show Path X.point X.point from p.2).source).trans
      (D.fixed p.1),
    (congrArg (fun x => D.deform (p.1,x)) (show Path X.point X.point from p.2).target).trans
      (D.fixed p.1)⟩
  let deform : C(I × L,L) := ⟨H, continuous_induced_rng.mpr F.curry.continuous⟩
  refine ⟨height, deform, ?_, ?_, ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      have hnorm : ‖hval.curry p‖ = 0 := congrArg Subtype.val hp
      have he : hval.curry p = 0 := norm_eq_zero.mp hnorm
      apply Path.ext
      funext t
      apply (D.height_zero _).mp
      exact Subtype.ext (congrArg (fun f : C(I,ℝ) => f t) he)
    · rintro rfl
      apply Subtype.ext
      change ‖hval.curry L.point‖ = 0
      rw [norm_eq_zero]
      ext t
      exact congrArg Subtype.val ((D.height_zero X.point).mpr rfl)
  · intro p
    exact Path.ext (funext fun t => D.start (ev (p,t)))
  · intro t
    exact Path.ext (funext fun s => D.fixed t)
  · intro p hp
    apply Path.ext
    funext t
    apply D.finish
    have h := ContinuousMap.apply_le_norm (hval.curry p) t
    exact h.trans_lt hp

/-- The iterated compact-open loop models carry the same global deformation data. -/
def iteratedLoopsBasepointNDR (X : BasedCW.{u}) (n : ℕ) :
    BasepointNDR (iteratedLoops X.toBasedSpace n) :=
  match n with
  | 0 => cwBasepointNDR X
  | n+1 => (iteratedLoopsBasepointNDR X n).loops


open Set Topology Function P202.GoodPairQuotient in
/-- Collapsing a subset of the fixed subspace preserves the neighborhood
deformation on the image of that subspace. -/
def goodPairCollapse (D : Data.{u}) (A : Set D.pair.space) (hA : A ⊆ D.pair.subspace) :
    {E : Data.{u} // E.pair =
      ⟨quotientSpace ⟨D.pair.space,A⟩, quotientProjection ⟨D.pair.space,A⟩ '' D.pair.subspace⟩} := by
  let P : JointGeometry.Homology.Specs.Pair := ⟨D.pair.space,A⟩
  let q := quotientProjection P
  let V := q '' D.neighborhood
  have hV := quotient_neighborhood_open P D.neighborhood (hA.trans D.subset_neighborhood)
    D.open_neighborhood
  let Q : C(D.neighborhood, V) :=
    ⟨fun x => ⟨q x.val, x.val, x.property, rfl⟩,
      (q.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hQ : IsQuotientMap Q :=
    ((quotientProjection_isQuotientMap P).restrictPreimage_isOpen hV).comp
      (Homeomorph.setCongr (quotient_preimage_neighborhood P D.neighborhood
        (hA.trans D.subset_neighborhood)).symm).isQuotientMap
  have hfib (t : I) {x y : D.neighborhood} (he : Q x = Q y) :
      Q (D.deformation (t,x)) = Q (D.deformation (t,y)) := by
    rcases (quotient_eq_iff P _ _).mp (congrArg Subtype.val he) with e | ⟨hx,hy⟩
    · rw [(Subtype.ext e : x = y)]
    · rw [D.fixes t x (hA hx), D.fixes t y (hA hy), he]
  let H : I × V → V := fun p => Q (D.deformation (p.1, surjInv hQ.surjective p.2))
  have hH (t : I) (x : D.neighborhood) : H (t,Q x) = Q (D.deformation (t,x)) :=
    hfib t (surjInv_eq hQ.surjective _)
  have hcont : Continuous H := by
    apply hQ.continuous_lift_prod_right
    have hh : (fun p : I × D.neighborhood => H (p.1,Q p.2)) =
        fun p => Q (D.deformation p) := funext fun p => hH p.1 p.2
    rw [hh]
    exact Q.continuous.comp D.deformation.continuous
  have hpre := quotient_preimage_neighborhood P D.pair.subspace hA
  refine ⟨{
    pair := ⟨quotientSpace P, q '' D.pair.subspace⟩
    nonempty := D.nonempty.image _
    closed := (quotientProjection_isQuotientMap P).isClosed_preimage.mp (hpre.symm ▸ D.closed)
    neighborhood := V
    open_neighborhood := hV
    subset_neighborhood := image_mono D.subset_neighborhood
    deformation := ⟨H,hcont⟩
    at_zero := ?_
    at_one := ?_
    fixes := ?_
  }, rfl⟩
  · intro y
    obtain ⟨x,rfl⟩ := hQ.surjective y
    change H (0,Q x) = Q x
    rw [hH, D.at_zero]
  · intro y
    obtain ⟨x,rfl⟩ := hQ.surjective y
    change (H (1,Q x)).val ∈ q '' D.pair.subspace
    rw [hH]
    exact ⟨_,D.at_one x,rfl⟩
  · intro t y hy
    obtain ⟨x,rfl⟩ := hQ.surjective y
    change H (t,Q x) = Q x
    rw [hH, D.fixes t x (hpre ▸ hy)]

open Set in
def suspensionCylinderPair (X : BasedSpace.{u}) : JointGeometry.Homology.Specs.Pair.{u} :=
  ⟨TopCat.of (I × X), {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point}⟩

open Set in
/-- Good neighborhood data for the ends and vertex line descend to the actual
reduced cone pair. -/
def coneGoodPairOfCylinder (X : BasedSpace.{u}) (D : Data.{u}) (hD : D.pair = suspensionCylinderPair X) :
    {E : Data.{u} // E.pair = conePair X} := by
  rcases D with ⟨P, hn, hc, W, ho, hs, H, h₀, h₁, hf⟩
  change P = suspensionCylinderPair X at hD
  subst P
  let D : Data := ⟨suspensionCylinderPair X, hn, hc, W, ho, hs, H, h₀, h₁, hf⟩
  let A := (cylinderPair X).subspace
  have ha : A ⊆ D.pair.subspace := fun _ h => h.imp id Or.inr
  let E := goodPairCollapse D A ha
  refine ⟨E.val, E.property.trans ?_⟩
  change (⟨(reducedCone X).space, coneMk X '' (suspensionCylinderPair X).subspace⟩ :
    JointGeometry.Homology.Specs.Pair) = conePair X
  congr 1
  ext z
  constructor
  · rintro ⟨⟨t,x⟩, ht | ht | hx, rfl⟩
    · exact ⟨X.point, (coneBase X).point_eq.trans (coneMk_eq_point (Or.inl ht)).symm⟩
    · change t = 1 at ht
      subst t
      exact ⟨x,rfl⟩
    · exact ⟨X.point, (coneBase X).point_eq.trans (coneMk_eq_point (Or.inr hx)).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(1,x),Or.inr (Or.inl rfl),rfl⟩


section CWControl

open Set Topology P202.Cellular

private theorem diskCozeroExtension (n : ℕ) (A : Set (Disk n)) (hA : IsClosed A)
    (f : C(Sphere n, I))
    (hf : ∀ z, f z = 0 ↔ boundaryInclusion n z ∈ A) :
    ∃ g : C(Disk n, I),
      (∀ z, g (boundaryInclusion n z) = f z) ∧ (∀ z, g z = 0 ↔ z ∈ A) := by
  classical
  let i := boundaryInclusion n
  have hi : IsEmbedding i :=
    (IsEmbedding.subtypeVal.of_comp_iff).mp IsEmbedding.subtypeVal
  let B := range i
  letI : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hB : IsClosed B := (isCompact_range hi.continuous).isClosed
  let b : B ≃ₜ Sphere n := hi.toHomeomorph.symm
  have hb (z : B) : i (b z) = z.val := by
    exact congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply z)
  let E := B ∪ A
  let F (x : Disk n) : I := if hx : x ∈ B then f (b ⟨x,hx⟩) else 0
  have hFb (x : B) : F x.val = f (b x) := dite_eq_left x.property
  have hFa (x : Disk n) (hx : x ∈ A) : F x = 0 := by
    by_cases h : x ∈ B
    · rw [show F x = f (b ⟨x,h⟩) from dite_eq_left h]
      apply (hf _).mpr
      change i (b ⟨x,h⟩) ∈ A
      rw [hb]
      exact hx
    · exact dite_eq_right h
  have hF : ContinuousOn F E := (continuousOn_union_iff_of_isClosed hB hA).2
    ⟨continuousOn_iff_continuous_domRestrict.mpr (by
      change Continuous (fun x : B => F x.val)
      simp only [hFb]
      exact f.continuous.comp b.continuous),
      continuous_const.continuousOn.congr hFa⟩
  let k : C(E,I) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hF⟩
  letI : TietzeExtension.{0,0} (I : Type) :=
    TietzeExtension.of_retract ⟨Subtype.val, continuous_subtype_val⟩
      ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩ (ContinuousMap.ext fun x =>
        projIcc_of_mem zero_le_one x.property)
  obtain ⟨g₀,hg₀⟩ := k.exists_restrict_eq (hB.union hA)
  have hg (x : Disk n) (hx : x ∈ E) : g₀ x = F x :=
    DFunLike.congr_fun hg₀ ⟨x,hx⟩
  by_cases hE : E.Nonempty
  · let v : C(Disk n,I) := ⟨fun x => ⟨min 1 (Metric.infDist x E),
        le_min zero_le_one Metric.infDist_nonneg, min_le_left _ _⟩,
      (continuous_const.min (Metric.continuous_infDist_pt E)).subtype_mk _⟩
    have hv (x : Disk n) : v x = 0 ↔ x ∈ E := by
      constructor
      · intro hx
        by_contra hn
        have h := ((hB.union hA).notMem_iff_infDist_pos hE).mp hn
        have hz : min (1:ℝ) (Metric.infDist x E) = 0 := congrArg Subtype.val hx
        exact (ne_of_gt (lt_min zero_lt_one h)) hz
      · intro hx
        apply Subtype.ext
        change min (1:ℝ) (Metric.infDist x E) = 0
        rw [Metric.infDist_zero_of_mem hx, min_eq_right zero_le_one]
    let g : C(Disk n,I) := ⟨fun x => max (g₀ x) (v x), g₀.continuous.max v.continuous⟩
    have he (x : Disk n) (hx : x ∈ E) : g x = F x := by
      change max (g₀ x) (v x) = _
      rw [(hv x).mpr hx, max_eq_left (show (0:I) ≤ g₀ x from (g₀ x).2.1), hg x hx]
    refine ⟨g, fun z => ?_, fun z => ⟨fun hz => ?_, fun hz => (he z (Or.inr hz)).trans (hFa z hz)⟩⟩
    · rw [he _ (Or.inl (mem_range_self z)), hFb ⟨i z, mem_range_self z⟩]
      exact congrArg f (hi.injective (hb ⟨i z, mem_range_self z⟩))
    · have hle : v z ≤ g z := le_max_right _ _
      rw [hz] at hle
      have hez := (hv z).mp (le_antisymm hle (show (0:I) ≤ v z from (v z).2.1))
      rcases hez with hbz | haz
      · have h := (hFb ⟨z,hbz⟩).symm.trans ((he z (Or.inl hbz)).symm.trans hz)
        have hh := (hf _).mp h
        change i (b ⟨z,hbz⟩) ∈ A at hh
        rwa [hb] at hh
      · exact haz
  · refine ⟨ContinuousMap.const _ 1, fun z => False.elim (hE ⟨i z,Or.inl (mem_range_self z)⟩),
      fun z => ⟨fun hz => ?_, fun hz => False.elim (hE ⟨z,Or.inr hz⟩)⟩⟩
    have h : (1:ℝ) = 0 := congrArg Subtype.val hz
    norm_num at h

private def CWZeroFunctions {X : Type u} [TopologicalSpace X] [CWStructure X] (A : Set X)
    (n : ℕ) := {f : C(skeletonLT X n,I) // ∀ x, f x = 0 ↔ x.val ∈ A}

private theorem cwZeroFunctionStep {X : Type u} [TopologicalSpace X] [CWStructure X]
    (A : Set X) (hA : IsClosed A) (n : ℕ) (f : CWZeroFunctions A n) :
    ∃ g : CWZeroFunctions A (n+1), ∀ x, g.val (oldSkeletonInclusion X n x) = f.val x := by
  have extDisk (c : Cell X n) := diskCozeroExtension n (characteristic X n c ⁻¹' A)
    (hA.preimage (characteristic X n c).continuous)
    (f.val.comp (attachingMap n c))
    (fun z => f.property (attachingMap n c z))
  choose k hk hkzero using extDisk
  obtain ⟨g,⟨hg,hk'⟩,_⟩ := P202.Topology.attachmentPushout n f.val k hk
  refine ⟨⟨g, ?_⟩, hg⟩
  intro x
  have hq := (CWStructure.attachment_quotient (X := X) n).surjective
  obtain ⟨p,rfl⟩ := hq x
  cases p with
  | inl x =>
    change g (oldSkeletonInclusion X n x) = 0 ↔ x.val ∈ A
    rw [hg]
    exact f.property x
  | inr p =>
    change g (diskToSkeleton X CWStructure.boundary_lands n p.1 p.2) = 0 ↔
      characteristic X n p.1 p.2 ∈ A
    rw [hk']
    exact hkzero p.1 p.2

/-- A closed subset of a CW complex is the zero set of a continuous interval-valued function. -/
private theorem cwZeroFunction {X : Type u} [TopologicalSpace X] [CWStructure X]
    (A : Set X) (hA : IsClosed A) : ∃ f : C(X,I), ∀ x, f x = 0 ↔ x ∈ A := by
  let f : (n : ℕ) → CWZeroFunctions A n := Nat.rec
    ⟨ContinuousMap.const _ 0, fun x => False.elim (by simpa [skeletonLT] using x.property)⟩
    (fun n f => (cwZeroFunctionStep A hA n f).choose)
  have hf (n : ℕ) (x : skeletonLT X n) :
      (f (n+1)).val (oldSkeletonInclusion X n x) = (f n).val x :=
    (cwZeroFunctionStep A hA n (f n)).choose_spec x
  have hh {n m : ℕ} (hnm : n ≤ m) (x : skeletonLT X n) :
      (f m).val ⟨x.val, P202.Topology.skeletonLT_mono hnm x.property⟩ = (f n).val x := by
    induction hnm with
    | refl => rfl
    | @step m h ih =>
      exact (hf m ⟨x.val, P202.Topology.skeletonLT_mono h x.property⟩).trans ih
  have hex (x : X) : ∃ n, x ∈ skeletonLT X n := by
    have hv : x ∈ ⋃ (n : ℕ) (c : Cell X n), openCell X n c := by
      rw [CWStructure.cover]
      exact mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hv
    exact ⟨n+1, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Nat.lt_succ_self _,hn⟩⟩⟩
  let G (x : X) : I := (f (hex x).choose).val ⟨x,(hex x).choose_spec⟩
  have hrest (n : ℕ) (x : skeletonLT X n) : G x.val = (f n).val x :=
    ((hh (le_max_left (hex x.val).choose n) ⟨x.val,(hex x.val).choose_spec⟩).symm).trans
      (hh (le_max_right (hex x.val).choose n) x)
  have hG : Continuous G := (P202.Topology.continuityTest G).mpr fun n c => by
    have h := (f (n+1)).val.continuous.comp
      ((characteristic X n c).continuous.subtype_mk
        (fun x => (diskToSkeleton X CWStructure.boundary_lands n c x).property))
    exact h.congr fun x => (hrest (n+1) (diskToSkeleton X CWStructure.boundary_lands n c x)).symm
  exact ⟨⟨G,hG⟩, fun x => (f (hex x).choose).property ⟨x,(hex x).choose_spec⟩⟩

end CWControl

section ControlledNeighborhood

open Set Topology

private structure ControlledContraction (X : BasedSpace.{u}) extends LocalContraction X where
  height : C(X,I)
  height_zero : ∀ x, height x = 0 ↔ x = X.point
  height_lt_one : ∀ x, height x < 1 ↔ x ∈ neighborhood

private theorem cwControlledContraction (X : BasedCW.{u}) :
    Nonempty (ControlledContraction X.toBasedSpace) := by
  let Y := X.toBasedSpace
  let B := JointGeometry.SpaceCofibers.basedCellular X
  letI : P202.Cellular.CWStructure Y := B.cellular
  obtain ⟨D⟩ := localContraction_exists (cwGoodBasepoint X)
  obtain ⟨f,hf⟩ := cwZeroFunction D.neighborhoodᶜ D.isOpen.isClosed_compl
  have hp : 0 < (f Y.point : ℝ) := by
    refine lt_of_le_of_ne (f Y.point).property.1 (fun e => ?_)
    exact ((hf _).mp (Subtype.ext e.symm)) D.contains
  let a := (cwBasepointNDR X).height
  let v (x : Y) : ℝ := max (1 - min 1 ((f x : ℝ) / (f Y.point : ℝ))) ((a x : ℝ) / 2)
  have hvc : Continuous v :=
    (continuous_const.sub (continuous_const.min
      ((continuous_subtype_val.comp f.continuous).div_const _))).max
        ((continuous_subtype_val.comp a.continuous).div_const _)
  have hv₀ x : 0 ≤ v x := le_trans (div_nonneg (a x).2.1 (by norm_num)) (le_max_right _ _)
  have hv₁ x : v x ≤ 1 := max_le
    (sub_le_self _ (le_min zero_le_one (div_nonneg (f x).2.1 hp.le)))
    (by linarith [(a x).2.2])
  let h : C(Y,I) := ⟨fun x => ⟨v x,hv₀ x,hv₁ x⟩, hvc.subtype_mk _⟩
  refine ⟨⟨D,h,?_,?_⟩⟩
  · intro x
    constructor
    · intro hx
      have hz : v x = 0 := congrArg Subtype.val hx
      have hl := le_max_right (1 - min 1 ((f x : ℝ)/(f Y.point : ℝ))) ((a x : ℝ)/2)
      change (a x : ℝ) / 2 ≤ v x at hl
      exact ((cwBasepointNDR X).height_zero _).mp
        (Subtype.ext (by
          change (a x : ℝ) = 0
          linarith [(a x).2.1]))
    · rintro rfl
      apply Subtype.ext
      have hz : a Y.point = 0 := ((cwBasepointNDR X).height_zero _).mpr rfl
      change v Y.point = 0
      dsimp [v]
      rw [div_self hp.ne', min_self, sub_self, hz]
      norm_num
  · intro x
    change v x < 1 ↔ x ∈ D.neighborhood
    constructor
    · intro hx
      by_contra hn
      have hz := (hf x).mpr hn
      have hl := lt_of_le_of_lt (le_max_left (1 - min 1 ((f x : ℝ)/(f Y.point : ℝ)))
        ((a x : ℝ)/2)) hx
      rw [hz] at hl
      norm_num at hl
    · intro hx
      have hfp : 0 < (f x : ℝ) := lt_of_le_of_ne (f x).2.1 (fun e =>
        ((hf x).mp (Subtype.ext e.symm)) hx)
      exact max_lt (sub_lt_self _ (lt_min zero_lt_one (div_pos hfp hp)))
        (by linarith [(a x).2.2])

private def ControlledContraction.loops {X : BasedSpace.{u}} (D : ControlledContraction X) :
    ControlledContraction (loopSpace X) := by
  let L := loopSpace X
  let base := loopContraction D.neighborhood D.isOpen D.contains D.deform D.start D.finish D.fixed
  let ev : C(L × I, X) := ⟨fun p => (show Path X.point X.point from p.1) p.2,
    (show Continuous (fun p : Path X.point X.point × I => p.1 p.2) from continuous_eval)⟩
  let hval : C(L × I, ℝ) :=
    ⟨fun p => (D.height (ev p) : ℝ),
      continuous_subtype_val.comp (D.height.continuous.comp ev.continuous)⟩
  have hpos (p : L) (t : I) : 0 ≤ hval.curry p t := (D.height (ev (p,t))).2.1
  let h : C(L,I) := ⟨fun p => ⟨‖hval.curry p‖, norm_nonneg _, by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos p t)]
    exact (D.height (ev (p,t))).2.2⟩,
    (continuous_norm.comp hval.curry.continuous).subtype_mk _⟩
  refine ⟨base,h,?_,?_⟩
  · intro p
    constructor
    · intro hp
      have hnorm : ‖hval.curry p‖ = 0 := congrArg Subtype.val hp
      have he : hval.curry p = 0 := norm_eq_zero.mp hnorm
      apply Path.ext
      funext t
      apply (D.height_zero _).mp
      exact Subtype.ext (congrArg (fun f : C(I,ℝ) => f t) he)
    · rintro rfl
      apply Subtype.ext
      change ‖hval.curry L.point‖ = 0
      rw [norm_eq_zero]
      ext t
      exact congrArg Subtype.val ((D.height_zero X.point).mpr rfl)
  · intro p
    change ‖hval.curry p‖ < 1 ↔ ∀ t : I, ev (p,t) ∈ D.neighborhood
    constructor
    · intro hp t
      exact (D.height_lt_one _).mp ((ContinuousMap.apply_le_norm (hval.curry p) t).trans_lt hp)
    · intro hp
      obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set I).Nonempty)
        (hval.curry p).continuous.continuousOn
      have hm : ‖hval.curry p‖ ≤ hval.curry p t := (ContinuousMap.norm_le _ (hpos p t)).mpr
        (fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hpos p s)]
          exact ht (mem_univ s))
      exact hm.trans_lt ((D.height_lt_one _).mpr (hp t))

private theorem iteratedLoops_controlled (X : BasedCW.{u}) (n : ℕ) :
    Nonempty (ControlledContraction (iteratedLoops X.toBasedSpace n)) := by
  induction n with
  | zero => exact cwControlledContraction X
  | succ n ih => exact ih.map ControlledContraction.loops

end ControlledNeighborhood

section CylinderContraction

open Set Topology Filter

private def intervalMiddle : I := ⟨1/2, by norm_num⟩

private def intervalRadius (t : I) : ℝ := 2 * abs ((t:ℝ) - 1/2)

private theorem intervalRadius_nonneg (t : I) : 0 ≤ intervalRadius t :=
  mul_nonneg (by norm_num) (abs_nonneg _)

private theorem intervalRadius_le_one (t : I) : intervalRadius t ≤ 1 := by
  unfold intervalRadius
  have h : abs ((t:ℝ) - 1/2) ≤ 1/2 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  linarith

private theorem intervalRadius_pos {t : I} (ht : t ≠ intervalMiddle) : 0 < intervalRadius t := by
  apply mul_pos (by norm_num)
  apply abs_pos.mpr
  intro h
  apply ht
  exact Subtype.ext (sub_eq_zero.mp h)

private theorem continuous_intervalRadius : Continuous intervalRadius :=
  ((continuous_subtype_val.sub continuous_const).abs).const_mul 2

private def radialDenominator (t a : I) : ℝ := max (intervalRadius t) (1 - (a:ℝ))

private def radialTarget (t a : I) : I :=
  projIcc 0 1 zero_le_one (1/2 + ((t:ℝ) - 1/2) / radialDenominator t a)

private def radialMove (s t a : I) : I :=
  Icc.convexComb t (radialTarget t a) s

private theorem radialTarget_coe (t a : I) (hM : 0 < radialDenominator t a) :
    (radialTarget t a : ℝ) = 1/2 + ((t:ℝ) - 1/2) / radialDenominator t a := by
  unfold radialTarget
  have hle : 2 * abs ((t:ℝ) - 1/2) ≤ radialDenominator t a := le_max_left _ _
  have hdiv : abs (((t:ℝ) - 1/2) / radialDenominator t a) ≤ 1/2 := by
    rw [abs_div, abs_of_pos hM, div_le_iff₀ hM]
    linarith
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨by linarith [(abs_le.mp hdiv).1], by linarith [(abs_le.mp hdiv).2]⟩)

private theorem radialTarget_fixed {t a : I} (h : radialDenominator t a = 1) :
    radialTarget t a = t := by
  have hp : 0 < radialDenominator t a := h.symm ▸ zero_lt_one
  apply Subtype.ext
  rw [radialTarget_coe _ _ hp, h, div_one]
  ring

private theorem radialTarget_end {t a : I} (hM : 0 < radialDenominator t a)
    (h : 1 - (a:ℝ) ≤ intervalRadius t) :
    radialTarget t a = 0 ∨ radialTarget t a = 1 := by
  have hm : radialDenominator t a = 2 * abs ((t:ℝ)-1/2) := max_eq_left h
  have ht : (t:ℝ) - 1/2 ≠ 0 := by
    intro he
    rw [hm, he, abs_zero, mul_zero] at hM
    exact (lt_irrefl _) hM
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · left
    apply Subtype.ext
    rw [radialTarget_coe _ _ hM, hm, abs_of_neg hneg]
    change _ = (0:ℝ)
    have he : ((t:ℝ)-1/2) / (2 * -((t:ℝ)-1/2)) = -(1/2) :=
      (div_eq_iff (mul_ne_zero (by norm_num) (neg_ne_zero.mpr ht))).mpr (by ring)
    rw [he]
    ring
  · right
    apply Subtype.ext
    rw [radialTarget_coe _ _ hM, hm, abs_of_pos hpos]
    change _ = (1:ℝ)
    have he : ((t:ℝ)-1/2) / (2 * ((t:ℝ)-1/2)) = 1/2 :=
      (div_eq_iff (mul_ne_zero (by norm_num) ht)).mpr (by ring)
    rw [he]
    norm_num

private theorem radialMove_ne_middle {s t a : I} (hM : 0 < radialDenominator t a)
    (ht : t ≠ intervalMiddle) : radialMove s t a ≠ intervalMiddle := by
  have he : (t:ℝ) - 1/2 ≠ 0 := fun h => ht (Subtype.ext (sub_eq_zero.mp h))
  have hh : ((radialMove s t a : I):ℝ) - 1/2 =
      ((1-(s:ℝ)) + (s:ℝ) / radialDenominator t a) * ((t:ℝ)-1/2) := by
    unfold radialMove
    rw [Icc.coe_convexComb, radialTarget_coe _ _ hM]
    ring
  have hs : 0 < (1-(s:ℝ)) + (s:ℝ) / radialDenominator t a := by
    rcases lt_or_eq_of_le s.2.2 with hlt | heq
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hlt) (div_nonneg s.2.1 hM.le)
    · rw [heq, sub_self, zero_add]
      exact div_pos zero_lt_one hM
  intro h
  have hzero : ((radialMove s t a : I):ℝ) - 1/2 = 0 := by
    rw [h]
    change (1/2 : ℝ) - 1/2 = 0
    exact sub_self _
  rw [hh] at hzero
  exact (mul_ne_zero hs.ne' he) hzero

/-- The time used to deform the second coordinate. It tapers to zero
near the part of the domain where the local contraction is undefined. -/
private def cylinderSideTime (t a : I) : I :=
  projIcc 0 1 zero_le_one ((1 - (a:ℝ)^2 - intervalRadius t) / ((a:ℝ) - (a:ℝ)^2))

private theorem sideDenominator_pos {a : I} (ha₀ : 0 < (a:ℝ)) (ha₁ : (a:ℝ) < 1) :
    0 < (a:ℝ) - (a:ℝ)^2 := by
  nlinarith [mul_pos ha₀ (sub_pos.mpr ha₁)]

private theorem cylinderSideTime_zero {t a : I}
    (h : 1 - (a:ℝ)^2 ≤ intervalRadius t) :
    cylinderSideTime t a = 0 := by
  apply (projIcc_eq_left zero_lt_one).mpr
  apply div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
  nlinarith [mul_nonneg a.2.1 (sub_nonneg.mpr a.2.2)]

private theorem cylinderSideTime_one {t a : I} (ha₀ : 0 < (a:ℝ)) (ha₁ : (a:ℝ) < 1)
    (h : intervalRadius t ≤ 1 - (a:ℝ)) : cylinderSideTime t a = 1 := by
  apply (projIcc_eq_right zero_lt_one).mpr
  rw [le_div_iff₀ (sideDenominator_pos ha₀ ha₁), one_mul]
  linarith

private def cylinderNeighborhood {X : BasedSpace.{u}} (D : LocalContraction X) : Set (I × X) :=
  {p | p.1 ≠ intervalMiddle ∨ p.2 ∈ D.neighborhood}

private theorem cylinderNeighborhood_open {X : BasedSpace.{u}} (D : LocalContraction X) :
    IsOpen (cylinderNeighborhood D) :=
  (isClosed_singleton.isOpen_compl.preimage continuous_fst).union
    (D.isOpen.preimage continuous_snd)

private theorem radialDenominator_pos {X : BasedSpace.{u}} (D : ControlledContraction X)
    (p : cylinderNeighborhood D.toLocalContraction) :
    0 < radialDenominator p.val.1 (D.height p.val.2) := by
  rcases p.property with ht | hx
  · exact (intervalRadius_pos ht).trans_le (le_max_left _ _)
  · have ha : (D.height p.val.2 : ℝ) < 1 := (D.height_lt_one _).mpr hx
    exact (sub_pos.mpr ha).trans_le (le_max_right _ _)

private theorem continuous_radialMove {X : BasedSpace.{u}} (D : ControlledContraction X) :
    Continuous (fun p : I × cylinderNeighborhood D.toLocalContraction =>
      radialMove p.1 p.2.val.1 (D.height p.2.val.2)) := by
  let W := cylinderNeighborhood D.toLocalContraction
  let t : I × W → I := fun p => p.2.val.1
  let x : I × W → X := fun p => p.2.val.2
  have ht : Continuous t := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hx : Continuous x := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have ha : Continuous (fun p => (D.height (x p) : ℝ)) :=
    continuous_subtype_val.comp (D.height.continuous.comp hx)
  have hM : Continuous (fun p => radialDenominator (t p) (D.height (x p))) :=
    (continuous_intervalRadius.comp ht).max (continuous_const.sub ha)
  have hq : Continuous (fun p => radialTarget (t p) (D.height (x p))) :=
    continuous_projIcc.comp (continuous_const.add
      (((continuous_subtype_val.comp ht).sub continuous_const).div hM
        (fun p => (radialDenominator_pos D p.2).ne')))
  exact Icc.continuous_convexComb_prod.comp (ht.prodMk (hq.prodMk continuous_fst))


private theorem continuousAt_localDeformation_atPoint {X : BasedSpace.{u}}
    (D : LocalContraction X) {Z : Type*} [TopologicalSpace Z]
    (s : Z → I) (x : Z → D.neighborhood) (p : Z)
    (hx : ContinuousAt x p) (hp : x p = ⟨X.point,D.contains⟩) :
    ContinuousAt (fun q => (D.deform (s q,x q)).val) p := by
  have hpoint : (D.deform (s p,x p)).val = X.point := by rw [hp,D.fixed]
  change Tendsto _ (𝓝 p) (𝓝 ((D.deform (s p,x p)).val))
  rw [hpoint]
  apply tendsto_def.mpr
  intro V hV
  have hf : Continuous (fun z : D.neighborhood × I => (D.deform (z.2,z.1)).val) :=
    continuous_subtype_val.comp (D.deform.continuous.comp continuous_swap)
  have hnear : ∀ᶠ z in 𝓝 (x p), ∀ t ∈ (univ : Set I), (D.deform (t,z)).val ∈ V := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t ht
    apply hf.continuousAt
    show V ∈ 𝓝 ((D.deform (t,x p)).val)
    rwa [hp, D.fixed]
  exact (hx.eventually hnear).mono fun q hq => hq (s q) (mem_univ _)

private def cylinderPointMove {X : BasedSpace.{u}} (D : ControlledContraction X)
    (s t : I) (x : X) : X := by
  classical
  exact if h : x ∈ D.neighborhood then
    (D.deform (s * cylinderSideTime t (D.height x),⟨x,h⟩)).val
    else x

private theorem cylinderPointMove_of_time_zero {X : BasedSpace.{u}} (D : ControlledContraction X)
    (s t : I) (x : X) (ht : cylinderSideTime t (D.height x) = 0) :
    cylinderPointMove D s t x = x := by
  unfold cylinderPointMove
  split_ifs with h
  · rw [ht,mul_zero,D.start]
  · rfl

private theorem cylinderPointMove_start {X : BasedSpace.{u}} (D : ControlledContraction X)
    (t : I) (x : X) : cylinderPointMove D 0 t x = x := by
  unfold cylinderPointMove
  split_ifs with h
  · rw [zero_mul,D.start]
  · rfl

private theorem cylinderPointMove_fixed {X : BasedSpace.{u}} (D : ControlledContraction X)
    (s t : I) : cylinderPointMove D s t X.point = X.point := by
  unfold cylinderPointMove
  rw [dite_eq_left D.contains,D.fixed]

private theorem cylinderPointMove_mem {X : BasedSpace.{u}} (D : ControlledContraction X)
    (s t : I) {x : X} (hx : x ∈ D.neighborhood) :
    cylinderPointMove D s t x ∈ D.neighborhood := by
  unfold cylinderPointMove
  rw [dite_eq_left hx]
  exact Subtype.property _

private theorem cylinderPointMove_end {X : BasedSpace.{u}} (D : ControlledContraction X)
    (t : I) (x : X) (ha₀ : 0 < (D.height x : ℝ)) (ha₁ : (D.height x : ℝ) < 1)
    (ht : intervalRadius t ≤ 1 - (D.height x : ℝ)) :
    cylinderPointMove D 1 t x = X.point := by
  unfold cylinderPointMove
  rw [dite_eq_left ((D.height_lt_one _).mp ha₁), cylinderSideTime_one ha₀ ha₁ ht, one_mul]
  exact D.finish _

private theorem continuous_cylinderPointMove {X : BasedSpace.{u}} (D : ControlledContraction X) :
    Continuous (fun p : I × cylinderNeighborhood D.toLocalContraction =>
      cylinderPointMove D p.1 p.2.val.1 p.2.val.2) := by
  let W := cylinderNeighborhood D.toLocalContraction
  let Z := I × W
  let t : Z → I := fun p => p.2.val.1
  let x : Z → X := fun p => p.2.val.2
  let a : Z → ℝ := fun p => (D.height (x p) : ℝ)
  have ht : Continuous t := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hx : Continuous x := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have ha : Continuous a := continuous_subtype_val.comp (D.height.continuous.comp hx)
  have hb := continuous_intervalRadius.comp ht
  let F : Z → X := fun p => cylinderPointMove D p.1 (t p) (x p)
  change Continuous F
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : x p ∈ D.neighborhood
  · let U := x ⁻¹' D.neighborhood
    have hU : IsOpen U := D.isOpen.preimage hx
    let q : U := ⟨p,hp⟩
    apply ContinuousWithinAt.continuousAt (s := U) _ (hU.mem_nhds hp)
    apply (continuousWithinAt_iff_continuousAt_domRestrict F hp).mpr
    let y : U → D.neighborhood := fun q => ⟨x q.val,q.property⟩
    have hy : Continuous y := (hx.comp continuous_subtype_val).subtype_mk _
    let S (z : U) : I := z.val.1 * cylinderSideTime (t z.val) (D.height (x z.val))
    have he : U.domRestrict F = (fun z : U => (D.deform (S z,y z)).val) := by
      funext z
      change cylinderPointMove D z.val.1 (t z.val) (x z.val) = _
      unfold cylinderPointMove
      exact dite_eq_left (show x z.val ∈ D.neighborhood from z.property)
    change ContinuousAt (U.domRestrict F) q
    rw [he]
    by_cases hvertex : x p = X.point
    · exact continuousAt_localDeformation_atPoint D.toLocalContraction S y q
        hy.continuousAt (Subtype.ext hvertex)
    · have hapos : 0 < a p := lt_of_le_of_ne (D.height (x p)).2.1
        (fun e => hvertex ((D.height_zero _).mp (Subtype.ext e.symm)))
      have halt : a p < 1 := (D.height_lt_one _).mpr hp
      have ha' := ha.comp (continuous_subtype_val : Continuous (Subtype.val : U → Z))
      have hb' := hb.comp (continuous_subtype_val : Continuous (Subtype.val : U → Z))
      have hnum : Continuous (fun z : U => 1 - (a z.val)^2 - intervalRadius (t z.val)) :=
        (continuous_const.sub (ha'.pow 2)).sub hb'
      have hden : Continuous (fun z : U => a z.val - (a z.val)^2) :=
        ha'.sub (ha'.pow 2)
      have hside : ContinuousAt (fun z : U => cylinderSideTime (t z.val) (D.height (x z.val))) q :=
        continuous_projIcc.continuousAt.comp (hnum.continuousAt.div hden.continuousAt
          (sideDenominator_pos hapos halt).ne')
      have hS : ContinuousAt S q := by
        have hc : Continuous (fun p : I × I => p.1 * p.2) := continuous_induced_rng.mpr
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd))
        exact hc.continuousAt.comp ((continuous_fst.comp continuous_subtype_val).continuousAt.prodMk hside)
      exact continuous_subtype_val.continuousAt.comp (D.deform.continuous.continuousAt.comp
        (hS.prodMk hy.continuousAt))
  · have hatop : D.height (x p) = 1 :=
      le_antisymm (D.height (x p)).2.2 (le_of_not_gt (fun h => hp ((D.height_lt_one _).mp h)))
    have htp : t p ≠ intervalMiddle := p.2.property.resolve_right hp
    have hstrict : 1 - (a p)^2 < intervalRadius (t p) := by
      change 1 - (D.height (x p) : ℝ)^2 < _
      rw [hatop]
      norm_num
      exact intervalRadius_pos htp
    have hnear : ∀ᶠ z in 𝓝 p, 1 - (a z)^2 < intervalRadius (t z) :=
      ((isOpen_lt (continuous_const.sub (ha.pow 2)) hb).mem_nhds hstrict)
    apply hx.continuousAt.congr
    exact hnear.mono fun z hz => (cylinderPointMove_of_time_zero D z.1 (t z) (x z)
      (cylinderSideTime_zero hz.le)).symm


private theorem intervalRadius_zero : intervalRadius 0 = 1 := by
  change 2 * abs ((0:ℝ) - 1/2) = 1
  norm_num

private theorem intervalRadius_one : intervalRadius 1 = 1 := by
  change 2 * abs ((1:ℝ) - 1/2) = 1
  norm_num

private theorem radialDenominator_at_end {t a : I} (h : intervalRadius t = 1) :
    radialDenominator t a = 1 := by
  unfold radialDenominator
  rw [h, max_eq_left]
  linarith [a.2.1]

private theorem radialDenominator_at_point (t : I) : radialDenominator t 0 = 1 := by
  change max (intervalRadius t) (1 - (0:ℝ)) = 1
  rw [sub_zero, max_eq_right (intervalRadius_le_one t)]

private theorem interval_zero_ne_middle : (0:I) ≠ intervalMiddle := by
  intro h
  have e : (0:ℝ) = 1/2 := congrArg Subtype.val h
  norm_num at e

private theorem interval_one_ne_middle : (1:I) ≠ intervalMiddle := by
  intro h
  have e : (1:ℝ) = 1/2 := congrArg Subtype.val h
  norm_num at e

/-- The two ends and the vertex line are a good pair in the actual cylinder.
Radial motion handles the interval coordinate, and the second coordinate
uses the controlled neighborhood contraction only where it is defined. -/
private def controlledCylinderPair {X : BasedSpace.{u}} [T1Space X]
    (D : ControlledContraction X) :
    {E : Data.{u} // E.pair = suspensionCylinderPair X} := by
  let W := cylinderNeighborhood D.toLocalContraction
  let h (p : I × W) : I × X :=
    (radialMove p.1 p.2.val.1 (D.height p.2.val.2),
      cylinderPointMove D p.1 p.2.val.1 p.2.val.2)
  have hw (p : I × W) : h p ∈ W := by
    rcases p.2.property with ht | hx
    · exact Or.inl (radialMove_ne_middle (radialDenominator_pos D p.2) ht)
    · exact Or.inr (cylinderPointMove_mem D _ _ hx)
  let H : C(I × W,W) := ⟨fun p => ⟨h p,hw p⟩,
    ((continuous_radialMove D).prodMk (continuous_cylinderPointMove D)).subtype_mk _⟩
  refine ⟨{
    pair := suspensionCylinderPair X
    nonempty := ⟨(0,X.point),Or.inl rfl⟩
    closed := (isClosed_singleton (x := (0:I))).preimage continuous_fst |>.union
      (((isClosed_singleton (x := (1:I))).preimage continuous_fst).union
        ((isClosed_singleton (x := X.point)).preimage continuous_snd))
    neighborhood := W
    open_neighborhood := cylinderNeighborhood_open D.toLocalContraction
    subset_neighborhood := ?_
    deformation := H
    at_zero := ?_
    at_one := ?_
    fixes := ?_
  }, rfl⟩
  · rintro ⟨t,x⟩ (ht | ht | hx)
    · exact Or.inl (fun e => interval_zero_ne_middle (ht.symm.trans e))
    · exact Or.inl (fun e => interval_one_ne_middle (ht.symm.trans e))
    · exact Or.inr (hx.symm ▸ D.contains)
  · intro p
    apply Subtype.ext
    change (radialMove 0 p.val.1 (D.height p.val.2),
      cylinderPointMove D 0 p.val.1 p.val.2) = p.val
    rw [cylinderPointMove_start]
    exact Prod.ext (Icc.convexComb_zero _ _) rfl
  · intro p
    let t := p.val.1
    let x := p.val.2
    let a := D.height x
    change radialMove 1 t a = 0 ∨ radialMove 1 t a = 1 ∨ cylinderPointMove D 1 t x = X.point
    by_cases hb : 1 - (a:ℝ) ≤ intervalRadius t
    · rcases radialTarget_end (radialDenominator_pos D p) hb with e | e
      · exact Or.inl ((Icc.convexComb_one _ _).trans e)
      · exact Or.inr (Or.inl ((Icc.convexComb_one _ _).trans e))
    · refine Or.inr (Or.inr ?_)
      by_cases hx : x = X.point
      · rw [hx, cylinderPointMove_fixed]
      · have ha₀ : 0 < (a:ℝ) := lt_of_le_of_ne a.2.1
          (fun e => hx ((D.height_zero x).mp (Subtype.ext e.symm)))
        have ha₁ : (a:ℝ) < 1 := sub_pos.mp ((intervalRadius_nonneg t).trans_lt (lt_of_not_ge hb))
        exact cylinderPointMove_end D t x ha₀ ha₁ (le_of_lt (lt_of_not_ge hb))
  · intro s p hp
    let t := p.val.1
    let x := p.val.2
    let a := D.height x
    change t = 0 ∨ t = 1 ∨ x = X.point at hp
    apply Subtype.ext
    change (radialMove s t a,cylinderPointMove D s t x) = (t,x)
    have endFix (h : intervalRadius t = 1) :
        (radialMove s t a,cylinderPointMove D s t x) = (t,x) := by
      have ht := radialTarget_fixed (radialDenominator_at_end (a := a) h)
      refine Prod.ext ?_ (cylinderPointMove_of_time_zero D s t x (cylinderSideTime_zero ?_))
      · unfold radialMove
        rw [ht, Icc.convexComb_eq]
      · rw [h]
        nlinarith
    rcases hp with h | h | h
    · exact endFix (h.symm ▸ intervalRadius_zero)
    · exact endFix (h.symm ▸ intervalRadius_one)
    · have ha : a = 0 := (D.height_zero x).mpr h
      apply Prod.ext
      · unfold radialMove
        rw [radialTarget_fixed (ha.symm ▸ radialDenominator_at_point t), Icc.convexComb_eq]
      · rw [h, cylinderPointMove_fixed]

private theorem loopSpace_t1 (X : BasedSpace.{u}) [T1Space X] : T1Space (loopSpace X) := by
  let f : loopSpace X → C(I,X) := fun p => (show Path X.point X.point from p).toContinuousMap
  exact t1Space_of_injective_of_continuous (f := f)
    (fun _ _ h => Path.ext (congrArg (fun g : C(I,X) => (g : I → X)) h)) continuous_induced_dom

private theorem iteratedLoops_t1 (X : BasedCW.{u}) (n : ℕ) :
    T1Space (iteratedLoops X.toBasedSpace n) := by
  induction n with
  | zero =>
    letI : T2Space X.toBasedSpace := X.hausdorff
    exact (inferInstance : T1Space X.toBasedSpace)
  | succ n ih =>
    letI := ih
    exact loopSpace_t1 _

theorem loopTowerSuspensionIso : Specs.loopTowerSuspensionIso.{u,v} := by
  intro R _ X j d
  let Y := iteratedLoops X.toBasedSpace j
  letI : T1Space Y := iteratedLoops_t1 X j
  obtain ⟨D⟩ := iteratedLoops_controlled X j
  let C := controlledCylinderPair D
  let E := coneGoodPairOfCylinder Y C.val C.property
  exact suspensionIso R Y E.val E.property d

end CylinderContraction

section WedgeComparison

open Set Topology

private abbrev WedgePoints {J : Type u} (X : J → BasedSpace.{u}) :=
  PUnit.{u+1} ⊕ (Σ i, X i)

private def wedgeProjection {J : Type u} (X : J → BasedSpace.{u}) :
    WedgePoints X → wedgeSpace X :=
  Quot.mk (wedgeRel X)

private theorem wedgeSpace_t1 {J : Type u} (X : J → BasedSpace.{u}) [∀ i, T1Space (X i)] :
    T1Space (wedgeSpace X) := by
  let q := wedgeProjection X
  let A : Set (WedgePoints X) := {x | x.elim (fun _ => True) (fun y => y.2 = (X y.1).point)}
  have hA : IsClosed A := by
    apply isClosed_sum_iff.mpr
    refine ⟨isClosed_univ,isClosed_sigma_iff.mpr ?_⟩
    intro i
    change IsClosed ({(X i).point} : Set (X i))
    exact isClosed_singleton
  let P : JointGeometry.Homology.Specs.Pair := ⟨TopCat.of (WedgePoints X),A⟩
  let k : wedgeSpace X → quotientSpace P := Quot.lift (quotientProjection P) (by
    rintro a b ⟨i,rfl,rfl⟩
    exact Quotient.sound (Or.inr ⟨rfl,trivial⟩))
  have hpt (a : WedgePoints X) (ha : a ∈ A) : q a = (wedgeSpace X).point := by
    rcases a with a | ⟨i,x⟩
    · cases a
      rfl
    · change x = (X i).point at ha
      subst x
      exact (wedgeInclusion X i).point_eq
  have hfib (a b : WedgePoints X) : q a = q b ↔ a = b ∨ (a ∈ A ∧ b ∈ A) :=
    ⟨fun h => Quotient.exact (congrArg k h),
      fun h => h.elim (congrArg q) (fun h => (hpt a h.1).trans (hpt b h.2).symm)⟩
  refine ⟨?_⟩
  intro x
  obtain ⟨a,rfl⟩ := (isQuotientMap_quot_mk (r := wedgeRel X)).surjective x
  apply (isQuotientMap_quot_mk (r := wedgeRel X)).isClosed_preimage.mp
  change IsClosed (q ⁻¹' {q a})
  by_cases ha : a ∈ A
  · suffices q ⁻¹' {q a} = A by rwa [this]
    ext b
    exact ⟨fun h => ((hfib b a).mp h).elim (fun e => e.symm ▸ ha) And.left,
      fun h => (hfib b a).mpr (Or.inr ⟨h,ha⟩)⟩
  · have hsingle : IsClosed ({a} : Set (WedgePoints X)) := by
      cases a with
      | inl p =>
        simpa only [image_singleton] using isClosedMap_inl _ (isClosed_singleton (x := p))
      | inr p =>
        have hs : IsClosed ({p} : Set (Σ i, X i)) := by
          have hi : IsClosedMap (fun z : X p.1 => (⟨p.1,z⟩ : Σ i, X i)) :=
            @isClosedMap_sigmaMk J (fun i : J => (X i : Type u)) (fun i => inferInstance) p.1
          simpa only [image_singleton] using hi ({p.2} : Set (X p.1)) isClosed_singleton
        simpa only [image_singleton] using
          (isClosedMap_inr (X := PUnit.{u+1}) (Y := Σ i, X i)) _ hs
    suffices q ⁻¹' {q a} = {a} by rwa [this]
    ext b
    exact ⟨fun h => ((hfib b a).mp h).resolve_right (fun h => ha h.2),
      fun h => (hfib b a).mpr (Or.inl h)⟩

private def wedgeHeight {J : Type u} (X : J → BasedSpace.{u})
    (D : ∀ i, ControlledContraction (X i)) : C(wedgeSpace X,I) := by
  let f (z : Σ i, X i) : I := (D z.1).height z.2
  refine ⟨Quot.lift (Sum.elim (fun _ => 0) f) ?_,
    continuous_quot_lift _ (continuous_sumElim.mpr
      ⟨continuous_const, continuous_sigma (f := f) (fun i => (D i).height.continuous)⟩)⟩
  rintro a b ⟨i,rfl,rfl⟩
  exact ((D i).height_zero _).mpr rfl

private def wedgeLocalMove {J : Type u} (X : J → BasedSpace.{u})
    (D : ∀ i, ControlledContraction (X i)) (s : I) (w : wedgeSpace X) : wedgeSpace X := by
  classical
  let F (p : WedgePoints X) : wedgeSpace X := p.elim (fun _ => (wedgeSpace X).point)
    (fun y => wedgeInclusion X y.1
      (if hy : y.2 ∈ (D y.1).neighborhood then ((D y.1).deform (s,⟨y.2,hy⟩)).val else y.2))
  refine Quot.lift F ?_ w
  rintro a b ⟨i,rfl,rfl⟩
  change wedgeInclusion X i (if h : (X i).point ∈ (D i).neighborhood then
    ((D i).deform (s,⟨(X i).point,h⟩)).val else (X i).point) = (wedgeSpace X).point
  rw [dite_eq_left (D i).contains, (D i).fixed, (wedgeInclusion X i).point_eq]

private theorem wedgeLocalMove_apply {J : Type u} (X : J → BasedSpace.{u})
    (D : ∀ i, ControlledContraction (X i)) (s : I) (i : J) (x : (D i).neighborhood) :
    wedgeLocalMove X D s (wedgeInclusion X i x.val) =
      wedgeInclusion X i ((D i).deform (s,x)).val := by
  classical
  change wedgeInclusion X i (if h : x.val ∈ (D i).neighborhood then
    ((D i).deform (s,⟨x.val,h⟩)).val else x.val) = _
  rw [dite_eq_left x.property]

private def wedgeContraction {J : Type u} (X : J → BasedSpace.{u})
    (D : ∀ i, ControlledContraction (X i)) : ControlledContraction (wedgeSpace X) := by
  let a := wedgeHeight X D
  let V : Set (wedgeSpace X) := {p | a p < 1}
  have hV : IsOpen V := isOpen_lt a.continuous continuous_const
  have hp : (wedgeSpace X).point ∈ V := by
    change (0:ℝ) < 1
    norm_num
  let q := wedgeProjection X
  let U := q ⁻¹' V
  have hU : IsOpen U := hV.preimage continuous_quot_mk
  let T := PUnit.{u+1} ⊕ Σ i, (D i).neighborhood
  let inc : T → WedgePoints X := Sum.map id (fun y => ⟨y.1,y.2.val⟩)
  have hinc : Continuous inc := continuous_id.sumMap
    (continuous_sigma (fun _ => continuous_sigmaMk.comp continuous_subtype_val))
  have hiopen : IsOpenMap inc :=
    (Homeomorph.refl PUnit.{u+1}).isOpenMap.sumMap (isOpenMap_sigma.mpr
      (fun i => isOpenMap_sigmaMk.comp (D i).isOpen.isOpenMap_subtype_val))
  have him (p : T) : inc p ∈ U := by
    cases p with
    | inl p => exact hp
    | inr p => exact ((D p.1).height_lt_one _).mpr p.2.property
  let incU : T → U := fun z => ⟨inc z,him z⟩
  have hincU : IsQuotientMap incU := by
    apply IsOpenMap.isQuotientMap
    · intro S hS
      apply (hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen).mpr
      rw [image_image]
      exact hiopen _ hS
    · exact hinc.subtype_mk _
    · rintro ⟨p,hp⟩
      cases p with
      | inl p => exact ⟨Sum.inl p,rfl⟩
      | inr p => exact ⟨Sum.inr ⟨p.1, p.2, ((D p.1).height_lt_one _).mp hp⟩,rfl⟩
  let Q : T → V := fun z => ⟨q (inc z),him z⟩
  have hQ : IsQuotientMap Q :=
    ((isQuotientMap_quot_mk (r := wedgeRel X)).restrictPreimage_isOpen hV).comp hincU
  have hm (s : I) (w : V) : wedgeLocalMove X D s w.val ∈ V := by
    obtain ⟨p,rfl⟩ := hQ.surjective w
    cases p with
    | inl p => exact hp
    | inr p =>
      change wedgeLocalMove X D s (wedgeInclusion X p.1 p.2.val) ∈ V
      rw [wedgeLocalMove_apply]
      exact ((D p.1).height_lt_one _).mpr (Subtype.property _)
  let H (p : I × V) : V := ⟨wedgeLocalMove X D p.1 p.2.val,hm p.1 p.2⟩
  have hH : Continuous H := by
    apply hQ.continuous_lift_prod_right
    apply Continuous.subtype_mk
    let F : I × (Σ i, (D i).neighborhood) → wedgeSpace X :=
      fun p => wedgeInclusion X p.2.1 ((D p.2.1).deform (p.1,p.2.2)).val
    have hF : Continuous F := by
      let G (z : Σ i, (D i).neighborhood × I) :=
        wedgeInclusion X z.1 ((D z.1).deform (z.2.2,z.2.1)).val
      have hg : Continuous G := continuous_sigma (fun i => (wedgeInclusion X i).hom.continuous.comp
        (continuous_subtype_val.comp ((D i).deform.continuous.comp continuous_swap)))
      exact hg.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
    have he : (fun p : I × T => (H (p.1,Q p.2)).val) =
        fun p => p.2.elim (fun _ => (wedgeSpace X).point) (fun z => F (p.1,z)) := by
      funext p
      rcases p with ⟨s,p | ⟨i,x⟩⟩
      · rfl
      · exact wedgeLocalMove_apply X D s i x
    rw [he]
    exact ((continuous_sumElim.2 ⟨continuous_const, hF⟩).comp
      Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,p | p⟩ <;> rfl)
  refine ⟨{
    neighborhood := V
    isOpen := hV
    contains := hp
    deform := ⟨H,hH⟩
    start := ?_
    finish := ?_
    fixed := fun s => rfl
  },a,?_,fun _ => Iff.rfl⟩
  · intro w
    obtain ⟨p,rfl⟩ := hQ.surjective w
    apply Subtype.ext
    cases p with
    | inl p => rfl
    | inr p =>
      change wedgeLocalMove X D 0 (wedgeInclusion X p.1 p.2.val) = wedgeInclusion X p.1 p.2.val
      rw [wedgeLocalMove_apply, (D p.1).start]
  · intro w
    obtain ⟨p,rfl⟩ := hQ.surjective w
    cases p with
    | inl p => rfl
    | inr p =>
      change wedgeLocalMove X D 1 (wedgeInclusion X p.1 p.2.val) = (wedgeSpace X).point
      rw [wedgeLocalMove_apply, (D p.1).finish, (wedgeInclusion X p.1).point_eq]
  · intro w
    obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r := wedgeRel X)).surjective w
    cases p with
    | inl p => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | inr p =>
      change (D p.1).height p.2 = 0 ↔ wedgeInclusion X p.1 p.2 = (wedgeSpace X).point
      rw [(D p.1).height_zero]
      exact ⟨fun e => e.symm ▸ (wedgeInclusion X p.1).point_eq,
        fun e => ((D p.1).height_zero _).mp (congrArg a e)⟩

/-- The comparison applies directly to the actual wedge of any family of based
CW spaces. The index type can be empty and need not be finite. -/
theorem cwWedgeSuspensionIso (R : Type v) [CommRing R] {J : Type u} (X : J → BasedCW.{u})
    (d : ℤ) :
    let W := wedgeSpace (fun i => (X i).toBasedSpace)
    ∃ s : reducedH R W.space d ≅ reducedH R (suspension W).space (d+1), Realizes R s.hom := by
  let Y := fun i => (X i).toBasedSpace
  letI (i : J) : T2Space (Y i) := (X i).hausdorff
  letI (i : J) : T1Space (Y i) := inferInstance
  letI : T1Space (wedgeSpace Y) := wedgeSpace_t1 Y
  let D := wedgeContraction Y (fun i => Classical.choice (cwControlledContraction (X i)))
  let C := controlledCylinderPair D
  let E := coneGoodPairOfCylinder _ C.val C.property
  exact suspensionIso R _ E.val E.property d

/-- Stagewise version of the wedge comparison, using presentation equalities
to apply it directly to the wedge spectrum. -/
theorem wedgeStageSuspensionIso (R : Type v) [CommRing R] {J : Type u}
    (E : J → Spectrum.{u}) (n : ℕ)
    (hE : ∀ i, ∃ X : BasedCW.{u}, X.toBasedSpace = (E i).stage n) (d : ℤ) :
    let W := (wedge E).stage n
    ∃ s : reducedH R W.space d ≅ reducedH R (suspension W).space (d+1), Realizes R s.hom := by
  choose X hX using hE
  have he : wedgeSpace (fun i => (X i).toBasedSpace) = (wedge E).stage n :=
    congrArg wedgeSpace (funext hX)
  rw [← he]
  exact cwWedgeSuspensionIso R X d

end WedgeComparison

section SpectrumStages

open Set Topology
open JointGeometry.RelativeExcision.SuspensionPairs (suspensionCW)

private def discreteBasedCW (A : Type u) [TopologicalSpace A] [DiscreteTopology A] (x : A) :
    BasedCW.{u} where
  toBasedSpace := based A x
  hausdorff := (inferInstance : T2Space A)
  cells := CWComplex.OfDiscreteClosed (X := A) IsDiscrete.univ isClosed_univ
  pointCell := by
    letI := CWComplex.OfDiscreteClosed (X := A) IsDiscrete.univ isClosed_univ
    let i : Topology.CWComplex.cell (univ : Set A) 0 := ⟨x,mem_univ _⟩
    refine ⟨i, ?_⟩
    rw [Topology.CWComplex.openCell_zero_eq_singleton]
    change x = (PartialEquiv.single ![] x) ![]
    simp

/-- The successive actual reduced suspensions of a based CW space carry
based CW presentations. -/
theorem suspensionSpectrum_stageCW (X : BasedCW.{u}) (n : ℕ) :
    ∃ Y : BasedCW.{u}, Y.toBasedSpace = (suspensionSpectrum X.toBasedSpace).stage n := by
  induction n with
  | zero => exact ⟨X,rfl⟩
  | succ n ih =>
    obtain ⟨Y,hY⟩ := ih
    exact ⟨suspensionCW Y, congrArg suspension hY⟩

/-- Dropping levels or inserting point levels preserves these stage presentations. -/
theorem shift_stageCW (E : Spectrum.{u})
    (hE : ∀ n, ∃ Y : BasedCW.{u}, Y.toBasedSpace = E.stage n) (k : ℤ) (n : ℕ) :
    ∃ Y : BasedCW.{u}, Y.toBasedSpace = (shift k E).stage n := by
  have hf (m : ℕ) : ∀ n, ∃ Y : BasedCW.{u}, Y.toBasedSpace = (forwardShift^[m] E).stage n := by
    induction m with
    | zero => exact hE
    | succ m ih =>
      intro n
      rw [Function.iterate_succ_apply']
      exact ih (n+1)
  have hb (m : ℕ) : ∀ n, ∃ Y : BasedCW.{u}, Y.toBasedSpace = (backwardShift^[m] E).stage n := by
    induction m with
    | zero => exact hE
    | succ m ih =>
      intro n
      rw [Function.iterate_succ_apply']
      cases n with
      | zero => exact ⟨discreteBasedCW (PUnit : Type u) PUnit.unit,rfl⟩
      | succ n => exact ih n
  cases k with
  | ofNat m => exact hf m n
  | negSucc m => exact hb (m+1) n

/-- The two-point suspension model used for the sequential sphere spectrum
and all its shifted stage spaces have actual based CW presentations. -/
theorem shiftedSphere_stageCW (k : ℤ) (n : ℕ) :
    ∃ Y : BasedCW.{u}, Y.toBasedSpace =
      (shift k (suspensionSpectrum (based (ULift.{u} Bool) (ULift.up false)))).stage n :=
  shift_stageCW _ (suspensionSpectrum_stageCW
    (discreteBasedCW (ULift.{u} Bool) (ULift.up false))) k n

end SpectrumStages

end JointGeometry.CellularSpectrum.Suspension
