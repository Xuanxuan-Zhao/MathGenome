import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceDivisorIntersection
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteNormalizationTheorem
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionCoefficients
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceLocalFactoriality
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularParameters
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Order
open scoped AlgebraicGeometry BigOperators Pointwise nonZeroDivisors

universe u

namespace SchemeFoundations.SurfaceDivisorIntersection

open _root_.Specs.SchemeFoundations.SurfaceDivisorIntersection
open _root_.Specs.SchemeFoundations.ChowIntersectionRing
open _root_.Specs.SchemeFoundations.ChowFirstChernAction
open _root_.Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType LiftsProperPush)
open ChowCycleSpecs DivisorSpecs LineBundleSpecs CartierPicardSpecs
open _root_.Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)
open _root_.SchemeFoundations.Specs.IntegralCurves (genericStalkMap map_genericPoint)

open private pointDim_map_le principalImage_eq_properPush properPush_single
  pointDim_generic dimension_normalization genericStalkMap_normalization_isIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private residueDegree_comp
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

open private pointDim_closedImmersion pointDim_residue_trdeg from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private sectionDivisor_iso residueDegree_generic from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
open private fractionalFrame_bijective fractionalValue_res fractionalValue_smul generic_mem
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
open private germ_restrict germ_smul frameStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- The residue-degree tower formula gives invariance of zero-cycle degree under proper pushforward. -/
private theorem degree_push (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [IsProper f] : (degree p).comp (properPush f 0) = degree (f ≫ p) := by
  apply Finsupp.addHom_ext
  intro x a
  have h : HasDimension (pointDim (f x.val)) 0 := by
    refine ⟨le_rfl, le_antisymm ?_ ?_⟩
    · simpa only [x.prop.2] using pointDim_map_le p f x.val
    · rw [CartierRestrictionOfCycles.pointDim_eq_height]
      exact WithBot.coe_le_coe.mpr zero_le
  rw [AddMonoidHom.comp_apply, properPush_single, map_zsmul]
  simp [pushGenerator, h, degree, residueDegree_comp, mul_comm]

theorem chowDegreeExists : chowDegreeExistsType.{u} := by
  intro k _ X p _
  letI := noetherianOfFiniteType p
  have hker : RationalEquivalence X 0 ≤ (degree p).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro c ⟨C, i, hi, hC, hd, W, hW, rfl⟩
    letI : IsNoetherian C := noetherianOfFiniteType (i ≫ p)
    change degree p (principalImage 0 i W) = 0
    rw [principalImage_eq_properPush p i 0 hd W]
    change ((degree p).comp (properPush i 0)) (cutCycle 0 W.val) = 0
    rw [degree_push]
    exact PrincipalDivisorsOnProperIntegralCurves.principalCycleDegreeZero (i ≫ p)
      (by simpa using hd.2) W hW
  refine ⟨QuotientAddGroup.lift _ (degree p) hker, ?_, ?_⟩
  · ext c
    rfl
  · intro d hd
    ext c
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact DFunLike.congr_fun hd z

noncomputable def intersectionPairing : intersectionPairingType.{u} :=
  intersectionPairingValue

theorem symmetricBilinear : symmetricBilinearType.{u} := by
  intro k _ X _ _ p hn A
  refine ⟨?_, ?_⟩
  · intro D E
    letI := A.ring
    have h := GradedMonoid.GCommMonoid.mul_comm
      (GradedMonoid.mk 1 (A.cycle D) : GradedMonoid (GradedChow X 2))
      (GradedMonoid.mk 1 (A.cycle E))
    change GradedMonoid.mk (1 + 1) (A.ring.mul (A.cycle D) (A.cycle E)) =
      GradedMonoid.mk (1 + 1) (A.ring.mul (A.cycle E) (A.cycle D)) at h
    exact congrArg A.degree (Sigma.mk.inj_iff.mp h).2.eq
  · refine ⟨{ toFun := fun D ↦
                { toFun := intersectionPairingValue A D
                  map_zero' := ?_
                  map_add' := ?_ }
              map_zero' := ?_
              map_add' := ?_ }, fun _ _ ↦ rfl⟩
    · simp [intersectionPairingValue, A.ring.mul_zero]
    · intro E F
      simp [intersectionPairingValue, A.ring.mul_add]
    · ext E
      simp [intersectionPairingValue, A.ring.zero_mul]
    · intro D E
      ext F
      simp [intersectionPairingValue, A.ring.add_mul]

theorem surfaceChowExists : surfaceChowExistsType.{u} := by
  intro k _ _ X _ p _ hp hn
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI := noetherianOfFiniteType p
  obtain ⟨_, R, hR⟩ := SchemeFoundations.ChowIntersectionRing.intersectionRing p hp 2 hn
  obtain ⟨d, hd, _⟩ := chowDegreeExists p
  let c (L : LineBundle X) : Chow X 2 →+ Chow X 1 :=
    (ChowFirstChernAction.chernActionExists p L 2).exists.choose
  have hc (L : LineBundle X) : IsChernAction L 2 (c L) :=
    (ChowFirstChernAction.chernActionExists p L 2).exists.choose_spec
  let ξ := fundamentalClass 2 hn
  have hIso (L M : LineBundle X) (e : Nonempty (L.val ≅ M.val)) : c L = c M :=
    ChowFirstChernAction.respectsIsomorphism p L M e 2 _ _ (hc L) (hc M)
  let φ : Pic X → Chow X 1 := Quotient.lift (fun L ↦ c L ξ)
    (fun L M e ↦ congrFun (congrArg DFunLike.coe (hIso L M e)) ξ)
  obtain ⟨G, hone, hmul, P, hP, _, _, e, he⟩ := CartierPicard.comparison X
  letI : CommGroup (Pic X) := G
  have hAdd (a b : Additive (Pic X)) : φ (a + b).toMul = φ a.toMul + φ b.toMul := by
    change φ (a.toMul * b.toMul) = _
    refine Quotient.inductionOn₂ a.toMul b.toMul ?_
    intro L M
    let N : LineBundle X := ⟨tensor L.val M.val,
      LineBundles.tensorIsLineBundle X L.val M.val L.prop M.prop⟩
    change φ (picClass L * picClass M) = c L ξ + c M ξ
    rw [hmul L M N.prop]
    change c N ξ = c L ξ + c M ξ
    have h := ChowFirstChernAction.tensorAdditivity p L M N ⟨Iso.refl _⟩
      2 _ _ _ (hc L) (hc M) (hc N)
    rw [h]
    rfl
  let ψ : Additive (Pic X) →+ Chow X 1 :=
    { toFun := fun a ↦ φ a.toMul
      map_add' := hAdd
      map_zero' := by
        have h := hAdd 0 0
        rw [zero_add] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm) }
  refine ⟨inferInstance, ⟨R, hR, d, hd, ψ.comp e.toAddMonoidHom, ?_⟩⟩
  intro D L hL C hC
  let N : LineBundle X := ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩
  change ψ (e (QuotientAddGroup.mk D)) = C ξ
  rw [he, hP D N.prop]
  change c N ξ = C ξ
  rw [hIso N L (hL.map Iso.symm)]
  exact DFunLike.congr_fun ((ChowFirstChernAction.chernActionExists p L 2).unique (hc L) hC) ξ

private theorem chowDegree_push [IsNoetherian X] [IsNoetherian Y]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [IsProper f] (P : Chow X 0 →+ Chow Y 0) (hP : LiftsProperPush f 0 P)
    (d : Chow Y 0 →+ ℤ) (e : Chow X 0 →+ ℤ) (hd : IsChowDegree p d)
    (he : IsChowDegree (f ≫ p) e) : d.comp P = e := by
  ext a
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective a
  change d (P (cycleClass 0 z)) = e (cycleClass 0 z)
  have hp : P (cycleClass 0 z) = cycleClass 0 (properPush f 0 z) :=
    DFunLike.congr_fun hP z
  rw [hp, show d (cycleClass 0 (properPush f 0 z)) = degree p (properPush f 0 z) from
    DFunLike.congr_fun hd _, show e (cycleClass 0 z) = degree (f ≫ p) z from DFunLike.congr_fun he z]
  exact DFunLike.congr_fun (degree_push p f) z

private def curvePoint {C : Scheme.{u}} [IsIntegral C] (dim : topologicalKrullDim C = 1) :
    CyclePoint C 1 :=
  ⟨genericPoint C, le_of_lt Int.zero_lt_one, by rw [pointDim_generic, dim]; rfl⟩

private theorem curveDegreeOfDivisors {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (q : C ⟶ Spec (.of k)) (L : LineBundle C) (n : ℤ)
    (h : ∀ (s : RationalSection L.val) (D : CartierDiv C) (W : WeilDiv C),
      IsSectionDivisor s D → IsDivisorCycle D W → n = degree q (cutCycle 0 W.val)) :
    IsCurveDegree q L.val n := by
  obtain ⟨s⟩ := ChowFirstChernAction.rationalSectionExists L
  obtain ⟨D, hD, _⟩ := ChowFirstChernAction.sectionDivisorExists L s
  obtain ⟨W, hW, _⟩ := ChowFirstChernAction.divisorCycleExists D
  exact ⟨L.prop, ⟨s, D, W, hD, hW⟩, h⟩

private theorem degree_of_chern_on_curve {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (q : C ⟶ Spec (.of k)) [IsProper q] (dim : topologicalKrullDim C = 1)
    (L : LineBundle C) (e : Chow C 0 →+ ℤ) (he : IsChowDegree q e)
    (B : Chow C 1 →+ Chow C 0) (hB : IsChernAction L 1 B) :
    IsCurveDegree q L.val (e (B (cycleClass 1 (Finsupp.single (curvePoint dim) 1)))) := by
  apply curveDegreeOfDivisors q L
  intro s D W hs hW
  obtain ⟨t, ht⟩ := sectionDivisor_iso ((Scheme.Modules.pullbackId C).symm.app L.val) hs
  have h := hB (𝟙 C) (curvePoint dim).prop t D W ht hW
  change B (cycleClass 1 (Finsupp.single (curvePoint dim) 1)) =
    cycleClass 0 (principalImage 0 (𝟙 C) W) at h
  have hd : HasDimension (topologicalKrullDim C) (0 + 1) := (curvePoint dim).prop |> fun hh =>
    ⟨hh.1, (pointDim_generic C).symm.trans hh.2⟩
  rw [h, principalImage_eq_properPush q (𝟙 C) 0 hd, ProperPushforwardOnChow.properPushId]
  exact DFunLike.congr_fun he (cutCycle 0 W.val)

private theorem degree_of_chern_restrict [IsNoetherian X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (e : Chow X 0 →+ ℤ) (he : IsChowDegree p e)
    {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C]
    (dim : topologicalKrullDim C = 1) (L : LineBundle X)
    (B : Chow X 1 →+ Chow X 0) (hB : IsChernAction L 1 B) :
    letI := noetherianOfFiniteType (i ≫ p)
    IsCurveDegree (i ≫ p) ((Scheme.Modules.pullback i).obj L.val)
      (e (B (cycleClass 1 (Finsupp.single ⟨i (genericPoint C),
        ⟨(curvePoint dim).prop.1, (pointDim_closedImmersion i _).trans (curvePoint dim).prop.2⟩⟩ 1)))) := by
  letI := noetherianOfFiniteType (i ≫ p)
  let M := LineBundles.pullbackLineBundle i L
  apply curveDegreeOfDivisors (i ≫ p) M
  intro s D W hs hW
  have hdim : HasDimension (pointDim (i (genericPoint C))) 1 :=
    ⟨(curvePoint dim).prop.1, (pointDim_closedImmersion i _).trans (curvePoint dim).prop.2⟩
  have h := hB i hdim s D W hs hW
  change B (cycleClass 1 (Finsupp.single ⟨i (genericPoint C), hdim⟩ 1)) =
    cycleClass 0 (principalImage 0 i W) at h
  rw [h]
  have hd : HasDimension (topologicalKrullDim C) (0 + 1) :=
    ⟨(curvePoint dim).prop.1, (pointDim_generic C).symm.trans (curvePoint dim).prop.2⟩
  rw [principalImage_eq_properPush p i 0 hd]
  exact (DFunLike.congr_fun he _).trans (DFunLike.congr_fun (degree_push p i) _)

private theorem degree_of_chern_on_normalization {C : Scheme.{u}} [IsIntegral C]
    (q : C ⟶ Spec (.of k)) [IsProper q] (dim : topologicalKrullDim C = 1)
    (L : LineBundle C) :
    letI := noetherianOfFiniteType q
    ∃ (hN : IsNoetherian (normalization C)) (hInt : IsIntegral (normalization C)),
      letI := hN; letI := hInt
      ∀ n, IsCurveDegree q L.val n →
        IsCurveDegree (fromNormalization C ≫ q) ((Scheme.Modules.pullback (fromNormalization C)).obj L.val) n := by
  classical
  letI := noetherianOfFiniteType q
  let N := normalization C
  let ν := fromNormalization C
  obtain ⟨_, hInt, hFin, hSurj, _, _⟩ := FiniteNormalizationTheorem.finiteNormalization k C q
  letI : IsIntegral N := hInt
  letI : IsFinite ν := hFin
  letI : IsDominant ν := ⟨hSurj.denseRange⟩
  letI : IsNoetherian N := noetherianOfFiniteType (ν ≫ q)
  refine ⟨inferInstance, hInt, ?_⟩
  intro n h
  let M := LineBundles.pullbackLineBundle ν L
  have dN : topologicalKrullDim N = 1 := (dimension_normalization C q).trans dim
  obtain ⟨P, hP, _⟩ := ProperPushforwardOnChow.chowPushExists q ν 1
  obtain ⟨Q, hQ, _⟩ := ProperPushforwardOnChow.chowPushExists q ν 0
  obtain ⟨B, hB, _⟩ := ChowFirstChernAction.chernActionExists q L 1
  obtain ⟨T, hT, _⟩ := ChowFirstChernAction.chernActionExists (ν ≫ q) M 1
  obtain ⟨d, hd, _⟩ := chowDegreeExists q
  obtain ⟨e, he, _⟩ := chowDegreeExists (ν ≫ q)
  let a := cycleClass 1 (Finsupp.single (curvePoint dN) 1)
  let b := cycleClass 1 (Finsupp.single (curvePoint dim) 1)
  have hν : ν.residueDegree (genericPoint N) = 1 := by
    letI := (genericStalkMap ν).hom.toAlgebra
    letI := genericStalkMap_normalization_isIso C
    rw [residueDegree_generic]
    rw [Module.finrank_of_bijective_algebraMap (ConcreteCategory.bijective_of_isIso (genericStalkMap ν))]
  have hPb : P a = b := by
    have hgen : ν (genericPoint N) = genericPoint C := map_genericPoint ν
    have hdim : HasDimension (pointDim (ν (genericPoint N))) 1 := hgen.symm ▸ (curvePoint dim).prop
    change P (cycleClass 1 _) = _
    rw [show P (cycleClass 1 (Finsupp.single (curvePoint dN) 1)) =
      cycleClass 1 (properPush ν 1 (Finsupp.single (curvePoint dN) 1)) from DFunLike.congr_fun hP _,
      properPush_single]
    have hx : (⟨ν (genericPoint N), hdim⟩ : CyclePoint C 1) = curvePoint dim :=
      Subtype.ext hgen
    rw [one_zsmul]
    change cycleClass 1 (if h : HasDimension (pointDim (ν (genericPoint N))) 1 then
      (Finsupp.single ⟨ν (genericPoint N), h⟩ (ν.residueDegree (genericPoint N) : ℤ)) else 0) = b
    rw [dite_eq_left hdim, hν, Nat.cast_one, hx]
  have hproj := ChowFirstChernAction.properProjection q ν L M ⟨Iso.refl _⟩
    1 B T P Q hB hT hP hQ
  have hChow : e (T a) = d (B b) := calc
    e (T a) = d (Q (T a)) := (DFunLike.congr_fun (chowDegree_push q ν Q hQ d e hd he) _).symm
    _ = d (B (P a)) := congrArg d (DFunLike.congr_fun hproj a)
    _ = d (B b) := by rw [hPb]
  have hdeg := degree_of_chern_on_curve q dim L d hd B hB
  obtain ⟨_, ⟨s, D, W, hD, hW⟩, hs⟩ := h
  obtain ⟨_, _, hDegree⟩ := hdeg
  have hn : n = d (B b) := (hs s D W hD hW).trans (hDegree s D W hD hW).symm
  rw [hn, ← hChow]
  exact degree_of_chern_on_curve (ν ≫ q) dN M e he T hT

/-- The rational section represented by the constant fraction one has the prescribed divisor. -/
private theorem associatedModule_sectionDivisor [IsIntegral X] (D : CartierDiv X) :
    ∃ s : RationalSection (associatedModule D), IsSectionDivisor s D := by
  obtain ⟨U, hU, g, hg⟩ := CartierAndWeilDivisors.exists_equation D (genericPoint X)
  obtain ⟨r, hr, hframe⟩ := CartierAndWeilDivisors.fractionalFrame X D U g hg
  let t : Section (associatedModule D) U := (toAssociatedModule D).app (Opposite.op U) r
  let s : RationalSection (associatedModule D) :=
    ⟨(g : X.functionField) • germ (genericPoint X) hU t, by
      have h : frameStalkEquiv t hframe (genericPoint X) hU (g : X.functionField) =
          (g : X.functionField) • germ (genericPoint X) hU t := rfl
      rw [← h, map_ne_zero_iff _ (LinearEquiv.injective _)]
      exact g.ne_zero⟩
  refine ⟨s, fun x ↦ ?_⟩
  obtain ⟨V, hV, f, hf⟩ := CartierAndWeilDivisors.exists_equation D x
  obtain ⟨r', hr', hframe'⟩ := CartierAndWeilDivisors.fractionalFrame X D V f hf
  let t' : Section (associatedModule D) V := (toAssociatedModule D).app (Opposite.op V) r'
  have ηV : genericPoint X ∈ V := generic_mem ⟨x, hV⟩
  refine ⟨V, hV, ηV, t', hframe', f, ?_, hf⟩
  let W := U ⊓ V
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  have ηW : genericPoint X ∈ W := ⟨hU, ηV⟩
  obtain ⟨a, ha⟩ := (fractionalFrame_bijective j r' hframe').surjective
    (show FractionalSection D W from (fractionalPresheaf D).map i.op r)
  have hval := congrArg (fun v : FractionalSection D W ↦ fractionalValue v ⟨genericPoint X, ηW⟩) ha
  rw [fractionalValue_smul, fractionalValue_res, fractionalValue_res, hr, hr'] at hval
  have ha' : (g : X.functionField) * X.presheaf.germ W (genericPoint X) ηW a = f := by
    change sectionInField ⟨genericPoint X, ηW⟩ a * (↑f⁻¹ : X.functionField) = ↑g⁻¹ at hval
    have he : sectionInField ⟨genericPoint X, ηW⟩ a =
        X.presheaf.germ W (genericPoint X) ηW a := by
      letI : Nonempty W := ⟨⟨genericPoint X, ηW⟩⟩
      exact X.algebraMap_germ_eq_germToFunctionField ηW a
    rw [he] at hval
    calc
      (g : X.functionField) * X.presheaf.germ W (genericPoint X) ηW a =
          (g : X.functionField) *
            ((X.presheaf.germ W (genericPoint X) ηW a * (↑f⁻¹ : X.functionField)) * f) := by
        rw [mul_assoc, Units.inv_mul, mul_one]
      _ = f := by rw [hval, ← mul_assoc, Units.mul_inv, one_mul]
  have hsec : LineBundles.restrictSection i t = a • LineBundles.restrictSection j t' := calc
    LineBundles.restrictSection i t = (toAssociatedModule D).app (Opposite.op W)
        ((fractionalPresheaf D).map i.op r) :=
      (PresheafOfModules.naturality_apply (toAssociatedModule D) i.op r).symm
    _ = (toAssociatedModule D).app (Opposite.op W)
        (a • (show FractionalSection D W from (fractionalPresheaf D).map j.op r')) :=
      congrArg ((toAssociatedModule D).app (Opposite.op W)) ha.symm
    _ = a • LineBundles.restrictSection j t' := by
      let m := (fractionalPresheaf D).map j.op r'
      calc
        _ = a • (toAssociatedModule D).app (Opposite.op W) m :=
          ((toAssociatedModule D).app (Opposite.op W)).hom.map_smul a m
        _ = _ := congrArg (fun z : Section (associatedModule D) W ↦ a • z)
          (PresheafOfModules.naturality_apply (toAssociatedModule D) j.op r')
  change (g : X.functionField) • germ (genericPoint X) hU t =
    (f : X.functionField) • germ (genericPoint X) ηV t'
  rw [← germ_restrict t i (genericPoint X) ηW, hsec, germ_smul, germ_restrict,
    smul_smul, ha']

private theorem associatedModule_chowClass [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hn : topologicalKrullDim X = 2) (A : SurfaceChow p hn)
    (D : CartierDiv X) (W : WeilDiv X) (hW : IsDivisorCycle D W) :
    A.cycle (divisorClass D) = cycleClass 1 (cutCycle 1 W.val) := by
  let L : LineBundle X := ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩
  obtain ⟨C, hC, _⟩ := ChowFirstChernAction.chernActionExists p L 2
  obtain ⟨s, hs⟩ := associatedModule_sectionDivisor D
  obtain ⟨t, ht⟩ := sectionDivisor_iso ((Scheme.Modules.pullbackId X).symm.app L.val) hs
  have hx : HasDimension (pointDim (genericPoint X)) 2 := by
    rw [pointDim_generic, hn]
    exact ⟨by decide, rfl⟩
  have h := hC (𝟙 X) hx t D W ht hW
  rw [A.isDivisorClass D L ⟨Iso.refl _⟩ C hC]
  change C (cycleClass 2 (Finsupp.single ⟨genericPoint X, hx⟩ 1)) =
    cycleClass 1 (cutCycle 1 W.val)
  change C (cycleClass 2 (Finsupp.single ⟨genericPoint X, hx⟩ 1)) =
    cycleClass 1 (principalImage 1 (𝟙 X) W) at h
  rw [h, principalImage_eq_properPush p (𝟙 X) 1
    ⟨hx.1, (pointDim_generic X).symm.trans hx.2⟩, ProperPushforwardOnChow.properPushId]
  rfl




/-- A nonzero ideal that is principal at a prime is principal on a principal neighbourhood. -/
private theorem exists_generator_on_away {R S : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S]
    (P I : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P]
    (hn : I ≠ ⊥) (hI : (I.map (algebraMap R S)).IsPrincipal) :
    ∃ a ∈ I, a ≠ 0 ∧ ∃ t ∉ P, ∀ {A : Type u} [CommRing A] [Algebra R A]
      [IsLocalization.Away t A], I.map (algebraMap R A) = Ideal.span {algebraMap R A a} := by
  classical
  obtain ⟨b, hb⟩ := hI
  have hinj : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S P.primeCompl_le_nonZeroDivisors
  have hb₀ : b ≠ 0 := by
    intro hz
    apply hn
    apply (Ideal.map_eq_bot_iff_of_injective hinj).mp
    rw [hb, hz, Ideal.span_singleton_eq_bot]
  obtain ⟨z, hs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff P.primeCompl (S := S)).mp
      (show b ∈ I.map (algebraMap R S) by rw [hb]; exact Ideal.mem_span_singleton_self _)
  let a := z.1.val
  have ha := z.1.prop
  let s := z.2
  change b * algebraMap R S s = algebraMap R S a at hs
  have ha₀ : a ≠ 0 := by
    intro hz
    have ht : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
    rw [hz, map_zero, ← zero_mul (algebraMap R S s)] at hs
    exact hb₀ (ht.mul_left_inj.mp hs)
  have hspan : I.map (algebraMap R S) = (Ideal.span {a}).map (algebraMap R S) := by
    rw [Ideal.map_span, Set.image_singleton, hb, ← hs,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units S s)]
  obtain ⟨F, hFfin, hF⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian I)
  letI := hFfin.fintype
  have hmem (x : F) : ∃ m ∈ P.primeCompl, m * x.val ∈ Ideal.span {a} := by
    refine (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S (Ideal.span {a}) x).mp ?_
    rw [← hspan]
    exact Ideal.mem_map_of_mem _ (hF ▸ Ideal.subset_span x.prop)
  choose m hm hmx using hmem
  let t := ∏ x : F, m x
  have ht : t ∈ P.primeCompl := Submonoid.prod_mem _ fun x _ ↦ hm x
  refine ⟨a, ha, ha₀, t, ht, ?_⟩
  intro A _ _ _
  apply le_antisymm
  · apply (Ideal.map_le_iff_le_comap).mpr
    rw [← hF]
    apply Ideal.span_le.mpr
    intro x hx
    let z : F := ⟨x, hx⟩
    have hdiv : m z ∣ t := Finset.dvd_prod_of_mem m (Finset.mem_univ z)
    have hu : IsUnit (algebraMap R A (m z)) :=
      isUnit_of_dvd_unit (map_dvd (algebraMap R A) hdiv) (IsLocalization.Away.algebraMap_isUnit t)
    change algebraMap R A x ∈ Ideal.span {algebraMap R A a}
    apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
    rw [← map_mul, ← Set.image_singleton, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ (hmx z)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ ha


open _root_.SchemeFoundations.CartierRestrictionStalkSpecs
open private map_affine_primeOf_height affine_primeOf_le
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison

attribute [local instance] specializationOrder

private theorem stalk_dimension_le_two {X : Scheme.{u}}
    (hn : topologicalKrullDim X = 2) (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ 2 := by
  rw [ringKrullDim_stalk_eq_coheight, ← hn]
  have h := Order.coheight_le_krullDim x
  rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at h
  exact h

theorem curveCartier : curveCartierType.{u} := by
  intro k _ _ X _ p _ hp hn C i _ _ hd x
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI := noetherianOfFiniteType p
  let η := i (genericPoint C)
  have hker := ChowCycleGroups.closedIntegralKernel i
  have hη : pointDim η = 1 :=
    (pointDim_closedImmersion i _).trans ((pointDim_generic C).trans hd)
  obtain ⟨d, h, hdim, hcoheight, hsum⟩ :=
    CartierRestrictionOfCycles.integralPointDimension p 2 hn η
  have hd' : d = 1 := by exact_mod_cast hdim.symm.trans hη
  have hco : Order.coheight η = 1 := by
    rw [hcoheight, show h = 1 by omega]
    rfl
  by_cases hx : x ∈ closure ({η} : Set X)
  · obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    let V : X.affineOpens := ⟨U, hU⟩
    have hs : η ⤳ x := specializes_iff_mem_closure.mpr hx
    have hηU : η ∈ U := hs.mem_open U.isOpen hxU
    have hI : i.ker.ideal V = (hU.primeIdealOf ⟨η, hηU⟩).asIdeal :=
      hker ▸ CartierRestrictionStalks.reducedClosureIdealOnChart V ⟨η, hηU⟩
    let R := Γ(X, U)
    let S := X.presheaf.stalk x
    letI : Nonempty U := ⟨⟨x, hxU⟩⟩
    letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    letI : Algebra R S := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    let P := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    letI : IsLocalization.AtPrime S P := hU.isLocalization_stalk ⟨x, hxU⟩
    let I : Ideal R := i.ker.ideal V
    have hh : (I.map (algebraMap R S)).height = 1 := by
      change (Ideal.map (X.presheaf.germ U x hxU).hom (i.ker.ideal V)).height = 1
      rw [hI, map_affine_primeOf_height hU (x := ⟨x, hxU⟩) (y := ⟨η, hηU⟩) hs, hco]
    letI : IsRegularLocalRing S := ProperIntersectionTorCycle.smoothStalks p x
    letI : UniqueFactorizationMonoid S :=
      (regularLocal_factorial_of_dim_le_two S (stalk_dimension_le_two hn x)).2
    have hP : (I.map (algebraMap R S)).IsPrime := by
      rw [show I = (hU.primeIdealOf ⟨η, hηU⟩).asIdeal from hI]
      refine IsLocalization.isPrime_of_isPrime_disjoint (S := S) P.primeCompl _ inferInstance ?_
      exact Set.disjoint_left.mpr (fun z hz hz' ↦
        (show z ∉ P from hz) (affine_primeOf_le hU (x := ⟨x, hxU⟩) (y := ⟨η, hηU⟩) hs hz'))
    have hnb : I ≠ ⊥ := by
      intro hbot
      have hc := Ideal.ne_bot_of_height_eq_one hh
      exact hc (by rw [hbot, Ideal.map_bot])
    obtain ⟨a, _, ha, t, ht, hgen⟩ := exists_generator_on_away P I hnb
      (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hh)
    let W := X.affineBasicOpen (U := V) t
    have hxW : x ∈ W.1 := by
      change x ∈ X.basicOpen t
      have ht' : hU.primeIdealOf ⟨x, hxU⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen t := by
        rwa [hU.fromSpec_preimage_basicOpen, PrimeSpectrum.mem_basicOpen]
      change hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) ∈ X.basicOpen t at ht'
      rw [hU.fromSpec_primeIdealOf] at ht'
      exact ht'
    let r := X.presheaf.map (homOfLE (X.affineBasicOpen_le (V := V) t)).op
    letI : Algebra R Γ(X, W.1) := r.hom.toAlgebra
    letI : IsLocalization.Away t Γ(X, W.1) := hU.isLocalization_basicOpen t
    letI : Nonempty W.1 := ⟨⟨x, hxW⟩⟩
    refine ⟨W, hxW, r a, mem_nonZeroDivisors_iff_ne_zero.mpr ?_, ?_⟩
    · exact (map_ne_zero_iff r.hom (map_injective_of_isIntegral X
        (homOfLE (X.affineBasicOpen_le (V := V) t)))).mpr ha
    · rw [← i.ker.map_ideal (X.affineBasicOpen_le (V := V) t)]
      exact hgen
  · have hopen : IsOpen (closure ({η} : Set X))ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx hopen
    let V : X.affineOpens := ⟨U, hU⟩
    refine ⟨V, hxU, 1, one_mem _, ?_⟩
    rw [Ideal.span_singleton_one, hker]
    change PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' closure ({η} : Set X)) = ⊤
    rw [show hU.fromSpec ⁻¹' closure ({η} : Set X) = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      (fun z hz ↦ hle ((Set.ext_iff.mp hU.range_fromSpec _).mp ⟨z, rfl⟩) hz)]
    exact PrimeSpectrum.vanishingIdeal_empty



private theorem coheight_of_cyclePoint_one [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hn : topologicalKrullDim X = 2) (x : CyclePoint X 1) : Order.coheight x.val = 1 := by
  obtain ⟨d, h, hd, hh, hsum⟩ := CartierRestrictionOfCycles.integralPointDimension p 2 hn x.val
  have hd' : d = 1 := by exact_mod_cast hd.symm.trans x.prop.2
  rw [hh, show h = 1 by omega]
  rfl

private theorem effectiveChowClass [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hn : topologicalKrullDim X = 2) (A : SurfaceChow p hn)
    (I : EffectiveCartier X) (D : CartierDiv X) (hD : RepresentsEffective I D) :
    A.cycle (divisorClass D) = cycleClass 1 (closedCycle 1 I.val.subschemeι) := by
  obtain ⟨W, hW, _⟩ := ChowFirstChernAction.divisorCycleExists D
  rw [associatedModule_chowClass p hn A D W hW]
  congr 1
  ext x
  change W.val x.val = moduleCycle 1 (closedModule I.val.subschemeι) x
  rw [CartierRestrictionOfCycles.moduleCycle_apply_eq_length _
    1 x (ChowCycleGroups.closedModuleCoherent I.val.subschemeι)]
  · obtain ⟨U, hx, a, ha, hI⟩ := I.prop x.val
    letI : Nonempty U.1 := ⟨⟨x.val, hx⟩⟩
    rw [hW x.val U.1 hx _ (hD U a ha hI)]
    change Scheme.ord (X.germToFunctionField U.1 a) x.val = _
    rw [(CartierRestrictionStalks.closedSubschemeStalkLength I.val U ⟨x.val, hx⟩).1]
    rw [chartIdealStalk, hI, Ideal.map_span, Set.image_singleton]
    let b : nonZeroDivisors (X.presheaf.stalk x.val) :=
      ⟨X.presheaf.germ U.1 x.val hx a, mem_nonZeroDivisors_iff_ne_zero.mpr
        ((map_ne_zero_iff _ (germ_injective_of_isIntegral X x.val hx)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp ha))⟩
    have h := ChowCycleGroups.principalOrderLength x.val (coheight_of_cyclePoint_one p hn x) b 1
    rw [← X.algebraMap_germ_eq_germToFunctionField hx a]
    simpa [b, IsLocalization.mk'_one, Ideal.span_singleton_one, Module.length_eq_zero]
      using h
  · rw [ChowCycleGroups.closedModuleSupport, I.val.range_subschemeι]
    exact CartierRestrictionOfCycles.effectiveCartier_support_dimension I 2 hn

open private genericPointsIn_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierCycleLocality
open private closedCycle_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
open private unitStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks

private theorem closedCurveCycle [IsNoetherian X] {C : Scheme.{u}} (i : C ⟶ X)
    [IsClosedImmersion i] [IsIntegral C]
    (hη : HasDimension (pointDim (i (genericPoint C))) 1) :
    closedCycle 1 (i.ker).subschemeι = Finsupp.single ⟨i (genericPoint C), hη⟩ 1 := by
  classical
  let e : C ≅ (i.ker).subscheme := asIso i.toImage
  have he : e.hom ≫ (i.ker).subschemeι = i := by
    simpa only [e, asIso_hom] using i.toImage_imageι
  rw [← closedCycle_iso (i.ker).subschemeι i e he 1]
  let η := genericPoint C
  have hLen : Module.length (X.presheaf.stalk (i η))
      (ChowCycleSpecs.ModuleStalk (closedModule i) (i η)) = 1 := by
    letI : Field (C.presheaf.stalk η) := inferInstanceAs (Field C.functionField)
    exact (CartierRestrictionOfCycles.length_pushforwardStalk i (unit C) η).trans
      ((unitStalkEquiv η).length_eq.trans (Module.length_eq_one _ _))
  have hgen (x : X) : x ∈ genericPointsIn (Set.range i) ↔ x = i η := by
    rw [genericPointsIn_iff i.isClosedEmbedding.isClosed_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, rfl⟩, h⟩
      exact (h (i η) ⟨η, rfl⟩ ((genericPoint_specializes z).map i.continuous)).symm
    · rintro rfl
      refine ⟨⟨η, rfl⟩, ?_⟩
      rintro _ ⟨z, rfl⟩ hz
      have h := i.isClosedEmbedding.isInducing.specializes_iff.mp hz
      exact congrArg i (h.antisymm (genericPoint_specializes z)).eq
  ext x
  change (if x.val ∈ genericPointsIn (closure (moduleSupport (closedModule i))) then
    (Module.length (X.presheaf.stalk x.val) (ChowCycleSpecs.ModuleStalk (closedModule i) x.val)).toNat
    else 0 : ℤ) = Finsupp.single ⟨i η, hη⟩ 1 x
  rw [ChowCycleGroups.closedModuleSupport, i.isClosedEmbedding.isClosed_range.closure_eq, hgen]
  by_cases hx : x = ⟨i η, hη⟩
  · subst x
    simp [hLen]
  · rw [ite_eq_right (fun h ↦ hx (Subtype.ext h)), Finsupp.single_eq_of_ne hx]


theorem curveRestriction : curveRestrictionType.{u} := by
  intro k _ _ X _ _ p _ hp hn A C i _ _ hc
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  let q := i ≫ p
  letI : IsNoetherian C := noetherianOfFiniteType q
  have hI := curveCartier p hp hn i hc
  obtain ⟨toD, htoD⟩ := CartierAndWeilDivisors.effectiveToCartier X
  let E := toD ⟨i.ker, hI⟩
  have hE : RepresentsEffective ⟨i.ker, hI⟩ E := htoD ⟨i.ker, hI⟩
  let η := i (genericPoint C)
  have hη : HasDimension (pointDim η) 1 :=
    ⟨(curvePoint hc).prop.1, (pointDim_closedImmersion i _).trans (curvePoint hc).prop.2⟩
  have hcycle : A.cycle (divisorClass E) = cycleClass 1 (Finsupp.single ⟨η, hη⟩ 1) := by
    rw [effectiveChowClass p hn A ⟨i.ker, hI⟩ E hE]
    change cycleClass 1 (closedCycle 1 (i.ker).subschemeι) = _
    exact congrArg (cycleClass 1) (closedCurveCycle i hη)
  let ν := fromNormalization C
  obtain ⟨_, hInt, hFin, _, _, _⟩ := FiniteNormalizationTheorem.finiteNormalization k C q
  letI : IsIntegral (normalization C) := hInt
  letI : IsFinite ν := hFin
  letI : IsNoetherian (normalization C) := noetherianOfFiniteType (ν ≫ q)
  refine ⟨hI, E, hE, ⟨hη, hcycle⟩, hFin, inferInstance, inferInstance, hInt, ?_⟩
  intro D
  let L : LineBundle X := ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩
  obtain ⟨F, hF, _⟩ := ChowFirstChernAction.chernActionExists p L 2
  obtain ⟨B, hB, _⟩ := ChowFirstChernAction.chernActionExists p L 1
  obtain ⟨_, h⟩ := SchemeFoundations.ChowIntersectionRing.chernIsMultiplication p hp 2 hn
  have hprod := h A.ring A.isRing L 1 F B hF hB
    (cycleClass 1 (Finsupp.single ⟨η, hη⟩ 1))
  have heq : intersectionPairingValue A (divisorClass D) (divisorClass E) =
      A.degree (B (cycleClass 1 (Finsupp.single ⟨η, hη⟩ 1))) := by
    rw [intersectionPairingValue, A.isDivisorClass D L ⟨Iso.refl _⟩ F hF, hcycle]
    exact congrArg A.degree hprod.symm
  rw [heq]
  have hdeg := degree_of_chern_restrict p A.degree A.isDegree i hc L B hB
  refine ⟨hdeg, ?_⟩
  let M := LineBundles.pullbackLineBundle i L
  obtain ⟨_, _, hdegree⟩ := degree_of_chern_on_normalization q hc M
  have hnorm := hdegree _ hdeg
  change IsCurveDegree (ν ≫ q) ((Scheme.Modules.pullback (ν ≫ i)).obj L.val) _
  let e := (Scheme.Modules.pullbackComp ν i).app L.val
  obtain ⟨_, _, hW⟩ := hnorm
  let M' := LineBundles.pullbackLineBundle (ν ≫ i) L
  apply curveDegreeOfDivisors (ν ≫ q) M'
  intro s T W hs hW'
  obtain ⟨t, ht⟩ := sectionDivisor_iso e.symm hs
  exact hW t T W ht hW'


open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (Tor koszulHomologyTorEquiv)
open AdvCommAlg.CohenMacaulay RingTheory.Sequence

/-- At an isolated intersection the two local equations are a system of parameters. -/
private theorem tor_quotients_vanish {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hDim : ringKrullDim R = 2) (a b : R)
    (ha : a ∈ IsLocalRing.maximalIdeal R) (hb : b ∈ IsLocalRing.maximalIdeal R)
    (hFin : IsFiniteLength R (R ⧸ (Ideal.span {a} ⊔ Ideal.span {b})))
    (q : ℕ) (hq : 0 < q) :
    Subsingleton (Tor (ModuleCat.of R (R ⧸ Ideal.span {a}))
      (ModuleCat.of R (R ⧸ Ideal.span {b})) q) := by
  let J : Ideal R := Ideal.span {a} ⊔ Ideal.span {b}
  have hList : (Ideal.ofList [a, b] • (⊤ : Submodule R R)) = J := by
    change ((Ideal.ofList [a, b] : Ideal R) * ⊤ : Ideal R) = J
    rw [Ideal.mul_top]
    simp [Ideal.ofList_cons, J]
  have hSop : IsSystemOfParameters R R [a, b] := by
    refine ⟨by simpa using And.intro ha hb, ?_, ?_⟩
    · change (2 : WithBot ℕ∞) = Module.supportDim R R
      rw [Module.supportDim_self_eq_ringKrullDim, hDim]
    · rw [hList]
      exact hFin
  have hReg : IsRegular R [a,b] :=
    (localCohenMacaulay_iff_every_systemOfParameters_regular (R := R) R).mp
      (regularLocal_cohenMacaulay R) [a,b] hSop
  have hA : IsRegular R [a] :=
    (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
      (M := R) (rs := [a]) (by simpa)).mpr <|
      (isWeaklyRegular_singleton_iff R a).mpr
        ((isWeaklyRegular_cons_iff R a [b]).mp hReg.toIsWeaklyRegular).1
  have hSwap := IsLocalRing.isRegular_of_perm hReg (List.Perm.swap b a [])
  have hWeak := ((isWeaklyRegular_cons_iff R b [a]).mp hSwap.toIsWeaklyRegular).2
  have hQuot : (b • (⊤ : Submodule R R)) = Ideal.span {b} := by
    rw [← Submodule.ideal_span_singleton_smul]
    exact Ideal.mul_top _
  have hB : IsWeaklyRegular (R ⧸ Ideal.span {b}) [a] :=
    ((Submodule.quotEquivOfEq _ _ hQuot).isWeaklyRegular_congr [a]).mp hWeak
  let E := koszulHomologyTorEquiv (ModuleCat.of R (R ⧸ Ideal.span {b})) [a] hA q
  haveI := _root_.AdvCommAlg.Koszul.weaklyRegular_acyclic (R ⧸ Ideal.span {b}) [a] hB q hq
  have h : Subsingleton (Tor (ModuleCat.of R (R ⧸ _root_.AdvCommAlg.Koszul.listIdeal [a]))
      (ModuleCat.of R (R ⧸ Ideal.span {b})) q) := E.symm.injective.subsingleton
  have hIdeal : _root_.AdvCommAlg.Koszul.listIdeal [a] = Ideal.span {a} := by
    unfold _root_.AdvCommAlg.Koszul.listIdeal
    congr 1
    ext x
    simp
  rwa [hIdeal] at h


open private mem_idealSupport_fromSpecStalk_iff finiteLength_quotient_of_support
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionCoefficients
open private supportDim_le_of_pointDim_le from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private closedModuleStalkQuotientAt torCoefficient_eq_zero_of_not_mem_support_inter
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open private torCongr
  from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.EqualCharacteristicIntersection

private theorem closedPoint_dimension (x : X) (hx : IsClosed ({x} : Set X)) :
    HasDimension (pointDim x) 0 := by
  refine ⟨le_rfl, ?_⟩
  have hm : IsMin x := fun y hy ↦ by
    have he : y = x := Set.mem_singleton_iff.mp
      ((show x ⤳ y from hy).mem_closed hx (Set.mem_singleton x))
    subst y
    exact le_rfl
  rw [CartierRestrictionOfCycles.pointDim_eq_height, hm.height_eq_zero]
  rfl

private theorem quotient_intersection_finite [IsLocallyNoetherian X]
    (I J : X.IdealSheafData)
    (h : ∀ x ∈ (I.support : Set X) ∩ J.support, IsClosed ({x} : Set X))
    (x : X) :
    IsFiniteLength (X.presheaf.stalk x)
      ((X.presheaf.stalk x) ⧸ (localIdeal I x ⊔ localIdeal J x)) := by
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let V : X.affineOpens := ⟨U, hU⟩
  apply finiteLength_quotient_of_support
  intro q hq
  let y := X.fromSpecStalk x q
  have hy₁ : y ∈ I.support := (mem_idealSupport_fromSpecStalk_iff I V ⟨x, hxU⟩ q).mpr
    (by rw [← CartierRestrictionStalks.idealStalk_eq_chart]; exact (sup_le_iff.mp hq).1)
  have hy₂ : y ∈ J.support := (mem_idealSupport_fromSpecStalk_iff J V ⟨x, hxU⟩ q).mpr
    (by rw [← CartierRestrictionStalks.idealStalk_eq_chart]; exact (sup_le_iff.mp hq).2)
  have hsp : y ⤳ x := by
    change y ∈ {z | z ⤳ x}
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨q, rfl⟩
  have hxy : x = y := Set.mem_singleton_iff.mp
    (hsp.mem_closed (h y ⟨hy₁, hy₂⟩) (Set.mem_singleton y))
  apply (X.fromSpecStalk x).isEmbedding.injective
  rw [Scheme.fromSpecStalk_closedPoint]
  exact hxy.symm

private theorem localIdeal_effective [IsIntegral X] (I : EffectiveCartier X) (x : X) :
    ∃ a : X.presheaf.stalk x, localIdeal I.val x = Ideal.span {a} := by
  obtain ⟨U, hx, f, hf, hI⟩ := I.prop x
  refine ⟨X.presheaf.germ U.1 x hx f, ?_⟩
  rw [localIdeal, CartierRestrictionStalks.idealStalk_eq_chart I.val U ⟨x,hx⟩,
    chartIdealStalk, hI, Ideal.map_span, Set.image_singleton]

private theorem closedStalk_equiv_quotient (I : X.IdealSheafData) (x : X) (hx : x ∈ I.support) :
    Nonempty (ChowCycleSpecs.ModuleStalk (closedModule I.subschemeι) x ≃ₗ[X.presheaf.stalk x]
      (X.presheaf.stalk x) ⧸ localIdeal I x) := by
  have hr : x ∈ Set.range I.subschemeι := by
    rw [I.range_subschemeι]
    exact hx
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (I.subschemeι z))
  let V : X.affineOpens := ⟨U, hU⟩
  obtain ⟨e⟩ := closedModuleStalkQuotientAt I.subschemeι z
  have he := CartierRestrictionStalks.closedImmersionStalkKer I z V hxU
  rw [← CartierRestrictionStalks.idealStalk_eq_chart I V ⟨I.subschemeι z, hxU⟩] at he
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _ he)⟩

private theorem degree_sum_closed_points [IsAlgClosed k] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (c : Cycles X 0) {S : Set X} (hS : S.Finite)
    (hClosed : ∀ x ∈ S, IsClosed ({x} : Set X)) (hSupp : ∀ x ∈ c.support, x.val ∈ S)
    (f : S → ℤ)
    (hf : ∀ x : S, c ⟨x.val, closedPoint_dimension x.val (hClosed x.val x.prop)⟩ = f x) :
    degree p c = ∑ᶠ x : S, f x := by
  classical
  letI := hS.fintype
  let e : S ↪ CyclePoint X 0 :=
    ⟨fun x ↦ ⟨x.val, closedPoint_dimension x.val (hClosed x.val x.prop)⟩,
      fun a b h ↦ Subtype.ext (congrArg (fun z : CyclePoint X 0 ↦ z.val) h)⟩
  have hd (x : CyclePoint X 0) : p.residueDegree x.val = 1 := by
    letI := _root_.SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra p x.val
    obtain ⟨a, ha, ht⟩ := pointDim_residue_trdeg p x.val
    have h0 : a = 0 := by exact_mod_cast ha.symm.trans x.prop.2
    haveI : Algebra.IsAlgebraic k (X.residueField x.val) :=
      trdeg_eq_zero_iff.mp (by rw [ht, h0]; rfl)
    letI : Algebra.IsIntegral k (X.residueField x.val) := inferInstance
    rw [Scheme.Hom.residueDegree_eq_finrank]
    exact Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  unfold degree
  rw [Finsupp.liftAddHom_apply]
  rw [Finsupp.sum_of_support_subset c (s := Finset.univ.map e)
    (fun x h ↦ Finset.mem_map.mpr ⟨⟨x.val, hSupp x h⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    _ (fun _ _ ↦ map_zero _)]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  have hx := hd (e x)
  change p.residueDegree x.val = 1 at hx
  simp [zmultiplesHom_apply, hx, hf, e]


open _root_.Specs.SchemeFoundations.ProperIntersectionTorCycle
open scoped TensorProduct

theorem effectiveLength : effectiveLengthType.{u} := by
  intro k _ _ X _ _ p _ hp hn A I J hProper
  classical
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  let S : Set X := (I.val.support : Set X) ∩ J.val.support
  have hClosed : IsClosed S := I.val.support.isClosed.inter J.val.support.isClosed
  have hSf : S.Finite := (finite_genericPointsIn S).subset fun x hx ↦
    (genericPointsIn_iff hClosed x).mpr ⟨hx, fun y hy h ↦
      (Set.mem_singleton_iff.mp
        (h.mem_closed (hProper y hy) (Set.mem_singleton y))).symm⟩
  obtain ⟨toD, htoD⟩ := CartierAndWeilDivisors.effectiveToCartier X
  let D := toD I
  let E := toD J
  refine ⟨D, E, htoD I, htoD J, hSf, fun x _ ↦ quotient_intersection_finite I.val J.val hProper x, ?_⟩
  let F := closedModule I.val.subschemeι
  let G := closedModule J.val.subschemeι
  have hF : IsCoherent F := ChowCycleGroups.closedModuleCoherent _
  have hG : IsCoherent G := ChowCycleGroups.closedModuleCoherent _
  have sF : moduleSupport F = I.val.support :=
    (ChowCycleGroups.closedModuleSupport _).trans I.val.range_subschemeι
  have sG : moduleSupport G = J.val.support :=
    (ChowCycleGroups.closedModuleSupport _).trans J.val.range_subschemeι
  have hSuppF : topologicalKrullDim (moduleSupport F) ≤ dimBound 1 := by
    rw [sF]
    exact CartierRestrictionOfCycles.effectiveCartier_support_dimension I 2 hn
  have hSuppG : topologicalKrullDim (moduleSupport G) ≤ dimBound 1 := by
    rw [sG]
    exact CartierRestrictionOfCycles.effectiveCartier_support_dimension J 2 hn
  have hSupp : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound 0 := by
    rw [sF,sG]
    apply supportDim_le_of_pointDim_le hClosed
    intro x hx
    rw [(closedPoint_dimension x (hProper x hx)).2]
    rfl
  choose T hT _ using fun q ↦ SchemeFoundations.ProperIntersectionTorCycle.coherentTor F G q hF hG
  obtain ⟨hMeet, hProd⟩ := SchemeFoundations.ProperIntersectionTorCycle.coherentProduct p 2 hn F G
    1 1 hF hG hSuppF hSuppG hSupp T hT
  let c := cycleProduct 2 (moduleCycle 1 F) (moduleCycle 1 G)
  have hc (x : CyclePoint X 0) : c x = torCoefficient F G x.val := by
    rw [show c = _ from hProd]
    exact SchemeFoundations.ProperIntersectionTorCycle.torSheafCycleSum_apply
      p 2 hn 0 F G hF hSupp T hT x
  have hcoeff (x : S) : c ⟨x.val, closedPoint_dimension x.val (hProper x.val x.prop)⟩ =
      localIntersectionLength I.val J.val x.val := by
    rw [hc]
    let R := X.presheaf.stalk x.val
    letI : IsRegularLocalRing R := SchemeFoundations.ProperIntersectionTorCycle.smoothStalks p x.val
    obtain ⟨d, t, hd, ht, hdt⟩ := CartierRestrictionOfCycles.integralPointDimension p 2 hn x.val
    have hd' : d = 0 := by
      exact_mod_cast hd.symm.trans (closedPoint_dimension x.val (hProper x.val x.prop)).2
    have hDim : ringKrullDim R = 2 := by
      rw [ringKrullDim_stalk_eq_coheight, ht, show t = 2 by omega]
      rfl
    obtain ⟨a, ha⟩ := localIdeal_effective I x.val
    obtain ⟨b, hb⟩ := localIdeal_effective J x.val
    obtain ⟨e₁⟩ := closedStalk_equiv_quotient I.val x.val x.prop.1
    obtain ⟨e₂⟩ := closedStalk_equiv_quotient J.val x.val x.prop.2
    have hFin := quotient_intersection_finite I.val J.val hProper x.val
    rw [ha, hb] at hFin
    obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x.val)
    let V : X.affineOpens := ⟨U, hU⟩
    have max_mem (K : X.IdealSheafData) (z : R) (hz : localIdeal K x.val = Ideal.span {z})
        (hK : x.val ∈ K.support) : z ∈ IsLocalRing.maximalIdeal R := by
      have h := (mem_idealSupport_fromSpecStalk_iff K V ⟨x.val,hxU⟩
        (IsLocalRing.closedPoint R)).mp (by
          rw [Scheme.fromSpecStalk_closedPoint]
          exact hK)
      rw [← CartierRestrictionStalks.idealStalk_eq_chart, ← localIdeal, hz] at h
      exact h (Ideal.mem_span_singleton_self z)
    have vanish (q : ℕ) (hq : 0 < q) : Subsingleton (stalkTor F G x.val q) := by
      let eA := e₁.trans (Submodule.quotEquivOfEq _ _ ha)
      let eB := e₂.trans (Submodule.quotEquivOfEq _ _ hb)
      haveI := tor_quotients_vanish hDim a b
        (max_mem I.val a ha x.prop.1) (max_mem J.val b hb x.prop.2) hFin q hq
      exact (torCongr (M := stalkModule F x.val) (N := stalkModule G x.val)
        (M' := ModuleCat.of R (R ⧸ Ideal.span {a})) (N' := ModuleCat.of R (R ⧸ Ideal.span {b}))
        eA eB q).injective.subsingleton
    rw [SchemeFoundations.ProperIntersectionTorCycle.torCoefficient_eq_tensor_length F G x.val vanish]
    exact congrArg (fun l : ℕ∞ ↦ (l.toNat : ℤ))
      ((TensorProduct.congr e₁ e₂).trans
        (SchemeFoundations.ProperIntersectionTorCycle.tensorQuotientsEquivSup R
          (localIdeal I.val x.val) (localIdeal J.val x.val))).length_eq
  have hsupp (x : CyclePoint X 0) (hx : x ∈ c.support) : x.val ∈ S := by
    by_contra h
    apply Finsupp.mem_support_iff.mp hx
    apply (hc x).trans
    apply torCoefficient_eq_zero_of_not_mem_support_inter
    rwa [sF, sG]
  rw [intersectionPairingValue, effectiveChowClass p hn A I D (htoD I),
    effectiveChowClass p hn A J E (htoD J)]
  change A.degree (A.ring.mul (i := 1) (j := 1)
    (cycleClass 1 (moduleCycle 1 F)) (cycleClass 1 (moduleCycle 1 G))) = _
  have hmul : A.ring.mul (i := 1) (j := 1)
      (cycleClass 1 (moduleCycle 1 F)) (cycleClass 1 (moduleCycle 1 G)) = cycleClass 0 c :=
    A.isRing.1 1 1 _ _ hMeet
  exact (congrArg A.degree hmul).trans
    ((DFunLike.congr_fun A.isDegree c).trans
      (degree_sum_closed_points p c hSf hProper hsupp _ hcoeff))

end

end SchemeFoundations.SurfaceDivisorIntersection
