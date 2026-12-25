import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableCoefficients_StagePairing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_Suspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_SuspensionPinch
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory HomologicalComplex
open JointGeometry.Spectra.Specs
universe u

namespace JointGeometry.StableCoefficients

section StageEvaluation

open Opposite JointGeometry.Homology.Specs
open JointGeometry.SpaceCofibers.Specs (pullback)
open P202Specs.UniversalCoefficientsCohomology (evaluation)

open EMSpaces.Specs (F₂)

abbrev reducedFieldEvaluation := @StagePairing.Specs.reducedFieldEvaluation
abbrev representedStageEvaluation := @StagePairing.Specs.stageEvaluation

theorem reducedFieldEvaluation_correct : StagePairing.Specs.Expected.reducedFieldEvaluation_correct.{u} :=
  fun _ _ _ => rfl

/-- Reduced evaluation sends pullback to precomposition with the
corresponding homology map. -/
theorem reducedFieldEvaluation_natural {X Y : BasedSpace.{u}}
    (f : BasedMap X Y) (q : ℤ) (a : reducedHC F₂ Y.space q) :
    reducedFieldEvaluation X.space q (pullback F₂ q f a) =
      (reducedFieldEvaluation Y.space q a).comp
        ((reducedHomologyFunctor F₂ q).map (TopCat.ofHom f.hom)).hom := by
  let c := (reducedChains F₂).map (TopCat.ofHom f.hom)
  ext z
  change evaluation F₂ F₂ _ q (homologyMap
    ((P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map c.op) q a) z =
      evaluation F₂ F₂ _ q a (homologyMap c q z)
  rw [← P202.UniversalCoefficientsCohomology.dualMap_id F₂ F₂ c]
  exact P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂ c
    LinearMap.id q a z

@[simp]
theorem representedStageEvaluation_class (D : EM.Specs.Family.{u}) (X : BasedCW.{u}) (n : ℕ)
    (f : BasedMap X.toBasedSpace (D.K n).toBasedSpace) :
    representedStageEvaluation D X n (Quotient.mk _ f) =
      reducedFieldEvaluation X.space n (pullback F₂ n f (D.universal n)) :=
  congrArg (reducedFieldEvaluation X.space n) ((D.represents n X).choose_spec f)

theorem representedStageEvaluation_natural (D : EM.Specs.Family.{u})
    {X Y : BasedCW.{u}} (n : ℕ) (f : BasedMap X.toBasedSpace Y.toBasedSpace)
    (g : BasedMap Y.toBasedSpace (D.K n).toBasedSpace) :
    representedStageEvaluation D X n (Quotient.mk _ (g.comp f)) =
      (representedStageEvaluation D Y n (Quotient.mk _ g)).comp
        ((reducedHomologyFunctor F₂ n).map (TopCat.ofHom f.hom)).hom := by
  rw [representedStageEvaluation_class, representedStageEvaluation_class,
    ← reducedFieldEvaluation_natural]
  change reducedFieldEvaluation X.space n
      ((reducedCohomologyFunctor F₂ n).map (TopCat.ofHom (g.comp f).hom).op (D.universal n)) =
    reducedFieldEvaluation X.space n ((reducedCohomologyFunctor F₂ n).map (TopCat.ofHom f.hom).op
      ((reducedCohomologyFunctor F₂ n).map (TopCat.ofHom g.hom).op (D.universal n)))
  exact congrArg (fun a => reducedFieldEvaluation X.space n (a (D.universal n)))
    ((reducedCohomologyFunctor F₂ n).map_comp (TopCat.ofHom g.hom).op (TopCat.ofHom f.hom).op)

end StageEvaluation

section ChainEvaluation

open Opposite P202Specs.ChainLES P202Specs.UniversalCoefficientsCohomology
open JointGeometry.Homology.Specs
open JointGeometry.EMSpaces.Specs (F₂)

private abbrev Chain := ChainComplex (ModuleCat.{u} F₂) ℤ

private lemma cycleClass_eq {ι : Type} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{u} F₂) c) (n : ι) (z : C.X n)
    (hz : C.d n (c.next n) z = 0) :
    P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ C n ⟨z, hz⟩ =
      P202Specs.ChainLES.cycleClass C (c.next n) rfl z hz := by
  apply (quotientHomologyEquiv F₂ C n).injective
  rw [P202Specs.UniversalCoefficientsCohomology.cycleClass, LinearEquiv.apply_symm_apply]
  let S := C.sc n
  let w := C.cyclesMk z (c.next n) rfl hz
  unfold quotientHomologyEquiv
  simp only [LinearEquiv.trans_apply]
  change _ = (Submodule.quotEquivOfEq _ _ _)
    (S.moduleCatHomologyIso.hom (S.homologyπ w))
  have hp := ConcreteCategory.congr_hom (ShortComplex.π_moduleCatCyclesIso_hom S) w
  change S.moduleCatHomologyIso.hom (S.homologyπ w) =
    S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom w) at hp
  rw [hp]
  have hw : S.moduleCatCyclesIso.hom w = ⟨z, hz⟩ := by
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (ShortComplex.moduleCatCyclesIso_hom_i S) w).trans
      (C.i_cyclesMk z (c.next n) rfl hz)
  rw [hw]
  rfl

private abbrev dualMap {C B : Chain.{u}} (f : C ⟶ B) :=
  (P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map f.op

private def dualSequence (S : ShortComplex Chain.{u}) :
    ShortComplex (CochainComplex (ModuleCat.{u} F₂) ℤ) :=
  ShortComplex.mk (dualMap S.g) (dualMap S.f) (by
    let D := P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
    change D.map S.g.op ≫ D.map S.f.op = 0
    rw [← D.map_comp, ← op_comp, S.zero, Limits.op_zero, D.map_zero])

private lemma evaluation_connecting (S : ShortComplex Chain.{u})
    (hS : DegreewiseShortExact S) (hT : DegreewiseShortExact (dualSequence S))
    (d : ℤ) (a : (dualChain F₂ F₂ S.X₁).homology d) (z : S.X₃.homology (d+1)) :
    evaluation F₂ F₂ S.X₃ (d+1) (connecting hT d (d+1) (by simp) a) z =
      evaluation F₂ F₂ S.X₁ d a (connecting hS (d+1) d (by simp) z) := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := P202.UniversalCoefficientsCohomology.cycleClass_surjective
    F₂ (dualChain F₂ F₂ S.X₁) d a
  obtain ⟨⟨z, hz⟩, rfl⟩ := P202.UniversalCoefficientsCohomology.cycleClass_surjective F₂ S.X₃ (d+1) z
  have hz₀ : S.X₃.d (d+1) ((ComplexShape.down ℤ).next (d+1)) z = 0 := hz
  have hz' : S.X₃.d (d+1) d z = 0 := by
    have hd : (ComplexShape.down ℤ).next (d+1) = d := by simp
    exact Eq.mp (congrArg (fun i => S.X₃.d (d+1) i z = 0) hd) hz₀
  have ha₀ : (dualChain F₂ F₂ S.X₁).d d (d+1) a = 0 := by
    have ha₁ : (dualChain F₂ F₂ S.X₁).d d ((ComplexShape.down ℤ).symm.next d) a = 0 := ha
    have hd : (ComplexShape.down ℤ).symm.next d = d+1 := by
      change (ComplexShape.up ℤ).next d = _
      simp
    exact Eq.mp (congrArg (fun i => (dualChain F₂ F₂ S.X₁).d d i a = 0) hd) ha₁
  obtain ⟨c, hc, x, ⟨hx, hxc⟩, _⟩ := P202.ChainLES.lifts_exist S hS (d+1) d (by simp) z hz'
  obtain ⟨b, hb, y, ⟨hy, hyc⟩, _⟩ := P202.ChainLES.lifts_exist _ hT d (d+1) (by simp) a ha₀
  have hδ : connecting hS (d+1) d (by simp)
      (P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ S.X₃ (d+1) ⟨z,hz⟩) =
        P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ S.X₁ d ⟨x,hxc _⟩ := by
    rw [cycleClass_eq, cycleClass_eq]
    have e : (ComplexShape.down ℤ).next (d+1) = d := by simp
    have hm : P202Specs.ChainLES.cycleClass S.X₃ _ rfl z hz₀ =
        P202Specs.ChainLES.cycleClass S.X₃ d e z hz' := by
      unfold P202Specs.ChainLES.cycleClass
      congr 1
    rw [hm]
    exact P202.ChainLES.lift_formula S hS (d+1) d (by simp) z hz' c hc x hx (hxc _)
  have hδ' : connecting hT d (d+1) (by simp)
      (P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ (dualChain F₂ F₂ S.X₁) d ⟨a,ha⟩) =
        P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ (dualChain F₂ F₂ S.X₃) (d+1)
          ⟨y,hyc _⟩ := by
    rw [cycleClass_eq, cycleClass_eq]
    exact P202.ChainLES.lift_formula _ hT d (d+1) (by simp) a ha₀ b hb y hy (hyc _)
  rw [hδ, hδ', P202.UniversalCoefficientsCohomology.evaluation_formula,
    P202.UniversalCoefficientsCohomology.evaluation_formula]
  change (show S.X₃.X (d+1) →ₗ[F₂] F₂ from y) z = (show S.X₁.X d →ₗ[F₂] F₂ from a) x
  change S.g.f (d+1) c = z at hc
  change S.f.f d x = S.X₂.d (d+1) d c at hx
  change (show S.X₂.X d →ₗ[F₂] F₂ from b).comp (S.f.f d).hom = a at hb
  change (show S.X₃.X (d+1) →ₗ[F₂] F₂ from y).comp (S.g.f (d+1)).hom =
    (show S.X₂.X d →ₗ[F₂] F₂ from b).comp (S.X₂.d (d+1) d).hom at hy
  have hb' := LinearMap.congr_fun hb x
  have hy' := LinearMap.congr_fun hy c
  change (show S.X₂.X d →ₗ[F₂] F₂ from b) (S.f.f d x) = (show S.X₁.X d →ₗ[F₂] F₂ from a) x at hb'
  change (show S.X₃.X (d+1) →ₗ[F₂] F₂ from y) (S.g.f (d+1) c) =
    (show S.X₂.X d →ₗ[F₂] F₂ from b) (S.X₂.d (d+1) d c) at hy'
  rw [← hc, hy', ← hx, hb']

end ChainEvaluation

section Pinch

open JointGeometry.Homology.Specs
open JointGeometry.EMSpaces.Specs (F₂ loopAdjoint)
open JointGeometry.SpaceCofibers.Specs (pullback)
open StagePairing.Specs (PinchConcatenates)
open scoped unitInterval

open private Pinch Pinch.W Pinch.c Pinch.p₁ Pinch.p₂ Pinch.j₁ Pinch.j₂
  Pinch.p₁j₁ Pinch.p₁j₂ Pinch.p₂j₁ Pinch.p₂j₂ Pinch.p₁c Pinch.p₂c
  Pinch.restrictions_injective suspensionPinch wedgeFold wedgeLeft wedgeRight pinchMap leftTime rightTime
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_SuspensionPinch
open private pullback_const from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_SuspensionPinch
open private pullback_comp_apply pullback_id_apply pullback_homotopic
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

/-- The two half-intervals in the pinch are exactly path concatenation. -/
theorem pinchConcatenates_iff {X T : BasedSpace.{u}} (f g h : BasedMap (suspension X) T) :
    PinchConcatenates f g h ↔ ∀ x, loopAdjoint h x = (loopAdjoint f x).trans (loopAdjoint g x) := by
  constructor
  · intro H x
    apply Path.ext
    funext t
    change h (suspMk X t x) = ((loopAdjoint f x).trans (loopAdjoint g x)) t
    rw [Path.trans_apply]
    exact H t x
  · intro H t x
    have Ht := congrArg (fun p : Path T.point T.point => p t) (H x)
    rwa [Path.trans_apply] at Ht

private theorem pinchFold_concatenates {X T : BasedSpace.{u}} (f g : BasedMap (suspension X) T) :
    PinchConcatenates f g ((wedgeFold f g).comp (pinchMap X)) := by
  intro t x
  change wedgeFold f g (if (t : ℝ) ≤ 1 / 2 then
    wedgeLeft _ (suspMk X (leftTime t) x) else
    wedgeRight _ (suspMk X (rightTime t) x)) = _
  split_ifs with ht
  · have he : (leftTime t : ℝ) = 2 * (t : ℝ) := min_eq_left (by linarith)
    exact congrArg (fun r : I => f (suspMk X r x)) (Subtype.ext he)
  · have he : (rightTime t : ℝ) = 2 * (t : ℝ) - 1 := max_eq_left (by linarith [lt_of_not_ge ht])
    exact congrArg (fun r : I => g (suspMk X r x)) (Subtype.ext he)

/-- The pinch realizes the pointwise concatenation as a continuous based suspension map. -/
theorem existsPinchConcatenation {X T : BasedSpace.{u}} (f g : BasedMap (suspension X) T) :
    ∃ h, PinchConcatenates f g h :=
  ⟨_, pinchFold_concatenates f g⟩

private theorem pinchFold_eq {X Z T : BasedSpace.{u}} (e : suspension X = Z)
    (f g h : BasedMap Z T) (H : PinchConcatenates (e.symm ▸ f) (e.symm ▸ g) (e.symm ▸ h)) :
    h = (wedgeFold f g).comp (cast (congrArg (fun A => BasedMap A _) e) (pinchMap X)) := by
  subst Z
  apply BasedMap.ext
  refine fun p => Quot.inductionOn p ?_
  rintro ⟨t,x⟩
  exact (H t x).trans ((pinchFold_concatenates f g) t x).symm

theorem pinchPairing : StagePairing.Specs.Expected.pinchPairing.{u} := by
  intro D X Y e n f g h H
  let G := suspensionPinch X Y e.symm
  let w : BasedMap (Pinch.W G).toBasedSpace (D.K n).toBasedSpace := wedgeFold f g
  have hh : h = w.comp (Pinch.c G) := pinchFold_eq e f g h H
  let a := pullback F₂ n f (D.universal n)
  let b := pullback F₂ n g (D.universal n)
  have hw : pullback F₂ n w (D.universal n) = pullback F₂ n (Pinch.p₁ G) a + pullback F₂ n (Pinch.p₂ G) b := by
    apply (Pinch.restrictions_injective G) D n
    apply Prod.ext
    · change pullback F₂ n (Pinch.j₁ G) (pullback F₂ n w (D.universal n)) =
        pullback F₂ n (Pinch.j₁ G)
          (pullback F₂ n (Pinch.p₁ G) a + pullback F₂ n (Pinch.p₂ G) b)
      rw [← pullback_comp_apply (Pinch.j₁ G) w, map_add,
        ← pullback_comp_apply (Pinch.j₁ G) (Pinch.p₁ G),
        ← pullback_comp_apply (Pinch.j₁ G) (Pinch.p₂ G),
        Pinch.p₁j₁, Pinch.p₂j₁, pullback_id_apply, pullback_const D, add_zero]
      rfl
    · change pullback F₂ n (Pinch.j₂ G) (pullback F₂ n w (D.universal n)) =
        pullback F₂ n (Pinch.j₂ G)
          (pullback F₂ n (Pinch.p₁ G) a + pullback F₂ n (Pinch.p₂ G) b)
      rw [← pullback_comp_apply (Pinch.j₂ G) w, map_add,
        ← pullback_comp_apply (Pinch.j₂ G) (Pinch.p₁ G),
        ← pullback_comp_apply (Pinch.j₂ G) (Pinch.p₂ G),
        Pinch.p₁j₂, Pinch.p₂j₂, pullback_id_apply, pullback_const D, zero_add]
      rfl
  change representedStageEvaluation D Y n (Quotient.mk _ h) = _
  rw [hh, representedStageEvaluation_class, pullback_comp_apply, hw, map_add,
    ← pullback_comp_apply (Pinch.c G) (Pinch.p₁ G), ← pullback_comp_apply (Pinch.c G) (Pinch.p₂ G),
    pullback_homotopic (Pinch.p₁c G).homotopic, pullback_homotopic (Pinch.p₂c G).homotopic,
    pullback_id_apply, pullback_id_apply, map_add]
  change _ = representedStageEvaluation D Y n (Quotient.mk _ f) +
    representedStageEvaluation D Y n (Quotient.mk _ g)
  rw [representedStageEvaluation_class, representedStageEvaluation_class]

end Pinch

section SuspensionEvaluation

open Opposite JointGeometry.Homology.Specs
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.CellularSpectrum.Suspension.Specs
open JointGeometry.SpaceCofibers.Specs (reducedPairSequence pullback)
open JointGeometry.SpaceCofibers.Specs.ConeGeometry
open JointGeometry.SpaceCofibers.Specs.Foundations
open P202Specs.ChainLES P202Specs.RelativeSingularChains
open P202Specs.UniversalCoefficientsCohomology
open P202.PrismHomotopy
open JointGeometry.SpaceCofibers.ConeGeometry (coneBaseHomeomorph)

open private coneCylinder conePairSequence conePairExact cone_prism_lift coneBaseConstant
  coneBaseConstant_homology cycle cycle_inclusion class_map d_map
  reducedPrism_natural
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_Suspension

private lemma evaluation_dualMap {C B : Chain.{u}} (f : C ⟶ B) (d : ℤ)
    (a : (dualChain F₂ F₂ B).homology d) (z : C.homology d) :
    evaluation F₂ F₂ C d (homologyMap (dualMap f) d a) z =
      evaluation F₂ F₂ B d a (homologyMap f d z) := by
  change evaluation F₂ F₂ C d (homologyMap
    ((P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ _).map f.op) d a) z = _
  rw [← P202.UniversalCoefficientsCohomology.dualMap_id F₂ F₂ f]
  exact P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂ f LinearMap.id d a z

theorem suspensionPairing : StagePairing.Specs.suspensionPairing.{u} := by
  intro D X d s hs a
  let A := X.toBasedSpace
  let P := conePair A
  let Q : JointGeometry.Homology.Specs.Pair.{u} := ⟨(suspension A).space, {(suspension A).point}⟩
  let F := reducedChains F₂
  let S := conePairSequence F₂ A
  let T := reducedPairSequence F₂ P
  let : T2Space A := X.hausdorff
  have hT : DegreewiseShortExact T :=
    (shortExact_iff_degreewise_shortExact T).mp
      (JointGeometry.SpaceCofibers.reducedCochainSequence_shortExact F₂ P)
  have hn := D.normalized X d
  unfold JointGeometry.EMSpaces.Specs.IsSuspensionComparison at hn
  obtain ⟨f,b,hf,hb,hq⟩ := hn
  obtain ⟨q,hq,hδq⟩ := hq hT
  let BI : A.space ≅ P.sub := TopCat.isoOfHomeo (coneBaseHomeomorph A)
  let B := BI.hom
  have hb' : b = B := TopCat.ext (fun v => Subtype.ext (hb v))
  have hf' : f.map = basedArrow (toSuspension A) := by
    ext v
    exact hf v
  ext v
  obtain ⟨⟨z,hz⟩, rfl⟩ := P202.UniversalCoefficientsCohomology.cycleClass_surjective
    F₂ (F.obj A.space) d v
  have hz' : (F.obj A.space).d d (d-1) z = 0 := by
    have h₀ : (F.obj A.space).d d ((ComplexShape.down ℤ).next d) z = 0 := hz
    exact Eq.mp (congrArg (fun i => (F.obj A.space).d d i z = 0)
      (show (ComplexShape.down ℤ).next d = d-1 by simp)) h₀
  let V := classOf F₂ d z hz'
  have hv : V = P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ (F.obj A.space) d ⟨z,hz⟩ :=
    (cycleClass_eq (F.obj A.space) d z hz).symm
  rw [← hv]
  obtain ⟨hw,hsz⟩ := hs z hz'
  let pz := prism F₂ (BasedMap.id (suspension A)) d z
  let c := (reducedPrism F₂ F₂ (coneCylinder A)).hom d (d+1) z
  let x := (F.map B).f d z - (F.map (coneBaseConstant A)).f d z
  let y := S.g.f (d+1) c
  have hx : S.f.f d x = S.X₂.d (d+1) d c := cone_prism_lift F₂ A d z hz'
  have hxc : S.X₁.d d (d-1) x = 0 := by
    change (F.obj P.sub).d d (d-1) x = 0
    have h₀ : (F.obj P.sub).d d (d-1) ((F.map (coneBaseConstant A)).f d z) = 0 :=
      d_map F₂ (F.map (coneBaseConstant A)) z hz'
    dsimp only [x]
    rw [map_sub, d_map F₂ (F.map B) z hz', h₀, sub_zero]
  have hy : S.X₃.d (d+1) d y = 0 := by
    change S.X₃.d (d+1) d (S.g.f (d+1) c) = 0
    rw [← ModuleCat.comp_apply, S.g.comm, ModuleCat.comp_apply, ← hx, ← ModuleCat.comp_apply]
    rw [show S.f.f d ≫ S.g.f d = 0 by exact congrArg (fun f => f.f d) S.zero]
    rfl
  let Y := S.X₃.homologyπ (d+1) (cycle F₂ (by omega) y hy)
  have hδ : connecting (conePairExact F₂ A) (d+1) d (by simp) Y =
      S.X₁.homologyπ d (cycle F₂ rfl x hxc) :=
    P202.ChainLES.lift_formula S (conePairExact F₂ A) (d+1) d (by simp)
      y hy c rfl x hx (by
        change S.X₁.d d ((ComplexShape.down ℤ).next d) x = 0
        rw [show (ComplexShape.down ℤ).next d = d-1 by simp]
        exact hxc)
  have hc : S.X₁.homologyπ d (cycle F₂ rfl x hxc) = homologyMap (F.map b) d V := by
    rw [hb']
    let z₁ := cycle F₂ rfl ((F.map B).f d z) (d_map F₂ (F.map B) z hz')
    let z₀ := cycle F₂ rfl ((F.map (coneBaseConstant A)).f d z)
      (d_map F₂ (F.map (coneBaseConstant A)) z hz')
    have he : cycle F₂ rfl x hxc = z₁ - z₀ := by
      apply (ModuleCat.mono_iff_injective (S.X₁.iCycles d)).mp inferInstance
      rw [map_sub, cycle_inclusion]
      change x = _ - _
      rw [show S.X₁.iCycles d z₁ = _ from cycle_inclusion F₂ rfl _ _,
        show S.X₁.iCycles d z₀ = _ from cycle_inclusion F₂ rfl _ _]
    have hz₁ := class_map F₂ (F.map B) rfl z hz' (d_map F₂ (F.map B) z hz')
    have hz₀ := class_map F₂ (F.map (coneBaseConstant A)) rfl z hz'
      (d_map F₂ (F.map (coneBaseConstant A)) z hz')
    rw [coneBaseConstant_homology F₂ A d] at hz₀
    rw [he, map_sub]
    change (F.obj P.sub).homologyπ d z₁ - (F.obj P.sub).homologyπ d z₀ = _
    rw [← hz₀]
    exact (sub_zero _).trans hz₁.symm
  have hprism : (F.map f.map).f (d+1) c = pz := by
    have h := reducedPrism_natural F₂ (coneCylinder A) (cylinder (BasedMap.id (suspension A)))
      (𝟙 A.space) f.map (by
        ext p
        change suspMk A (TopCat.I.homeomorph p.2) p.1 =
          f.map (coneMk A (TopCat.I.homeomorph p.2, p.1))
        rw [hf']
        rfl) d (d+1)
    rw [show F.map (𝟙 A.space) = 𝟙 _ from F.map_id _, id_f, Category.id_comp] at h
    exact (ConcreteCategory.congr_hom h z).symm
  let p := projection F Q
  let j := relativeMap F f
  have hmap : homologyMap j (d+1) Y = homologyMap p (d+1) (s V) := by
    have e₁ := class_map F₂ j (show d+1-1 = d by omega) y hy (d_map F₂ j y hy)
    have e₂ := class_map F₂ p (show d+1-1 = d by omega) pz hw (d_map F₂ p pz hw)
    refine e₁.trans ?_
    refine Eq.trans ?_ ((congrArg (homologyMap p (d+1)) hsz).trans e₂).symm
    congr 1
    apply (ModuleCat.mono_iff_injective ((reducedRelativeChains F₂ Q).iCycles (d+1))).mp inferInstance
    rw [cycle_inclusion, cycle_inclusion]
    have h := congrArg (fun f => f.f (d+1)) (projection_map F f)
    rw [comp_f, comp_f] at h
    exact (ConcreteCategory.congr_hom h c).trans (congrArg (p.f (d+1)) hprism)
  let β := (D.suspensionIso X d).hom a
  let G := reducedCohomologyFunctor F₂ d
  let α : (G.obj (op P.sub)) := G.map BI.inv.op a
  have ha : G.map b.op α = a := by
    rw [hb']
    change G.map BI.hom.op (G.map BI.inv.op a) = a
    rw [← ModuleCat.comp_apply, ← G.map_comp, ← op_comp, BI.hom_inv_id, op_id, G.map_id]
    rfl
  have hco : connecting hT d (d+1) (by simp) α = homologyMap (dualMap j) (d+1) (q.hom β) := by
    have h := ConcreteCategory.congr_hom hδq α
    change reducedPairCohomologyMap F₂ f (d+1)
      (q.hom ((D.suspensionIso X d).hom (G.map b.op α))) = _ at h
    rw [ha] at h
    exact h.symm
  have hp : homologyMap (dualMap p) (d+1) (q.hom β) = β := by
    change reducedPairProjection F₂ Q (d+1) (q.hom β) = β
    rw [hq, ← ModuleCat.comp_apply, q.hom_inv_id]
    rfl
  have hpaired := evaluation_connecting S (conePairExact F₂ A) hT d α Y
  calc
    _ = P202Specs.UniversalCoefficientsCohomology.evaluation F₂ F₂
        (F.obj (suspension A).space) (d+1) β (s V) := rfl
    _ = P202Specs.UniversalCoefficientsCohomology.evaluation F₂ F₂
        S.X₃ (d+1) (connecting hT d (d+1) (by simp) α) Y := by
      symm
      refine (congrArg (fun a => P202Specs.UniversalCoefficientsCohomology.evaluation F₂ F₂
        S.X₃ (d+1) a Y) hco).trans ?_
      refine (evaluation_dualMap j (d+1) (q.hom β) Y).trans ?_
      refine (congrArg (P202Specs.UniversalCoefficientsCohomology.evaluation F₂ F₂
        (reducedRelativeChains F₂ Q) (d+1) (q.hom β)) hmap).trans ?_
      exact (evaluation_dualMap p (d+1) (q.hom β) (s V)).symm.trans
        (congrArg (fun a => P202Specs.UniversalCoefficientsCohomology.evaluation F₂ F₂
          (F.obj (suspension A).space) (d+1) a (s V)) hp)
    _ = P202Specs.UniversalCoefficientsCohomology.evaluation F₂ F₂
        S.X₁ d α (connecting (conePairExact F₂ A) (d+1) d (by simp) Y) := hpaired
    _ = _ := by
      rw [hδ, hc]
      have h := evaluation_dualMap (F.map b) d α V
      change P202Specs.UniversalCoefficientsCohomology.evaluation F₂ F₂ (F.obj A.space) d
        (G.map b.op α) V = _ at h
      rw [ha] at h
      exact h.symm

end SuspensionEvaluation

section StageTransition

open JointGeometry.Homology.Specs
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.CellularSpectrum.Suspension.Specs
open StagePairing.Specs (IsStageRegrading)
open private cycle cycle_inclusion class_map d_map homology_hom_ext
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_Suspension

private lemma shortComplex_class_map {S T : ShortComplex (ModuleCat.{u} F₂)} (f : S ⟶ T)
    (x : S.cycles) (y : T.cycles) (h : f.τ₂ (S.iCycles x) = T.iCycles y) :
    ShortComplex.homologyMap f (S.homologyπ x) = T.homologyπ y := by
  have e : ShortComplex.cyclesMap f x = y := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    exact (ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i f) x).trans h
  exact (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality f) x).trans
    (congrArg T.homologyπ e)

/-- The actual regrading isomorphism keeps the same cycle in the middle term. -/
theorem stageHomologyIso_on_class (E : Spectrum.{u}) (n : ℕ) (k : ℤ) :
    IsStageRegrading E n k (StableChains.stageHomologyIso F₂ E n k) := by
  intro z hz hz'
  unfold StableChains.stageHomologyIso
  simp only [Iso.trans_hom, Iso.symm_hom, homologyIsoSc', ShortComplex.homologyMapIso,
    ← ShortComplex.homologyMap_comp]
  apply shortComplex_class_map
  change ((StableChains.Specs.chainsDiagram F₂ E).obj n).iCycles k
      (((StableChains.Specs.chainsDiagram F₂ E).obj n).cyclesMk z _ _ hz') =
    (chain F₂ (E.stage n)).iCycles (k+n) ((chain F₂ (E.stage n)).cyclesMk z _ _ hz)
  exact (cycle_inclusion F₂ (K := (StableChains.Specs.chainsDiagram F₂ E).obj n)
    rfl z hz').trans (cycle_inclusion F₂ rfl z hz).symm

theorem stageRegradingExists : StagePairing.Specs.stageRegradingExists.{u} :=
  fun E n k => ⟨StableChains.stageHomologyIso F₂ E n k, stageHomologyIso_on_class E n k⟩

private lemma cycle_of_regraded (E : Spectrum.{u}) (n : ℕ) (k : ℤ)
    (z : (chain F₂ (E.stage n)).X (k+n))
    (hz : ((StableChains.Specs.chainsDiagram F₂ E).obj n).d k (k-1) z = 0) :
    (chain F₂ (E.stage n)).d (k+n) (k+n-1) z = 0 := by
  let a := Int.negOnePow (n : ℤ)
  change ((a : ℤ) • (chain F₂ (E.stage n)).d (k+n) (k-1+n)) z = 0 at hz
  rw [show k-1+(n : ℤ) = k+n-1 by omega] at hz
  change (a : ℤ) • ((chain F₂ (E.stage n)).d (k+n) (k+n-1) z) = 0 at hz
  exact a.isUnit.smul_eq_zero.mp hz

private lemma class_transport (C : Chain.{u}) {i j j' : ℤ} (e : i = j) (hj : j-1 = j')
    (z : C.X i) (hz : C.d i (i-1) z = 0)
    (hz' : C.d j j' (eqToHom (congrArg C.X e) z) = 0) :
    (eqToHom (congrArg (fun j => C.homology j) e))
      (C.homologyπ i (cycle F₂ rfl z hz)) =
      C.homologyπ j (cycle F₂ hj (eqToHom (congrArg C.X e) z) hz') := by
  subst j
  subst j'
  rfl

theorem stageTransitionPairing : StagePairing.Specs.stageTransitionPairing.{u} := by
  intro E n k e e' he he' s hs
  have hm : (StableChains.Specs.chainsDiagram F₂ E).map (homOfLE (Nat.le_succ n)) =
      StableChains.Specs.stageTransition F₂ E n :=
    Functor.ofSequence_map_homOfLE_succ _ n
  rw [hm]
  apply (cancel_epi e.hom).mp
  simp only [Iso.hom_inv_id_assoc]
  apply homology_hom_ext F₂
  intro z hz
  let C := (StableChains.Specs.chainsDiagram F₂ E).obj n
  let K := chain F₂ (E.stage (n+1))
  let C' := (StableChains.Specs.chainsDiagram F₂ E).obj (n+1)
  let F : C ⟶ C' := StableChains.Specs.stageTransition F₂ E n
  let w := F.f k z
  have hz₀ := cycle_of_regraded E n k z hz
  have hw := d_map F₂ F z hz
  have hw₀ := cycle_of_regraded E (n+1) k w hw
  obtain ⟨hw₁, hprism⟩ := CellularSpectrum.Suspension.stageTransition_on_class F₂ E n k s hs z hz₀
  let i : ℤ := k + ((n+1 : ℕ) : ℤ)
  let j : ℤ := k+n+1
  let hd : i = j := by dsimp [i, j]; omega
  let τ : K.homology i ⟶ K.homology j := eqToHom (congrArg (fun m => K.homology m) hd)
  let p := homologyMapOf F₂ (E.structureMap n) j
  let x := C.homologyπ k (cycle F₂ rfl z hz)
  let x' := C'.homologyπ k (cycle F₂ rfl w hw)
  change τ (e'.hom (homologyMap F k x)) = p (s (e.hom x))
  calc
    _ = τ (e'.hom x') :=
      congrArg (fun v => τ (e'.hom v)) (class_map F₂ F rfl z hz hw)
    _ = τ (classOf F₂ i w hw₀) := congrArg τ (he' w hw₀ hw)
    _ = K.homologyπ j (cycle F₂ (show j-1 = k+n by dsimp [j]; omega)
        (eqToHom (congrArg K.X hd) w) hw₁) :=
      class_transport K hd (by dsimp [j]; omega) w hw₀ hw₁
    _ = p (s (classOf F₂ (k+n) z hz₀)) := hprism.symm
    _ = _ := congrArg (fun v => p (s v)) (he z hz₀ hz).symm

/-- The successor in the actual chain diagram is ordinary suspension followed by the structure map. -/
theorem stageHomologyTransition (E : Spectrum.{u}) (n : ℕ) (k : ℤ)
    (s : reducedH F₂ (E.stage n).space (k+n) ⟶
      reducedH F₂ (suspension (E.stage n)).space (k+n+1))
    (hs : Realizes F₂ s) :
    (StableChains.stageHomologyIso F₂ E n k).inv ≫
      homologyMap ((StableChains.Specs.chainsDiagram F₂ E).map (homOfLE (Nat.le_succ n))) k ≫
      (StableChains.stageHomologyIso F₂ E (n+1) k).hom ≫
      eqToHom (congrArg (reducedH F₂ (E.stage (n+1)).space)
        (show k + ((n+1 : ℕ) : ℤ) = k+n+1 by omega)) =
      s ≫ homologyMapOf F₂ (E.structureMap n) (k+n+1) :=
  stageTransitionPairing E n k _ _ (stageHomologyIso_on_class E n k)
    (stageHomologyIso_on_class E (n+1) k) s hs

end StageTransition

section RepresentedSuspension

open JointGeometry.Homology.Specs
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.SpaceCofibers.Specs (pullback)
open private pullback_comp_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

private lemma evaluation_transport {A B T : BasedSpace.{u}} (e : A = B)
    (f : BasedMap A T) (d : ℤ) (a : reducedHC F₂ T.space d) (z : reducedH F₂ A.space d) :
    reducedFieldEvaluation B.space d (pullback F₂ d (e ▸ f) a)
        (eqToHom (congrArg (fun V : BasedSpace.{u} => reducedH F₂ V.space d) e) z) =
      reducedFieldEvaluation A.space d (pullback F₂ d f a) z := by
  subst B
  rfl

theorem representedSuspensionPairing : StagePairing.Specs.Expected.representedSuspensionPairing.{u} := by
  intro D X Y e n f s hs
  change (representedStageEvaluation D Y (n+1) (Quotient.mk _ _)).comp _ =
    representedStageEvaluation D X n (Quotient.mk _ f)
  rw [representedStageEvaluation_class, representedStageEvaluation_class]
  ext z
  let g := (D.sigma n).comp (suspMap f)
  change reducedFieldEvaluation Y.space ((n : ℤ)+1)
      (pullback F₂ ((n : ℤ)+1) (e ▸ g) (D.universal (n+1)))
      (eqToHom (congrArg (fun V : BasedSpace.{u} => reducedH F₂ V.space ((n : ℤ)+1)) e) (s z)) =
    _
  rw [evaluation_transport e g]
  have h : pullback F₂ ((n : ℤ)+1) g (D.universal (n+1)) =
      (D.suspensionIso X n).hom (pullback F₂ n f (D.universal n)) := by
    rw [show g = (D.sigma n).comp (suspMap f) from rfl, pullback_comp_apply, D.universalSuspension]
    exact (ConcreteCategory.congr_hom (D.natural f n) (D.universal n)).symm
  rw [h]
  exact LinearMap.congr_fun (suspensionPairing D X n s hs (pullback F₂ n f (D.universal n))) z

end RepresentedSuspension

end JointGeometry.StableCoefficients
