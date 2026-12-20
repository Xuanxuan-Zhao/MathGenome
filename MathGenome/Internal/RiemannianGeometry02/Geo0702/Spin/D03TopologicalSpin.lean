import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.D03TopologicalSpin
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SignBundles
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinStructure
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Twisting
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Group.Action.Hom

set_option autoImplicit false

noncomputable section

namespace Geo0702.Spin.TopologicalSpin

open Specs.Geo0702.Spin.TopologicalSpin
open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.Twisting Specs.Geo0702.Spin.SignBundles
open Specs.Geo0702.Spin.OrientationClass (SignBundle w1)
open Specs.Geo0702.Spin.Lines (signBit chooseUnitVectors edgePath UnitVectorChoice)
open Geo0702.DoubleObstruction.Spec
open Geo0702.CliffordSpec (SpinGroup spinVal)
open Geo0702.SpinCoverSpec (frameCover)
open P202Specs.SmallChainHomology (OpenCover)
open TopologicalSpace Topology

universe u

private abbrev LiftedSO := Specs.Geo0702.Spin.TopologicalSpin.SO.{u}

open private spinTopologicalGroup frameCover_continuous frameCover_ker spinVal_injective
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover
open private liftedSignDiscrete from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines

private theorem spinCentralKernel {n : ℕ} (C : SpinCover n)
    (D : CentralDoubleCover (SpinStructureData.SpinCover.hom C : Spin.{u} n →* LiftedSO.{u} n))
    (ι : Signs.{u} →* Spin.{u} n) (hι : IsSignInclusion D ι) :
    CentralKernel ι (SpinStructureData.SpinCover.hom C) := by
  let : IsTopologicalGroup (SpinGroup n) := spinTopologicalGroup C.rank
  let : DiscreteTopology (Signs.{u}) := liftedSignDiscrete
  let : DiscreteTopology ((SpinStructureData.SpinCover.hom C : Spin.{u} n →* LiftedSO.{u} n).ker) :=
    (D.evenlyCovered 1).discreteTopology_fiber
  have hsurj : Function.Surjective (fun a : Signs.{u} =>
      Multiplicative.ofAdd (signBit a.down)) :=
    Lines.signEquiv.val.surjective.comp MulEquiv.ulift.surjective
  have hker (a : Signs.{u}) : ι a ∈ (SpinStructureData.SpinCover.hom C : Spin.{u} n →* LiftedSO.{u} n).ker := by
    rw [← D.range_sign, hι a]
    exact ⟨_, rfl⟩
  let e : Signs.{u} ≃ (SpinStructureData.SpinCover.hom C : Spin.{u} n →* LiftedSO.{u} n).ker :=
    Equiv.ofBijective (fun a => ⟨ι a, hker a⟩) ⟨by
      intro a b hab
      apply MulEquiv.ulift.injective
      apply Lines.signEquiv.val.injective
      apply D.injective_sign
      exact (hι a).symm.trans ((congrArg Subtype.val hab).trans (hι b)), by
      intro g
      have hg : g.val ∈ D.sign.range := by rw [D.range_sign]; exact g.property
      obtain ⟨k, hk⟩ := hg
      obtain ⟨a, ha⟩ := hsurj k
      exact ⟨a, Subtype.ext ((hι a).trans ((congrArg D.sign ha).trans hk))⟩⟩
  refine ⟨inferInstance, fun a g => ?_, ?_, fun g => ?_⟩
  · rw [hι a]
    exact D.central_sign _ g
  · exact IsEmbedding.subtypeVal.comp e.toHomeomorphOfDiscrete.isEmbedding
  · constructor
    · intro hg
      obtain ⟨a, ha⟩ := e.surjective ⟨g, hg⟩
      exact ⟨a, congrArg Subtype.val ha⟩
    · rintro ⟨a, rfl⟩
      exact hker a

private theorem locallySplitOfDoubleCover {n : ℕ} {C : SpinCover n}
    (D : CentralDoubleCover (SpinStructureData.SpinCover.hom C : Spin.{u} n →* LiftedSO.{u} n)) :
    LocallySplit (SpinStructureData.SpinCover.hom C : Spin.{u} n →* LiftedSO.{u} n) := by
  intro h
  obtain ⟨_, U, hh, hU, _, e, he⟩ := D.evenlyCovered h
  refine ⟨U, hU, hh, fun x => (e.symm (x, 0)).val,
    continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_id.prodMk continuous_const)), fun x => ?_⟩
  simpa only [e.apply_symm_apply] using (he (e.symm (x, 0))).symm

theorem spinDoubleCover : spinDoubleCoverType.{u} := by
  intro n C
  let f := frameCover C.rank C.identification
  obtain ⟨_, _, hf, _⟩ := smoothDoubleCover n C.rank C.identification C.standardFrame
  let upG : SpinGroup n ≃ₜ Spin.{u} n := Homeomorph.ulift.symm
  let upH : Geo0702.SpinCoverSpec.MatrixGroup.SO n ≃ₜ LiftedSO.{u} n := Homeomorph.ulift.symm
  have hcover (h : LiftedSO.{u} n) :
      IsEvenlyCovered (SpinStructureData.SpinCover.hom C : Spin.{u} n →* LiftedSO.{u} n)
        h (Fin 2) :=
    ((hf h.down).homeomorph_comp upH).comp_homeomorph upG.symm
  have hc : Continuous (SpinStructureData.SpinCover.hom C : Spin.{u} n →* LiftedSO.{u} n) :=
    upH.continuous.comp ((frameCover_continuous C.rank C.standardFrame).comp upG.symm.continuous)
  have hcentral (g : Spin.{u} n) (hg : g ∈ (SpinStructureData.SpinCover.hom C).ker)
      (x : Spin.{u} n) : Commute g x := by
    apply ULift.ext
    apply spinVal_injective n
    change spinVal g.down * spinVal x.down = spinVal x.down * spinVal g.down
    have hg' : f g.down = 1 := congrArg ULift.down hg
    rcases (frameCover_ker C.rank C.identification g.down).mp hg' with hg' | hg'
    · rw [hg', one_mul, mul_one]
    · rw [hg', neg_mul, mul_neg, one_mul, mul_one]
  let D := DoubleObstruction.centralDoubleCoverOfEvenlyCovered
    (SpinStructureData.SpinCover.hom C) hc hcover hcentral
  let ι : Signs.{u} →* Spin.{u} n :=
    D.sign.comp (Lines.signEquiv.val.toMonoidHom.comp MulEquiv.ulift.toMonoidHom)
  exact ⟨D, ι, fun _ => rfl, spinCentralKernel C D ι (fun _ => rfl),
    locallySplitOfDoubleCover D⟩

theorem existence : existenceType.{u} := by
  intro n Y P I _ _ _ _ _ C D B U hU
  let : IsTopologicalGroup (SpinGroup n) := spinTopologicalGroup C.rank
  let : IsTopologicalGroup (Spin.{u} n) := inferInstanceAs (IsTopologicalGroup (ULift (SpinGroup n)))
  obtain ⟨o, ho, hu⟩ := DoubleObstruction.obstruction D B U hU
  refine ⟨o, ⟨ho, (DoubleObstruction.vanishes D B U hU o ho).trans ?_⟩,
    fun o' ho' => hu o' ho'.1⟩
  constructor
  · rintro ⟨L⟩
    let := L.topology
    exact ⟨L.Total, L.topology, ⟨⟨L.lift,
      (CoverLift.doubleCover L.lift D.evenlyCovered).2⟩⟩⟩
  · rintro ⟨Q, t, ⟨L⟩⟩
    exact ⟨⟨Q, t, L.val⟩⟩


section Contract

variable {G K Y Q E : Type u} [Group G] [CommGroup K] [TopologicalSpace G]
    [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace E]

private theorem contract_act_pair (ι : K →* G)
    (B : PrincipalBundle G Y Q) (S : PrincipalBundle K Y E)
    (A : PrincipalBundle G Y (ContractTotal ι B S)) (hA : IsContract ι B S A)
    (z : FibrePairs B.proj S.proj) (g : G) (k : K) :
    A.action.act (contractMk ι B S z) (g * ι k) =
      contractMk ι B S ⟨(B.action.act z.val.1 g, S.action.act z.val.2 k),
        (B.proj_act _ _).trans (z.property.trans (S.proj_act _ _).symm)⟩ := by
  rw [hA.2]
  apply Quotient.sound
  refine ⟨k⁻¹, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change B.action.act (B.action.act z.val.1 (g * ι k)) (ι k⁻¹) = B.action.act z.val.1 g
    rw [B.action.act_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · change S.action.act z.val.2 k⁻¹⁻¹ = S.action.act z.val.2 k
    rw [inv_inv]

end Contract

open private presentation_of_sections action_cancel from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction

theorem transitions : transitionsType.{u} := by
  intro n Y P Q E I _ _ _ _ _ C D ι hι B L S A hA U F T
  let z (i : I) (x : U.sets i) : FibrePairs L.bundle.proj S.proj :=
    ⟨(F.sectionMap i x, T.sectionMap i x), (F.over_base i x).trans (T.over_base i x).symm⟩
  let s (i : I) : C(U.sets i, ContractTotal ι L.bundle S) :=
    ⟨fun x => contractMk ι L.bundle S (z i x),
      continuous_quotient_mk'.comp
        (((F.sectionMap i).continuous.prodMk (T.sectionMap i).continuous).subtype_mk _)⟩
  obtain ⟨F', hF'⟩ := presentation_of_sections (B := A.bundle) s
    (fun i x => (hA.1.1 _).trans (F.over_base i x))
  refine ⟨F', fun i x => DFunLike.congr_fun (congrFun hF' i) x, ?_⟩
  intro i j x
  have ht := F'.section_transition i j x.val x.property.1 x.property.2
  rw [hF'] at ht
  apply action_cancel A.bundle (s i ⟨x.val, x.property.1⟩)
  refine ht.symm.trans ?_
  rw [(D.central_sign (Multiplicative.ofAdd (signBit (T.transitions.g i j x).down))
    (F.transitions.g i j x)).eq, ← hι]
  change s j ⟨x.val, x.property.2⟩ =
    A.bundle.action.act (contractMk ι L.bundle S (z i ⟨x.val, x.property.1⟩)) _
  rw [contract_act_pair ι L.bundle S A.bundle hA.1]
  apply congrArg (contractMk ι L.bundle S)
  exact Subtype.ext (Prod.ext (F.section_transition i j x.val x.property.1 x.property.2)
    (T.section_transition i j x.val x.property.1 x.property.2))

section SignProduct

open P202Specs.SingularChains
open P202Specs.UniversalCoefficientsCohomology (cycleClass)
open Specs.Geo0702.Spin.OrientationClass (F₂ discrepancy cochain classFromChoice)
open private edgeLift edgeLift_over edgeLift_zero discrepancy_eq_bit bit_mul
  cochain_value cocycleOf class_eq SingularCochains from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass
open private absolute_ext from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology

variable {Y Q E : Type u} [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace E]

/-- Pairing path lifts multiplies their endpoint signs in the contracted product. -/
private theorem signProductClass (B : SignBundle Y Q) (S : SignBundle Y E)
    (A : SignBundle Y (ContractTotal (MonoidHom.id Signs.{u}) B S))
    (hA : IsContract (MonoidHom.id Signs.{u}) B S A) :
    w1 A = w1 B + w1 S := by
  let ι := MonoidHom.id Signs.{u}
  let s := chooseUnitVectors B
  let t := chooseUnitVectors S
  let z (y : Y) : FibrePairs B.proj S.proj :=
    ⟨(s.vector y, t.vector y), (s.over y).trans (t.over y).symm⟩
  let k : UnitVectorChoice A :=
    ⟨fun y => contractMk ι B S (z y), fun y => (hA.1 _).trans (s.over y)⟩
  have hbit (e : Simplex (TopCat.of Y) 1) :
      discrepancy A k e = discrepancy B s e + discrepancy S t e := by
    let L := edgeLift B s e
    let M := edgeLift S t e
    have hproj (r : unitInterval) : B.proj (L r) = S.proj (M r) :=
      (congrFun (edgeLift_over B s e) r).trans (congrFun (edgeLift_over S t e) r).symm
    let J : C(unitInterval, ContractTotal ι B S) :=
      ⟨fun r => contractMk ι B S ⟨(L r, M r), hproj r⟩,
        continuous_quotient_mk'.comp ((L.continuous.prodMk M.continuous).subtype_mk _)⟩
    obtain ⟨a, ha, hda⟩ := OrientationClass.discrepancyFormula B s e L
      (edgeLift_over B s e) (edgeLift_zero B s e)
    obtain ⟨b, hb, hdb⟩ := OrientationClass.discrepancyFormula S t e M
      (edgeLift_over S t e) (edgeLift_zero S t e)
    have hJ0 : J 0 = k.vector (edgePath e 0) :=
      congrArg (contractMk ι B S)
        (Subtype.ext (Prod.ext (edgeLift_zero B s e) (edgeLift_zero S t e)))
    have hJ1 : J 1 = A.action.act (k.vector (edgePath e 1)) (a * b) := by
      change J 1 = A.action.act (contractMk ι B S (z (edgePath e 1))) (a * ι b)
      rw [contract_act_pair ι B S A hA]
      exact congrArg (contractMk ι B S) (Subtype.ext (Prod.ext ha hb))
    have hJ : A.proj ∘ J = edgePath e := funext fun r =>
      (hA.1 _).trans (congrFun (edgeLift_over B s e) r)
    exact (discrepancy_eq_bit A k e J hJ hJ0 _ hJ1).trans
      ((bit_mul a b).trans (congrArg₂ (· + ·) hda.symm hdb.symm))
  have hc : cocycleOf A k = cocycleOf B s + cocycleOf S t := by
    apply Subtype.ext
    change cochain A k = cochain B s + cochain S t
    apply absolute_ext (n := 1)
    intro e
    rw [cochain_value]
    exact (hbit e).trans (by
      unfold Cohomology.Spec.simplexValue
      rw [map_add, LinearMap.add_apply]
      exact (congrArg₂ (· + ·) (cochain_value B s e) (cochain_value S t e)).symm)
  rw [← OrientationClass.choiceIndependent A k, ← OrientationClass.choiceIndependent B s,
    ← OrientationClass.choiceIndependent S t, class_eq]
  change cycleClass F₂ (SingularCochains Y) 1 (cocycleOf A k) =
    classFromChoice B s + classFromChoice S t
  rw [class_eq, class_eq, hc]
  simp [cycleClass]

end SignProduct

section SignClassification

open Specs.Geo0702.Spin.LineBundles (PrincipalObject)
open Geo0702.Augmentation.Spec (GoodCover)

variable {Y : Type u} [TopologicalSpace Y]

private def signCoverEquiv : BundleClass Signs.{u} Y ≃ SignCover Y where
  toFun := Quot.map (fun D => ⟨D.Total, D.topology, D.bundle⟩) fun _ _ h => h
  invFun := Quot.map (fun D => ⟨D.total, D.topology, D.bundle⟩) fun _ _ h => h
  left_inv := by rintro ⟨D⟩; rfl
  right_inv := by rintro ⟨D⟩; rfl

private theorem signClassEquiv_exists [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {I : Type u} [LinearOrder I] (U : OpenCover (TopCat.of Y) I) (hU : GoodCover U) :
    ∃ e : BundleClass Signs.{u} Y ≃ Multiplicative (H1 Y),
      ∀ {E : Type u} [TopologicalSpace E] (S : SignBundle Y E),
        e (bundleClass S) = Multiplicative.ofAdd (w1 S) := by
  obtain ⟨_, e, p, _, hep⟩ := SignBundles.topologicalClassification U hU
  refine ⟨signCoverEquiv.trans (p.symm.trans e.toEquiv), ?_⟩
  intro E _ S
  obtain ⟨T, hT⟩ := (LineBundles.topologicalCorrespondence (K := ℝ)).2.1 S
  let D : PrincipalObject Signs.{u} Y := ⟨E, inferInstance, S⟩
  obtain ⟨hp, he⟩ := hep T D hT
  change e (p.symm (Quot.mk _ D)) = _
  rw [← hp, p.symm_apply_apply, he]

private theorem signClass_represented [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {I : Type u} [LinearOrder I] (U : OpenCover (TopCat.of Y) I) (hU : GoodCover U)
    (h : H1 Y) : ∃ (E : Type u) (t : TopologicalSpace E),
      let := t
      ∃ S : SignBundle Y E, w1 S = h := by
  obtain ⟨e, he⟩ := signClassEquiv_exists U hU
  obtain ⟨D, hD⟩ := Quot.exists_rep (e.symm (Multiplicative.ofAdd h))
  let := D.topology
  refine ⟨D.Total, D.topology, D.bundle, ?_⟩
  apply Multiplicative.ofAdd.injective
  rw [← he, show bundleClass D.bundle = e.symm (Multiplicative.ofAdd h) from hD,
    e.apply_symm_apply]

end SignClassification

theorem torsor : torsorType.{u} := by
  intro n Y P I _ _ _ _ _ C D ι hι B U hU
  have hk := spinCentralKernel C D ι hι
  obtain ⟨g, act, hmul, htwist, _, hfree⟩ :=
    Twisting.twistingTorsor (P₀ := B) ι hk (locallySplitOfDoubleCover D)
  let := g
  let := act
  obtain ⟨e, he⟩ := signClassEquiv_exists U hU
  have hemul (a b : BundleClass Signs.{u} Y) : e (a * b) = e a * e b := by
    induction a using Quot.ind with
    | _ S =>
      induction b using Quot.ind with
      | _ T =>
        let := S.topology
        let := T.topology
        let J := MonoidHom.id Signs.{u}
        obtain ⟨A, hA⟩ := Twisting.contractBundle J (fun _ _ => mul_comm _ _)
          continuous_id S.bundle T.bundle
        change e (g.mul (bundleClass S.bundle) (bundleClass T.bundle)) =
          e (bundleClass S.bundle) * e (bundleClass T.bundle)
        rw [← hmul S.bundle T.bundle A hA, he, he, he, signProductClass _ _ _ hA]
        rfl
  let em : BundleClass Signs.{u} Y ≃* Multiplicative (H1 Y) :=
    { e with map_mul' := hemul }
  let act' := MulAction.compHom (MarkedIsoClass (SpinStructureData.SpinCover.hom C) B) em.symm.toMonoidHom
  refine ⟨act', ?_, ?_⟩
  · intro Q E _ _ L S A hA
    change liftClass A = act.smul (em.symm (Multiplicative.ofAdd (w1 S))) (liftClass L)
    rw [show Multiplicative.ofAdd (w1 S) = em (bundleClass S) from (he S).symm,
      em.symm_apply_apply]
    exact htwist L S A hA
  · intro a b
    obtain ⟨x, hx, hu⟩ := hfree a b
    refine ⟨em x, ?_, fun y hy => ?_⟩
    · change act.smul (em.symm (em x)) a = b
      rw [em.symm_apply_apply]
      exact hx
    · rw [← em.apply_symm_apply y]
      exact congrArg em (hu _ hy)

open private liftClass_eq_iff from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Twisting

theorem pullbackNaturality : Specs.Geo0702.Spin.TopologicalSpin.pullbackType.{u} := by
  intro n X Y P Q R I _ _ _ _ _ _ _ _ C D ι hι U hU B f a b ha hb h L L' e
  obtain ⟨E, t, S, hS⟩ := signClass_represented U hU h
  let := t
  have hk := spinCentralKernel C D ι hι
  obtain ⟨A, hA⟩ := Twisting.twistBundle ι hk L S
  obtain ⟨A', hA'⟩ := Twisting.twistBundle ι hk
    (pullbackLift L f f.continuous) (Specs.Geo0702.Core.Principal.pullback S f f.continuous)
  have hAL : liftClass A = liftClass L' := by
    rw [ha L S A hA, hS, e]
  obtain ⟨j⟩ := (liftClass_eq_iff A L').mp hAL
  obtain ⟨j'⟩ := Twisting.twistPullback ι hk L S A hA f f.continuous A' hA'
  rw [← hS, ← SignBundles.naturalClassification S f, ← hb _ _ A' hA']
  exact (liftClass_eq_iff _ _).mpr ⟨Geo0702.MarkedIso.trans j' (Geo0702.MarkedIso.pullback j f f.continuous)⟩

theorem markingNaturality : markingType.{u} := by
  intro n Y P Q R W I _ _ _ _ _ _ _ _ C D ι hι U hU B B' j a b ha hb h L L' e
  obtain ⟨E, t, S, hS⟩ := signClass_represented U hU (Multiplicative.toAdd h)
  let := t
  have hk := spinCentralKernel C D ι hι
  obtain ⟨A, hA⟩ := Twisting.twistBundle ι hk L S
  obtain ⟨A', hA'⟩ := Twisting.twistBundle ι hk (changeMarking L j) S
  have hh : Multiplicative.ofAdd (w1 S) = h := congrArg Multiplicative.ofAdd hS
  have hAL : liftClass A = liftClass L' := by
    rw [ha L S A hA, hh, e]
  obtain ⟨i⟩ := (liftClass_eq_iff A L').mp hAL
  obtain ⟨i'⟩ := Twisting.twistChangeMarking ι L S j A A' hA hA'
  rw [← hh, ← hb _ _ A' hA']
  exact (liftClass_eq_iff _ _).mpr ⟨Geo0702.MarkedIso.trans i' (Geo0702.MarkedIso.changeMarking i j)⟩

end Geo0702.Spin.TopologicalSpin
