import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TopologicalCriteria
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DeterminantObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCTwist
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CircleBundles
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Bockstein
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.D03TopologicalSpin
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace Geo0702.Spin.TopologicalCriteria

open Specs.Geo0702.Spin.TopologicalCriteria
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.SpinCLift Specs.Geo0702.Spin.Lines
open Specs.Geo0702.Spin.LineBundles Specs.Geo0702.Spin.Twisting
open Specs.Geo0702.Spin.SpinCTwist (centralCircle)
open Geo0702.CircleBundles.Spec (LineClasses IsClassification ofLine)
open Geo0702.ChernNormalization.Spec (firstChern IsComplexThom)
open Geo0702.SpinStructureData (SpinCover)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.Augmentation.Spec (GoodCover)
open Geo0702.DoubleObstruction.Spec (CentralDoubleCover IsObstruction SingularClass)
open Geo0702.Bockstein.Spec (rho₂ beta)
open TopologicalSpace

universe u

open private fromMatrix sameCharts continuousLaws from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LineBundles
open private ofLine_eq hasThom good_rep from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CircleBundles
open private lineCharts from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DeterminantObstruction
open private action_free act_divide from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence

section LineComparison

variable {Y E I J : Type u} [TopologicalSpace Y] [TopologicalSpace E]

private theorem ofLine_unitary {L : HermitianLine Y I} {N : HermitianLine Y J}
    (φ : UnitaryIso L N) : ofLine L = ofLine N := by
  classical
  apply ofLine_eq (X := TopCat.of Y)
  let A (i : J) (j : I) (x : Y) : Circle :=
    if h : x ∈ L.baseSet j ∩ N.baseSet i then φ.scalar i j ⟨x, h⟩ else 1
  apply fromMatrix continuousLaws A
  · intro i j
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : Continuous (fun x : ↥(N.baseSet i ∩ L.baseSet j) =>
        φ.scalar i j ⟨x.val, x.property.2, x.property.1⟩) :=
      (φ.continuous_scalar i j).comp (continuous_subtype_val.subtype_mk _)
    convert h using 1
    funext x
    exact dite_eq_left ⟨x.property.2, x.property.1⟩
  · intro i k j l x hi hk hj hl
    simp only [A, dite_eq_left (show x ∈ L.baseSet l ∩ N.baseSet k from ⟨hl, hk⟩),
      dite_eq_left (show x ∈ L.baseSet j ∩ N.baseSet i from ⟨hj, hi⟩)]
    rw [← φ.compatible j l i k x hj hl hi hk, mul_assoc,
      L.comp j l j x hj hl hj, L.self j x hj, mul_one]

private theorem continuous_transition (F : PrincipalBundle UnitGroup.{u} Y E)
    (i j : PrincipalChart F.proj F.action) :
    Continuous (Specs.Geo0702.Core.Principal.PrincipalChart.transition i j) := by
  have hsec : Continuous (Specs.Geo0702.Core.Principal.PrincipalChart.section j) :=
    continuous_subtype_val.comp (j.trivialization.symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  unfold Specs.Geo0702.Core.Principal.PrincipalChart.transition
  exact continuous_snd.comp (i.trivialization.continuous.comp
    ((hsec.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _))

private def unitaryOfCharts (F : PrincipalBundle UnitGroup.{u} Y E)
    (L : HermitianLine Y I) (N : HermitianLine Y J)
    (a : I → PrincipalChart F.proj F.action) (b : J → PrincipalChart F.proj F.action)
    (ha : ∀ i, (a i).baseSet = L.baseSet i) (hb : ∀ j, (b j).baseSet = N.baseSet j)
    (hL : ∀ i j x (hi : x ∈ (a i).baseSet) (hj : x ∈ (a j).baseSet),
      Specs.Geo0702.Core.Principal.PrincipalChart.transition (a i) (a j) ⟨x, hi, hj⟩ = ULift.up (L.g i j x))
    (hN : ∀ i j x (hi : x ∈ (b i).baseSet) (hj : x ∈ (b j).baseSet),
      Specs.Geo0702.Core.Principal.PrincipalChart.transition (b i) (b j) ⟨x, hi, hj⟩ = ULift.up (N.g i j x)) :
    UnitaryIso L N where
  scalar j i x := (Specs.Geo0702.Core.Principal.PrincipalChart.transition (b j) (a i)
    ⟨x.val, (hb j).symm ▸ x.property.2, (ha i).symm ▸ x.property.1⟩).down
  continuous_scalar j i := continuous_uliftDown.comp
    ((continuous_transition F (b j) (a i)).comp (continuous_subtype_val.subtype_mk _))
  compatible i k j l x hi hk hj hl := by
    have hi' : x ∈ (a i).baseSet := (ha i).symm ▸ hi
    have hk' : x ∈ (a k).baseSet := (ha k).symm ▸ hk
    have hj' : x ∈ (b j).baseSet := (hb j).symm ▸ hj
    have hl' : x ∈ (b l).baseSet := (hb l).symm ▸ hl
    have h₁ := Geo0702.transitionCocycle F (b j) (a i) (a k) x hj' hi' hk'
    have h₂ := Geo0702.transitionCocycle F (b j) (b l) (a k) x hj' hl' hk'
    rw [hL i k x hi' hk'] at h₁
    rw [hN j l x hj' hl'] at h₂
    exact congrArg ULift.down (h₁.trans h₂.symm)

end LineComparison

theorem determinantReduction : DeterminantReduction.{u} := by
  intro n Y P Q I _ _ _ _ _ _ C D B U hU o ho c hc S L hL
  let F := Spin.SpinCLift.unitFrameBundle L
  obtain ⟨A, T, hA⟩ := LogClass.frames F.val U hU
  let hT := hasThom hU T
  have hclass : ofLine L = ofLine T.val := by
    let charts := lineCharts F
    exact ofLine_unitary (unitaryOfCharts F.val L T.val charts.val A charts.property.1
      (fun i => (hA.1 i).trans (congrFun T.property i).symm) charts.property.2 hA.2)
  rw [hclass, hc.thom hU T hT]
  exact DeterminantObstruction.existingDeterminant C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C)
    S L hL F U hU T hT A hA D o ho

theorem determinantRealization : DeterminantRealization.{u} := by
  intro n Y P I _ _ _ _ _ C D B U hU _ o ho c hc d hd
  obtain ⟨l, rfl⟩ := hc.bijective.surjective d
  obtain ⟨T, rfl⟩ := good_rep hU l
  let hT := hasThom hU T
  rw [hc.thom hU T hT] at hd
  obtain ⟨Q, t, ⟨S⟩⟩ := (DeterminantObstruction.prescribedCriterion
    C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C) B U hU T hT D o ho).mpr hd
  let := t
  exact ⟨Q, t, S.lift, S.determinant, S.determinant_formula, congrArg c (ofLine_unitary S.identify)⟩

open private spinTopologicalGroup from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover

theorem criteria : Criteria.{u} := by
  intro n Y P I _ _ _ _ _ C D B U hU hfin
  let : IsTopologicalGroup (CliffordSpec.SpinGroup n) := spinTopologicalGroup C.rank
  let : IsTopologicalGroup (Specs.Geo0702.Spin.TopologicalSpin.Spin.{u} n) := inferInstance
  obtain ⟨o, ⟨ho, hs⟩, _⟩ := TopologicalSpin.existence C D B U hU
  obtain ⟨_, _, hu⟩ := DoubleObstruction.obstruction D B U hU
  obtain ⟨c, hc⟩ := CircleBundles.classification (TopCat.of Y)
    ⟨I, inferInstance, U, hU, hfin⟩
  refine ⟨o, ⟨ho, hs, ?_⟩, fun o' ho' => (hu o' ho'.1).trans (hu o ho).symm⟩
  rw [Bockstein.exactness (TopCat.of Y) o]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨Q, t, S, _, _, _⟩ := determinantRealization C D B U hU hfin o ho c hc d hd
    exact ⟨Q, t, ⟨S⟩⟩
  · rintro ⟨Q, t, ⟨S⟩⟩
    let := t
    let L := Spin.SpinCLift.determinantLine S.bundle
    exact ⟨c (ofLine L.val), determinantReduction C D B U hU o ho c hc S L.val L.property⟩

theorem signTorsor : SignTorsor.{u} := TopologicalSpin.torsor
theorem signPullback : SignPullback.{u} := TopologicalSpin.pullbackNaturality
theorem signMarking : SignMarking.{u} := TopologicalSpin.markingNaturality


section CircleClasses

variable {Y : Type u} [TopologicalSpace Y]

private def circleBundleEquiv : BundleClass UnitGroup.{u} Y ≃ PrincipalClasses UnitGroup.{u} Y where
  toFun := Quot.map (fun D => ⟨D.Total, D.topology, D.bundle⟩) fun _ _ h => h
  invFun := Quot.map (fun D => ⟨D.total, D.topology, D.bundle⟩) fun _ _ h => h
  left_inv := by rintro ⟨D⟩; rfl
  right_inv := by rintro ⟨D⟩; rfl

private theorem ofLine_rep (T : Presentation (ContinuousRegularity (G := Circle) (X := Y))) :
    ofLine T.val = Quot.mk _ T := by
  apply Quot.sound
  apply fromMatrix continuousLaws
    (fun i j => T.val.g i (anchor T.val j))
  · exact fun i j => T.val.continuousOn_g i (anchor T.val j)
  · intro i k j l x hi hk hj hl
    change T.val.g i k x * T.val.g k (anchor T.val l) x *
      T.val.g (anchor T.val l) (anchor T.val j) x = T.val.g i (anchor T.val j) x
    rw [T.val.comp i k _ x hi hk hl, T.val.comp i _ _ x hi hl hj]

private theorem ofLine_reindex {I : Type u} (L : HermitianLine Y I) :
    ofLine (reindex L) = ofLine L :=
  (ofLine_eq (X := TopCat.of Y) (sameCharts (T := L) (U := reindex L)
    continuousLaws (anchor L) (fun _ => Set.Subset.rfl)
    (fun _ _ _ _ _ => rfl) L.continuousOn_g)).symm

private theorem circleChernEquiv (c : LineClasses Y → H2 Y)
    (hc : Function.Bijective c) :
    ∃ e : BundleClass UnitGroup.{u} Y ≃ Multiplicative (H2 Y),
      ∀ {E : Type u} [TopologicalSpace E] (L : HermitianLine Y Y)
        (F : PrincipalBundle UnitGroup.{u} Y E), Presents L F →
        e (bundleClass F) = Multiplicative.ofAdd (c (ofLine L)) := by
  obtain ⟨e, he⟩ := Spin.LineBundles.topologicalEquivalence (X := Y) (K := ℂ)
  let ec : LineClasses Y ≃ Multiplicative (H2 Y) := Equiv.ofBijective c hc
  refine ⟨circleBundleEquiv.trans (e.symm.trans ec), ?_⟩
  intro E _ L F hF
  let T : Presentation (ContinuousRegularity (G := Circle) (X := Y)) := ⟨L, L.continuousOn_g⟩
  let D : PrincipalObject (ULift.{u} (UnitScalars ℂ)) Y := ⟨E, inferInstance, F⟩
  have he' := congrArg e.symm (he T D hF)
  rw [e.symm_apply_apply] at he'
  change c (e.symm (Quot.mk _ D)) = c (ofLine L)
  exact congrArg c (he'.symm.trans (ofLine_rep T).symm)

private theorem circleRepresentative (c : LineClasses Y → H2 Y) (hc : Function.Surjective c)
    (h : H2 Y) :
    ∃ (L : HermitianLine Y Y) (E : Type u) (t : TopologicalSpace E),
      let := t
      ∃ F : PrincipalBundle UnitGroup.{u} Y E, Presents L F ∧ c (ofLine L) = h := by
  obtain ⟨l, hl⟩ := hc h
  obtain ⟨T, rfl⟩ := Quot.exists_rep l
  obtain ⟨E, t, F, hF⟩ := (Spin.LineBundles.topologicalCorrespondence (X := Y) (K := ℂ)).1 T
  exact ⟨T.val, E, t, F, hF, (congrArg c (ofLine_rep T)).trans hl⟩

open private LocalFrames LocalFrames.ofCharts LocalFrames.transition LocalFrames.contract
  LocalFrames.contract_transition LocalFrames.existsIso chartPoint from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence

private theorem chartFrames_transition {E I : Type u} [TopologicalSpace E]
    (F : PrincipalBundle UnitGroup.{u} Y E) (V : Cover I Y)
    (a : I → PrincipalChart F.proj F.action) (ha : ∀ i, V.U i ⊆ (a i).baseSet)
    (i j : I) (x : ↥(V.U i ∩ V.U j)) :
    LocalFrames.transition (LocalFrames.ofCharts F a ha) i j x =
      Specs.Geo0702.Core.Principal.PrincipalChart.transition (a i) (a j) ⟨x.val, ha i x.property.1, ha j x.property.2⟩ :=
  by
    apply action_free F
    exact (act_divide F _).trans
      (Geo0702.sectionTransition F (a i) (a j) ⟨x.val, ha i x.property.1, ha j x.property.2⟩)

private theorem circleTensorIso {I J : Type u}
    (L : HermitianLine Y I) (N : HermitianLine Y J)
    (F : UnitFrameBundle L) (G : UnitFrameBundle N) (H : UnitFrameBundle (tensor L N))
    (A : PrincipalBundle UnitGroup.{u} Y (ContractTotal (MonoidHom.id _) F.val G.val))
    (hA : IsContract (MonoidHom.id _) F.val G.val A) :
    Nonempty (PrincipalIso A H.val) := by
  let V : Cover (I × J) Y :=
    ⟨(tensor L N).baseSet, (tensor L N).isOpen_baseSet, (tensor L N).covers⟩
  let a := lineCharts F
  let b := lineCharts G
  let c := lineCharts H
  let ha (i : I × J) : V.U i ⊆ (a.val i.1).baseSet :=
    fun _ hx => (a.property.1 i.1).symm ▸ hx.1
  let hb (i : I × J) : V.U i ⊆ (b.val i.2).baseSet :=
    fun _ hx => (b.property.1 i.2).symm ▸ hx.2
  let hc (i : I × J) : V.U i ⊆ (c.val i).baseSet :=
    fun _ hx => (c.property.1 i).symm ▸ hx
  let s := LocalFrames.ofCharts F.val (V := V) (fun i => a.val i.1) ha
  let t := LocalFrames.ofCharts G.val (V := V) (fun i => b.val i.2) hb
  let w := LocalFrames.ofCharts H.val (V := V) c.val hc
  obtain ⟨e, _⟩ := LocalFrames.existsIso
    (LocalFrames.contract F.val G.val (MonoidHom.id _) A hA s t) w (by
      intro i j x
      have hs : LocalFrames.transition s i j x = ULift.up (L.g i.1 j.1 x.val) :=
        (chartFrames_transition F.val V _ ha i j x).trans 
          (a.property.2 i.1 j.1 x.val (ha i x.property.1) (ha j x.property.2))
      have ht : LocalFrames.transition t i j x = ULift.up (N.g i.2 j.2 x.val) :=
        (chartFrames_transition G.val V _ hb i j x).trans 
          (b.property.2 i.2 j.2 x.val (hb i x.property.1) (hb j x.property.2))
      have hw : LocalFrames.transition w i j x = ULift.up ((tensor L N).g i j x.val) :=
        (chartFrames_transition H.val V _ hc i j x).trans 
          (c.property.2 i j x.val (hc i x.property.1) (hc j x.property.2))
      exact (LocalFrames.contract_transition F.val G.val (MonoidHom.id _) A hA s t i j x).trans
        ((congrArg₂ (· * ·) hs ht).trans hw.symm))
  exact ⟨e⟩

end CircleClasses

theorem circleTorsor : CircleTorsor.{u} := by
  intro n Y P I _ _ _ _ _ C B U hU hfin c hc
  obtain ⟨g, a, hmul, _, ha, hfree⟩ := SpinCTwist.twistingTorsor C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C) B
  let := g
  let := a
  obtain ⟨e, he⟩ := circleChernEquiv c hc.bijective
  have heFr {J : Type u} (L : HermitianLine Y J) (F : UnitFrameBundle L) :
      e (bundleClass F.val) = Multiplicative.ofAdd (c (ofLine L)) := by
    rw [he (reindex L) F.val (Spin.LineBundles.unitFrameComparison L F.val F.property),
      ofLine_reindex]
  have heMul (x y : BundleClass UnitGroup.{u} Y) : e (x * y) = e x * e y := by
    obtain ⟨L, _, _, _, _, hL⟩ := circleRepresentative c hc.bijective.surjective
      (Multiplicative.toAdd (e x))
    obtain ⟨N, _, _, _, _, hN⟩ := circleRepresentative c hc.bijective.surjective
      (Multiplicative.toAdd (e y))
    let F' := Spin.SpinCLift.unitFrameBundle L
    let G' := Spin.SpinCLift.unitFrameBundle N
    let H := Spin.SpinCLift.unitFrameBundle (tensor L N)
    have hx : bundleClass F'.val = x := e.injective ((heFr L F').trans (congrArg Multiplicative.ofAdd hL))
    have hy : bundleClass G'.val = y := e.injective ((heFr N G').trans (congrArg Multiplicative.ofAdd hN))
    obtain ⟨A, hA⟩ := Twisting.contractBundle (MonoidHom.id UnitGroup.{u})
      (fun _ _ => mul_comm _ _) continuous_id F'.val G'.val
    have hAH := (Twisting.bundleClass_eq_iff A H.val).2 (circleTensorIso L N F' G' H A hA)
    rw [← hx, ← hy]
    change e (g.mul (bundleClass F'.val) (bundleClass G'.val)) = _
    rw [← hmul F'.val G'.val A hA, hAH, heFr (tensor L N) H, heFr L F', heFr N G',
      hc.tensor L N]
    rfl
  let em : BundleClass UnitGroup.{u} Y ≃* Multiplicative (H2 Y) :=
    { e with map_mul' := heMul }
  let a' := @MulAction.compHom _ _ (SpinCClasses C B) g.toMonoid a _ em.symm.toMonoidHom
  refine ⟨a', ?_, ?_⟩
  · intro Q E _ _ S L F hF A hA
    change liftClass A = a.smul (em.symm (Multiplicative.ofAdd (c (ofLine L)))) (liftClass S)
    rw [← he L F hF, show e (bundleClass F) = em (bundleClass F) from rfl, em.symm_apply_apply]
    exact ha S F A hA
  · intro s t
    obtain ⟨x, hx, hu⟩ := hfree s t
    refine ⟨em x, ?_, fun y hy => ?_⟩
    · change a.smul (em.symm (em x)) s = t
      rw [em.symm_apply_apply]
      exact hx
    · rw [← em.apply_symm_apply y]
      exact congrArg em (hu _ hy)

open private centralKernel from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCTwist
open private liftClass_eq_iff from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Twisting

theorem circlePullback : CirclePullback.{u} := by
  intro n X Y P Q I J _ _ _ _ _ _ _ _ C U V hU hUfin hV hVfin
    cX cY hcX hcY B f aY aX haY haX R _ h S T hST
  obtain ⟨L, E, t, F, hF, hL⟩ := circleRepresentative cY hcY.bijective.surjective h
  let := t
  have hk := centralKernel.{u} C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C)
  obtain ⟨A, hA⟩ := Twisting.twistBundle (centralCircle n) hk S F
  obtain ⟨A', hA'⟩ := Twisting.twistBundle (centralCircle n) hk
    (pullbackLift S f f.continuous) (pullback F f f.continuous)
  have hAT : liftClass A = liftClass T := by
    rw [haY S L F hF A hA, hL, hST]
  obtain ⟨j⟩ := (liftClass_eq_iff A T).mp hAT
  obtain ⟨j'⟩ := Twisting.twistPullback (centralCircle n) hk S F A hA f f.continuous A' hA'
  have hp := Spin.LineBundles.topologicalPullback L F hF f f.continuous
  have hC := CircleBundles.naturality.{u,u,u}
    (X := TopCat.of X) (Y := TopCat.of Y)
    ⟨I, inferInstance, U, hU, hUfin⟩ ⟨J, inferInstance, V, hV, hVfin⟩
    hcX hcY (TopCat.ofHom f) L
  change cX (ofLine (pull L f f.continuous)) =
    Cohomology.Spec.pullback ℤ (TopCat.ofHom f) 2 (cY (ofLine L)) at hC
  rw [hL, ← ofLine_reindex (pull L f f.continuous)] at hC
  rw [← hC]
  refine (haX (pullbackLift S f f.continuous) _ _ hp A' hA').symm.trans ?_
  exact (liftClass_eq_iff _ _).mpr
    ⟨Geo0702.MarkedIso.trans j' (Geo0702.MarkedIso.pullback j f f.continuous)⟩

theorem circleMarking : CircleMarking.{u} := by
  intro n Y P P' Q R _ _ _ _ _ C B B' j c hc a b ha hb h S T hST
  obtain ⟨L, E, t, F, hF, hL⟩ := circleRepresentative c hc.bijective.surjective
    (Multiplicative.toAdd h)
  let := t
  have hk := centralKernel.{u} C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C)
  obtain ⟨A, hA⟩ := Twisting.twistBundle (centralCircle n) hk S F
  obtain ⟨A', hA'⟩ := Twisting.twistBundle (centralCircle n) hk (changeMarking S j) F
  have hh : Multiplicative.ofAdd (c (ofLine L)) = h := congrArg Multiplicative.ofAdd hL
  have hAT : liftClass A = liftClass T := by
    rw [ha S L F hF A hA, hh, hST]
  obtain ⟨i⟩ := (liftClass_eq_iff A T).mp hAT
  obtain ⟨i'⟩ := Twisting.twistChangeMarking (centralCircle n) S F j A A' hA hA'
  rw [← hh, ← hb _ L F hF A' hA']
  exact (liftClass_eq_iff _ _).mpr
    ⟨Geo0702.MarkedIso.trans i' (Geo0702.MarkedIso.changeMarking i j)⟩

end Geo0702.Spin.TopologicalCriteria
