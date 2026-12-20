import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SignBundles
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LineBundles
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.HomotopyTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmallCochains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Urysohn
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace Geo0702.Spin.SignBundles

open Set
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Spin.LineBundles Specs.Geo0702.Spin.OrientationClass
open Specs.Geo0702.Spin.SignBundles
open P202Specs.SingularChains P202Specs.SmallChainHomology
open Geo0702.Augmentation.Spec (GoodCover)
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData

universe u v

open private fiberSign fiberSign_spec action_injective discrepancy_from_lift bit_mul bit_inv
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass
open private signBit_one liftedSignDiscrete smoothOnBase_congr from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
open private continuous_point point_transition point_act from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

theorem naturalClassification : NaturalClassification := by
  intro X Y P _ _ _ B f
  exact OrientationClass.natural f B (pullback B f f.continuous)
    ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩
    (fun p => p.property.symm) (fun _ _ => rfl)

theorem transitionComparison : TransitionComparison.{u} := by
  intro X P I _ _ U B A C hA s
  let a (i : I) (x : U.U i) :=
    fiberSign B (A.point i x 1) (s.vector x)
      ((s.over x).trans (A.proj_point i x 1).symm)
  have ha (i : I) (x : U.U i) :
      s.vector x = B.action.act (A.point i x 1) (a i x) :=
    fiberSign_spec B _ _ _
  refine ⟨fun i x => signBit (a i x).down, ?_, ?_⟩
  · intro i j x
    have h := (ha i ⟨x.val, x.property.1⟩).symm.trans (ha j ⟨x.val, x.property.2⟩)
    have hp : A.point i ⟨x.val, x.property.1⟩ (C.g i j x) =
        B.action.act (A.point i ⟨x.val, x.property.1⟩ 1) (C.g i j x) := by
      simpa only [one_mul] using (point_act A i ⟨x.val, x.property.1⟩ 1 (C.g i j x)).symm
    rw [point_transition A C hA i j x.val x.property.1 x.property.2,
      mul_one, hp, B.action.act_mul] at h
    have he := action_injective B _ h
    have hb := congrArg (fun g : ULift.{u} Sign => signBit g.down) he
    rw [bit_mul] at hb
    exact eq_sub_of_add_eq hb.symm
  · intro i e he
    let p : C(unitInterval, P) :=
      ⟨fun t => A.point i ⟨edgePath e t, he t⟩ 1,
        (continuous_point A i).comp
          (((edgePath e).continuous.subtype_mk he).prodMk continuous_const)⟩
    have hp : B.proj ∘ p = edgePath e := funext fun t => A.proj_point i _ _
    have endpt (t : unitInterval) :
        p t = B.action.act (s.vector (edgePath e t)) (a i ⟨edgePath e t, he t⟩)⁻¹ := by
      rw [ha i ⟨edgePath e t, he t⟩, B.action.act_mul, mul_inv_cancel, B.action.act_one]
      rfl
    change OrientationClass.discrepancy B s e = _
    rw [discrepancy_from_lift B s e p hp _ _ (endpt 0) (endpt 1)]
    rw [bit_inv, bit_inv]
    simp only [ZMod.neg_eq_self_mod_two]

theorem smoothSignCoordinates : SmoothSignCoordinates.{u} := by
  intro X _ n a S L V hV s
  letI : DiscreteTopology (ULift.{u} Sign) := liftedSignDiscrete
  classical
  let g (x : X) : ℝ := if hx : x ∈ V then (s ⟨x, hx⟩).down.val else 1
  have hg : ∀ x : V, g x = (s x).down.val := fun x => dite_eq_left x.property
  have hloc (x : V) : g =ᶠ[nhds x.val] fun _ => (s x).down.val := by
    have he : ∀ᶠ y in nhds x, s y = s x :=
      s.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_discrete ({s x} : Set _)).mem_nhds (mem_singleton _))
    rw [← (hV.isOpenEmbedding_subtypeVal.map_nhds_eq x)]
    apply Filter.eventually_map.mpr
    filter_upwards [he] with y hy
    rw [hg y, hy]
  have hs : OverlapScalarSmooth S s := by
    refine ⟨g, ?_, hg⟩
    intro x hx
    have h := hloc (⟨x, hx⟩ : V)
    refine ⟨continuousAt_const.congr h.symm, ?_⟩
    intro c hc hcx
    exact ⟨univ, isOpen_univ, mem_univ _, fun _ => (s ⟨x, hx⟩).down.val,
      contDiffOn_const, h.symm⟩
  exact ⟨hs, (Lines.signOverlapSmooth S L V hV s).mp hs⟩

private theorem signRegular_iff {X : Type u} [TopologicalSpace X] {n : ℕ} {a : ModelKind}
    (S : SmoothManifold n a X) {V : Set X} (hV : IsOpen V) (f : X → Sign) :
    SmoothRegularity (K := ℝ) S f V ↔ ContinuousOn f V := by
  constructor
  · intro h
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp
      (fun x hx => (h x hx).1.continuousWithinAt)).subtype_mk _
  · intro h
    obtain ⟨L⟩ := Lines.signFrameManifold.{u}
    let s : C(V, ULift.{u} Sign) :=
      ⟨fun x => ULift.up (f x), Homeomorph.ulift.symm.continuous.comp
        (continuousOn_iff_continuous_domRestrict.mp h)⟩
    obtain ⟨g, hg, he⟩ := (smoothSignCoordinates S L V hV s).1
    exact smoothOnBase_congr hV hg (fun x hx => he ⟨x, hx⟩)

theorem smoothForgetClassification : SmoothForgetClassification.{u} := by
  intro X _ n a S
  let smooth : Presentation (ContinuousRegularity (G := Sign) (X := X)) →
      Presentation (SmoothRegularity (K := ℝ) S) :=
    fun T => ⟨T.val, fun i j => (signRegular_iff S
      ((T.val.isOpen_baseSet i).inter (T.val.isOpen_baseSet j)) _).mpr (T.property i j)⟩
  let forget : Presentation (SmoothRegularity (K := ℝ) S) →
      Presentation (ContinuousRegularity (G := Sign) (X := X)) :=
    fun T => ⟨T.val, fun i j => (signRegular_iff S
      ((T.val.isOpen_baseSet i).inter (T.val.isOpen_baseSet j)) _).mp (T.property i j)⟩
  have rel (T V : UnitTransitions Sign X X) :
      Isomorphic (SmoothRegularity (K := ℝ) S) T V ↔ Isomorphic ContinuousRegularity T V := by
    unfold Isomorphic
    exact exists_congr fun f => forall_congr' fun i => forall_congr' fun j =>
      signRegular_iff S ((V.isOpen_baseSet i).inter (T.isOpen_baseSet j)) _
  refine ⟨
    { toFun := Quot.lift (fun T => Quot.mk _ (forget T))
        (fun T V h => Quot.sound ((rel T.val V.val).mp h))
      invFun := Quot.lift (fun T => Quot.mk _ (smooth T))
        (fun T V h => Quot.sound ((rel T.val V.val).mpr h))
      left_inv := Quot.ind (fun _ => rfl)
      right_inv := Quot.ind (fun _ => rfl) }, ?_⟩
  intro T
  exact ⟨(forget T).property, rfl⟩

section GoodCover

open TopologicalSpace
open Geo0702.CoverComplex.Spec (Tuple intersection AbsolutePair)

variable {X : Type u} {I : Type v} [TopologicalSpace X] [LinearOrder I]
  {U : OpenCover (TopCat.of X) I}

private theorem contractible_member (hU : GoodCover U) (i : I) (hi : (U.sets i).Nonempty) :
    ContractibleSpace (U.sets i) := by
  let t : Tuple I 0 := OrderEmbedding.ofStrictMono (fun _ : Fin 1 => i)
    (fun a b h => (by omega : False).elim)
  have h : intersection (P := AbsolutePair (TopCat.of X)) U t = U.sets i := by
    ext x
    rw [intersection, mem_iInter]
    exact ⟨fun h => h 0, fun h _ => h⟩
  rw [← h] at hi ⊢
  exact hU 0 t hi

private theorem contractible_overlap (hU : GoodCover U) (i j : I)
    (hij : (U.sets i ∩ U.sets j).Nonempty) :
    ContractibleSpace ↥(U.sets i ∩ U.sets j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · let t : Tuple I 1 := OrderEmbedding.ofStrictMono
      (fun k : Fin 2 => if k = 0 then i else j) (by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro k
        fin_cases k
        exact h)
    have he : intersection (P := AbsolutePair (TopCat.of X)) U t = U.sets i ∩ U.sets j := by
      ext x
      simp [intersection, Fin.forall_fin_two, t]
    rw [← he] at hij ⊢
    exact hU 1 t hij
  · letI : ContractibleSpace (U.sets i) :=
      contractible_member hU i (by simpa only [inter_self] using hij)
    exact (Homeomorph.setCongr (inter_self (U.sets i))).contractibleSpace
  · let t : Tuple I 1 := OrderEmbedding.ofStrictMono
      (fun k : Fin 2 => if k = 0 then j else i) (by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro k
        fin_cases k
        exact h)
    have he : intersection (P := AbsolutePair (TopCat.of X)) U t = U.sets i ∩ U.sets j := by
      ext x
      simp [intersection, Fin.forall_fin_two, t, and_comm]
    rw [← he] at hij ⊢
    exact hU 1 t hij

variable {P : Type u} [TopologicalSpace P]

private def restrictedTotal (B : SignBundle X P) (S : Set X) :
    (B.proj ⁻¹' S) ≃ₜ PullbackTotal B (Subtype.val : S → X) := by
  let F (p : B.proj ⁻¹' S) : PullbackTotal B (Subtype.val : S → X) :=
    ⟨(⟨B.proj p.val, p.property⟩, p.val), rfl⟩
  let h (p : PullbackTotal B (Subtype.val : S → X)) : B.proj p.val.2 ∈ S :=
    p.property ▸ p.val.1.property
  let G (p : PullbackTotal B (Subtype.val : S → X)) : B.proj ⁻¹' S :=
    ⟨p.val.2, h p⟩
  refine ⟨⟨F, G, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    exact Subtype.ext rfl
  · intro p
    exact Subtype.ext (Prod.ext (Subtype.ext p.property.symm) rfl)
  · exact (((B.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk
      continuous_subtype_val).subtype_mk _
  · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _

private theorem chart_on_good_member [MetrizableSpace X] (hU : GoodCover U)
    (B : SignBundle X P) (i : I) :
    ∃ c : PrincipalChart B.proj B.action, c.baseSet = U.sets i := by
  let V := U.sets i
  have hV : IsOpen V := U.isOpen i
  by_cases h : V.Nonempty
  · letI : ContractibleSpace V := contractible_member hU i h
    letI : MetricSpace V := metrizableSpaceMetric V
    obtain ⟨e, he, ha⟩ := HomotopyTransport.contractibleTrivialization B
      (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))
    let r := restrictedTotal B V
    refine ⟨⟨V, hV, r.trans e, fun p => congrArg Subtype.val (he (r p)), ?_⟩, rfl⟩
    intro p g hp
    change (e (r ⟨B.action.act p.val g, hp⟩)).2 = (e (r p)).2 * g
    have hEq : r ⟨B.action.act p.val g, hp⟩ =
        (pullbackAction B (Subtype.val : V → X)).act (r p) g :=
      Subtype.ext (Prod.ext (Subtype.ext (B.proj_act _ _)) rfl)
    rw [hEq]
    exact congrArg Prod.snd (ha (r p) g)
  · letI : IsEmpty V := ⟨fun x => h ⟨x.val, x.property⟩⟩
    letI : IsEmpty (B.proj ⁻¹' V) := ⟨fun p => h ⟨_, p.property⟩⟩
    let e : (B.proj ⁻¹' V) ≃ₜ (V × ULift.{u} Sign) :=
      ⟨Equiv.equivOfIsEmpty _ _, continuous_empty_function _, continuous_empty_function _⟩
    exact ⟨⟨V, hV, e, fun p => isEmptyElim p, fun p => isEmptyElim p⟩, rfl⟩

theorem coverClassification : CoverClassification.{u} := by
  classical
  intro X I _ _ _ _ U hU
  let V := principalCover U
  letI : DiscreteTopology (ULift.{u} Sign) := liftedSignDiscrete
  refine ⟨?_, ?_, ?_⟩
  · intro P _ B
    choose c hc using chart_on_good_member hU B
    exact ⟨c, hc, Geo0702.PrincipalGluing.prescribedPresentation V B c hc⟩
  · intro C
    refine ⟨?_, ?_⟩
    · intro i j x y
      letI : ContractibleSpace ↥(V.U i ∩ V.U j) := contractible_overlap hU i j ⟨x.val, x.property⟩
      exact PreconnectedSpace.constant inferInstance (C.continuous_g i j)
    · obtain ⟨P, t, B, A, hA, _, _⟩ := Geo0702.PrincipalGluing.topologicalGluing C
      exact ⟨P, t, B, A, hA⟩
  · intro P Q _ _ B D A F C E hA hF
    constructor
    · rintro ⟨φ⟩
      obtain ⟨b, hb, hc, _⟩ :=
        Geo0702.PrincipalGluing.isoLocalFunctions A F C E hA hF φ
      let a (i : I) := if hi : Nonempty (V.U i) then b i (Classical.choice hi) else 1
      have ha (i : I) (x : V.U i) : a i = b i x := by
        letI : ContractibleSpace (V.U i) := contractible_member hU i ⟨x.val, x.property⟩
        change (if h : Nonempty (V.U i) then b i (Classical.choice h) else 1) = b i x
        rw [dite_eq_left ⟨x⟩]
        exact PreconnectedSpace.constant inferInstance (hb i)
      exact ⟨a, fun i j x hi hj => by
        show a i * C.g i j ⟨x, hi, hj⟩ = E.g i j ⟨x, hi, hj⟩ * a j
        rw [ha i ⟨x, hi⟩, ha j ⟨x, hj⟩]
        exact hc i j x hi hj⟩
    · rintro ⟨a, ha⟩
      obtain ⟨φ, _⟩ := (Geo0702.PrincipalGluing.changeOfSections A F C E hA hF
        (fun i _ => a i)).mp ⟨fun _ => continuous_const, ha⟩
      exact ⟨φ⟩

end GoodCover


section ClassMap

variable {X : Type u} [TopologicalSpace X]

private def principalClass : SignCover X → H1 X :=
  Quot.lift (fun B => @w1 X B.total _ B.topology B.bundle) (by
    intro B D h
    letI := B.topology
    letI := D.topology
    obtain ⟨e⟩ := h
    have he := OrientationClass.natural (ContinuousMap.id X) D.bundle B.bundle
      ⟨e.toHomeomorph, e.toHomeomorph.continuous⟩ e.over_base e.equivariant
    rw [TopCat.ofHom_id, Geo0702.Cohomology.Spec.pullback,
      CategoryTheory.op_id, CategoryTheory.Functor.map_id] at he
    exact he)

private def realizedFrame {I : Type u} (T : RealMetricLine X I) :
    PrincipalObject (ULift.{u} Sign) X :=
  ⟨(frameCore (liftTransitions T)).TotalSpace, (frameCore (liftTransitions T)).toTopologicalSpace,
    (Lines.realizeFrames (liftTransitions T)).val⟩

private theorem realizedFrame_presents {I : Type u} (T : RealMetricLine X I) :
    @Presents X _ ℝ _ (realizedFrame T).total (realizedFrame T).topology
        (reindex T) (realizedFrame T).bundle :=
  LineBundles.unitFrameComparison T _ (Lines.realizeFrames (liftTransitions T)).property

private theorem frameClass_mul (T V : RealMetricLine X X) :
    principalClass (Quot.mk _ (realizedFrame (tensor T V))) =
      principalClass (Quot.mk _ (realizedFrame T)) +
      principalClass (Quot.mk _ (realizedFrame V)) :=
  OrientationClass.tensor T V _ _ _
    (Lines.realizeFrames (liftTransitions T)).property
    (Lines.realizeFrames (liftTransitions V)).property
    (Lines.realizeFrames (liftTransitions (tensor T V))).property

private theorem equal_reindexClass
    (T : Presentation (ContinuousRegularity (G := Sign) (X := X)))
    (h : ∀ i j, ContinuousOn ((reindex T.val).g i j)
      ((reindex T.val).baseSet i ∩ (reindex T.val).baseSet j)) :
    (Quot.mk _ T : RealClasses X) = Quot.mk _ ⟨reindex T.val, h⟩ :=
  Quot.sound (LineBundles.continuousReindex T.val)

end ClassMap


section Kernel

open CategoryTheory HomologicalComplex Opposite
open P202Specs.CohomologyPairs
open P202Specs.UniversalCoefficientsCohomology
open Topology

open private class_eq cochain_value cocycleOf edge_face_vertex edge_loopSimplex discrepancy_change
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass
open private d_simplexValue from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology

variable {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]

private def vertexOf (e : Simplex (TopCat.of X) 0) : X :=
  simplexEquiv _ 0 e (Convexity.StdSimplex.single 0)

private abbrev Ordinary (X : Type u) [TopologicalSpace X] :=
  ordinaryCochains F₂ F₂ (TopCat.of X)

private abbrev value := @Geo0702.Cohomology.Spec.simplexValue

private theorem boundary_value (b : (Ordinary X).X 0) (e : Simplex (TopCat.of X) 1) :
    value (TopCat.of X) 1 ((Ordinary X).d 0 1 b) e =
      value (TopCat.of X) 0 b (face 0 e) - value (TopCat.of X) 0 b (face 1 e) := by
  have h := d_simplexValue (TopCat.of X) 0 b e
  change value (TopCat.of X) 1 ((Ordinary X).d 0 1 b) e = _ at h
  rw [h]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

private theorem coboundary_of_zero (a : Algebraic.cycles (Ordinary X) 1)
    (h : cycleClass F₂ (Ordinary X) 1 a = 0) :
    ∃ b : (Ordinary X).X 0, (Ordinary X).d 0 1 b = a.val := by
  have hz := congrArg (quotientHomologyEquiv F₂ (Ordinary X) 1) h
  simp only [cycleClass, LinearEquiv.apply_symm_apply, map_zero] at hz
  have hex := (Submodule.Quotient.mk_eq_zero _).mp hz
  change ∃ b : (Ordinary X).X ((ComplexShape.up ℤ).prev 1),
    (Ordinary X).d ((ComplexShape.up ℤ).prev 1) 1 b = a.val at hex
  rwa [ComplexShape.prev_eq' _ (ComplexShape.up_mk (0 : ℤ) 1 rfl)] at hex

private def pointSimplex (x : X) : Simplex (TopCat.of X) 0 :=
  (simplexEquiv (TopCat.of X) 0).symm (ContinuousMap.const _ x)

private theorem pointSimplex_vertex (s : Simplex (TopCat.of X) 0) :
    pointSimplex (vertexOf s) = s := by
  apply (simplexEquiv (TopCat.of X) 0).injective
  rw [pointSimplex, Equiv.apply_symm_apply]
  ext t
  have h : t = (Convexity.StdSimplex.single 0 : Convexity.StdSimplex ℝ (Fin 1)) :=
    Subsingleton.elim _ _
  simp [h, vertexOf]

private theorem zero_discrepancy (B : SignBundle X P) (h : w1 B = 0) :
    ∃ t : UnitVectorChoice B, ∀ e, discrepancy B t e = 0 := by
  let s := chooseUnitVectors B
  change classFromChoice B s = 0 at h
  rw [class_eq] at h
  obtain ⟨b, hb⟩ := coboundary_of_zero (cocycleOf B s) h
  let a (x : X) : ULift.{u} Sign :=
    ULift.up ((Lines.signEquiv.val).symm (Multiplicative.ofAdd
      (value (TopCat.of X) 0 b (pointSimplex x))))
  have ha (x : X) : signBit (a x).down =
      value (TopCat.of X) 0 b (pointSimplex x) := by
    rw [← Lines.signEquiv.property]
    exact congrArg Multiplicative.toAdd (Lines.signEquiv.val.apply_symm_apply _)
  have ha' (e : Simplex (TopCat.of X) 0) :
      signBit (a (vertexOf e)).down = value (TopCat.of X) 0 b e := by
    rw [ha, pointSimplex_vertex]
  let t : UnitVectorChoice B :=
    ⟨fun x => B.action.act (s.vector x) (a x), fun x => (B.proj_act _ _).trans (s.over x)⟩
  refine ⟨t, fun e => ?_⟩
  have hd := discrepancy_change B t s a (fun _ => rfl) e
  have hv := congrArg (fun z => value (TopCat.of X) 1 z e) hb
  change value (TopCat.of X) 1 ((Ordinary X).d 0 1 b) e =
    value (TopCat.of X) 1 (cochain B s) e at hv
  have hval := cochain_value B s e
  change value (TopCat.of X) 1 (cochain B s) e = _ at hval
  rw [boundary_value, hval, ← ha', ← ha'] at hv
  have he0 : vertexOf (face 0 e) = edgePath e 1 := by
    simpa [vertexOf] using edge_face_vertex e 0
  have he1 : vertexOf (face 1 e) = edgePath e 0 := by
    simpa [vertexOf] using edge_face_vertex e 1
  rw [he0, he1] at hv
  exact sub_eq_self.mp (hd.trans hv)

private theorem continuous_of_zero_discrepancy [LocallyPathConnectedSpace X]
    (B : SignBundle X P) (s : UnitVectorChoice B)
    (hs : ∀ e, discrepancy B s e = 0) : Continuous s.vector := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨c, _, hx⟩ := B.covers x
  let a (y : c.baseSet) := fiberSign B (c.section y) (s.vector y)
    ((s.over y).trans (c.section_proj y).symm)
  have ha (y : c.baseSet) : s.vector y = B.action.act (c.section y) (a y) :=
    fiberSign_spec B _ _ _
  let W := pathComponentIn c.baseSet x
  have hW : IsOpen W := c.isOpen_baseSet.pathComponentIn x
  have hxW : x ∈ W := mem_pathComponentIn_self hx
  let r : W → c.baseSet := fun y => ⟨y.val, pathComponentIn_subset y.property⟩
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  let f : W → P := fun y => B.action.act (c.section (r y)) (a ⟨x, hx⟩)
  have hf : Continuous f := B.continuous_action.comp
    (((Geo0702.continuous_chartSection c).comp hr).prodMk continuous_const)
  have heq (y : W) : f y = s.vector y := by
    obtain ⟨γ, hγ⟩ := y.property
    let e := loopSimplex γ.toContinuousMap
    have he : edgePath e = γ.toContinuousMap := edge_loopSimplex _
    have hmem (t : unitInterval) : edgePath e t ∈ c.baseSet := by rw [he]; exact hγ t
    let L : C(unitInterval, P) :=
      ⟨fun t => c.section ⟨edgePath e t, hmem t⟩,
        (Geo0702.continuous_chartSection c).comp
          ((edgePath e).continuous.subtype_mk hmem)⟩
    have hL : B.proj ∘ L = edgePath e := funext fun t => c.section_proj _
    have hL' (t : unitInterval) : L t = B.action.act (s.vector (edgePath e t))
        (a ⟨edgePath e t, hmem t⟩)⁻¹ := by
      rw [ha ⟨edgePath e t, hmem t⟩, B.action.act_mul, mul_inv_cancel, B.action.act_one]
      rfl
    have hd := discrepancy_from_lift B s e L hL _ _ (hL' 0) (hL' 1)
    change discrepancy B s e = _ at hd
    rw [hs, bit_inv, bit_inv, ZMod.neg_eq_self_mod_two, ZMod.neg_eq_self_mod_two] at hd
    have hbit := sub_eq_zero.mp hd.symm
    have hEq : a (r y) = a ⟨x, hx⟩ := by
      apply ULift.ext
      apply Lines.signBitEquiv.1.injective
      have hzero : edgePath e 0 = x := by rw [he]; exact γ.source
      have hone : edgePath e 1 = y.val := by rw [he]; exact γ.target
      exact (congrArg (fun z : c.baseSet => signBit (a z).down) (Subtype.ext hone)).symm.trans
        (hbit.trans (congrArg (fun z : c.baseSet => signBit (a z).down) (Subtype.ext hzero)))
    exact (congrArg (B.action.act (c.section (r y))) hEq.symm).trans (ha (r y)).symm
  rw [← hW.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hxW⟩)]
  exact hf.continuousAt.congr (Filter.Eventually.of_forall heq)

/-- A zero edge-discrepancy class gives a continuous global unit section. -/
theorem exists_section_of_w1_eq_zero [LocallyPathConnectedSpace X]
    (B : SignBundle X P) (h : w1 B = 0) : Nonempty (PrincipalSection B) := by
  obtain ⟨s, hs⟩ := zero_discrepancy B h
  exact ⟨⟨s.vector, s.over, continuous_of_zero_discrepancy B s hs⟩⟩

end Kernel


section Trivialization

open Topology
variable {X P Q : Type u} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]

private def sectionCoordinates (B : SignBundle X P) (s : PrincipalSection B) :
    P ≃ₜ X × ULift.{u} Sign := by
  let a (p : P) := fiberSign B (s.toFun (B.proj p)) p (s.right_inv _).symm
  have ha (p : P) : p = B.action.act (s.toFun (B.proj p)) (a p) := fiberSign_spec B _ _ _
  refine ⟨⟨fun p => (B.proj p, a p), fun z => B.action.act (s.toFun z.1) z.2, ?_, ?_⟩, ?_, ?_⟩
  · exact fun p => (ha p).symm
  · intro z
    have h : B.proj (B.action.act (s.toFun z.1) z.2) = z.1 :=
      (B.proj_act _ _).trans (s.right_inv _)
    refine Prod.ext h (action_injective B (s.toFun z.1) ?_)
    have e := ha (B.action.act (s.toFun z.1) z.2)
    rw [h] at e
    exact e.symm
  · refine B.continuous_proj.prodMk ?_
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨c, _, hp⟩ := B.covers (B.proj p)
    let V := B.proj ⁻¹' c.baseSet
    have hV : IsOpen V := c.isOpen_baseSet.preimage B.continuous_proj
    let f (q : V) : V := ⟨s.toFun (B.proj q.val), by
      change B.proj (s.toFun (B.proj q.val)) ∈ c.baseSet
      rw [s.right_inv]
      exact q.property⟩
    have hf : Continuous f :=
      (s.continuous_toFun.comp (B.continuous_proj.comp continuous_subtype_val)).subtype_mk _
    let k (q : V) := (c.trivialization (f q)).2⁻¹ * (c.trivialization q).2
    have hk : Continuous k :=
      ((continuous_snd.comp (c.trivialization.continuous.comp hf)).inv).mul
        (continuous_snd.comp c.trivialization.continuous)
    have he (q : V) : k q = a q.val := by
      have hmem : B.proj (B.action.act (f q).val (a q.val)) ∈ c.baseSet := by
        change B.proj (B.action.act (s.toFun (B.proj q.val)) (a q.val)) ∈ c.baseSet
        rw [← ha]
        exact q.property
      have h := c.equivariant (f q) (a q.val) hmem
      have hq : (⟨B.action.act (f q).val (a q.val), hmem⟩ : V) = q := Subtype.ext (ha q.val).symm
      rw [hq] at h
      change (c.trivialization (f q)).2⁻¹ * (c.trivialization q).2 = a q.val
      rw [h, inv_mul_cancel_left]
    exact (hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, hp⟩)).mp
      (hk.continuousAt.congr (Filter.Eventually.of_forall he))
  · exact B.continuous_action.comp ((s.continuous_toFun.comp continuous_fst).prodMk continuous_snd)

private theorem isoOfSections (B : SignBundle X P) (D : SignBundle X Q)
    (s : PrincipalSection B) (t : PrincipalSection D) : Nonempty (PrincipalIso B D) := by
  let e := sectionCoordinates B s
  let f := sectionCoordinates D t
  refine ⟨⟨e.trans f.symm, ?_, ?_⟩⟩
  · intro p
    simp only [e, f, Homeomorph.trans_apply, sectionCoordinates]
    exact (D.proj_act _ _).trans (t.right_inv _)
  · intro p g
    have he (q : P) : q = B.action.act (s.toFun (B.proj q)) (e q).2 := by
      simp only [e, sectionCoordinates]
      exact fiberSign_spec B _ _ (s.right_inv _).symm
    have ha : (e (B.action.act p g)).2 = (e p).2 * g := by
      apply action_injective B (s.toFun (B.proj p))
      rw [← B.action.act_mul, ← he p]
      exact (congrArg (fun x => B.action.act (s.toFun x) (e (B.action.act p g)).2)
        (B.proj_act p g).symm).trans (he _).symm
    simp only [Homeomorph.trans_apply]
    unfold f sectionCoordinates
    change D.action.act (t.toFun (B.proj (B.action.act p g))) (e (B.action.act p g)).2 =
      D.action.act (D.action.act (t.toFun (B.proj p)) (e p).2) g
    rw [ha, B.proj_act, D.action.act_mul]

end Trivialization


section Realization

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open P202Specs.CohomologyPairs P202Specs.UniversalCoefficientsCohomology
open Geo0702.CoverComplex.Spec (AbsolutePair supported SmallSimplex)
open Geo0702.SmallCochains.Spec (smallAbsoluteDual integerGrading generator)

open private pullback_simplexValue from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology
open private cochain_value edge_postcomp edge_loopSimplex edge_face_vertex from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass

variable {X : Type u} [TopologicalSpace X]

private theorem small_cochains_agree {J : Type v} [LinearOrder J]
    (U : OpenCover (TopCat.of X) J)
    (a b : Algebraic.cycles (Ordinary X) 1)
    (h : ∀ e : SmallSimplex (AbsolutePair (TopCat.of X)) U 1,
      value (TopCat.of X) 1 a.val e.val = value (TopCat.of X) 1 b.val e.val) :
    cycleClass F₂ (Ordinary X) 1 a = cycleClass F₂ (Ordinary X) 1 b := by
  obtain ⟨E, hE, hv⟩ := Geo0702.SmallCochains.compareAbsolute F₂ (TopCat.of X) J U
  let D := smallAbsoluteDual F₂ U
  let j := D.extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 1 = (1 : ℤ) from rfl)
  have hEq : E.hom.f 1 a.val = E.hom.f 1 b.val := by
    apply (ModuleCat.mono_iff_injective j.hom).mp inferInstance
    change (show (P202Specs.SmallChainHomology.smallComplex F₂ U).X 1 →ₗ[F₂] F₂
        from j.hom (E.hom.f 1 a.val)) =
      (show (P202Specs.SmallChainHomology.smallComplex F₂ U).X 1 →ₗ[F₂] F₂
        from j.hom (E.hom.f 1 b.val))
    apply (P202.SmallChainEquivalence.smallBasis F₂ U 1).ext
    intro s
    exact (hv 1 a.val s).trans ((h s).trans (hv 1 b.val s).symm)
  letI := hE 1
  apply (ModuleCat.mono_iff_injective (homologyMap E.hom 1)).mp inferInstance
  rw [P202.UniversalCoefficientsCohomology.cycleClass_map,
    P202.UniversalCoefficientsCohomology.cycleClass_map]
  exact congrArg (cycleClass F₂ _ 1) (Subtype.ext hEq)

private theorem contractibleH1 [ContractibleSpace X] : Subsingleton (H1 X) := by
  letI : Nonempty (TopCat.of X) := inferInstanceAs (Nonempty X)
  letI : ContractibleSpace (TopCat.of X) := inferInstanceAs (ContractibleSpace X)
  have hz : IsZero (P202Specs.SingularChains.homology F₂ F₂ (TopCat.of X) 1) :=
    (P202.SingularDegreeZero.reducedPositiveIso F₂ F₂ (TopCat.of X) 1 (by decide)).isZero_iff.mp
      (P202.PrismHomotopy.contractible F₂ F₂ (TopCat.of X) 1)
  letI := ModuleCat.subsingleton_of_isZero hz
  let E := P202Specs.UniversalCoefficients.evaluation F₂ F₂
    (ordinaryComplex F₂ F₂ (TopCat.of X)) 1
  have he := (P202.UniversalCoefficients.evaluation_bijective F₂
    (ordinaryComplex F₂ F₂ (TopCat.of X)) 1).injective
  exact ⟨fun x y => he (Subsingleton.elim _ _)⟩

private theorem edgePath_injective : Function.Injective (edgePath (M := X)) := by
  intro e d h
  apply (simplexEquiv (TopCat.of X) 1).injective
  ext t
  obtain ⟨r, rfl⟩ := Convexity.StdSimplex.homeomorphI.symm.surjective t
  exact DFunLike.congr_fun h r

-- A restricted cocycle has a primitive because the cover member is contractible.
private theorem localPotential (V : Set X) [ContractibleSpace V]
    (a : Algebraic.cycles (Ordinary X) 1) :
    ∃ b : V → F₂, ∀ (e : Simplex (TopCat.of X) 1) (he : ∀ t, edgePath e t ∈ V),
      value (TopCat.of X) 1 a.val e = b ⟨edgePath e 1, he 1⟩ - b ⟨edgePath e 0, he 0⟩ := by
  let f : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let F := (ordinaryCochainFunctor F₂ F₂).map (TopCat.ofHom f).op
  let a' := Algebraic.cyclesMap F 1 a
  letI := contractibleH1 (X := V)
  obtain ⟨q, hq⟩ := coboundary_of_zero a' (Subsingleton.elim _ _)
  let b (x : V) := value (TopCat.of V) 0 q (pointSimplex x)
  refine ⟨b, fun e he => ?_⟩
  let l : C(unitInterval, V) := ⟨fun t => ⟨edgePath e t, he t⟩,
    (edgePath e).continuous.subtype_mk he⟩
  let e' := loopSimplex l
  have he' : edgePath e' = l := edge_loopSimplex _
  have hmap : ((TopCat.toSSet.map (TopCat.ofHom f)).app _ e') = e := by
    apply edgePath_injective
    rw [edge_postcomp, he']
    rfl
  have h := congrArg (fun z => value (TopCat.of V) 1 z e') hq
  change value (TopCat.of V) 1 ((Ordinary V).d 0 1 q) e' =
    value (TopCat.of V) 1 (F.f 1 a.val) e' at h
  have hf := pullback_simplexValue (TopCat.ofHom f) 1 a.val e'
  change value (TopCat.of V) 1 (F.f 1 a.val) e' =
    value (TopCat.of X) 1 a.val ((TopCat.toSSet.map (TopCat.ofHom f)).app _ e') at hf
  rw [hmap] at hf
  have hface (i : Fin 2) : face i e' = pointSimplex (edgePath e' (if i = 0 then 1 else 0)) := by
    rw [← edge_face_vertex]
    exact (pointSimplex_vertex _).symm
  rw [boundary_value, hf, hface 0, hface 1] at h
  simpa [b, he', l] using h.symm

end Realization


section RealizeClass

open private edge_loopSimplex discrepancy_from_lift class_eq cocycleOf cochain_value
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass

open CategoryTheory HomologicalComplex
open P202Specs.UniversalCoefficientsCohomology
open Geo0702.CoverComplex.Spec (AbsolutePair SmallSimplex)

variable {X : Type u} [TopologicalSpace X] {J : Type v} [LinearOrder J]

private def bitSign (b : F₂) : Sign :=
  Lines.signEquiv.val.symm (Multiplicative.ofAdd b)

private theorem bitSign_bit (b : F₂) : signBit (bitSign b) = b := by
  rw [← Lines.signEquiv.property]
  exact congrArg Multiplicative.toAdd (Lines.signEquiv.val.apply_symm_apply _)

private theorem bitSign_mul (x y : F₂) : bitSign x * bitSign y = bitSign (x + y) :=
  (map_mul Lines.signEquiv.val.symm (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)).symm

private theorem potentials (U : OpenCover (TopCat.of X) J) (hU : GoodCover U)
    (a : Algebraic.cycles (Ordinary X) 1) :
    ∃ b : (i : J) → U.sets i → F₂,
      ∀ i (e : Simplex (TopCat.of X) 1) (he : ∀ t, edgePath e t ∈ U.sets i),
        value (TopCat.of X) 1 a.val e =
          b i ⟨edgePath e 1, he 1⟩ - b i ⟨edgePath e 0, he 0⟩ := by
  classical
  have h (i : J) : ∃ b : U.sets i → F₂, ∀ e (he : ∀ t, edgePath e t ∈ U.sets i),
      value (TopCat.of X) 1 a.val e =
        b ⟨edgePath e 1, he 1⟩ - b ⟨edgePath e 0, he 0⟩ := by
    by_cases hi : (U.sets i).Nonempty
    · letI := contractible_member hU i hi
      exact localPotential (U.sets i) a
    · exact ⟨fun _ => 0, fun e he => (hi ⟨edgePath e 0, he 0⟩).elim⟩
  choose b hb using h
  exact ⟨b, hb⟩

private def transitionsOfPotentials (U : OpenCover (TopCat.of X) J) (hU : GoodCover U)
    (a : Algebraic.cycles (Ordinary X) 1) (b : (i : J) → U.sets i → F₂)
    (hb : ∀ i (e : Simplex (TopCat.of X) 1) (he : ∀ t, edgePath e t ∈ U.sets i),
        value (TopCat.of X) 1 a.val e =
          b i ⟨edgePath e 1, he 1⟩ - b i ⟨edgePath e 0, he 0⟩) :
    RealMetricLine X J := by
  classical
  let g (i j : J) (x : X) : Sign :=
    if h : x ∈ U.sets i ∩ U.sets j then bitSign (b i ⟨x, h.1⟩ - b j ⟨x, h.2⟩) else 1
  have hg (i j : J) (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) :
      g i j x = bitSign (b i ⟨x, hi⟩ - b j ⟨x, hj⟩) := dite_eq_left ⟨hi, hj⟩
  refine ⟨U.sets, U.isOpen, U.covers, g, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : (U.sets i ∩ U.sets j).Nonempty
    · letI := contractible_overlap hU i j h
      let x : ↥(U.sets i ∩ U.sets j) := ⟨h.choose, h.choose_spec⟩
      apply (continuousOn_const (c := g i j x.val)).congr
      intro y hy
      obtain ⟨p⟩ := PathConnectedSpace.joined x (⟨y, hy⟩ : ↥(U.sets i ∩ U.sets j))
      let l : C(unitInterval, X) := ⟨fun r => (p r).val,
        continuous_subtype_val.comp p.continuous⟩
      let e := loopSimplex l
      have he : edgePath e = l := edge_loopSimplex l
      have hi (r : unitInterval) : edgePath e r ∈ U.sets i := by rw [he]; exact (p r).property.1
      have hj (r : unitInterval) : edgePath e r ∈ U.sets j := by rw [he]; exact (p r).property.2
      have hdiff := (hb i e hi).symm.trans (hb j e hj)
      have h0 : edgePath e 0 = x.val := by rw [he]; exact congrArg Subtype.val p.source
      have h1 : edgePath e 1 = y := by rw [he]; exact congrArg Subtype.val p.target
      have hbi0 : (⟨edgePath e 0, hi 0⟩ : U.sets i) = ⟨x.val, x.property.1⟩ := Subtype.ext h0
      have hbj0 : (⟨edgePath e 0, hj 0⟩ : U.sets j) = ⟨x.val, x.property.2⟩ := Subtype.ext h0
      have hbi1 : (⟨edgePath e 1, hi 1⟩ : U.sets i) = ⟨y, hy.1⟩ := Subtype.ext h1
      have hbj1 : (⟨edgePath e 1, hj 1⟩ : U.sets j) = ⟨y, hy.2⟩ := Subtype.ext h1
      rw [hbi0, hbj0, hbi1, hbj1] at hdiff
      rw [hg i j y hy.1 hy.2, hg i j x.val x.property.1 x.property.2]
      apply congrArg bitSign
      exact (sub_eq_sub_iff_sub_eq_sub).mp hdiff
    · intro x hx
      exact (h ⟨x, hx⟩).elim
  · intro i x h
    rw [hg i i x h h, sub_self]
    exact map_one Lines.signEquiv.val.symm
  · intro i j k x hi hj hk
    rw [hg i j x hi hj, hg j k x hj hk, hg i k x hi hk, bitSign_mul, sub_add_sub_cancel]

-- Glue the differences of the local primitives. The trivial-frame sections
-- multiplied by those primitives give a single pointwise choice of unit vectors.
private theorem realize_class (U : OpenCover (TopCat.of X) J) (hU : GoodCover U)
    (z : H1 X) :
    ∃ B : PrincipalObject (ULift.{u} Sign) X, principalClass (Quot.mk _ B) = z := by
  let E := quotientHomologyEquiv F₂ (Ordinary X) 1
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (E z)
  have haz : cycleClass F₂ (Ordinary X) 1 a = z := E.injective (by
    change E (E.symm _) = E z
    rw [LinearEquiv.apply_symm_apply]
    exact ha)
  obtain ⟨b, hb⟩ := potentials U hU a
  let T := transitionsOfPotentials U hU a b hb
  have hT (i j : J) (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) :
      T.g i j x = bitSign (b i ⟨x, hi⟩ - b j ⟨x, hj⟩) := by
    classical
    unfold T transitionsOfPotentials
    exact dite_eq_left ⟨hi, hj⟩
  let frame := Lines.realizeFrames (liftTransitions T)
  let B := frame.val
  obtain ⟨_, _, c, _, hbase, _, ht⟩ := frame.property
  let k (x : X) : J := (U.covers x).choose
  let hki (x : X) : x ∈ U.sets (k x) := (U.covers x).choose_spec
  let σ (i : J) (x : U.sets i) := (c i).section ⟨x.val, (hbase i).symm ▸ x.property⟩
  have hσ (i : J) (x : U.sets i) : B.proj (σ i x) = x.val := (c i).section_proj _
  have hσc (i : J) : Continuous (σ i) := (Geo0702.continuous_chartSection (c i)).comp
    (continuous_subtype_val.subtype_mk _)
  have changeSection (i j : J) (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) :
      σ j ⟨x, hj⟩ =
        B.action.act (σ i ⟨x, hi⟩) (ULift.up (bitSign (b i ⟨x, hi⟩ - b j ⟨x, hj⟩))) := by
    have hi' : x ∈ (c i).baseSet := (hbase i).symm ▸ hi
    have hj' : x ∈ (c j).baseSet := (hbase j).symm ▸ hj
    have h := Geo0702.sectionTransition B (c i) (c j) ⟨x, hi', hj'⟩
    rw [ht i j x hi' hj'] at h
    change σ j ⟨x, hj⟩ =
      B.action.act (σ i ⟨x, hi⟩) (ULift.up (T.g i j x)) at h
    exact h.trans (congrArg (fun g => B.action.act (σ i ⟨x, hi⟩) (ULift.up g)) (hT i j x hi hj))
  let s : UnitVectorChoice B :=
    ⟨fun x => B.action.act (σ (k x) ⟨x, hki x⟩) (ULift.up (bitSign (b (k x) ⟨x, hki x⟩))),
      fun x => (B.proj_act _ _).trans (hσ _ _)⟩
  have hvec (i : J) (x : U.sets i) :
      s.vector x = B.action.act (σ i x) (ULift.up (bitSign (b i x))) := by
    change B.action.act (σ (k x.val) ⟨x.val, hki x.val⟩) _ = _
    rw [changeSection i (k x.val) x.val x.property (hki x.val), B.action.act_mul]
    congr 1
    apply ULift.ext
    change bitSign (b i x - b (k x.val) ⟨x.val, hki x.val⟩) *
      bitSign (b (k x.val) ⟨x.val, hki x.val⟩) = bitSign (b i x)
    rw [bitSign_mul, sub_add_cancel]
  let O : PrincipalObject (ULift.{u} Sign) X :=
    ⟨(frameCore (liftTransitions T)).TotalSpace, (frameCore (liftTransitions T)).toTopologicalSpace, B⟩
  refine ⟨O, ?_⟩
  change w1 B = z
  rw [← haz, ← OrientationClass.choiceIndependent B s]
  have hc := class_eq B s
  change classFromChoice B s = cycleClass F₂ (Ordinary X) 1 (cocycleOf B s) at hc
  rw [hc]
  apply small_cochains_agree U
  intro e
  obtain ⟨i, hi⟩ := e.property
  have he (r : unitInterval) : edgePath e.val r ∈ U.sets i :=
    hi ⟨Convexity.StdSimplex.homeomorphI.symm r, rfl⟩
  let L : C(unitInterval, (frameCore (liftTransitions T)).TotalSpace) :=
    ⟨fun r => σ i ⟨edgePath e.val r, he r⟩,
      (hσc i).comp ((edgePath e.val).continuous.subtype_mk he)⟩
  have hL : B.proj ∘ L = edgePath e.val := funext fun r => hσ i _
  have hL' (r : unitInterval) : L r = B.action.act (s.vector (edgePath e.val r))
      (ULift.up (bitSign (b i ⟨edgePath e.val r, he r⟩)))⁻¹ := by
    rw [hvec i ⟨edgePath e.val r, he r⟩, B.action.act_mul, mul_inv_cancel, B.action.act_one]
    rfl
  have hd := discrepancy_from_lift B s e.val L hL _ _ (hL' 0) (hL' 1)
  rw [bit_inv, bit_inv, ZMod.neg_eq_self_mod_two, ZMod.neg_eq_self_mod_two] at hd
  exact (cochain_value B s e.val).trans (hd.trans (by simpa only [bitSign_bit] using (hb i e.val he).symm))

end RealizeClass

section Classification

variable {X : Type u} [TopologicalSpace X]

private theorem topologicalClassification_of_surjective [LocallyPathConnectedSpace X]
    (hsurj : Function.Surjective (principalClass (X := X))) :
    ∃ (_ : CommGroup (RealClasses X))
      (e : RealClasses X ≃* Multiplicative (H1 X))
      (p : RealClasses X ≃ SignCover X),
      (∀ T V : Presentation (ContinuousRegularity (G := Sign) (X := X)), ∃ h,
        (Quot.mk _ T : RealClasses X) * Quot.mk _ V =
          Quot.mk _ ⟨reindex (tensor T.val V.val), h⟩) ∧
      ∀ (T : Presentation (ContinuousRegularity (G := Sign) (X := X)))
        (B : PrincipalObject (ULift.{u} Sign) X),
        letI := B.topology
        Presents T.val B.bundle →
          p (Quot.mk _ T) = Quot.mk _ B ∧
            e (Quot.mk _ T) = Multiplicative.ofAdd (w1 B.bundle) := by
  obtain ⟨g, _, hmul, _⟩ := LineBundles.topologicalGroup (X := X) (K := ℝ)
  letI := g
  obtain ⟨p, hp⟩ := LineBundles.topologicalEquivalence (X := X) (K := ℝ)
  let f : RealClasses X → Multiplicative (H1 X) := fun x =>
    Multiplicative.ofAdd (principalClass (p x))
  have hframe (T : Presentation (ContinuousRegularity (G := Sign) (X := X))) :
      p (Quot.mk _ T) = Quot.mk _ (realizedFrame T.val) := by
    rw [equal_reindexClass T (reindex T.val).continuousOn_g]
    exact hp _ _ (realizedFrame_presents T.val)
  have hf (q r : RealClasses X) : f (q * r) = f q * f r := by
    induction q using Quot.ind with
    | _ T =>
      induction r using Quot.ind with
      | _ V =>
        obtain ⟨h, hh⟩ := hmul T V
        change Multiplicative.ofAdd (principalClass (p (_ * _))) =
          Multiplicative.ofAdd (principalClass (p _ ) + principalClass (p _))
        rw [hh, hframe T, hframe V, hp _ _ (realizedFrame_presents (tensor T.val V.val))]
        exact congrArg Multiplicative.ofAdd (frameClass_mul T.val V.val)
  let m := MonoidHom.mk' f hf
  have hzero (q : RealClasses X) (hq : f q = 1) : q = 1 := by
    apply p.injective
    obtain ⟨B, hB⟩ := Quot.exists_rep (p q)
    obtain ⟨D, hD⟩ := Quot.exists_rep (p 1)
    letI := B.topology
    letI := D.topology
    have hb : w1 B.bundle = 0 := by
      change Multiplicative.ofAdd (principalClass (p q)) = 1 at hq
      rw [← hB] at hq
      exact congrArg Multiplicative.toAdd hq
    have hd : w1 D.bundle = 0 := by
      have hh : f 1 = 1 := m.map_one
      change Multiplicative.ofAdd (principalClass (p 1)) = 1 at hh
      rw [← hD] at hh
      exact congrArg Multiplicative.toAdd hh
    obtain ⟨s⟩ := exists_section_of_w1_eq_zero B.bundle hb
    obtain ⟨t⟩ := exists_section_of_w1_eq_zero D.bundle hd
    rw [← hB, ← hD]
    exact Quot.sound (isoOfSections B.bundle D.bundle s t)
  have hfinj : Function.Injective f := by
    intro q r h
    apply div_eq_one.mp
    apply hzero
    change m (q / r) = 1
    rw [map_div, div_eq_one]
    exact h
  have hfb : Function.Bijective f := ⟨hfinj, hsurj.comp p.surjective⟩
  refine ⟨g, { Equiv.ofBijective f hfb with map_mul' := hf }, p, hmul, ?_⟩
  intro T B hB
  exact ⟨hp T B hB, congrArg (fun q => Multiplicative.ofAdd (principalClass q)) (hp T B hB)⟩

theorem topologicalClassification : TopologicalClassification.{u,v} := by
  intro X _ _ _ J _ U hU
  apply topologicalClassification_of_surjective
  intro z
  obtain ⟨B, hB⟩ := realize_class U hU z
  exact ⟨Quot.mk _ B, hB⟩

end Classification


section SmoothClassification

open _root_.SmoothManifolds (exists_openSubset_smoothManifold)

open private regular_iff_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LineBundles
open private smooth_pair smooth_comp smooth_restrict smooth_of_restrictions
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

theorem smoothLifts : SmoothLifts.{u} := by
  intro X Y P _ _ _ n m a b S R L H B f hf s hs
  have hs' (y : Y) : B.proj (s y) = f y := congrFun hs y
  let V (i : ↥B.charts) := f ⁻¹' i.val.baseSet
  have hV (i : ↥B.charts) : IsOpen (V i) :=
    i.val.isOpen_baseSet.preimage (continuous_iff_continuousAt.mpr fun y => (hf y).1)
  apply smooth_of_restrictions V hV (fun y => ?_) (s : Y → P)
  · intro i
    let c := i.val
    let C := openManifold S c.baseSet c.isOpen_baseSet
    let D := openManifold R (V i) (hV i)
    let hP := c.isOpen_baseSet.preimage B.continuous_proj
    let E := openManifold B.totalManifold (B.proj ⁻¹' c.baseSet) hP
    let F (y : V i) : c.baseSet := ⟨f y.val, y.property⟩
    let A (y : V i) : B.proj ⁻¹' c.baseSet :=
      ⟨s y.val, by
        change B.proj (s y.val) ∈ c.baseSet
        rw [hs']
        exact y.property⟩
    let g (y : V i) : ULift.{u} Sign := (c.trivialization (A y)).2
    have hg : Continuous g := continuous_snd.comp
      (c.trivialization.continuous.comp ((s.continuous.comp continuous_subtype_val).subtype_mk _))
    have hg' : IsSmoothMap D L g := by
      apply (regular_iff_smooth L (fun T U hU q => Lines.signOverlapSmooth T L U hU q)
        D (fun y => (g y).down)).mp
      exact (signRegular_iff D isOpen_univ _).mpr (Homeomorph.ulift.continuous.comp hg).continuousOn
    obtain ⟨prod, _, hprod⟩ := B.smooth_charts c i.property
    have hF : IsSmoothMap D C F := smooth_restrict (hV i) c.isOpen_baseSet f hf (fun _ h => h)
    have hp : IsSmoothMap D prod.manifold (fun y => (F y, g y)) :=
      smooth_pair prod F g hF hg'
    have hinc : IsSmoothMap E B.totalManifold Subtype.val :=
      (exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
    have hsm := smooth_comp hp (smooth_comp hprod hinc)
    have hprodEq (y : V i) : (F y, g y) = c.trivialization (A y) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      exact (hs' y.val).symm.trans (c.over_base (A y)).symm
    convert hsm using 1
    funext y
    rw [hprodEq, Homeomorph.symm_apply_apply]
  · obtain ⟨c, hc, hy⟩ := B.covers (f y)
    exact ⟨⟨c, hc⟩, hy⟩

theorem smoothPrincipalClassification : SmoothPrincipalClassification.{u,v} := by
  intro X _ n a S L H I _ U hU
  letI := S.topologicalManifold.hausdorff
  letI := S.topologicalManifold.secondCountable
  letI := _root_.SmoothManifolds.TopologicalManifold.regularSpace S.topologicalManifold
  letI := _root_.SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  letI : TopologicalSpace.MetrizableSpace X := inferInstance
  obtain ⟨gT, eT, pT, hmulT, heT⟩ := topologicalClassification U hU
  letI := gT
  obtain ⟨gS, _, hmulS, _⟩ := LineBundles.smoothGroup (K := ℝ) S
  letI := gS
  obtain ⟨eF, heF⟩ := smoothForgetClassification S
  obtain ⟨pS, hpS⟩ := LineBundles.smoothEquivalence S L H
    (fun V hV f => Lines.signOverlapSmooth S L V hV f)
  have hFmul (x y : Classes (SmoothRegularity (K := ℝ) S)) :
      eF (x * y) = eF x * eF y := by
    induction x using Quot.ind with
    | _ T =>
      induction y using Quot.ind with
      | _ V =>
        obtain ⟨ht, ht'⟩ := heF T
        obtain ⟨hv, hv'⟩ := heF V
        obtain ⟨hs, eqs⟩ := hmulS T V
        obtain ⟨hc, eqc⟩ := hmulT ⟨T.val, ht⟩ ⟨V.val, hv⟩
        obtain ⟨_, he⟩ := heF ⟨reindex (tensor T.val V.val), hs⟩
        rw [eqs, he, ht', hv', eqc]
  refine ⟨gS, { eF.trans eT.toEquiv with map_mul' := fun x y => ?_ }, pS, hmulS, ?_⟩
  · change eT (eF (x * y)) = eT (eF x) * eT (eF y)
    rw [hFmul, map_mul]
  · intro T B hB
    obtain ⟨h, he⟩ := heF T
    refine ⟨hpS T B hB, ?_⟩
    change eT (eF (Quot.mk _ T)) = _
    rw [he]
    exact (heT ⟨T.val, h⟩ B.forget hB).2

end SmoothClassification

end Geo0702.Spin.SignBundles
