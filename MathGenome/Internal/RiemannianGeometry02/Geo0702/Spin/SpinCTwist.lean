import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCTwist
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Twisting

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Geo0702.Spin.SpinCTwist

open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Spin.SpinCLift
open Specs.Geo0702.Spin.Twisting Specs.Geo0702.Spin.SpinCTwist
open _root_.SmoothManifolds (ModelKind manifoldContDiffAt_iff_oneChart
  manifoldContDiffAt_comp manifoldContDiffAt_congr)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.LieBracketData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.LieBrackets (constant_smooth)
open Set Function Topology Filter
open scoped Manifold ContDiff Topology

open private chartPoint smooth_chartPoint action_free divide act_divide continuous_divide
  smooth_divide_along smooth_mul contract_divide from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence
open private smooth_to_open smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private continuous_det chart_mem_of_maximalExtension from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCLift
open private topology_instances cayleyManifold from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCGroup

universe u v

theorem determinantOnCircle : determinantOnCircleType.{u} := by
  intro n z
  rfl

private theorem centralKernel {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n) :
    CentralKernel (centralCircle.{u} n) (frameProjection hn e) := by
  obtain ⟨_, _, _, he, hk, hc⟩ := Geo0702.Spin.SpinCGroup.circleKernel n hn
  let := (topology_instances hn).2.2
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro z g
    exact congrArg ULift.up (hc z.down g.down)
  · exact Homeomorph.ulift.symm.isEmbedding.comp (he.comp Homeomorph.ulift.isEmbedding)
  · intro g
    constructor
    · intro h
      have h' : SpinCSpec.projection n hn g.down = 1 :=
        e.val.injective ((congrArg ULift.down h).trans (map_one e.val).symm)
      obtain ⟨z, hz⟩ := (hk g.down).mp h'
      exact ⟨⟨z⟩, congrArg ULift.up hz⟩
    · rintro ⟨z, rfl⟩
      have hz := (hk (SpinCSpec.circle n z.down)).mpr ⟨_, rfl⟩
      exact congrArg ULift.up ((congrArg e.val hz).trans (map_one e.val))

private theorem projectionLocallySplit {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n) :
    LocallySplit (frameProjection.{u} hn e) := by
  intro g
  obtain ⟨s, hs⟩ := Geo0702.Spin.q_surjective n hn (e.val.symm g.down)
  have hs' : SpinCoverSpec.frameCover hn e.val s = g.down := by
    change e.val (SpinActionSpec.q n hn s) = g.down
    rw [hs, e.val.apply_symm_apply]
  obtain ⟨U, V, a, b, hU, hg, hV, hz, ha, hb, _, _, _, _, hr⟩ :=
    Geo0702.Spin.SpinCGroup.productBranches n hn e.val e.property s 1
  refine ⟨ULift.down ⁻¹' U, hU.preimage continuous_uliftDown, (show g.down ∈ U by rwa [hs'] at hg),
    fun x => ⟨SpinCSpec.classOf n (a x.val.down, b 1)⟩, ?_, ?_⟩
  · have h := continuousOn_iff_continuous_domRestrict.mp ha
    exact continuous_uliftUp.comp
      ((QuotientGroup.continuous_mk (N := SpinCSpec.diagonal n)).comp
        ((h.comp ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk
          (fun x => x.property))).prodMk continuous_const))
  · intro x
    exact congrArg (fun p : SpinCoverSpec.MatrixGroup.SO n × Circle => ULift.up p.1)
      (hr (x.val.down, 1) ⟨x.property, by simpa using hz⟩)

theorem twistingTorsor : Specs.Geo0702.Spin.SpinCTwist.twistingTorsorType.{u} := by
  intro Y P _ _ n hn e P₀
  obtain ⟨g, act, hm, ht, _, hu⟩ :=
    Geo0702.Spin.Twisting.twistingTorsor (P₀ := P₀) (centralCircle n)
      (centralKernel hn e) (projectionLocallySplit hn e)
  exact ⟨g, act, hm, Geo0702.Spin.Twisting.twistBundle (centralCircle n) (centralKernel hn e), ht, hu⟩

section Comparison

variable {Y Q E : Type u} [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace E]
  {n : ℕ} {J : Type v}
  (B : PrincipalBundle (SpinCGroup.{u} n) Y Q) (D : PrincipalBundle UnitGroup.{u} Y E)
  (A : PrincipalBundle (SpinCGroup.{u} n) Y (ContractTotal (centralCircle n) B D))
  (hA : IsContract (centralCircle n) B D A)
  (T : HermitianLine Y (↥B.charts)) (L : HermitianLine Y J) (T' : HermitianLine Y (↥A.charts))
  (hT : DeterminantPresentation B T) (hT' : DeterminantPresentation A T')
  (c : J → PrincipalChart D.proj D.action)
  (hc : ∀ i, (c i).baseSet = L.baseSet i)

private abbrev tensorLine {B : PrincipalBundle (SpinCGroup.{u} n) Y Q}
    (T : HermitianLine Y (↥B.charts)) (L : HermitianLine Y J) := tensor T (tensor L L)

private abbrev sectionPair (i : ↥B.charts × (J × J))
    (x : (tensorLine T L).baseSet i) : FibrePairs B.proj D.proj :=
  let xb : i.1.val.baseSet := ⟨x.val, congrFun hT.1 i.1 ▸ x.property.1⟩
  let xd : (c i.2.1).baseSet := ⟨x.val, hc _ ▸ x.property.2.1⟩
  ⟨(i.1.val.section xb, Specs.Geo0702.Core.Principal.PrincipalChart.section (c i.2.1) xd),
    (i.1.val.section_proj xb).trans ((c i.2.1).section_proj xd).symm⟩

private theorem sectionPair_proj (i : ↥B.charts × (J × J))
    (x : (tensorLine T L).baseSet i) :
    B.proj (sectionPair B D T L hT c hc i x).val.1 = x.val :=
  i.1.val.section_proj ⟨x.val, congrFun hT.1 i.1 ▸ x.property.1⟩

private abbrev comparison (j : ↥A.charts) (i : ↥B.charts × (J × J))
    (x : ↥((tensorLine T L).baseSet i ∩ T'.baseSet j)) :
    FibrePairs A.proj A.proj :=
  let p := sectionPair B D T L hT c hc i ⟨x.val, x.property.1⟩
  let xj : j.val.baseSet := ⟨x.val, congrFun hT'.1 j ▸ x.property.2⟩
  ⟨(j.val.section xj, contractMk (centralCircle n) B D p),
    (j.val.section_proj xj).trans ((hA.1 p).trans (sectionPair_proj B D T L hT c hc i _)).symm⟩

private theorem continuous_chartSection {G X : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] {C : PrincipalBundle G Y X} (q : PrincipalChart C.proj C.action) :
    Continuous (Specs.Geo0702.Core.Principal.PrincipalChart.section q) :=
  continuous_subtype_val.comp (q.trivialization.symm.continuous.comp
    (continuous_id.prodMk continuous_const))

private theorem comparison_continuous (j : ↥A.charts) (i : ↥B.charts × (J × J)) :
    Continuous (comparison B D A hA T L T' hT hT' c hc j i) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (continuous_chartSection j.val).comp (continuous_subtype_val.subtype_mk _)
  · have hb : Continuous (fun x : ↥((tensorLine T L).baseSet i ∩ T'.baseSet j) =>
        (⟨x.val, congrFun hT.1 i.1 ▸ x.property.1.1⟩ : i.1.val.baseSet)) :=
      continuous_subtype_val.subtype_mk _
    have hd : Continuous (fun x : ↥((tensorLine T L).baseSet i ∩ T'.baseSet j) =>
        (⟨x.val, hc _ ▸ x.property.1.2.1⟩ : (c i.2.1).baseSet)) :=
      continuous_subtype_val.subtype_mk _
    exact continuous_quotient_mk'.comp
      ((((continuous_chartSection i.1.val).comp hb).prodMk
        ((continuous_chartSection (c i.2.1)).comp hd)).subtype_mk _)

private theorem section_divide {G X : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] (C : PrincipalBundle G Y X) (i j : PrincipalChart C.proj C.action)
    (x : ↥(i.baseSet ∩ j.baseSet)) :
    divide C ⟨(Specs.Geo0702.Core.Principal.PrincipalChart.section i ⟨x.val, x.property.1⟩, Specs.Geo0702.Core.Principal.PrincipalChart.section j ⟨x.val, x.property.2⟩),
      (i.section_proj ⟨x.val, x.property.1⟩).trans (j.section_proj ⟨x.val, x.property.2⟩).symm⟩ = Specs.Geo0702.Core.Principal.PrincipalChart.transition i j x := by
  apply action_free C
  exact (act_divide C _).trans (Geo0702.sectionTransition C i j x)

private theorem divide_square {G X : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] (D : PrincipalBundle G Y X) (p q r s : X) (hpq : D.proj p = D.proj q)
    (hpr : D.proj p = D.proj r) (hqs : D.proj q = D.proj s)
    (hrs : D.proj r = D.proj s) :
    divide D ⟨(p, q), hpq⟩ * divide D ⟨(q, s), hqs⟩ =
      divide D ⟨(p, r), hpr⟩ * divide D ⟨(r, s), hrs⟩ := by
  apply action_free D p
  rw [← D.action.act_mul, ← D.action.act_mul,
    act_divide D ⟨(p, q), hpq⟩, act_divide D ⟨(p, r), hpr⟩,
    act_divide D ⟨(q, s), hqs⟩, act_divide D ⟨(r, s), hrs⟩]

private def circleCharacter (n : ℕ) : SpinCGroup.{u} n →* Circle :=
  MulEquiv.ulift.toMonoidHom.comp (determinantCharacter n)

private theorem contracted_transition
    (htrans : ∀ i j x (hi : x ∈ (c i).baseSet) (hj : x ∈ (c j).baseSet),
      Specs.Geo0702.Core.Principal.PrincipalChart.transition (c i) (c j) ⟨x, hi, hj⟩ = ⟨L.g i j x⟩)
    (i i' : ↥B.charts × (J × J)) (x : Y)
    (hi : x ∈ (tensorLine T L).baseSet i) (hi' : x ∈ (tensorLine T L).baseSet i') :
    let p := sectionPair B D T L hT c hc i ⟨x, hi⟩
    let r := sectionPair B D T L hT c hc i' ⟨x, hi'⟩
    circleCharacter n (divide A ⟨(contractMk (centralCircle n) B D p, contractMk (centralCircle n) B D r),
      (hA.1 p).trans ((sectionPair_proj B D T L hT c hc i _).trans
        ((sectionPair_proj B D T L hT c hc i' _).symm.trans (hA.1 r).symm))⟩) =
      T.g i.1 i'.1 x * L.g i.2.1 i'.2.1 x ^ 2 := by
  intro p r
  let xb : ↥(i.1.val.baseSet ∩ i'.1.val.baseSet) :=
    ⟨x, congrFun hT.1 i.1 ▸ hi.1, congrFun hT.1 i'.1 ▸ hi'.1⟩
  let xd : ↥((c i.2.1).baseSet ∩ (c i'.2.1).baseSet) :=
    ⟨x, hc _ ▸ hi.2.1, hc _ ▸ hi'.2.1⟩
  have hb : B.proj p.val.1 = B.proj r.val.1 :=
    (sectionPair_proj B D T L hT c hc i ⟨x, hi⟩).trans
      (sectionPair_proj B D T L hT c hc i' ⟨x, hi'⟩).symm
  have hbd : divide B ⟨(p.val.1, r.val.1), hb⟩ = i.1.val.transition i'.1.val xb :=
    section_divide B i.1.val i'.1.val xb
  have hdd : divide D ⟨(p.val.2, r.val.2), p.property.symm.trans (hb.trans r.property)⟩ =
      (⟨L.g i.2.1 i'.2.1 x⟩ : UnitGroup.{u}) :=
    (section_divide D (c i.2.1) (c i'.2.1) xd).trans (htrans _ _ x xd.property.1 xd.property.2)
  rw [contract_divide B D (centralCircle n) A hA p r hb, map_mul, hbd, hdd]
  change (determinantCharacter n (i.1.val.transition i'.1.val xb)).down *
    (determinantCharacter.{u} n (centralCircle n ⟨L.g i.2.1 i'.2.1 x⟩)).down =
    T.g i.1 i'.1 x * L.g i.2.1 i'.2.1 x ^ 2
  rw [determinantOnCircle, hT.2.1 i.1 i'.1 x xb.property.1 xb.property.2]
  rfl

/-- Compare the contracted section to the target chart. The last factor
converts the second copy of the twisting line to its chosen unit frame. -/
private def scalar (j : ↥A.charts) (i : ↥B.charts × (J × J))
    (x : ↥((tensorLine T L).baseSet i ∩ T'.baseSet j)) : Circle :=
  circleCharacter n (divide A (comparison B D A hA T L T' hT hT' c hc j i x)) *
    L.g i.2.1 i.2.2 x.val

private def determinantComparison
    (htrans : ∀ i j x (hi : x ∈ (c i).baseSet) (hj : x ∈ (c j).baseSet),
      Specs.Geo0702.Core.Principal.PrincipalChart.transition (c i) (c j) ⟨x, hi, hj⟩ = ⟨L.g i j x⟩) :
    UnitaryIso (tensorLine T L) T' where
  scalar := scalar B D A hA T L T' hT hT' c hc
  continuous_scalar j i := by
    apply Continuous.mul
    · exact (continuous_uliftDown.comp (continuous_det n)).comp
        ((continuous_divide A).comp (comparison_continuous B D A hA T L T' hT hT' c hc j i))
    · exact (L.continuousOn_g i.2.1 i.2.2).comp_continuous continuous_subtype_val
        (fun x => x.property.1.2)
  compatible := by
    intro i i' j j' x hi hi' hj hj'
    let p := comparison B D A hA T L T' hT hT' c hc j i ⟨x, hi, hj⟩
    let r := comparison B D A hA T L T' hT hT' c hc j' i' ⟨x, hi', hj'⟩
    have hp : A.proj p.val.1 = x := j.val.section_proj _
    have hr : A.proj r.val.1 = x := j'.val.section_proj _
    have h₁ := divide_square A p.val.1 p.val.2 r.val.1 r.val.2 p.property
      (hp.trans hr.symm) (p.property.symm.trans (hp.trans (hr.symm.trans r.property)))
      r.property
    have h₂ := congrArg (circleCharacter n) h₁
    simp only [map_mul] at h₂
    have hj₀ : x ∈ j.val.baseSet := congrFun hT'.1 j ▸ hj
    have hj₁ : x ∈ j'.val.baseSet := congrFun hT'.1 j' ▸ hj'
    have h₃ : circleCharacter n (divide A ⟨(p.val.1, r.val.1), hp.trans hr.symm⟩) =
        T'.g j j' x := by
      exact (congrArg (circleCharacter n) (section_divide A j.val j'.val ⟨x, hj₀, hj₁⟩)).trans
        (hT'.2.1 j j' x hj₀ hj₁).symm
    rw [h₃, contracted_transition B D A hA T L hT c hc htrans i i' x hi hi'] at h₂
    change (circleCharacter n (divide A p) * L.g i.2.1 i.2.2 x) *
        (T.g i.1 i'.1 x * (L.g i.2.1 i'.2.1 x * L.g i.2.2 i'.2.2 x)) =
      T'.g j j' x * (circleCharacter n (divide A r) * L.g i'.2.1 i'.2.2 x)
    have ht : L.g i.2.1 i.2.2 x * L.g i.2.2 i'.2.2 x =
        L.g i.2.1 i'.2.1 x * L.g i'.2.1 i'.2.2 x :=
      (L.comp _ _ _ x hi.2.1 hi.2.2 hi'.2.2).trans
        (L.comp _ _ _ x hi.2.1 hi'.2.1 hi'.2.2).symm
    calc
      _ = (circleCharacter n (divide A p) *
          (T.g i.1 i'.1 x * L.g i.2.1 i'.2.1 x)) *
          (L.g i.2.1 i.2.2 x * L.g i.2.2 i'.2.2 x) := by ac_rfl
      _ = (circleCharacter n (divide A p) *
          (T.g i.1 i'.1 x * L.g i.2.1 i'.2.1 x ^ 2)) * L.g i'.2.1 i'.2.2 x := by
            rw [ht, pow_two]
            ac_rfl
      _ = _ := by rw [h₂, mul_assoc]

end Comparison

theorem determinantTwist : determinantTwistType.{u,v} := by
  intro Y P Q _ _ _ n hn e P₀ B J L D A hA T T' hT hT'
  obtain ⟨_, _, c, _, hc, _, htrans⟩ := D.property
  exact ⟨determinantComparison B.bundle D.val A.bundle hA.1 T L T' hT hT' c hc htrans⟩


private theorem smooth_sectionAlong {Y W X G : Type u}
    [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace G] [Group G]
    {m l d : ℕ} {a b : ModelKind} {S : SmoothManifold m a Y} {S' : SmoothManifold l b W}
    {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
    (B : SmoothPrincipalBundle S LG GG X) (c : PrincipalChart B.proj B.action)
    (hc : c ∈ B.charts) (x : W → Y) (hx : IsSmoothMap S' S x) (hm : ∀ w, x w ∈ c.baseSet) :
    IsSmoothMap S' B.totalManifold (fun w => Specs.Geo0702.Core.Principal.PrincipalChart.section c ⟨x w, hm w⟩) :=
  smooth_chartPoint B c hc _ _ (smooth_to_open c.isOpen_baseSet x hx hm) (constant_smooth _ 1)

theorem smoothDeterminantTwist : smoothDeterminantTwistType.{u,v} := by
  intro Y P Q _ _ _ n m a S LG LH LU GG HH UU hLU hχ hn e P₀ B J L D A hA T T' hT hT'
  obtain ⟨_, _, c, hcMem, hc, _, htrans⟩ := D.property
  let V := Geo0702.Spin.Lines.smoothTensor T (Geo0702.Spin.Lines.smoothTensor L L).val
  refine ⟨V.val, rfl, ⟨⟨
    determinantComparison B.bundle.toPrincipalBundle D.val.toPrincipalBundle A.bundle.toPrincipalBundle
      hA.1.1 T.toUnitTransitions L.toUnitTransitions T'.toUnitTransitions hT hT' c hc htrans,
    ?_⟩⟩⟩
  intro j i
  let U := V.val.baseSet i ∩ T'.baseSet j
  have hU : IsOpen U := (V.val.isOpen_baseSet i).inter (T'.isOpen_baseSet j)
  let S' := openManifold S U hU
  have hv : IsSmoothMap S' S (Subtype.val : U → Y) :=
    (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  let xb (x : U) : i.1.val.baseSet := ⟨x.val, congrFun hT.1 i.1 ▸ x.property.1.1⟩
  let xd (x : U) : (c i.2.1).baseSet := ⟨x.val, hc _ ▸ x.property.1.2.1⟩
  let xj (x : U) : j.val.baseSet := ⟨x.val, congrFun hT'.1 j ▸ x.property.2⟩
  let q (x : U) := i.1.val.section (xb x)
  let d (x : U) := Specs.Geo0702.Core.Principal.PrincipalChart.section (c i.2.1) (xd x)
  let t (x : U) := j.val.section (xj x)
  have hq : IsSmoothMap S' B.bundle.totalManifold q :=
    smooth_sectionAlong B.bundle i.1.val i.1.property Subtype.val hv _
  have hd : IsSmoothMap S' D.val.totalManifold d :=
    smooth_sectionAlong D.val (c i.2.1) (hcMem.symm ▸ Set.mem_range_self i.2.1) Subtype.val hv _
  have ht : IsSmoothMap S' A.bundle.totalManifold t :=
    smooth_sectionAlong A.bundle j.val j.property Subtype.val hv _
  let s (x : U) := contractMk (centralCircle n) B.bundle.toPrincipalBundle D.val.toPrincipalBundle
    ⟨(q x, d x), (i.1.val.section_proj (xb x)).trans ((c i.2.1).section_proj (xd x)).symm⟩
  have hs : IsSmoothMap S' A.bundle.totalManifold s :=
    hA.1.2 U hU q d (fun _ => i.1.val.section_proj _) (fun _ => (c i.2.1).section_proj _) hq hd
  have heq (x : U) : A.bundle.proj (t x) = A.bundle.proj (s x) :=
    (j.val.section_proj _).trans ((hA.1.1.1 _).trans (i.1.val.section_proj _)).symm
  let f (x : U) := determinantCharacter n
    (divide A.bundle.toPrincipalBundle ⟨(t x, s x), heq x⟩)
  have hf : IsSmoothMap S' LU f :=
    smooth_comp (smooth_divide_along A.bundle t s ht hs heq) hχ
  let W := L.baseSet i.2.1 ∩ L.baseSet i.2.2
  have hW : IsOpen W := (L.isOpen_baseSet _).inter (L.isOpen_baseSet _)
  let w (x : U) : W := ⟨x.val, x.property.1.2⟩
  have hw : IsSmoothMap S' (openManifold S W hW) w :=
    smooth_to_open hW Subtype.val hv (fun x => x.property.1.2)
  let k (x : W) : UnitGroup.{u} := ⟨L.g i.2.1 i.2.2 x.val⟩
  have hk : IsSmoothMap (openManifold S W hW) LU k :=
    (Geo0702.Spin.Lines.circleOverlapSmooth S LU hLU W hW k).mp
      ⟨_, L.smooth_g _ _, fun _ => rfl⟩
  have hscalar : IsSmoothMap S' LU (fun x => f x * k (w x)) :=
    smooth_mul (H := UU) f (fun x => k (w x)) hf (smooth_comp hw hk)
  exact (Geo0702.Spin.Lines.circleOverlapSmooth S LU hLU U hU _).mpr hscalar

private def linearChart {E X X' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [TopologicalSpace X'] {n : ℕ}
    (h : X ≃ₜ X') (C : E ≃L[ℝ] Euclidean n) (e : OpenPartialHomeomorph X E) :
    ModelChart n .euclidean X' :=
  h.symm.toOpenPartialHomeomorph.trans
    (e.trans (C.toHomeomorph.trans (Homeomorph.Set.univ _).symm).toOpenPartialHomeomorph)

/-- Ordinary smoothness in the Mathlib charts gives the intrinsic chart
extension test after the linear changes of model coordinates. -/
private theorem intrinsicSmoothOn {E F X Y : Type v} {X' Y' : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    [ChartedSpace E X] [ChartedSpace F Y] [IsManifold (𝓘(ℝ, E)) ∞ X] [IsManifold (𝓘(ℝ, F)) ∞ Y]
    {n m : ℕ} (S : SmoothManifold n .euclidean X') (T : SmoothManifold m .euclidean Y')
    (h : X ≃ₜ X') (k : Y ≃ₜ Y') (C : E ≃L[ℝ] Euclidean n) (D : F ≃L[ℝ] Euclidean m)
    (hs : ∀ x, linearChart h C (chartAt E x) ∈ S.smoothStructure.val)
    (ht : ∀ y, linearChart k D (chartAt F y) ∈ T.smoothStructure.val)
    {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f U) :
    ManifoldContDiffOn ⊤ S.smoothStructure.val T.smoothStructure.val
      (fun x => k (f (h.symm x))) (h.symm ⁻¹' U) := by
  intro x hx
  let e := chartAt E (h.symm x)
  let d := chartAt F (f (h.symm x))
  have he : h.symm x ∈ e.source := mem_chart_source _ _
  have hd : f (h.symm x) ∈ d.source := mem_chart_source _ _
  have hf' : ContinuousAt f (h.symm x) := (hf _ hx).continuousWithinAt.continuousAt (hU.mem_nhds hx)
  apply (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
    T.smoothStructure.property.1 _ x).mpr
  refine ⟨k.continuous.continuousAt.comp (hf'.comp h.symm.continuous.continuousAt), linearChart h C e, hs _,
    linearChart k D d, ht _, ⟨mem_univ _, he, mem_univ _⟩, ?_, ?_⟩
  · exact ⟨mem_univ _, by change k.symm (k (f (h.symm x))) ∈ d.source; rwa [k.symm_apply_apply], mem_univ _⟩
  let V := U ∩ (e.source ∩ f ⁻¹' d.source)
  have hV : IsOpen V := by
    rw [show V = (U ∩ e.source) ∩ f ⁻¹' d.source from (inter_assoc _ _ _).symm]
    exact (hf.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hU.inter e.open_source) d.open_source
  have hxV : h.symm x ∈ V := ⟨hx, he, hd⟩
  have hZ : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV (fun _ z => z.2.1)
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => d (f (e.symm z))) (e '' V) :=
    (contMDiffOn_iff_of_mem_maximalAtlas'
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (h.symm x)))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (f (h.symm x))))
      (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)).mp (hf.mono inter_subset_left)
  refine ⟨C.symm ⁻¹' (e '' V), hZ.preimage C.symm.continuous, ?_,
    D ∘ d ∘ f ∘ e.symm ∘ C.symm, ?_, ?_⟩
  · change C.symm (C (e (h.symm x))) ∈ e '' V
    rw [C.symm_apply_apply]
    exact mem_image_of_mem e hxV
  · exact D.contDiff.comp_contDiffOn
      (hdiff.comp C.symm.contDiff.contDiffOn (fun _ hz => hz))
  · filter_upwards [h.symm.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)] with y hy
    change D (d (f (e.symm (C.symm (C (e (h.symm y))))))) = D (d (k.symm (k (f (h.symm y)))))
    rw [C.symm_apply_apply, e.left_inv hy, k.symm_apply_apply]

private theorem circle_chart_mem
    (LU : SmoothManifold 1 .euclidean UnitGroup.{u})
    (hU : LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas) (z : Circle) :
    linearChart Homeomorph.ulift.symm (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ))
      (chartAt (EuclideanSpace ℝ (Fin 1)) z) ∈ LU.smoothStructure.val :=
  chart_mem_of_maximalExtension LU hU ⟨_, ⟨_, chart_mem_atlas _ z, rfl⟩, rfl⟩

private theorem square_branch_unique (z w : Circle) (h : z ^ 2 = w ^ 2)
    (hne : (z : ℂ) ≠ -(w : ℂ)) : z = w := by
  apply Subtype.ext
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp _).resolve_right hne
  simpa only [Circle.coe_pow] using congrArg (fun z : Circle => (z : ℂ)) h

/-- A continuous circle-valued map is smooth if its square is smooth.
Continuity selects the local square root through the value at each point. -/
private theorem square_reflects_smoothness
    {X : Type u} [TopologicalSpace X] {m : ℕ} {a : ModelKind} {S : SmoothManifold m a X}
    (LU : SmoothManifold 1 .euclidean UnitGroup.{u})
    (hU : LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas)
    {f : X → UnitGroup.{u}} (hf : Continuous f)
    (hs : IsSmoothMap S LU (fun x => f x ^ 2)) : IsSmoothMap S LU f := by
  intro x
  obtain ⟨W, hW, hx, r, hr, hr0, hr2⟩ := Geo0702.Spin.UnitCircle.smooth_localSquareRoots.2 (f x).down
  let g (y : UnitGroup.{u}) : UnitGroup.{u} := ⟨r y.down⟩
  have hgs := intrinsicSmoothOn LU LU Homeomorph.ulift.symm Homeomorph.ulift.symm
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ))
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ))
    (circle_chart_mem LU hU) (circle_chart_mem LU hU) hW hr
  have hx' : f x ^ 2 ∈ ULift.down ⁻¹' W := hx
  have hg : ManifoldContDiffAt ⊤ LU.smoothStructure.val LU.smoothStructure.val g (f x ^ 2) :=
    hgs (f x ^ 2) hx'
  have hsq : Continuous (fun y => f y ^ 2) := continuous_iff_continuousAt.mpr fun y => (hs y).1
  have hcomp := manifoldContDiffAt_comp LU.smoothStructure.property.1.1 (hs x) hg
  have hl : ContinuousAt (g ∘ fun y : X => f y ^ 2) x :=
    hg.1.comp (x := x) (f := fun y : X => f y ^ 2) (g := g) hsq.continuousAt
  have coe_cont : Continuous (fun z : UnitGroup.{u} => (z.down : ℂ)) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hleft : ContinuousAt (fun y => ((g (f y ^ 2)).down : ℂ)) x :=
    coe_cont.continuousAt.comp hl
  have hright : ContinuousAt (fun y => -((f y).down : ℂ)) x :=
    ((continuous_subtype_val.comp continuous_uliftDown).continuousAt.comp hf.continuousAt).neg
  have hne : ((g (f x ^ 2)).down : ℂ) ≠ -((f x).down : ℂ) := by
    change (r ((f x).down ^ 2) : ℂ) ≠ -((f x).down : ℂ)
    rw [hr0]
    exact fun e => (f x).down.coe_ne_zero (by linear_combination e / 2)
  have hne' : ∀ᶠ y in 𝓝 x, ((g (f y ^ 2)).down : ℂ) ≠ -((f y).down : ℂ) :=
    (hleft.prodMk hright).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  have he : (fun y => g (f y ^ 2)) =ᶠ[𝓝 x] f := by
    filter_upwards [hne', hsq.continuousAt.preimage_mem_nhds
      ((hW.preimage continuous_uliftDown).mem_nhds hx')] with y hy hyW
    apply ULift.ext
    exact square_branch_unique _ _ (hr2 _ hyW) hy
  exact manifoldContDiffAt_congr hcomp he

open Geo0702.SpinCSpec (Coord Model Dim)

private theorem frame_chart_mem {n : ℕ}
    (K : SpinCoverSpec.MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (LH : SmoothManifold (SpinCoverSpec.MatrixGroup.dim n) .euclidean (FrameGroup.{u} n))
    (hH : LH.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (transportAtlas Homeomorph.ulift.symm (range K.chart))) :
    let := SpinCSpec.cayleyCharts K
    ∀ g : SpinCoverSpec.MatrixGroup.SO n,
      linearChart Homeomorph.ulift.symm (ContinuousLinearEquiv.refl ℝ _)
        (chartAt (Euclidean (SpinCoverSpec.MatrixGroup.dim n)) g) ∈ LH.smoothStructure.val := by
  let := SpinCSpec.cayleyCharts K
  intro _ g
  apply chart_mem_of_maximalExtension LH hH
  refine ⟨K.chart g, mem_range_self g, ?_⟩
  congr 1
  symm
  let p : OpenPartialHomeomorph (SpinCoverSpec.MatrixGroup.SO n)
      (↥(Set.univ : Set (Euclidean (SpinCoverSpec.MatrixGroup.dim n)))) := K.chart g
  change (p.trans (Homeomorph.Set.univ _).toOpenPartialHomeomorph).trans
    (Homeomorph.Set.univ _).toOpenPartialHomeomorph.symm = p
  rw [OpenPartialHomeomorph.trans_assoc, Homeomorph.toOpenPartialHomeomorph_trans_symm_self,
    OpenPartialHomeomorph.trans_refl]

private theorem spin_chart_mem {n : ℕ} [ChartedSpace (Coord n) (SpinCSpec.SpinC n)]
    (LG : SmoothManifold (Dim n) .euclidean (SpinCGroup.{u} n))
    (hG : LG.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (transportAtlas Homeomorph.ulift.symm (SpinCSpec.standardAtlas n))) (g : SpinCSpec.SpinC n) :
    linearChart Homeomorph.ulift.symm (SpinCSpec.linearCoordinates n)
        (chartAt (Coord n) g) ∈ LG.smoothStructure.val :=
  chart_mem_of_maximalExtension LG hG ⟨_, ⟨_, chart_mem_atlas _ g, rfl⟩, rfl⟩

private theorem standardSmoothKernel {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    (K : SpinCoverSpec.MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ)) :
    ∃ C : ChartedSpace (Coord n) (SpinCSpec.SpinC n),
      letI := C
      SpinCSpec.StandardManifold n ∧
      ∀ (LG : SmoothManifold (Dim n) .euclidean (SpinCGroup.{u} n))
        (LH : SmoothManifold (SpinCoverSpec.MatrixGroup.dim n) .euclidean (FrameGroup.{u} n))
        (LU : SmoothManifold 1 .euclidean UnitGroup.{u}),
        LG.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (transportAtlas Homeomorph.ulift.symm (SpinCSpec.standardAtlas n)) →
        LH.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (transportAtlas Homeomorph.ulift.symm (range K.chart)) →
        LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas →
        SmoothCentralKernel (centralCircle n) (frameProjection hn e) LU LG ∧
          SmoothLocallySplit (frameProjection hn e) LG LH ∧
          IsSmoothMap LG LU (determinantCharacter n) := by
  let := SpinCSpec.cayleyCharts K
  let := cayleyManifold K
  obtain ⟨C, _, _, hm, _, _, _, _, hStd, hι, hdet, _, _, hbranch⟩ :=
    Geo0702.Spin.SpinCGroup.smoothJointCover n hn e.val e.property K
  let := C
  let := hm
  let E := Euclidean (SpinCoverSpec.MatrixGroup.dim n) × EuclideanSpace ℝ (Fin 1)
  let : NormedAddCommGroup E := inferInstanceAs (NormedAddCommGroup (_ × _))
  let : NormedSpace ℝ E := inferInstanceAs (NormedSpace ℝ (_ × _))
  let : ChartedSpace E (SpinCSpec.SpinC n) := C
  have hmodel : 𝓘(ℝ, E) = Model n :=
    modelWithCornersSelf_prod (𝕜 := ℝ)
      (E := Euclidean (SpinCoverSpec.MatrixGroup.dim n)) (F := EuclideanSpace ℝ (Fin 1))
  have : IsManifold (𝓘(ℝ, E)) ∞ (SpinCSpec.SpinC n) := hmodel ▸ hm
  refine ⟨C, hStd, ?_⟩
  intro LG LH LU hG hH hU
  have hχ := Geo0702.Spin.SpinCLift.smooth_determinantCharacter LG LU hG hU hdet
  have hG' : ∀ g, linearChart Homeomorph.ulift.symm (SpinCSpec.linearCoordinates n)
      (chartAt E g) ∈ LG.smoothStructure.val := spin_chart_mem LG hG
  have hU' := circle_chart_mem LU hU
  have hH' := frame_chart_mem K LH hH
  have hι' : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (𝓘(ℝ, E)) ∞
      (SpinCSpec.circle n) := by rw [hmodel]; exact hι
  have hιs : IsSmoothMap LU LG (centralCircle n) := fun z =>
    intrinsicSmoothOn LU LG Homeomorph.ulift.symm Homeomorph.ulift.symm
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)) (SpinCSpec.linearCoordinates n)
      hU' hG' isOpen_univ hι'.contMDiffOn z (mem_univ _)
  have hk := centralKernel.{u} hn e
  refine ⟨⟨hk, hιs, ?_⟩, ?_, hχ⟩
  · intro X _ m a S f hf
    have hcont : Continuous f := hk.embedded.isInducing.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun x => (hf x).1)
    apply square_reflects_smoothness LU hU hcont
    have hcomp := SmoothManifolds.manifoldContDiff_comp _ _ _ _ LG.smoothStructure.property.1.1
      _ _ hf hχ
    exact fun x => manifoldContDiffAt_congr (hcomp x)
      (Eventually.of_forall fun y => Geo0702.Spin.SpinCTwist.determinantOnCircle n (f y))
  · intro g
    obtain ⟨s, hs⟩ := Geo0702.Spin.q_surjective n hn (e.val.symm g.down)
    have hs' : SpinCoverSpec.frameCover hn e.val s = g.down := by
      change e.val (SpinActionSpec.q n hn s) = g.down
      rw [hs, e.val.apply_symm_apply]
    obtain ⟨W, V, a, b, hW, hg, hV, hz, _, _, har, hbr, hσ⟩ := hbranch s 1
    let U : Set (FrameGroup.{u} n) := ULift.down ⁻¹' W
    have hUo : IsOpen U := hW.preimage continuous_uliftDown
    have hgU : g ∈ U := show g.down ∈ W by rwa [hs'] at hg
    have h1 : (1 : Circle) ∈ V := by simpa using hz
    let sec (x : SpinCoverSpec.MatrixGroup.SO n) := SpinCSpec.classOf n (a x, b 1)
    have hsec : ContMDiffOn (𝓘(ℝ, Euclidean (SpinCoverSpec.MatrixGroup.dim n)))
        (𝓘(ℝ, E)) ∞ sec W := by
      rw [hmodel]
      exact hσ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun _ hx => ⟨hx, h1⟩)
    have hsec' := intrinsicSmoothOn LH LG Homeomorph.ulift.symm Homeomorph.ulift.symm
      (ContinuousLinearEquiv.refl ℝ _) (SpinCSpec.linearCoordinates n) hH' hG' hW hsec
    refine ⟨U, hUo, hgU, (fun x => ⟨sec x.val.down⟩), ?_, ?_⟩
    · intro x
      have hv : IsSmoothMap (Specs.Geo0702.Core.Principal.openManifold LH U hUo) LH Subtype.val :=
        (SmoothManifolds.exists_openSubset_smoothManifold LH U hUo).choose_spec.2.2
      exact manifoldContDiffAt_comp LH.smoothStructure.property.1.1 (hv x) (hsec' _ x.property)
    · intro x
      have hh := (Geo0702.Spin.SpinCLift.jointProjection_onRepresentatives hn e (a x.val.down) (b 1))
      have heq := congrArg Prod.fst hh
      exact heq.trans (congrArg ULift.up (har x.val.down x.property))


theorem smoothTwistingTorsor : Specs.Geo0702.Spin.SpinCTwist.smoothTwistingTorsorType.{u} := by
  intro n hn e K
  obtain ⟨C, hStd, hKernel⟩ := standardSmoothKernel.{u} hn e K
  refine ⟨C, hStd, ?_⟩
  intro Y P _ _ m a S LG LH LU GG HH UU P₀ hG hH hU
  obtain ⟨hk, hs, hχ⟩ := hKernel LG LH LU hG hH hU
  obtain ⟨g, act, hm, ht, _, hu⟩ :=
    Geo0702.Spin.Twisting.smoothTwistingTorsor (Pₛ := P₀) (KK := UU) (centralCircle n) hk hs
  exact ⟨hχ, g, act, hm, Geo0702.Spin.Twisting.smoothTwistBundle (centralCircle n) hk, ht, hu⟩

end Geo0702.Spin.SpinCTwist
