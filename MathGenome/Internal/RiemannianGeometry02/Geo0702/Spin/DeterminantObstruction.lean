import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.DeterminantObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ChernNormalization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Bockstein
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.UnitCircle
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section

namespace Geo0702.Spin.DeterminantObstruction

open Specs.Geo0702.Spin.DeterminantObstruction
open Specs.Geo0702.Spin.SpinCLift
open DoubleObstruction.Spec
open CliffordSpec (spinVal)
open Function

universe u v

open private frameCover_continuous spinTopologicalGroup from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover
open private matrixJoint_kernel topology_instances continuous_class from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCGroup
open private continuous_det from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCLift

private theorem spinKernel {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    (s : Specs.Geo0702.Spin.DeterminantObstruction.SpinGroup.{u} n) :
    s ∈ (spinProjection hn e).ker ↔ spinVal s.down = 1 ∨ spinVal s.down = -1 := by
  rw [MonoidHom.mem_ker]
  change ULift.up (e.val (SpinActionSpec.q n hn s.down)) = 1 ↔ _
  change ULift.up (e.val (SpinActionSpec.q n hn s.down)) = ULift.up (1 : SpinCoverSpec.MatrixGroup.SO n) ↔ _
  rw [ULift.up_inj, ← e.val.map_one, e.val.injective.eq_iff]
  exact Spin.q_kernel n hn _

theorem spinCover : SpinCoverType.{u} := by
  intro n hn e
  have hc := frameCover_continuous hn e.property
  obtain ⟨_, _, he, _⟩ := Spin.smoothDoubleCover n hn e.val e.property
  apply Nonempty.intro
  apply DoubleObstruction.centralDoubleCoverOfEvenlyCovered
  · exact Homeomorph.ulift.symm.continuous.comp (hc.comp Homeomorph.ulift.continuous)
  · intro x
    exact ((he x.down).comp_homeomorph Homeomorph.ulift).homeomorph_comp
      Homeomorph.ulift.symm
  · intro s hs t
    change s * t = t * s
    apply ULift.ext
    apply SpinCSpec.spinVal_injective n
    change spinVal s.down * spinVal t.down = spinVal t.down * spinVal s.down
    rcases (spinKernel hn e s).mp hs with h | h <;> simp [h]

theorem jointCover : JointCoverType.{u} := by
  intro n hn e
  let W : SpinCoverSpec.MatrixGroup.SO n × Circle ≃ₜ FrameGroup.{u} n × UnitGroup.{u} :=
    Homeomorph.prodCongr Homeomorph.ulift.symm Homeomorph.ulift.symm
  apply Nonempty.intro
  apply DoubleObstruction.centralDoubleCoverOfEvenlyCovered
  · exact SpinCLift.continuous_jointProjection hn e
  · intro x
    rw [← W.apply_symm_apply x]
    exact ((SpinCGroup.evenlyCovered hn e.property (W.symm x)).comp_homeomorph
      Homeomorph.ulift).homeomorph_comp W
  · intro s hs t
    change s * t = t * s
    apply ULift.ext
    have h : SpinCSpec.matrixJoint hn e.val s.down = 1 := by
      exact Prod.ext (congrArg (fun p : FrameGroup.{u} n × UnitGroup.{u} => p.1.down) hs)
        (congrArg (fun p : FrameGroup.{u} n × UnitGroup.{u} => p.2.down) hs)
    rcases (matrixJoint_kernel hn e.val _).mp h with h | h
    · change s.down * t.down = t.down * s.down
      rw [h, one_mul, mul_one]
    · change s.down * t.down = t.down * s.down
      rw [h]
      exact (SpinCGroup.circleKernel n hn).2.2.2.2.2 _ _



open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.Lines
open Set


section Coordinates

variable {G Y Q : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace Y] [TopologicalSpace Q]
  {B : PrincipalBundle G Y Q} (c : Specs.Geo0702.Core.Principal.PrincipalChart B.proj B.action)

private def coord (q : Q) (hq : B.proj q ∈ c.baseSet) : G :=
  (c.trivialization ⟨q, hq⟩).2

private theorem section_continuous : Continuous c.section :=
  continuous_subtype_val.comp
    (c.trivialization.symm.continuous.comp (continuous_id.prodMk continuous_const))

private theorem continuous_coord {X : Type*} [TopologicalSpace X]
    (f : X → Q) (hf : Continuous f) (h : ∀ x, B.proj (f x) ∈ c.baseSet) :
    Continuous (fun x => coord c (f x) (h x)) :=
  continuous_snd.comp (c.trivialization.continuous.comp (hf.subtype_mk _))

private theorem coord_section (x : c.baseSet) :
    coord c (c.section x) (c.section_proj x ▸ x.property) = 1 := by
  exact congrArg Prod.snd (c.trivialization.apply_symm_apply (x, 1))

private theorem coord_act (q : Q) (hq : B.proj q ∈ c.baseSet) (g : G) :
    coord c (B.action.act q g) (B.proj_act q g ▸ hq) = coord c q hq * g :=
  c.equivariant ⟨q, hq⟩ g _

private theorem act_coord (q : Q) (hq : B.proj q ∈ c.baseSet) :
    B.action.act (c.section ⟨B.proj q, hq⟩) (coord c q hq) = q := by
  let x : c.baseSet := ⟨B.proj q, hq⟩
  have hb : B.proj (B.action.act (c.section x) (coord c q hq)) = B.proj q :=
    (B.proj_act _ _).trans (c.section_proj x)
  let p₁ : B.proj ⁻¹' c.baseSet :=
    ⟨B.action.act (c.section x) (coord c q hq), by change B.proj _ ∈ c.baseSet; rw [hb]; exact hq⟩
  let p₂ : B.proj ⁻¹' c.baseSet := ⟨q, hq⟩
  apply congrArg Subtype.val (c.trivialization.injective (a₁ := p₁) (a₂ := p₂) ?_)
  apply Prod.ext
  · exact Subtype.ext ((c.over_base p₁).trans (hb.trans (c.over_base p₂).symm))
  · exact (coord_act c _ (c.section_proj x ▸ hq) _).trans
      (by rw [coord_section c x, one_mul]; rfl)

private theorem coord_congr {q q' : Q} (h : q = q') (hq : B.proj q ∈ c.baseSet)
    (hq' : B.proj q' ∈ c.baseSet) : coord c q hq = coord c q' hq' := by
  subst q'
  rfl

private theorem coord_change (d : Specs.Geo0702.Core.Principal.PrincipalChart B.proj B.action)
    (q : Q) (hc : B.proj q ∈ c.baseSet) (hd : B.proj q ∈ d.baseSet) :
    coord c q hc = c.transition d ⟨B.proj q, hc, hd⟩ * coord d q hd := by
  have h := act_coord d q hd
  have hv := coord_act c (d.section ⟨B.proj q, hd⟩) (d.section_proj _ ▸ hc) (coord d q hd)
  exact (coord_congr c h.symm hc _).trans hv

end Coordinates

section Markings

variable {n : ℕ} {Y P Q : Type u} [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] {I : Type v} {L : HermitianLine Y I}
  (F : UnitFrameBundle L) {B : PrincipalBundle (SpinCGroup.{u} n) Y Q}

private abbrev unitCharts := {c : I → Specs.Geo0702.Core.Principal.PrincipalChart F.val.proj F.val.action //
    (∀ j, (c j).baseSet = L.baseSet j) ∧
    ∀ i j x (hi : x ∈ (c i).baseSet) (hj : x ∈ (c j).baseSet),
      (c i).transition (c j) ⟨x, hi, hj⟩ = ULift.up (L.g i j x)}

private def lineCharts : unitCharts F := by
  let w := F.property.2.2
  let c := w.choose
  let h := w.choose_spec.2
  exact ⟨c, h.choose, h.choose_spec.2⟩

private theorem unitProjectionOfIso
    {T : HermitianLine Y (↥B.charts)} (hT : DeterminantPresentation B T)
    (a : UnitaryIso T L) :
    ∃ f : C(Q, (frameCore (liftTransitions L)).TotalSpace),
      (∀ q, F.val.proj (f q) = B.proj q) ∧
      (∀ q g, f (B.action.act q g) = F.val.action.act (f q) (determinantCharacter n g)) := by
  let c := lineCharts F
  let V (i : ↥B.charts) (j : I) := B.proj ⁻¹' (i.val.baseSet ∩ (c.val j).baseSet)
  let localMap (i : ↥B.charts) (j : I) (q : V i j) :=
    F.val.action.act ((c.val j).section ⟨B.proj q.val, q.property.2⟩)
      (ULift.up (a.scalar j i ⟨B.proj q.val,
        (congrFun hT.1 i).symm ▸ q.property.1, (c.property.1 j) ▸ q.property.2⟩) *
          determinantCharacter n (coord i.val q.val q.property.1))
  have localContinuous (i : ↥B.charts) (j : I) : Continuous (localMap i j) := by
    letI := F.val.group_topology
    have hp := B.continuous_proj.comp (continuous_subtype_val : Continuous (Subtype.val : V i j → Q))
    exact F.val.continuous_action.comp
      (((section_continuous _).comp (hp.subtype_mk _)).prodMk
        ((Homeomorph.ulift.symm.continuous.comp ((a.continuous_scalar j i).comp (hp.subtype_mk _))).mul
          ((continuous_det n).comp
            (continuous_coord i.val Subtype.val continuous_subtype_val _))))
  have projects (i : ↥B.charts) (j : I) (q : V i j) :
      F.val.proj (localMap i j q) = B.proj q.val :=
    (F.val.proj_act _ _).trans ((c.val j).section_proj _)
  have agree (i i' : ↥B.charts) (j j' : I) (q : Q) (hq : q ∈ V i j) (hq' : q ∈ V i' j') :
      localMap i j ⟨q, hq⟩ = localMap i' j' ⟨q, hq'⟩ := by
    have hscalar := a.compatible i i' j j' (B.proj q)
      ((congrFun hT.1 i).symm ▸ hq.1) ((congrFun hT.1 i').symm ▸ hq'.1)
      ((c.property.1 j) ▸ hq.2) ((c.property.1 j') ▸ hq'.2)
    rw [hT.2.1 i i' _ hq.1 hq'.1] at hscalar
    have hscalar' := congrArg (ULift.up : Circle → UnitGroup.{u}) hscalar
    change _ * determinantCharacter n (i.val.transition i'.val ⟨_, hq.1, hq'.1⟩) =
      ULift.up (L.g j j' (B.proj q)) * _ at hscalar'
    rw [← c.property.2 j j' (B.proj q) hq.2 hq'.2] at hscalar'
    dsimp only [localMap]
    rw [Geo0702.sectionTransition F.val (c.val j) (c.val j')
      ⟨B.proj q, hq.2, hq'.2⟩, F.val.action.act_mul, coord_change i.val i'.val q hq.1 hq'.1,
      map_mul, ← mul_assoc, hscalar', mul_assoc]
  have equiv (i : ↥B.charts) (j : I) (q : V i j) (g : SpinCGroup.{u} n) :
      localMap i j ⟨B.action.act q.val g, by
        change B.proj (B.action.act q.val g) ∈ i.val.baseSet ∩ (c.val j).baseSet
        rw [B.proj_act]
        exact q.property⟩ =
        F.val.action.act (localMap i j q) (determinantCharacter n g) := by
    dsimp only [localMap]
    have hproj := B.proj_act q.val g
    have hp₁ : (⟨B.proj (B.action.act q.val g), hproj ▸ q.property.2⟩ : (c.val j).baseSet) =
        ⟨B.proj q.val, q.property.2⟩ := Subtype.ext hproj
    have hp₂ : (⟨B.proj (B.action.act q.val g), hproj ▸ (show B.proj q.val ∈ T.baseSet i ∩ L.baseSet j from
        ⟨(congrFun hT.1 i).symm ▸ q.property.1, c.property.1 j ▸ q.property.2⟩)⟩ : ↥(T.baseSet i ∩ L.baseSet j)) =
        ⟨B.proj q.val, (congrFun hT.1 i).symm ▸ q.property.1,
          (c.property.1 j) ▸ q.property.2⟩ := Subtype.ext hproj
    rw [hp₁, hp₂, coord_act, F.val.action.act_mul, map_mul, mul_assoc]
  have covers (q : Q) : ∃ p : (↥B.charts × I), q ∈ V p.1 p.2 := by
    obtain ⟨i, hi, hq⟩ := B.covers (B.proj q)
    obtain ⟨j, hj⟩ := L.covers (B.proj q)
    exact ⟨(⟨i, hi⟩, j), hq, (c.property.1 j).symm ▸ hj⟩
  let f (q : Q) := localMap (covers q).choose.1 (covers q).choose.2 ⟨q, (covers q).choose_spec⟩
  have eqLocal (i : ↥B.charts) (j : I) (q : V i j) : f q.val = localMap i j q :=
    agree _ i _ j _ (covers q.val).choose_spec q.property
  refine ⟨⟨f, ?_⟩, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨⟨i, j⟩, hq⟩ := covers q
    have hcont : ContinuousOn f (V i j) := continuousOn_iff_continuous_domRestrict.mpr
      ((localContinuous i j).congr fun x => (eqLocal i j x).symm)
    exact hcont.continuousAt
      (((i.val.isOpen_baseSet.inter (c.val j).isOpen_baseSet).preimage B.continuous_proj).mem_nhds hq)
  · intro q
    exact projects _ _ ⟨q, (covers q).choose_spec⟩
  · intro q g
    obtain ⟨⟨i, j⟩, hq⟩ := covers q
    have hq' : B.action.act q g ∈ V i j := by
      change B.proj (B.action.act q g) ∈ i.val.baseSet ∩ (c.val j).baseSet
      rw [B.proj_act]
      exact hq
    change f (B.action.act q g) = F.val.action.act (f q) (determinantCharacter n g)
    exact (eqLocal i j ⟨B.action.act q g, hq'⟩).trans
      ((equiv i j ⟨q, hq⟩ g).trans
        (congrArg (fun p => F.val.action.act p (determinantCharacter n g))
          (eqLocal i j ⟨q, hq⟩).symm))

private def isoOfUnitProjection
    {T : HermitianLine Y (↥B.charts)} (hT : DeterminantPresentation B T)
    (f : C(Q, (frameCore (liftTransitions L)).TotalSpace))
    (hf : ∀ q, F.val.proj (f q) = B.proj q)
    (he : ∀ q g, f (B.action.act q g) = F.val.action.act (f q) (determinantCharacter n g)) :
    UnitaryIso T L := by
  let c := lineCharts F
  let s (i : ↥B.charts) (j : I) (x : ↥(T.baseSet i ∩ L.baseSet j)) :=
    i.val.section ⟨x.val, (congrFun hT.1 i) ▸ x.property.1⟩
  have hs (i : ↥B.charts) (j : I) (x : ↥(T.baseSet i ∩ L.baseSet j)) :
      F.val.proj (f (s i j x)) = x.val :=
    (hf _).trans (i.val.section_proj _)
  let a (j : I) (i : ↥B.charts) (x : ↥(T.baseSet i ∩ L.baseSet j)) :=
    (coord (c.val j) (f (s i j x)) (hs i j x ▸ (c.property.1 j).symm ▸ x.property.2)).down
  refine ⟨a, ?_, ?_⟩
  · intro j i
    exact Homeomorph.ulift.continuous.comp
      (continuous_coord _ _ (f.continuous.comp ((section_continuous _).comp
        (continuous_subtype_val.subtype_mk _))) _)
  · intro i i' j j' x hi hi' hj hj'
    let hi₀ := (congrFun hT.1 i) ▸ hi
    let hi₁ := (congrFun hT.1 i') ▸ hi'
    let hj₀ := (c.property.1 j).symm ▸ hj
    let hj₁ := (c.property.1 j').symm ▸ hj'
    let qi := i.val.section ⟨x, hi₀⟩
    let qj := i'.val.section ⟨x, hi₁⟩
    have hqi : F.val.proj (f qi) = x := hs i j ⟨x, hi, hj⟩
    have hqj : F.val.proj (f qj) = x := hs i' j' ⟨x, hi', hj'⟩
    let g := i.val.transition i'.val ⟨x, hi₀, hi₁⟩
    have heq : f qj = F.val.action.act (f qi) (determinantCharacter n g) :=
      (congrArg f (Geo0702.sectionTransition B i.val i'.val ⟨x, hi₀, hi₁⟩)).trans
        (he qi g)
    have hact := coord_act (c.val j) (f qi) (hqi ▸ hj₀) (determinantCharacter n g)
    have heq' :
        coord (c.val j) (f qj) (hqj ▸ hj₀) =
          coord (c.val j) (f qi) (hqi ▸ hj₀) * determinantCharacter n g :=
      (coord_congr (c.val j) heq _ _).trans hact
    have hchange := coord_change (c.val j) (c.val j') (f qj) (hqj ▸ hj₀) (hqj ▸ hj₁)
    rw [hT.2.1 i i' x hi₀ hi₁]
    change ((coord (c.val j) (f qi) (hqi ▸ hj₀) * determinantCharacter n g).down) =
      ((ULift.up (L.g j j' x) * coord (c.val j') (f qj) (hqj ▸ hj₁)).down)
    rw [← c.property.2 j j' x hj₀ hj₁]
    have hg : (c.val j).transition (c.val j') ⟨F.val.proj (f qj), hqj ▸ hj₀, hqj ▸ hj₁⟩ =
        (c.val j).transition (c.val j') ⟨x, hj₀, hj₁⟩ :=
      congrArg ((c.val j).transition (c.val j')) (Subtype.ext hqj)
    exact congrArg ULift.down (heq'.symm.trans (hchange.trans (congrArg (· * _) hg)))

end Markings

theorem markingEquivalence : MarkingEquivalence.{u,v} := by
  intro n hn e Y P Q _ _ _ I B L F product
  constructor
  · rintro ⟨J⟩
    let T := SpinCLift.determinantLine J.bundle
    have proj₁ (q : Q) : B.proj (J.mark q).val.1 = J.bundle.proj q :=
      ((product B F.val).property.1 _).symm.trans (J.over_base q)
    have proj₂ (q : Q) : F.val.proj (J.mark q).val.2 = J.bundle.proj q :=
      (J.mark q).property.symm.trans (proj₁ q)
    have eqv (q : Q) (g : SpinCGroup.{u} n) :
        (J.mark (J.bundle.action.act q g)).val =
          (B.action.act (J.mark q).val.1 (frameProjection hn e g),
            F.val.action.act (J.mark q).val.2 (determinantCharacter n g)) :=
      (congrArg Subtype.val (J.equivariant q g)).trans ((product B F.val).property.2 _ _)
    let f : C(Q, (frameCore (liftTransitions L)).TotalSpace) :=
      ⟨fun q => (J.mark q).val.2, continuous_snd.comp
        (continuous_subtype_val.comp J.continuous_mark)⟩
    refine ⟨⟨{
      bundle := J.bundle
      continuous_hom := continuous_fst.comp J.continuous_hom
      mark := fun q => (J.mark q).val.1
      continuous_mark := continuous_fst.comp (continuous_subtype_val.comp J.continuous_mark)
      over_base := proj₁
      equivariant := fun q g => congrArg Prod.fst (eqv q g)
    }, T.val, T.property, isoOfUnitProjection F T.property f proj₂
        (fun q g => congrArg Prod.snd (eqv q g))⟩⟩
  · rintro ⟨A⟩
    obtain ⟨f, hf, he⟩ := unitProjectionOfIso F A.determinant_formula A.identify
    let j (q : Q) : JointTarget B F.val :=
      ⟨(A.lift.mark q, f q), (A.lift.over_base q).trans (hf q).symm⟩
    exact ⟨{
      bundle := A.lift.bundle
      continuous_hom := SpinCLift.continuous_jointProjection hn e
      mark := j
      continuous_mark := (A.lift.continuous_mark.prodMk f.continuous).subtype_mk _
      over_base := fun q => ((product B F.val).property.1 _).trans (A.lift.over_base q)
      equivariant := fun q g => Subtype.ext
        ((Prod.ext (A.lift.equivariant q g) (he q g)).trans ((product B F.val).property.2 _ _).symm)
    }⟩

section Discrepancy

open Specs.Geo0702.Spin.UnitCircle (unitExpValue)
open Spin.UnitCircle (unitExp_add unitExp_kernel)

private theorem expHalfSq (t : ℝ) : unitExpValue (t / 2) ^ 2 = unitExpValue t := by
  rw [pow_two, ← unitExp_add]
  congr 1 <;> ring

private theorem expHalfNeg (t : ℝ) :
    unitExpValue (-t / 2) = (unitExpValue (t / 2))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← unitExp_add, show -t / 2 + t / 2 = 0 by ring]
  exact (unitExp_kernel 0).mpr ⟨0, by simp⟩

private theorem expHalfOne : unitExpValue (1 / 2 : ℝ) = -(1 : Circle) := by
  apply Subtype.ext
  change (Circle.exp (2 * Real.pi * (1 / 2 : ℝ)) : ℂ) = _
  rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Circle.coe_exp]
  exact Complex.exp_pi_mul_I

private theorem expHalfInt (k : ℤ) :
    unitExpValue ((k : ℝ) / 2) = if (k : ZMod 2) = 0 then 1 else -1 := by
  have h0 (j : ℤ) : unitExpValue (j : ℝ) = 1 := (unitExp_kernel _).mpr ⟨j, rfl⟩
  let j := k / 2
  have hk : k = 2 * j ∨ k = 2 * j + 1 := by omega
  rcases hk with h | h
  · rw [h]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, if_pos rfl]
    rw [show 2 * (j : ℝ) / 2 = j by ring]; exact h0 j
  · rw [h]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add, if_neg (by decide : (1 : ZMod 2) ≠ 0)]
    rw [show (2 * (j : ℝ) + 1) / 2 = j + 1 / 2 by ring, unitExp_add, h0, expHalfOne, one_mul]

private theorem signOne_ne_one {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] {f : G →* H}
    (D : CentralDoubleCover f) : D.sign (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
  rw [← D.sign.map_one]
  exact fun h => (by decide : (1 : ZMod 2) ≠ 0)
    (congrArg Multiplicative.toAdd (D.injective_sign h))

private theorem sign_mem {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] {f : G →* H}
    (D : CentralDoubleCover f) (z : ZMod 2) : D.sign (Multiplicative.ofAdd z) ∈ f.ker :=
  D.range_sign ▸ ⟨_, rfl⟩

private theorem spinSignOne {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    (D : CentralDoubleCover (spinProjection.{u} hn e)) {d : CliffordSpec.SpinGroup n}
    (hd : spinVal d = -1) :
    (D.sign (Multiplicative.ofAdd (1 : ZMod 2))).down = d := by
  let s := D.sign (Multiplicative.ofAdd (1 : ZMod 2))
  rcases (spinKernel hn e s).mp (sign_mem D 1) with h | h
  · exact False.elim (signOne_ne_one D (ULift.ext (SpinCSpec.spinVal_injective n h)))
  · exact SpinCSpec.spinVal_injective n (h.trans hd.symm)

private theorem jointSignOne {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    (J : CentralDoubleCover (jointProjection.{u} hn e)) :
    J.sign (Multiplicative.ofAdd (1 : ZMod 2)) = ULift.up (SpinCSpec.circle n (-1)) := by
  let s := J.sign (Multiplicative.ofAdd (1 : ZMod 2))
  have h := sign_mem J 1
  have hm : SpinCSpec.matrixJoint hn e.val s.down = 1 :=
    Prod.ext (congrArg (fun p : FrameGroup.{u} n × UnitGroup.{u} => p.1.down) h)
      (congrArg (fun p : FrameGroup.{u} n × UnitGroup.{u} => p.2.down) h)
  rcases (matrixJoint_kernel hn e.val _).mp hm with h | h
  · exact False.elim (signOne_ne_one J (ULift.ext h))
  · exact ULift.ext h

private def jointClass {n : ℕ} : (Specs.Geo0702.Spin.DeterminantObstruction.SpinGroup.{u} n × Circle) →* SpinCGroup.{u} n :=
  MulEquiv.ulift.symm.toMonoidHom.comp
    ((SpinCSpec.classOf n).comp ((MulEquiv.ulift.toMonoidHom).prodMap (MonoidHom.id Circle)))

private theorem sumOfSigns {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    (D : CentralDoubleCover (spinProjection.{u} hn e))
    (J : CentralDoubleCover (jointProjection.{u} hn e))
    (z : ZMod 2) (k : ℤ) :
    jointClass (D.sign (Multiplicative.ofAdd z), unitExpValue ((k : ℝ) / 2)) =
      J.sign (Multiplicative.ofAdd (z + (k : ZMod 2))) := by
  obtain ⟨d, hd, hdiag⟩ := SpinCGroup.diagonalPair n hn
  have h : SpinCSpec.classOf n (d, -1) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    change (d, -(1 : Circle)) ∈ (SpinCSpec.diagonal n : Set (SpinCSpec.Product n))
    rw [hdiag]
    simp
  have h' : SpinCSpec.classOf n (d, 1) = SpinCSpec.circle n (-1) := by
    have hp : (d, -(1 : Circle)) * (1, -(1 : Circle)) = (d, 1) := by simp
    rw [← hp, map_mul, h, one_mul]
    rfl
  have z₀ : Multiplicative.ofAdd (0 : ZMod 2) = 1 := rfl
  have s₁ := spinSignOne hn e D hd
  have j₁ := jointSignOne hn e J
  rw [expHalfInt]
  generalize (k : ZMod 2) = b
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases two z with rfl | rfl <;> rcases two b with rfl | rfl
  · rw [show (0 + 0 : ZMod 2) = 0 by decide, if_pos rfl, z₀, D.sign.map_one, J.sign.map_one]
    exact jointClass.map_one
  · rw [show (0 + 1 : ZMod 2) = 1 by decide, if_neg (by decide : (1 : ZMod 2) ≠ 0),
      z₀, map_one, j₁]
    rfl
  · rw [show (1 + 0 : ZMod 2) = 1 by decide, if_pos rfl, j₁]
    change ULift.up (SpinCSpec.classOf n ((D.sign (Multiplicative.ofAdd (1 : ZMod 2))).down, 1)) = _
    rw [s₁, h']
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, if_neg (by decide : (1 : ZMod 2) ≠ 0),
      z₀, J.sign.map_one]
    change ULift.up (SpinCSpec.classOf n ((D.sign (Multiplicative.ofAdd (1 : ZMod 2))).down, -1)) = _
    rw [s₁, h]
    rfl

end Discrepancy


section Product

open CategoryTheory HomologicalComplex
open P202Specs.SmallChainHomology
open CoverComplex.Spec Augmentation.Spec CoverComparison.Spec
open Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Spin.UnitCircle (unitExpValue)
open Spin.UnitCircle (unitExp_add)

variable {Y P I : Type u} [TopologicalSpace Y] [TopologicalSpace P] [LinearOrder I]
  {n : ℕ} {U : OpenCover (TopCat.of Y) I} {B : PrincipalBundle (FrameGroup.{u} n) Y P}
  {T : LogClass.Spec.Presentation U} {K : Type v} {L : HermitianLine Y K}
  (F : UnitFrameBundle L) (product : JointTargetBundleType.{u})
  (c : I → Specs.Geo0702.Core.Principal.PrincipalChart F.val.proj F.val.action)
  (hc : LogClass.Spec.Induces T c)

private def productPresentation (A : Presentation B U) :
    Presentation (product B F.val).val U := by
  let xIn (i : I) (x : U.sets i) : (c i).baseSet :=
    ⟨x.val, (hc.1 i).symm ▸ x.property⟩
  let s (i : I) (x : U.sets i) : JointTarget B F.val :=
    ⟨(A.sectionMap i x, (c i).section (xIn i x)),
      (A.over_base i x).trans ((c i).section_proj (xIn i x)).symm⟩
  refine ⟨fun i => ⟨s i, ((A.sectionMap i).continuous.prodMk
      ((section_continuous _).comp (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩,
    fun i x => ((product B F.val).property.1 _).trans (A.over_base i x),
    ⟨fun i j x => (A.transitions.g i j x, ULift.up (T.val.g i j x)), ?_, ?_, ?_⟩, ?_⟩
  · intro i x hi
    exact Prod.ext (A.transitions.one i x hi) (congrArg ULift.up
      (T.val.self i x ((congrFun T.property i).symm ▸ hi)))
  · intro i j k x hi hj hk
    exact Prod.ext (A.transitions.mul i j k x hi hj hk) (congrArg ULift.up
      (T.val.comp i j k x ((congrFun T.property i).symm ▸ hi)
        ((congrFun T.property j).symm ▸ hj) ((congrFun T.property k).symm ▸ hk)))
  · intro i j
    exact (A.transitions.continuous_g i j).prodMk (Homeomorph.ulift.symm.continuous.comp
      ((T.val.continuousOn_g i j).comp_continuous continuous_subtype_val
        (fun x => ⟨(congrFun T.property i).symm ▸ x.property.1,
          (congrFun T.property j).symm ▸ x.property.2⟩)))
  · intro i j x hi hj
    apply Subtype.ext
    rw [(product B F.val).property.2]
    apply Prod.ext (A.section_transition i j x hi hj)
    have h := Geo0702.sectionTransition F.val (c i) (c j)
      ⟨x, (xIn i ⟨x, hi⟩).property, (xIn j ⟨x, hj⟩).property⟩
    rw [hc.2 i j x (xIn i ⟨x, hi⟩).property (xIn j ⟨x, hj⟩).property] at h
    exact h

private def productLifts {hn : 2 ≤ n} {e : FrameIdentification n}
    (A : Presentation B U) (S : LiftedTransitions A.transitions (spinProjection hn e))
    (t : LogClass.Spec.Logarithms T) :
    LiftedTransitions (productPresentation F product c hc A).transitions (jointProjection hn e) := by
  let r (i j : I) (x : ↥(U.sets i ∩ U.sets j)) :=
    jointClass (S.s i j x, unitExpValue (t.value i j x / 2))
  refine ⟨fun i j => ⟨r i j, ?_⟩, ?_, ?_, ?_⟩
  · let h := (continuous_class n).comp ((Homeomorph.ulift.continuous.comp continuous_fst).prodMk
      continuous_snd)
    exact (Homeomorph.ulift.symm.continuous.comp h).comp ((S.s i j).continuous.prodMk
      (Spin.UnitCircle.unitExp_covering.continuous.comp
        (((continuousOn_iff_continuous_restrict.mp (t.continuousOn i j)).div_const 2))))
  · intro i j x
    change jointProjection hn e (ULift.up (SpinCSpec.classOf n
      ((S.s i j x).down, unitExpValue (t.value i j x / 2)))) =
      (A.transitions.g i j x, ULift.up (T.val.g i j x))
    rw [SpinCLift.jointProjection_onRepresentatives]
    exact Prod.ext (S.projects i j x)
      (congrArg ULift.up ((expHalfSq _).trans (t.exp_eq i j x x.property.1 x.property.2)))
  · intro i x hi
    change r i i ⟨x, hi, hi⟩ = 1
    dsimp only [r]
    rw [S.one i x hi, t.self, zero_div, (Spin.UnitCircle.unitExp_kernel 0).mpr ⟨0, by simp⟩]
    exact jointClass.map_one
  · intro i j x hi hj
    change r j i ⟨x, hj, hi⟩ = (r i j ⟨x, hi, hj⟩)⁻¹
    dsimp only [r]
    rw [S.reverse i j x hi hj, t.swap i j x, expHalfNeg]
    exact jointClass.map_inv (S.s i j ⟨x, hi, hj⟩, unitExpValue (t.value i j x / 2))

private def reduceNerve (a : LogClass.Spec.NerveCochain U 2) : Cochain U 2 :=
  ⟨fun p => (a.val p : ZMod 2), fun p hp => by simpa only [Int.cast_zero] using congrArg (Int.cast : ℤ → ZMod 2) (a.property p hp)⟩

private theorem productDefect {hn : 2 ≤ n} {e : FrameIdentification n}
    (D : CentralDoubleCover (spinProjection.{u} hn e))
    (J : CentralDoubleCover (jointProjection.{u} hn e))
    (A : Presentation B U) (S : LiftedTransitions A.transitions (spinProjection hn e))
    (t : LogClass.Spec.Logarithms T)
    {z : Cochain U 2} {a : LogClass.Spec.NerveCochain U 2}
    (hz : IsDefect D S z) (ha : LogClass.Spec.IsDefect t a) :
    IsDefect J (productLifts F product c hc A S t) (z + reduceNerve a) := by
  intro p x
  let h := Set.mem_iInter.mp x.property
  let b := fun i j : Fin 3 => t.value (p i) (p j) x.val / 2
  have hsum : b 0 1 + b 1 2 = (a.val p : ℝ) / 2 + b 0 2 := by
    rw [ha p x]
    unfold LogClass.Spec.defect b
    ring
  change jointClass (S.s (p 0) (p 1) ⟨x.val, h 0, h 1⟩, unitExpValue (b 0 1)) *
      jointClass (S.s (p 1) (p 2) ⟨x.val, h 1, h 2⟩, unitExpValue (b 1 2)) =
    J.sign (Multiplicative.ofAdd (z.val p + (a.val p : ZMod 2))) *
      jointClass (S.s (p 0) (p 2) ⟨x.val, h 0, h 2⟩, unitExpValue (b 0 2))
  rw [← map_mul, Prod.mk_mul_mk, ← unitExp_add, hsum, unitExp_add]
  have he := hz p x
  dsimp only at he
  rw [he, ← Prod.mk_mul_mk, map_mul, sumOfSigns hn e D J]

end Product


section Coefficients

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ ComplexShape
open P202Specs.SmallChainHomology P202Specs.CohomologyPairs P202Specs.RelativeSingularChains
open CoverComplex.Spec CoverComparison.Spec Augmentation.Spec
open Bockstein.Spec (rho₂ moduloTwo)

open private ordinaryClassIso compareCycles compareCycles_value compareCycles_class absoluteCycle_value
    extendAddMap
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison

private theorem homologyπ_mapCyclesIso {C D : Type*} [Category C] [Category D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] (S : ShortComplex C)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [S.HasHomology] [(S.map F).HasHomology]
    [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let l := S.leftHomologyData
  rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq l F,
    ShortComplex.LeftHomologyData.mapCyclesIso_eq l F]
  simp only [Iso.trans_hom, Category.assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  change (l.map F).cyclesIso.hom ≫ F.map l.π ≫ F.map l.homologyIso.inv =
    (l.map F).cyclesIso.hom ≫ F.map l.cyclesIso.inv ≫ F.map S.homologyπ
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (fun z => (l.map F).cyclesIso.hom ≫ F.map z)
  apply (cancel_epi l.cyclesIso.hom).mp
  have hπ : S.homologyπ ≫ l.homologyIso.hom = l.cyclesIso.hom ≫ l.π :=
    l.homologyπ_comp_homologyIso_hom
  rw [← Category.assoc, ← hπ, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]


private theorem mapClassByCycle {R S : Type} [CommRing R] [CommRing S]
    {K : CochainComplex (ModuleCat.{u} R) ℕ} {L : CochainComplex (ModuleCat.{u} S) ℕ}
    (f : NatAb.{0,u,u} K ⟶ NatAb.{0,u,u} L) (n : ℕ)
    (x : K.cycles n) (y : L.cycles n)
    (h : f.f n (K.iCycles n x) = L.iCycles n y) :
    homologyMap f n
      (((K.sc n).mapHomologyIso (forget₂ _ Ab)).inv (K.homologyπ n x)) =
      ((L.sc n).mapHomologyIso (forget₂ _ Ab)).inv (L.homologyπ n y) := by
  let F := forget₂ (ModuleCat.{u} R) Ab.{u}
  let G := forget₂ (ModuleCat.{u} S) Ab.{u}
  let cx := ((K.sc n).mapCyclesIso F).inv x
  let cy := ((L.sc n).mapCyclesIso G).inv y
  have ex : ((K.sc n).mapCyclesIso F).hom cx = x :=
    Iso.inv_hom_id_apply ((K.sc n).mapCyclesIso F) x
  have ey : ((L.sc n).mapCyclesIso G).hom cy = y :=
    Iso.inv_hom_id_apply ((L.sc n).mapCyclesIso G) y
  have hx : (NatAb.{0,u,u} K).iCycles n cx = K.iCycles n x := by
    have hh := congrArg (fun a => a cx) ((K.sc n).mapCyclesIso_hom_iCycles F)
    exact hh.symm.trans (congrArg (fun a => K.iCycles n a) ex)
  have hy : (NatAb.{0,u,u} L).iCycles n cy = L.iCycles n y := by
    have hh := congrArg (fun a => a cy) ((L.sc n).mapCyclesIso_hom_iCycles G)
    exact hh.symm.trans (congrArg (fun a => L.iCycles n a) ey)
  have hxy : cyclesMap f n cx = cy := by
    apply (AddCommGrpCat.mono_iff_injective ((NatAb.{0,u,u} L).iCycles n)).mp inferInstance
    change (NatAb.{0,u,u} L).iCycles n (cyclesMap f n cx) = _
    rw [show (NatAb.{0,u,u} L).iCycles n (cyclesMap f n cx) =
      f.f n ((NatAb.{0,u,u} K).iCycles n cx) from
      congrArg (fun k => k cx) (cyclesMap_i f n), hx, h, hy]
  have hπx : (NatAb.{0,u,u} K).homologyπ n cx =
      ((K.sc n).mapHomologyIso F).inv (K.homologyπ n x) := by
    let e := (K.sc n).mapHomologyIso F
    apply (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
    change e.hom ((NatAb.{0,u,u} K).homologyπ n cx) = e.hom (e.inv (K.homologyπ n x))
    rw [Iso.inv_hom_id_apply]
    exact (congrArg (fun a => a cx) (homologyπ_mapCyclesIso (K.sc n) F)).trans
      (congrArg (fun a => K.homologyπ n a) ex)
  have hπy : (NatAb.{0,u,u} L).homologyπ n cy =
      ((L.sc n).mapHomologyIso G).inv (L.homologyπ n y) := by
    let e := (L.sc n).mapHomologyIso G
    apply (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
    change e.hom ((NatAb.{0,u,u} L).homologyπ n cy) = e.hom (e.inv (L.homologyπ n y))
    rw [Iso.inv_hom_id_apply]
    exact (congrArg (fun a => a cy) (homologyπ_mapCyclesIso (L.sc n) G)).trans
      (congrArg (fun a => L.homologyπ n a) ey)
  rw [← hπx, ← hπy, ← hxy]
  exact congrArg (fun a => a cx) (homologyπ_naturality (i := n) f)

variable {X : TopCat.{u}} {I : Type u} [LinearOrder I] {U : OpenCover X I}

private def toTotal {R : Type} [CommRing R]
    {K : CoverGrid (P := AbsolutePair X) U R} (B : Relative K) (N : NerveModel K)
    (e : relativeCochains R R (AbsolutePair X) ≅ ordinaryCochains R R X) :
    (lift.{0,u,u} R).obj (Cohomology.Spec.Absolute R X 2) ≅ (Tot K).homology 2 :=
  ordinaryClassIso K B e 2

private theorem representationTotal {R : Type} [CommRing R]
    {K : CoverGrid (P := AbsolutePair X) U R} (B : Relative K) (N : NerveModel K)
    [IsIso (emptyToAbsolute R X)] (c : Cohomology.Spec.Absolute R X 2)
    (z : (Extend.{0,u,u} N.complex).cycles 2) :
    (ordinaryToNerve B N 2).hom (ULift.up c) = (Extend.{0,u,u} N.complex).homologyπ 2 z ↔
    homologyMap N.comparison 2 (N.complex.homologyπ 2
      ((N.complex.extendCyclesIso embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom z)) =
      (toTotal B N (asIso (emptyToAbsolute R X))).hom (ULift.up c) := by
  letI := N.quasiIso
  let T := homologyMap N.comparison (2 : ℕ)
  let H := (N.complex).extendHomologyIso embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl
  let V := (N.complex).extendCyclesIso embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl
  let H' := (Tot K).extendHomologyIso embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl
  let T' := homologyMap ((embeddingUpNat.extendFunctor _).map N.comparison) (2 : ℤ)
  have hn : T' ≫ H'.hom = H.hom ≫ T :=
    extendHomologyIso_hom_naturality N.comparison embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl
  have hπ : (Extend.{0,u,u} N.complex).homologyπ 2 ≫ H.hom = V.hom ≫ N.complex.homologyπ 2 :=
    homologyπ_extendHomologyIso_hom N.complex embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl
  have h₁ : (ordinaryToNerve B N 2).hom ≫ H.hom ≫ T =
      (toTotal B N (asIso (emptyToAbsolute R X))).hom := by
    letI : QuasiIso ((embeddingUpNat.extendFunctor _).map N.comparison) :=
      (quasiIso_extendMap_iff N.comparison embeddingUpNat).2 N.quasiIso
    rw [← hn]
    unfold ordinaryToNerve toTotal ordinaryClassIso
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
    change _ ≫ _ ≫ inv T' ≫ T' ≫ H'.hom = _
    rw [IsIso.inv_hom_id_assoc]
    simp only [homologyMapIso, Functor.mapIso_hom, Iso.symm_hom, asIso_inv, homologyMap_inv]
    rfl
  have h₂ : (Extend.{0,u,u} N.complex).homologyπ 2 ≫ H.hom ≫ T =
      V.hom ≫ N.complex.homologyπ 2 ≫ T := by rw [← Category.assoc, hπ, Category.assoc]
  let W := H.hom ≫ T
  have hinj : Function.Injective W := (ModuleCat.mono_iff_injective W).mp inferInstance
  have hc := congrArg (fun f => f (ULift.up c)) h₁
  have hz := congrArg (fun f => f z) h₂
  change W ((ordinaryToNerve B N 2).hom (ULift.up c)) = _ at hc
  change W ((Extend.{0,u,u} N.complex).homologyπ 2 z) = T (N.complex.homologyπ 2 (V.hom z)) at hz
  constructor
  · intro h
    exact hz.symm.trans ((congrArg W h).symm.trans hc)
  · intro h
    apply hinj
    exact hc.trans (h.symm.trans hz.symm)

private theorem reduceRepresents
    (A : LogClass.Spec.Comparison U)
    {K : CoverGrid (P := AbsolutePair X) U (ZMod 2)} (B : Relative K) (N : NerveModel K)
    [IsIso (emptyToAbsolute (ZMod 2) X)]
    (a : LogClass.Spec.NerveCochain U 2) (c : LogClass.Spec.Class X)
    (hc : LogClass.Spec.Represents A a c) :
    ∃ z : (Extend.{0,u,u} N.complex).cycles 2,
      N.coords 2 ((extendComponent.{0,u,u} N.complex 2).hom ((Extend.{0,u,u} N.complex).iCycles 2 z)) =
        reduceNerve a ∧
      (ordinaryToNerve B N 2).hom (ULift.up (rho₂ X c)) = (Extend.{0,u,u} N.complex).homologyπ 2 z := by
  letI := A.emptyIso
  let E := A.relative
  let M := A.nerve
  let eqZ := asIso (emptyToAbsolute ℤ X)
  let eq₂ := asIso (emptyToAbsolute (ZMod 2) X)
  obtain ⟨z, hz, hcoeff⟩ := hc
  obtain ⟨F, G, hF, hG, hcomm⟩ :=
    CoverComparison.nerveCoefficientComparison ℤ (ZMod 2) moduloTwo U A.grid K M N
  let z₀ := (M.complex.extendCyclesIso embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom z
  let W := extendAddMap.{0,u,u} G
  let uz := ((Extend.{0,u,u} M.complex).sc 2).mapCyclesIso (forget₂ _ Ab)
  let vz := ((Extend.{0,u,u} N.complex).sc 2).mapCyclesIso (forget₂ _ Ab)
  let z' := vz.hom (cyclesMap W 2 (uz.inv z))
  have huz : uz.hom (uz.inv z) = z := Iso.inv_hom_id_apply uz z
  have hz' : (Extend.{0,u,u} N.complex).iCycles 2 z' =
      W.f 2 ((Extend.{0,u,u} M.complex).iCycles 2 z) := by
    have h1 := congrArg (fun f => f (cyclesMap W 2 (uz.inv z)))
      (((Extend.{0,u,u} N.complex).sc 2).mapCyclesIso_hom_iCycles (forget₂ _ Ab))
    have h2 := congrArg (fun f => f (uz.inv z))
      (((Extend.{0,u,u} M.complex).sc 2).mapCyclesIso_hom_iCycles (forget₂ _ Ab))
    have hx := congrArg (fun f => f (uz.inv z)) (cyclesMap_i W (2 : ℤ))
    exact h1.trans (hx.trans (congrArg (W.f 2) (h2.symm.trans
      (congrArg (fun a => (Extend.{0,u,u} M.complex).iCycles 2 a) huz))))
  refine ⟨z', ?_, ?_⟩
  · apply Subtype.ext
    funext p
    rw [hz']
    change (N.coords 2 ((extendComponent.{0,u,u} N.complex 2).hom
      ((extendComponent.{0,u,u} N.complex 2).inv (G.f 2
        ((extendComponent.{0,u,u} M.complex 2).hom ((Extend.{0,u,u} M.complex).iCycles 2 z)))))).val p = _
    rw [Iso.inv_hom_id_apply, hG, hz]
    rfl
  · have hr := Bockstein.reductionGraph X c
    have hr' : Bockstein.Spec.ReductionGraph X c (rho₂ X c) := by
      unfold rho₂ Bockstein.Spec.graphValue
      rw [dif_pos hr]
      exact hr.exists.choose_spec
    obtain ⟨b, b', hb, hb', hr⟩ := hr'
    let totalCycle := compareCycles A.grid E 2 (ULift.up (cyclesMap eqZ.inv 2 b))
    let totalCycle' := compareCycles K B 2 (ULift.up (cyclesMap eq₂.inv 2 b'))
    have totalClass {R : Type} [CommRing R] {D : CoverGrid (P := AbsolutePair X) U R}
        (V : Relative D) (T : NerveModel D) (eqR : relativeCochains R R (AbsolutePair X) ≅
        ordinaryCochains R R X) (d : (ordinaryCochains R R X).cycles 2) :
        (Tot D).homologyπ 2 (compareCycles D V 2 (ULift.up (cyclesMap eqR.inv 2 d))) =
          (toTotal V T eqR).hom (ULift.up ((ordinaryCochains R R X).homologyπ 2 d)) := by
      rw [compareCycles_class]
      have he := congrArg (fun f => f d) (homologyπ_naturality (i := (2 : ℤ)) eqR.inv)
      unfold toTotal ordinaryClassIso
      exact congrArg (fun z => ((singularIso V (2 : ℤ)).hom ≫
        ((Tot D).extendHomologyIso embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom)
          (ULift.up z)) he.symm
    have hrel : F.f 2 ((Tot A.grid).iCycles 2 totalCycle) =
        (Tot K).iCycles 2 totalCycle' := by
      dsimp only [totalCycle, totalCycle']
      rw [compareCycles_value, compareCycles_value]
      let bZ : (liftedRelative.{0,u,u} ℤ (AbsolutePair X)).X (2 : ℤ) :=
        ULift.up ((relativeCochains ℤ ℤ (AbsolutePair X)).iCycles 2 (cyclesMap eqZ.inv 2 b))
      let b₂ : (liftedRelative.{0,u,u} (ZMod 2) (AbsolutePair X)).X (2 : ℤ) :=
        ULift.up ((relativeCochains (ZMod 2) (ZMod 2) (AbsolutePair X)).iCycles 2
          (cyclesMap eq₂.inv 2 b'))
      obtain ⟨x, hx, hxa⟩ := E.values 2 bZ
      obtain ⟨y, hy, hyb⟩ := B.values 2 b₂
      change F.f 2 ((extendComponent.{0,u,u} (Tot A.grid) 2).hom (E.comparison.f ((2 : ℕ) : ℤ) bZ)) =
        (extendComponent.{0,u,u} (Tot K) 2).hom (B.comparison.f ((2 : ℕ) : ℤ) b₂)
      rw [hxa, hyb]
      change F.f (0+2) (summand A.grid 0 2 x) = summand K 0 2 y
      rw [hF]
      congr 1
      funext p
      apply Subtype.ext
      funext σ
      change moduloTwo ((x p).val σ) = (y p).val σ
      rw [hx, hy]
      change moduloTwo (relativeValue.{0,u,u} bZ σ.val) = relativeValue.{0,u,u} b₂ σ.val
      have hzVal := absoluteCycle_value.{0,u,u} eqZ rfl 2 b σ.val
      have h₂Val := absoluteCycle_value.{0,u,u} eq₂ rfl 2 b' σ.val
      exact (congrArg moduloTwo hzVal).trans ((hr σ.val).symm.trans h₂Val.symm)
    let z₀' := (N.complex.extendCyclesIso embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom z'
    have hGcyc : G.f 2 (M.complex.iCycles 2 z₀) = N.complex.iCycles 2 z₀' := by
      have val {R : Type} [CommRing R] (T : CC.{0,u,u} R) (v : (Extend.{0,u,u} T).cycles 2) :
          T.iCycles 2 ((T.extendCyclesIso embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom v) =
            (extendComponent.{0,u,u} T 2).hom ((Extend.{0,u,u} T).iCycles 2 v) :=
        congrArg (fun f => f v) (extendCyclesIso_hom_iCycles T embeddingUpNat
          (j := 2) (j' := (2 : ℤ)) rfl)
      dsimp only [z₀, z₀']
      rw [val M.complex z, val N.complex z', hz']
      exact (Iso.inv_hom_id_apply (extendComponent.{0,u,u} N.complex 2) _).symm
    have hnerve : F.f 2 ((Tot A.grid).iCycles 2 (cyclesMap M.comparison 2 z₀)) =
        (Tot K).iCycles 2 (cyclesMap N.comparison 2 z₀') := by
      have h0 : (Tot A.grid).iCycles 2 (cyclesMap M.comparison 2 z₀) =
          M.comparison.f 2 (M.complex.iCycles 2 z₀) :=
        congrArg (fun f => f z₀) (cyclesMap_i M.comparison 2)
      have h1 : (Tot K).iCycles 2 (cyclesMap N.comparison 2 z₀') =
          N.comparison.f 2 (N.complex.iCycles 2 z₀') :=
        congrArg (fun f => f z₀') (cyclesMap_i N.comparison 2)
      have h2 := congrArg (fun f => f.f 2 (M.complex.iCycles 2 z₀)) hcomm
      change F.f 2 (M.comparison.f 2 (M.complex.iCycles 2 z₀)) =
        N.comparison.f 2 (G.f 2 (M.complex.iCycles 2 z₀)) at h2
      rw [h0, h1, h2, hGcyc]
    have old := (representationTotal E M c z).mp hcoeff
    have imZ := mapClassByCycle (K := Tot A.grid) (L := Tot K) F 2 totalCycle totalCycle' hrel
    have imN := mapClassByCycle (K := Tot A.grid) (L := Tot K) F 2 _ _ hnerve
    have hold : (Tot A.grid).homologyπ 2 (cyclesMap M.comparison 2 z₀) =
        (Tot A.grid).homologyπ 2 totalCycle := by
      rw [totalClass E M eqZ b, hb]
      exact (congrArg (fun f => f z₀) (homologyπ_naturality (i := 2) M.comparison)).symm.trans old
    rw [hold, imZ] at imN
    let hnew := ((Tot K).sc 2).mapHomologyIso (forget₂ _ Ab)
    have same : (Tot K).homologyπ 2 totalCycle' =
        (Tot K).homologyπ 2 (cyclesMap N.comparison 2 z₀') := by
      apply (AddCommGrpCat.mono_iff_injective hnew.inv).mp inferInstance
      exact imN
    change (Tot K).homologyπ 2 (compareCycles K B 2 (ULift.up (cyclesMap eq₂.inv 2 b'))) = _ at same
    rw [totalClass B N eq₂ b', hb'] at same
    have hcomp : homologyMap N.comparison 2 ((N.complex).homologyπ 2 z₀') =
        (toTotal B N eq₂).hom (ULift.up (rho₂ X c)) :=
      (congrArg (fun f => f z₀') (homologyπ_naturality (i := 2) N.comparison)).trans same.symm
    exact (representationTotal B N (rho₂ X c) z').mpr hcomp

end Coefficients

open CategoryTheory HomologicalComplex
open P202Specs.SmallChainHomology
open CoverComplex.Spec CoverComparison.Spec Augmentation.Spec
open Bockstein.Spec (rho₂)

open private modelRep_unique defect_unique models_exist from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction

theorem formulaInUnitFrames : FormulaInUnitFrames.{u,v} := by
  intro n hn e Y P I _ _ _ _ _ B U hU K₀ line F L hL charts hcharts product D J o o' ho ho'
  obtain ⟨A⟩ := ho.1
  obtain ⟨S⟩ := (ho.2 A).1
  obtain ⟨z, hz, _, hrep⟩ := (ho.2 A).2 S
  obtain ⟨t⟩ := LogClass.logarithms hU L
  obtain ⟨a, ha, _⟩ := LogClass.cocycle hU t
  let p := productPresentation F product charts hcharts A
  let s := productLifts F product charts hcharts A S t
  obtain ⟨w, hw, _, hwrep⟩ := (ho'.2 p).2 s
  have he : w = z + reduceNerve a :=
    defect_unique J s hw (productDefect F product charts hcharts D J A S t hz ha)
  subst w
  letI := CoverComparison.absoluteBridge (ZMod 2) (TopCat.of Y)
  obtain ⟨K, ⟨E⟩, ⟨N⟩⟩ := models_exist hU
  obtain ⟨M⟩ := LogClass.comparison U hU
  obtain ⟨b, hb, hb'⟩ := hrep K E N
  obtain ⟨c, hc, hc'⟩ := reduceRepresents M E N a _
    (ChernNormalization.normalization hU M t ha hL)
  apply modelRep_unique E N (hwrep K E N)
  refine ⟨b + c, ?_, ?_⟩
  · let φ := ((Extend N.complex).iCycles 2 ≫ (extendComponent N.complex 2).hom).hom
    change N.coords 2 (φ (b + c)) = _
    rw [φ.map_add, (N.coords 2).map_add]
    exact congrArg₂ (· + ·) hb hc
  · let r := rho₂ (TopCat.of Y) (ChernNormalization.Spec.firstChern L.val hL)
    let iso := (ordinaryToNerve E N (2 : ℤ)).hom.hom
    let p := ((Extend N.complex).homologyπ (2 : ℤ)).hom
    change iso (ULift.up o + ULift.up r) = p (b + c)
    rw [iso.map_add, p.map_add]
    exact congrArg₂ (· + ·) hb' hc'

theorem formula : Formula.{u} := by
  intro n hn e Y P I _ _ _ _ _ B U hU L hL F product D J o o' ho ho'
  let charts := lineCharts F
  have hcharts : LogClass.Spec.Induces L charts.val :=
    ⟨fun i => (charts.property.1 i).trans (congrFun L.property i), charts.property.2⟩
  exact formulaInUnitFrames hn e B U hU L.val F L hL charts.val hcharts product D J o o' ho ho'

theorem criterionInUnitFrames : CriterionInUnitFrames.{u,v} := by
  intro n hn e Y P I _ _ _ _ _ B U hU K₀ line F L hL charts hcharts D o ho
  obtain ⟨J⟩ := jointCover hn e
  letI : IsTopologicalGroup (SpinCSpec.SpinC n) := (topology_instances hn).2.2
  let prod : JointTargetBundleType.{u} := SpinCLift.jointTargetBundle
  obtain ⟨o', ho', _⟩ := DoubleObstruction.obstruction J (prod B F.val).val U hU
  have he := formulaInUnitFrames hn e B U hU line F L hL charts hcharts prod D J o o' ho ho'
  have hz : o + o = 0 := by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hv := DoubleObstruction.vanishes J (prod B F.val).val U hU o' ho'
  constructor
  · rintro ⟨Q, t, ⟨A⟩⟩
    letI := t
    obtain ⟨s⟩ := (markingEquivalence.{u,v} hn e B line F prod).mpr ⟨A⟩
    have h := hv.mpr ⟨⟨Q, t, s⟩⟩
    exact add_left_cancel (he.symm.trans (h.trans hz.symm))
  · intro h
    rw [h, hz] at he
    obtain ⟨⟨Q, t, s⟩⟩ := hv.mp he
    letI := t
    exact ⟨Q, t, (markingEquivalence.{u,v} hn e B line F prod).mp ⟨s⟩⟩


theorem prescribedCriterion : PrescribedCriterion.{u} := by
  intro n hn e Y P I _ _ _ _ _ B U hU L hL D o ho
  let F := SpinCLift.unitFrameBundle L.val
  let charts := lineCharts F
  have hcharts : LogClass.Spec.Induces L charts.val :=
    ⟨fun i => (charts.property.1 i).trans (congrFun L.property i), charts.property.2⟩
  exact criterionInUnitFrames hn e B U hU L.val F L hL charts.val hcharts D o ho

theorem existingDeterminant : ExistingDeterminant.{u} := by
  intro n hn e Y P Q I _ _ _ _ t _ B S L hL F U hU T hT A hA D o ho
  let ident : UnitaryIso L L := {
    scalar := fun j i x => L.g j i x
    continuous_scalar := fun j i => continuousOn_iff_continuous_domRestrict.mp
      ((L.continuousOn_g j i).mono (fun _ h => ⟨h.2, h.1⟩))
    compatible := fun i i' j j' x hi hi' hj hj' =>
      (L.comp j i i' x hj hi hi').trans (L.comp j j' i' x hj hj' hi').symm
  }
  exact (criterionInUnitFrames hn e B U hU L F T hT A hA D o ho).mp
    ⟨Q, t, ⟨⟨S, L, hL, ident⟩⟩⟩

end Geo0702.Spin.DeterminantObstruction
