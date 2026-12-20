import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Lines
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Principal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.UnitCircle
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option linter.checkUnivs false

noncomputable section

namespace Geo0702.Spin.Lines

open Set Bundle Filter
open scoped Topology
open Specs.Geo0702.Spin.Lines

abbrev UnitTransitions : Specs.Geo0702.Spin.Lines.UnitTransitionsType :=
  @Specs.Geo0702.Spin.Lines.UnitTransitions
abbrev RealMetricLine : Specs.Geo0702.Spin.Lines.RealMetricLineType :=
  @Specs.Geo0702.Spin.Lines.RealMetricLine
abbrev HermitianLine : Specs.Geo0702.Spin.Lines.HermitianLineType :=
  @Specs.Geo0702.Spin.Lines.HermitianLine
abbrev SmoothUnitTransitions : Specs.Geo0702.Spin.Lines.SmoothUnitTransitionsType :=
  @Specs.Geo0702.Spin.Lines.SmoothUnitTransitions
abbrev SmoothRealMetricLine : Specs.Geo0702.Spin.Lines.SmoothRealMetricLineType :=
  @Specs.Geo0702.Spin.Lines.SmoothRealMetricLine
abbrev SmoothHermitianLine : Specs.Geo0702.Spin.Lines.SmoothHermitianLineType :=
  @Specs.Geo0702.Spin.Lines.SmoothHermitianLine
abbrev bundleCore : Specs.Geo0702.Spin.Lines.bundleCoreType :=
  @Specs.Geo0702.Spin.Lines.bundleCore
abbrev lineCore : Specs.Geo0702.Spin.Lines.lineCoreType :=
  @Specs.Geo0702.Spin.Lines.lineCore
abbrev frameCore : Specs.Geo0702.Spin.Lines.frameCoreType :=
  @Specs.Geo0702.Spin.Lines.frameCore
abbrev lineLength : Specs.Geo0702.Spin.Lines.lineLengthType :=
  @Specs.Geo0702.Spin.Lines.lineLength
abbrev UnitVectorSpace : Specs.Geo0702.Spin.Lines.UnitVectorSpaceType :=
  @Specs.Geo0702.Spin.Lines.UnitVectorSpace
abbrev tensor : Specs.Geo0702.Spin.Lines.tensorType :=
  @Specs.Geo0702.Spin.Lines.tensor
abbrev dual : Specs.Geo0702.Spin.Lines.dualType :=
  @Specs.Geo0702.Spin.Lines.dual
abbrev liftTransitions : Specs.Geo0702.Spin.Lines.liftTransitionsType :=
  @Specs.Geo0702.Spin.Lines.liftTransitions
abbrev UnitVectorChoice : Specs.Geo0702.Spin.Lines.UnitVectorChoiceType :=
  @Specs.Geo0702.Spin.Lines.UnitVectorChoice
abbrev signBit : Specs.Geo0702.Spin.Lines.signBitType :=
  @Specs.Geo0702.Spin.Lines.signBit
abbrev edgePath : Specs.Geo0702.Spin.Lines.edgePathType :=
  @Specs.Geo0702.Spin.Lines.edgePath
abbrev complexOrientation : Specs.Geo0702.Spin.Lines.complexOrientationType :=
  @Specs.Geo0702.Spin.Lines.complexOrientation

abbrev lowerTransitions : Specs.Geo0702.Spin.Lines.lowerTransitionsType :=
  @Specs.Geo0702.Spin.Lines.lowerTransitions
abbrev SmoothPrincipalTransitions : Specs.Geo0702.Spin.Lines.SmoothPrincipalTransitionsType :=
  @Specs.Geo0702.Spin.Lines.SmoothPrincipalTransitions

private lemma sign_cases (s : Sign) : s = 1 ∨ s = -1 := by
  have h : |(s : ℝ)| = 1 := by
    simpa only [Real.norm_eq_abs] using mem_sphere_zero_iff_norm.mp s.property
  rcases le_total 0 (s : ℝ) with h₀ | h₀
  · left
    exact Subtype.ext ((abs_of_nonneg h₀).symm.trans h)
  · right
    apply Subtype.ext
    change (s : ℝ) = -(1 : ℝ)
    rw [abs_of_nonpos h₀] at h
    exact neg_eq_iff_eq_neg.mp h

private lemma sign_neg_mul_neg : (-1 : Sign) * (-1 : Sign) = 1 :=
  Subtype.ext (by change (-1 : ℝ) * (-1) = 1; norm_num)

private lemma signBit_one : signBit (1 : Sign) = 0 := by
  change (if (1 : ℝ) = 1 then _ else _) = _
  simp

private lemma signBit_neg : signBit (-1 : Sign) = 1 := by
  change (if (-1 : ℝ) = 1 then _ else _) = _
  norm_num

theorem signBitEquiv : SignBitEquiv := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    rcases sign_cases a with rfl | rfl <;> rcases sign_cases b with rfl | rfl <;>
      simp_all only [signBit_one, signBit_neg, zero_ne_one, one_ne_zero]
  · intro a
    fin_cases a
    · exact ⟨1, signBit_one⟩
    · exact ⟨-1, signBit_neg⟩
  · intro a b
    rcases sign_cases a with rfl | rfl <;> rcases sign_cases b with rfl | rfl <;>
      simp [signBit_one, signBit_neg, sign_neg_mul_neg]; decide

def signEquiv : ConstructSignEquivType :=
  ⟨{ Equiv.ofBijective (fun s : Sign => Multiplicative.ofAdd (signBit s))
        (Multiplicative.ofAdd.bijective.comp signBitEquiv.1) with
      map_mul' := fun x y => signBitEquiv.2 x y }, fun _ => rfl⟩

theorem complexOrientationInvariant : ComplexOrientationInvariant := by
  intro z
  refine ⟨det_rotation z, ?_⟩
  rw [← Complex.basisOneI.orientation_map]
  exact (Complex.basisOneI.orientation_comp_linearEquiv_eq_iff_det_pos _).mpr
    (by rw [det_rotation]; exact zero_lt_one)

abbrev lineVectorCore : Specs.Geo0702.Spin.Lines.lineVectorCoreType :=
  @Specs.Geo0702.Spin.Lines.lineVectorCore
abbrev linePairing : Specs.Geo0702.Spin.Lines.linePairingType :=
  @Specs.Geo0702.Spin.Lines.linePairing

universe u₁ v₁ w₁
theorem linePairingInvariant {M : Type u₁} [TopologicalSpace M] {ι : Type v₁} :
    LinePairingInvariant.{u₁, v₁, w₁} (M := M) (ι := ι) := by
  intro K _ T i j x v w
  let z : K := T.g j i x
  change (z * v) * star (z * w) = v * star w
  have hz : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (T.g j i x).property
  have hunit : z * star z = 1 := by
    simp [RCLike.star_def, RCLike.mul_conj, hz]
  rw [star_mul]
  calc
    (z * v) * (star w * star z) = (z * star z) * (v * star w) := by ac_rfl
    _ = v * star w := by rw [hunit, one_mul]

private theorem signDiscrete : DiscreteTopology Sign := by
  let : Finite Sign := Finite.of_injective signBit signBitEquiv.1.1
  infer_instance

universe u v

section Principal

variable {G M P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace M]
  [TopologicalSpace P]
local notation "Chart" => Specs.Geo0702.Core.Principal.PrincipalChart

private def totalTransition (B : PrincipalBundle G M P) (i j : Chart B.proj B.action)
    (x : M) : G := by
  classical
  exact if h : x ∈ i.baseSet ∩ j.baseSet then i.transition j ⟨x, h⟩ else 1

private theorem continuous_totalTransition (B : PrincipalBundle G M P)
    (i j : Chart B.proj B.action) :
    ContinuousOn (totalTransition B i j) (i.baseSet ∩ j.baseSet) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let sec : (i.baseSet ∩ j.baseSet : Set M) → B.proj ⁻¹' i.baseSet :=
    fun x => ⟨j.section ⟨x.val, x.property.2⟩, by
      change B.proj (j.section _) ∈ i.baseSet
      rw [j.section_proj]
      exact x.property.1⟩
  have hs : Continuous sec := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (j.trivialization.symm.continuous.comp
      ((continuous_subtype_val.subtype_mk _).prodMk continuous_const))
  refine (continuous_snd.comp (i.trivialization.continuous.comp hs)).congr ?_
  intro x
  change i.transition j x = totalTransition B i j x
  rw [totalTransition, dite_eq_left x.property]

def presentPrincipal : PresentPrincipalType.{u} := by
  intro M P G _ _ _ _ B
  refine ⟨{
    baseSet := fun i => i.val.baseSet
    isOpen_baseSet := fun i => i.val.isOpen_baseSet
    covers := fun x => by
      obtain ⟨c, hc, hx⟩ := B.covers x
      exact ⟨⟨c, hc⟩, hx⟩
    g := fun i j => totalTransition B i.val j.val
    continuousOn_g := fun i j => continuous_totalTransition B i.val j.val
    self := ?_
    comp := ?_ }, ?_⟩
  · intro i x hi
    rw [totalTransition, dite_eq_left (show x ∈ i.val.baseSet ∩ i.val.baseSet from ⟨hi, hi⟩)]
    change (i.val.trivialization (i.val.trivialization.symm (⟨x, hi⟩, 1))).2 = 1
    simp
  · intro i j k x hi hj hk
    exact (show totalTransition B i.val j.val x * totalTransition B j.val k.val x =
      totalTransition B i.val k.val x from by
        simp only [totalTransition, dite_eq_left (show x ∈ i.val.baseSet ∩ j.val.baseSet from ⟨hi, hj⟩),
          dite_eq_left (show x ∈ j.val.baseSet ∩ k.val.baseSet from ⟨hj, hk⟩),
          dite_eq_left (show x ∈ i.val.baseSet ∩ k.val.baseSet from ⟨hi, hk⟩)]
        exact Geo0702.transitionCocycle B i.val j.val k.val x hi hj hk)
  · exact ⟨rfl, fun i j x hi hj => dite_eq_left (show x ∈ i.val.baseSet ∩ j.val.baseSet from ⟨hi, hj⟩)⟩

variable [IsTopologicalGroup G] {ι : Type v}
variable (T : UnitTransitions G M ι)

private def frameAction (p : (frameCore T).TotalSpace) (g : G) :
    (frameCore T).TotalSpace :=
  ⟨p.proj, @HMul.hMul G G G _ p.2 g⟩

private theorem frameAction_coord (i : ι) (p : (frameCore T).TotalSpace) (g : G) :
    ((frameCore T).localTriv i (frameAction T p g)).2 =
    ((frameCore T).localTriv i p).2 * g := by
  change T.g i ((frameCore T).indexAt p.proj) p.proj * ((show G from p.2) * g) =
    T.g i ((frameCore T).indexAt p.proj) p.proj * (show G from p.2) * g
  rw [mul_assoc]

private theorem frameAction_continuous :
    Continuous (fun z : (frameCore T).TotalSpace × G => frameAction T z.1 z.2) := by
  let Z := frameCore T
  rw [continuous_iff_continuousAt]
  intro z
  let i := Z.indexAt z.1.proj
  let e := Z.localTriv i
  have hz : z.1.proj ∈ T.baseSet i := Z.mem_baseSet_at _
  have hn : {w : Z.TotalSpace × G | w.1.proj ∈ T.baseSet i} ∈ 𝓝 z :=
    ((T.isOpen_baseSet i).preimage (Z.continuous_proj.comp continuous_fst)).mem_nhds hz
  refine (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
    (f := fun w : Z.TotalSpace × G => frameAction T w.1 w.2) hn).2 ?_
  have hc : ContinuousAt (fun w : Z.TotalSpace × G => e w.1) z :=
    (e.continuousAt (e.mem_source.mpr hz)).comp continuous_fst.continuousAt
  refine (Z.continuous_proj.comp continuous_fst).continuousAt.prodMk
    ((continuous_snd.continuousAt.comp hc).mul continuous_snd.continuousAt) |>.congr ?_
  filter_upwards [hn] with w hw
  exact (Prod.ext (e.proj_toFun w.1 (e.mem_source.mpr hw)) (frameAction_coord T i w.1 w.2)).symm

private def frameRightAction :
    RightAction G (frameCore T).TotalSpace where
  act := frameAction T
  act_one p := by
    cases p with
    | mk x y => exact congrArg (TotalSpace.mk x) (mul_one (show G from y))
  act_mul p g h := by
    cases p with
    | mk x y => exact congrArg (TotalSpace.mk x) (mul_assoc (show G from y) g h)

private lemma frameBaseSubset (i : ι) : T.baseSet i ⊆ ((frameCore T).localTriv i).baseSet :=
  fun _ hx => hx

private def frameChart (i : ι) : Chart (frameCore T).proj (frameRightAction T) where
  baseSet := T.baseSet i
  isOpen_baseSet := T.isOpen_baseSet i
  trivialization := ((frameCore T).localTriv i).preimageHomeomorph (frameBaseSubset T i)
  over_base p := congrArg (fun z => z.1.val)
    (Trivialization.preimageHomeomorph_apply ((frameCore T).localTriv i) (frameBaseSubset T i) p)
  equivariant p g h := by
    simp only [Trivialization.preimageHomeomorph_apply]
    exact frameAction_coord T i p.val g

private theorem frameChart_coord (i : ι) (p : (frameCore T).proj ⁻¹' (frameChart T i).baseSet) :
    ((frameChart T i).trivialization p).2 = ((frameCore T).localTriv i p.val).2 :=
  congrArg Prod.snd
    (Trivialization.preimageHomeomorph_apply ((frameCore T).localTriv i) (frameBaseSubset T i) p)

private theorem frameChart_section (i : ι) (x : (frameChart T i).baseSet) :
    (frameChart T i).section x =
      ⟨x.val, T.g ((frameCore T).indexAt x.val) i x.val⟩ := by
  let Z := frameCore T
  let c := frameChart T i
  let k := Z.indexAt x.val
  let p : Z.proj ⁻¹' c.baseSet := ⟨⟨x.val, T.g k i x.val⟩, x.property⟩
  have hp : c.trivialization p = (x, 1) := by
    apply Prod.ext
    · exact Subtype.ext (c.over_base p)
    · rw [frameChart_coord]
      change T.g i k x.val * T.g k i x.val = 1
      rw [T.comp i k i x.val x.property (Z.mem_baseSet_at _) x.property, T.self i x.val x.property]
  exact congrArg Subtype.val (c.trivialization.symm_apply_eq.mpr hp.symm)

private theorem frameChart_transition (i j : ι) (x : M)
    (hi : x ∈ (frameChart T i).baseSet) (hj : x ∈ (frameChart T j).baseSet) :
    (frameChart T i).transition (frameChart T j) ⟨x, hi, hj⟩ = T.g i j x := by
  unfold Specs.Geo0702.Core.Principal.PrincipalChart.transition
  rw [frameChart_coord]
  let k := (frameCore T).indexAt x
  have hs := frameChart_section T j ⟨x, hj⟩
  change ((frameCore T).localTriv i ((frameChart T j).section ⟨x, hj⟩)).2 = T.g i j x
  rw [hs]
  change T.g i k x * T.g k j x = T.g i j x
  exact T.comp i k j x hi ((frameCore T).mem_baseSet_at x) hj

def realizeFrames : RealizeFramesType.{u, v} := by
  intro M G _ _ _ _ ι T
  let B : FramePrincipalType T :=
    { group_topology := inferInstance
      proj := (frameCore T).proj
      continuous_proj := (frameCore T).continuous_proj
      action := frameRightAction T
      continuous_action := frameAction_continuous T
      proj_act := by intros; rfl
      charts := Set.range (frameChart T)
      covers := fun x => ⟨frameChart T ((frameCore T).indexAt x), ⟨_, rfl⟩,
        (frameCore T).mem_baseSet_at x⟩ }
  exact ⟨B, fun _ => rfl, fun _ _ => rfl, frameChart T, rfl, fun _ => rfl,
    frameChart_coord T, frameChart_transition T⟩

end Principal

def associateLine : AssociateLineType.{u} := by
  intro M P _ _ K _ B
  let T := presentPrincipal B
  exact ⟨lowerTransitions T.val, T.property.1, T.property.2⟩

section Edge

variable {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]

abbrev chooseUnitVectors : Specs.Geo0702.Spin.Lines.chooseUnitVectorsType :=
  @Specs.Geo0702.Spin.Lines.chooseUnitVectors

theorem signCovering : SignCovering (P := P) (M := M) := by
  intro B x
  let : DiscreteTopology Sign := signDiscrete
  obtain ⟨c, _, hx⟩ := B.covers x
  exact ⟨inferInstance, c.baseSet, hx, c.isOpen_baseSet,
    c.isOpen_baseSet.preimage B.continuous_proj, c.trivialization, c.over_base⟩

private theorem act_transitive {G : Type u} [Group G] [TopologicalSpace G]
    (B : PrincipalBundle G M P) (p q : P) (h : B.proj q = B.proj p) :
    ∃ g : G, q = B.action.act p g := by
  obtain ⟨c, _, hp⟩ := B.covers (B.proj p)
  let pc : B.proj ⁻¹' c.baseSet := ⟨p, hp⟩
  let qc : B.proj ⁻¹' c.baseSet := ⟨q, by change B.proj q ∈ c.baseSet; rw [h]; exact hp⟩
  let g := (c.trivialization pc).2⁻¹ * (c.trivialization qc).2
  have hg : B.proj (B.action.act p g) ∈ c.baseSet := by rwa [B.proj_act]
  let pg : B.proj ⁻¹' c.baseSet := ⟨B.action.act p g, hg⟩
  refine ⟨g, congrArg Subtype.val (c.trivialization.injective (a₁ := qc) (a₂ := pg) ?_)⟩
  apply Prod.ext
  · apply Subtype.ext
    rw [c.over_base, c.over_base]
    change B.proj q = B.proj (B.action.act p g)
    rw [B.proj_act]
    exact h
  · rw [show pg = ⟨B.action.act pc.val g, hg⟩ from rfl, c.equivariant pc g hg]
    simp [g]

def edgeDiscrepancy : ConstructDiscrepancyType.{u} := by
  intro M P _ _ B
  let cov : IsCoveringMap B.proj := fun x => (signCovering (M := M) (P := P) B x).to_isEvenlyCovered_preimage
  let lift (s : UnitVectorChoice B) (e : P202Specs.SingularChains.Simplex (TopCat.of M) 1) :=
    cov.liftPath (edgePath e) (s.vector (edgePath e 0)) (s.over _).symm
  have sameFiber (s : UnitVectorChoice B) (e : P202Specs.SingularChains.Simplex (TopCat.of M) 1) :
      B.proj (lift s e 1) = B.proj (s.vector (edgePath e 1)) :=
    (congrFun (cov.liftPath_lifts (edgePath e) _ (s.over _).symm) 1).trans (s.over _).symm
  let g (s : UnitVectorChoice B) (e : P202Specs.SingularChains.Simplex (TopCat.of M) 1) :=
    (act_transitive B _ _ (sameFiber s e)).choose
  refine ⟨fun s e => signBit (g s e).down, ?_⟩
  intro s e L hproj hinit
  have hL : L = lift s e := (cov.eq_liftPath_iff' (s.over _).symm).mpr ⟨hproj, hinit⟩
  refine ⟨g s e, ?_, rfl⟩
  rw [hL]
  exact (act_transitive B _ _ (sameFiber s e)).choose_spec

end Edge

section UnitVectors

variable {M : Type u} [TopologicalSpace M] {ι : Type v} {K : Type*} [NontriviallyNormedField K]

def frameUnitHomeomorph (T : UnitTransitions (UnitScalars K) M ι) :
    FrameUnitHomeomorphType T := by
  let F := frameCore T
  let L := lineCore T
  let intoLine (p : F.TotalSpace) : L.TotalSpace :=
    ⟨p.proj, ((show UnitScalars K from p.2) : K)⟩
  let toUnit (p : F.TotalSpace) : UnitVectorSpace T :=
    ⟨intoLine p, mem_sphere_zero_iff_norm.mp (show UnitScalars K from p.2).property⟩
  let fromUnit (p : UnitVectorSpace T) : F.TotalSpace :=
    ⟨p.val.proj, ⟨p.val.2, mem_sphere_zero_iff_norm.mpr p.property⟩⟩
  refine ⟨{
    toFun := toUnit
    invFun := fromUnit
    left_inv := by rintro ⟨x, z⟩; rfl
    right_inv := by rintro ⟨⟨x, z⟩, hz⟩; rfl
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ => ⟨rfl, rfl⟩⟩
  · apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro p
    apply (FiberBundle.continuousAt_totalSpace K intoLine).mpr
    refine ⟨F.continuous_proj.continuousAt, ?_⟩
    change ContinuousAt (fun q : F.TotalSpace =>
      ((F.localTrivAt p.proj q).2 : K)) p
    exact continuous_subtype_val.continuousAt.comp (continuous_snd.continuousAt.comp
      ((F.localTrivAt p.proj).continuousAt
        ((F.localTrivAt p.proj).mem_source.mpr (F.mem_baseSet_at p.proj))))
  · rw [continuous_iff_continuousAt]
    intro p
    apply (FiberBundle.continuousAt_totalSpace (UnitScalars K) fromUnit).mpr
    refine ⟨L.continuous_proj.continuousAt.comp continuous_subtype_val.continuousAt, ?_⟩
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    change ContinuousAt (fun q : UnitVectorSpace T => (L.localTrivAt p.val.proj q.val).2) p
    exact continuous_snd.continuousAt.comp
      (((L.localTrivAt p.val.proj).continuousAt
        ((L.localTrivAt p.val.proj).mem_source.mpr (L.mem_baseSet_at p.val.proj))).comp
          continuous_subtype_val.continuousAt)

def liftedFrameComparison {H : Type*} [Group H] [TopologicalSpace H] [ContinuousMul H]
    (T : UnitTransitions H M ι) : LiftedFrameComparisonType T := by
  let F := frameCore (liftTransitions T)
  let Z := frameCore T
  let down (p : F.TotalSpace) : Z.TotalSpace := ⟨p.proj, (show ULift.{u} H from p.2).down⟩
  let up (p : Z.TotalSpace) : F.TotalSpace := ⟨p.proj, ULift.up (show H from p.2)⟩
  refine ⟨{
    toFun := down
    invFun := up
    left_inv := by rintro ⟨x, z⟩; rfl
    right_inv := by rintro ⟨x, z⟩; rfl
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ => ⟨rfl, rfl⟩⟩
  · rw [continuous_iff_continuousAt]
    intro p
    apply (FiberBundle.continuousAt_totalSpace H down).mpr
    refine ⟨F.continuous_proj.continuousAt, ?_⟩
    change ContinuousAt (fun q : F.TotalSpace => (F.localTrivAt p.proj q).2.down) p
    exact Homeomorph.ulift.continuous.continuousAt.comp (continuous_snd.continuousAt.comp
      ((F.localTrivAt p.proj).continuousAt
        ((F.localTrivAt p.proj).mem_source.mpr (F.mem_baseSet_at p.proj))))
  · rw [continuous_iff_continuousAt]
    intro p
    apply (FiberBundle.continuousAt_totalSpace (ULift.{u} H) up).mpr
    refine ⟨Z.continuous_proj.continuousAt, ?_⟩
    change ContinuousAt (fun q : Z.TotalSpace => ULift.up (Z.localTrivAt p.proj q).2) p
    exact Homeomorph.ulift.symm.continuous.continuousAt.comp (continuous_snd.continuousAt.comp
      ((Z.localTrivAt p.proj).continuousAt
        ((Z.localTrivAt p.proj).mem_source.mpr (Z.mem_baseSet_at p.proj))))

def unitFrames : UnitFramesConstructionType.{u, v} := by
  intro M _ ι K _ T
  let B := realizeFrames (liftTransitions T)
  let h₁ := liftedFrameComparison T
  let h₂ := frameUnitHomeomorph T
  let e := h₁.val.trans h₂.val
  have over (p : (frameCore (liftTransitions T)).TotalSpace) : (e p).val.proj = p.proj :=
    (h₂.property (h₁.val p)).1.trans (h₁.property p).1
  have coord (p : (frameCore (liftTransitions T)).TotalSpace) :
      (show K from (e p).val.2) = ((show ULift.{u} (UnitScalars K) from p.2).down : K) :=
    (h₂.property (h₁.val p)).2.trans (congrArg (fun z : UnitScalars K => (z : K)) (h₁.property p).2)
  refine ⟨B.val, B.property, e, fun p => ⟨(B.property.1 p).trans (over p).symm, ?_⟩⟩
  intro g
  refine ⟨(over _).trans ((B.property.1 _).symm.trans
    ((B.val.proj_act p g).trans ((B.property.1 p).trans (over p).symm))), ?_⟩
  rw [coord, coord, B.property.2.1]
  rfl

end UnitVectors

section Smooth

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.BundleData

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
  {ι : Type v}

def smoothTensor {J : Type*} (T : SmoothUnitTransitions (K := K) S ι)
    (U : SmoothUnitTransitions (K := K) S J) : SmoothTensorType T U := by
  refine ⟨⟨tensor T.toUnitTransitions U.toUnitTransitions, ?_⟩, rfl⟩
  intro i j x hx
  obtain ⟨hT, eT⟩ := T.smooth_g i.1 j.1 x ⟨hx.1.1, hx.2.1⟩
  obtain ⟨hU, eU⟩ := U.smooth_g i.2 j.2 x ⟨hx.1.2, hx.2.2⟩
  refine ⟨hT.mul hU, ?_⟩
  intro c hc hcx
  obtain ⟨V, hV, hxV, f, hf, ef⟩ := eT c hc hcx
  obtain ⟨W, hW, hxW, g, hg, eg⟩ := eU c hc hcx
  refine ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩, fun y => f y * g y,
    (hf.mono inter_subset_left).mul (hg.mono inter_subset_right), ?_⟩
  exact ef.mul eg

def smoothDual (T : SmoothUnitTransitions (K := K) S ι) : SmoothDualType T := by
  refine ⟨⟨dual T.toUnitTransitions, ?_⟩, rfl⟩
  intro i j x hx
  obtain ⟨hT, eT⟩ := T.smooth_g i j x hx
  have hn : (T.g i j x : K) ≠ 0 := ne_zero_of_mem_unit_sphere (T.g i j x)
  refine ⟨hT.inv₀ hn, ?_⟩
  intro c hc hcx
  obtain ⟨V, hV, hxV, f, hf, ef⟩ := eT c hc hcx
  have fx : f (c x).val = (T.g i j x : K) := ef.self_of_nhds
  have fn : f (c x).val ≠ 0 := fx ▸ hn
  have hN : {y : Euclidean n | f y ≠ 0} ∈ 𝓝 (c x).val :=
    ((hf.continuousOn.continuousAt (hV.mem_nhds hxV)).eventually_ne fn)
  obtain ⟨W, hWf, hW, hxW⟩ := mem_nhds_iff.mp (inter_mem (hV.mem_nhds hxV) hN)
  refine ⟨W, hW, hxW, fun y => (f y)⁻¹,
    (hf.mono (fun y hy => (hWf hy).1)).inv (fun y hy => (hWf hy).2), ?_⟩
  exact ef.inv

private lemma smoothOnBase_congr {f g : M → K} {V : Set M} (hV : IsOpen V)
    (hf : SmoothOnBase S f V) (hfg : Set.EqOn f g V) : SmoothOnBase S g V := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hV.mem_nhds hx) hfg
  refine ⟨(hf x hx).1.congr he, ?_⟩
  intro c hc hcx
  obtain ⟨W, hW, hxW, F, hF, eF⟩ := (hf x hx).2 c hc hcx
  exact ⟨W, hW, hxW, F, hF, eF.trans he⟩

def presentSmoothPrincipal {P : Type u} [TopologicalSpace P] {K : Type}
    [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) M P) :
    PresentSmoothPrincipalType S B := by
  intro hs
  let T := (presentPrincipal B).val
  have hT := (presentPrincipal B).property
  refine ⟨⟨lowerTransitions T, ?_⟩, ?_⟩
  · intro i j
    obtain ⟨f, hf, he⟩ := hs i j
    change SmoothOnBase S (fun x => ((T.g i j x).down : K)) (T.baseSet i ∩ T.baseSet j)
    rw [hT.1]
    refine smoothOnBase_congr (i.val.isOpen_baseSet.inter j.val.isOpen_baseSet) hf ?_
    intro x hx
    exact (he ⟨x, hx⟩).trans (congrArg (fun z => (z.down : K)) (hT.2 i j x hx.1 hx.2)).symm
  · exact ⟨hT.1, fun i j x hi hj => hT.2 i j x hi hj⟩

def realizeSmoothFrames {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    (T : SmoothUnitTransitions (K := K) S ι) : RealizeSmoothFramesType T := by
  let R := realizeFrames (liftTransitions T.toUnitTransitions)
  refine ⟨R.val, R.property, ?_⟩
  obtain ⟨_, _, c, hc, hbase, _, htrans⟩ := R.property
  rintro ⟨ci, hci⟩ ⟨cj, hcj⟩
  rw [hc] at hci hcj
  obtain ⟨i, rfl⟩ := hci
  obtain ⟨j, rfl⟩ := hcj
  refine ⟨fun x => (T.g i j x : K), ?_, ?_⟩
  · change SmoothOnBase S _ ((c i).baseSet ∩ (c j).baseSet)
    rw [hbase, hbase]
    exact T.smooth_g i j
  · intro x
    exact (congrArg (fun z => (z.down : K)) (htrans i j x.val x.property.1 x.property.2)).symm

end Smooth


section SmoothAtlas

open _root_.SmoothManifolds _root_.SmoothManifolds.BundleData
open Specs.Geo0702.Core.Principal (openManifold)
open Specs.Geo0702.Spin.UnitCircle (coordinates circleAtlasValue)

open private circleAtlas_compatible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.UnitCircle

abbrev circleFrameAtlas : CircleFrameAtlasType := Specs.Geo0702.Spin.Lines.circleFrameAtlas

private theorem circleFrameAtlas_compatible :
    IsContDiffAtlas (⊤ : ℕ∞) (Geo0702.Spin.Lines.circleFrameAtlas.{u}) :=
  transportAtlas_isContDiffAtlas _ _ _ circleAtlas_compatible

theorem circleFrameManifold : CircleFrameManifoldType.{u} := by
  let : SecondCountableTopology (ULift.{u} Circle) :=
    (Homeomorph.ulift : ULift.{u} Circle ≃ₜ Circle).secondCountableTopology
  exact ⟨⟨⟨inferInstance, inferInstance, _, circleFrameAtlas_compatible.1⟩,
    ⟨_, maximalExtension_isMaximal circleFrameAtlas_compatible⟩⟩, rfl, rfl⟩

private def OpenScalarTest {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (S : SmoothManifold n a M) (U : Set M) (hU : IsOpen U) (g : U → K) : Prop :=
  ∀ x : U, ContinuousAt g x ∧ ∀ c ∈ openSubsetAtlas S.smoothStructure.val U hU, x ∈ c.source →
    ∃ W : Set (Euclidean n), IsOpen W ∧ (c x).val ∈ W ∧
      ∃ F : Euclidean n → K, ContDiffOn ℝ (⊤ : ℕ∞) F W ∧
        (fun y => F (c y).val) =ᶠ[𝓝 x] g

private theorem openScalarTest_iff {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (S : SmoothManifold n a M) (U : Set M) (hU : IsOpen U) (g : U → K) :
    (∃ F : M → K, SmoothOnBase S F U ∧ ∀ x : U, F x = g x) ↔
      OpenScalarTest S U hU g := by
  constructor
  · rintro ⟨f, hf, he⟩ x
    have hg : g = f ∘ Subtype.val := funext fun y => (he y).symm
    rw [hg]
    refine ⟨(hf x.val x.property).1.comp continuousAt_subtype_val, ?_⟩
    rintro _ ⟨hne, c, hc, rfl⟩ hx
    obtain ⟨W, hW, hxW, F, hF, hEq⟩ := (hf x.val x.property).2 c hc
      (by simpa only [OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hx)
    exact ⟨W, hW, hxW, F, hF, hEq.comp_tendsto continuousAt_subtype_val⟩
  · classical
    intro h
    let f (x : M) := if hx : x ∈ U then g ⟨x, hx⟩ else 0
    have he (x : U) : f x = g x := dite_eq_left x.property
    refine ⟨f, ?_, he⟩
    intro x hx
    let z : U := ⟨x, hx⟩
    have hg : g = f ∘ Subtype.val := funext fun y => (he y).symm
    have hz := h z
    rw [hg] at hz
    refine ⟨hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hz.1, ?_⟩
    intro c hc hcx
    obtain ⟨W, hW, hxW, F, hF, hEq⟩ := hz.2
      (c.subtypeRestr (s := ⟨U, hU⟩) ⟨z⟩) ⟨⟨z⟩, c, hc, rfl⟩
      (by simpa only [OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hcx)
    refine ⟨W, hW, hxW, F, hF, ?_⟩
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq z]
    exact hEq

private theorem continuousAt_unit_iff {X : Type*} [TopologicalSpace X] {K : Type}
    [NontriviallyNormedField K] {f : X → ULift.{u} (UnitScalars K)} {x : X} :
    ContinuousAt f x ↔ ContinuousAt (fun y => (f y).down.val) x :=
  (Topology.IsEmbedding.subtypeVal.comp Homeomorph.ulift.isEmbedding).isInducing.continuousAt_iff

private theorem liftedSignDiscrete : DiscreteTopology (ULift.{u} Sign) := by
  have : DiscreteTopology Sign := signDiscrete
  exact (Homeomorph.ulift : ULift.{u} Sign ≃ₜ Sign).symm.discreteTopology

theorem signFrameManifold : SignFrameManifoldType.{u} := by
  have : DiscreteTopology (ULift.{u} Sign) := liftedSignDiscrete
  let modelZero : ModelSpace 0 .euclidean := ⟨0, mem_univ _⟩
  have modelConstant (f : ModelSpace 0 .euclidean → ModelSpace 0 .euclidean)
      (s : Set (ModelSpace 0 .euclidean)) : ContDiffOnModel (⊤ : ℕ∞) f s := by
    intro x hx
    exact ⟨univ, isOpen_univ, mem_univ _, fun _ => 0, contDiffOn_const,
      fun _ _ _ => Subsingleton.elim _ _⟩
  have hA : IsContDiffAtlas (⊤ : ℕ∞) (univ : Set (ModelChart 0 .euclidean (ULift.{u} Sign))) := by
    refine ⟨?_, fun c _ d _ => ⟨modelConstant _ _, modelConstant _ _⟩⟩
    intro z
    let c : ModelChart 0 .euclidean (ULift.{u} Sign) :=
      { toFun := fun _ => modelZero
        invFun := fun _ => z
        source := {z}
        target := univ
        map_source' := fun _ _ => mem_univ _
        map_target' := fun _ _ => mem_singleton _
        left_inv' := fun _ hx => (mem_singleton_iff.mp hx).symm
        right_inv' := fun _ _ => Subsingleton.elim _ _
        open_source := isOpen_discrete _
        open_target := isOpen_univ
        continuousOn_toFun := continuousOn_const
        continuousOn_invFun := continuousOn_const }
    exact ⟨c, mem_univ _, mem_singleton _⟩
  let : SecondCountableTopology (ULift.{u} Sign) :=
    (Homeomorph.ulift : ULift.{u} Sign ≃ₜ Sign).secondCountableTopology
  exact ⟨⟨⟨inferInstance, inferInstance, _, hA.1⟩, ⟨_, maximalExtension_isMaximal hA⟩⟩⟩

theorem signOverlapSmooth : SignOverlapSmoothType.{u} := by
  intro n a M _ S L U hU f
  have : DiscreteTopology (ULift.{u} Sign) := liftedSignDiscrete
  change (∃ g : M → ℝ, SmoothOnBase S g U ∧ ∀ x : U, g x = (f x).down.val) ↔ _
  rw [openScalarTest_iff S U hU]
  constructor
  · intro h x
    refine ⟨continuousAt_unit_iff.mpr (h x).1, ?_⟩
    intro c hc d hd hxc hxd
    refine ⟨univ, isOpen_univ, mem_univ _, fun _ => (d (f x)).val, contDiffOn_const, ?_⟩
    exact Eventually.of_forall fun _ => Subsingleton.elim _ _
  · intro h x
    refine ⟨continuousAt_unit_iff.mp (h x).1, ?_⟩
    intro c hc hxc
    refine ⟨univ, isOpen_univ, mem_univ _, fun _ => (f x).down.val, contDiffOn_const, ?_⟩
    filter_upwards [(h x).1.preimage_mem_nhds ((isOpen_discrete ({f x} : Set (ULift.{u} Sign))).mem_nhds (mem_singleton _))] with y hy
    exact congrArg (fun z : ULift.{u} Sign => z.down.val) (Set.mem_singleton_iff.mp hy).symm

private theorem circleFrameChart_extensions (d : ModelChart 1 .euclidean (ULift.{u} Circle))
    (hd : d ∈ Geo0702.Spin.Lines.circleFrameAtlas) :
    (∃ V : Set ℂ, IsOpen V ∧ (∀ z ∈ d.source, (z : ULift.{u} Circle).down.val ∈ V) ∧
      ∃ enc : ℂ → Euclidean 1, ContDiffOn ℝ (⊤ : ℕ∞) enc V ∧
        ∀ z ∈ d.source, enc z.down.val = (d z).val) ∧
    (∃ dec : Euclidean 1 → ℂ, ContDiff ℝ (⊤ : ℕ∞) dec ∧
      ∀ z ∈ d.source, dec (d z).val = z.down.val) := by
  let := finrank_real_complex_fact'
  rcases hd with ⟨_, ⟨e, he, rfl⟩, rfl⟩
  obtain ⟨v, rfl⟩ : ∃ v : Circle, e = stereographic' 1 v := he
  let C : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] Euclidean 1 :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)
  let A : (ℝ ∙ (v : ℂ))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 1 (ne_zero_of_mem_unit_sphere v)).repr
  let V : Set ℂ := {z | innerSL ℝ (v : ℂ) z ≠ 1}
  let enc := C ∘ A ∘ stereoToFun (v : ℂ)
  let dec := stereoInvFunAux (v : ℂ) ∘ (ℝ ∙ (v : ℂ))ᗮ.subtypeL ∘ A.symm ∘ C.symm
  constructor
  · refine ⟨V, isOpen_ne_fun (innerSL ℝ (v : ℂ)).continuous continuous_const, ?_,
      enc, C.contDiff.comp_contDiffOn (A.contDiff.comp_contDiffOn contDiffOn_stereoToFun), ?_⟩
    · intro z hz
      have hv : z.down ≠ v := by
        rw [OpenPartialHomeomorph.trans_source] at hz
        have h : z.down ∈ (stereographic' 1 v).source := (hz.2 : _ ∧ _).1
        rw [stereographic'_source (n := 1) (E := ℂ) v] at h
        exact h
      exact fun h => hv ((sphere_ext_iff v z.down).mpr (by simpa using h)).symm
    · intro z hz
      rfl
  · refine ⟨dec, contDiff_stereoInvFunAux.comp
      ((ℝ ∙ (v : ℂ))ᗮ.subtypeL.contDiff.comp (A.symm.contDiff.comp C.symm.contDiff)), ?_⟩
    intro z hz
    have hv : z.down ∈ (stereographic (norm_eq_of_mem_sphere v)).source := by
      rw [OpenPartialHomeomorph.trans_source] at hz
      have h : z.down ∈ (stereographic' 1 v).source := (hz.2 : _ ∧ _).1
      exact (h : _ ∧ _).1
    change stereoInvFunAux (v : ℂ) ((A.symm (C.symm (C (A (stereoToFun (v : ℂ) z.down.val))))) : ℂ) = _
    rw [C.symm_apply_apply, A.symm_apply_apply]
    exact congrArg Subtype.val ((stereographic (norm_eq_of_mem_sphere v)).left_inv hv)

theorem circleOverlapSmooth : CircleOverlapSmoothType.{u} := by
  intro n a M _ S L hL U hU f
  change (∃ g : M → ℂ, SmoothOnBase S g U ∧ ∀ x : U, g x = (f x).down.val) ↔ _
  rw [openScalarTest_iff S U hU]
  let A := openSubsetAtlas S.smoothStructure.val U hU
  have hA : IsContDiffAtlas (⊤ : ℕ∞) A := by
    exact openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 _ hU
  have hR : (openManifold S U hU).smoothStructure.val = maximalExtension (⊤ : ℕ∞) A :=
    (exists_openSubset_smoothManifold S U hU).choose_spec.2.1
  change OpenScalarTest S U hU _ ↔ ManifoldContDiff (⊤ : ℕ∞)
    (openManifold S U hU).smoothStructure.val L.smoothStructure.val f
  rw [hR, hL, manifoldContDiff_maximalExtension_iff _ _ _ hA circleFrameAtlas_compatible]
  constructor
  · intro h x
    have hcont := continuousAt_unit_iff.mpr (h x).1
    refine ⟨hcont, ?_⟩
    intro c hc d hd hxc hxd
    obtain ⟨V, hV, hin, enc, henc, heq⟩ := (circleFrameChart_extensions d hd).1
    obtain ⟨W, hW, hxW, F, hF, hFg⟩ := (h x).2 c hc hxc
    refine ⟨W ∩ F ⁻¹' V, hF.continuousOn.isOpen_inter_preimage hW hV,
      ⟨hxW, ?_⟩, enc ∘ F, henc.comp (hF.mono inter_subset_left) (fun _ hy => hy.2), ?_⟩
    · change F (c x).val ∈ V
      rw [hFg.eq_of_nhds]
      exact hin _ hxd
    · filter_upwards [hFg, hcont.preimage_mem_nhds (d.open_source.mem_nhds hxd)] with y hy hyd
      exact (congrArg enc hy).trans (heq _ hyd)
  · intro h x
    refine ⟨continuousAt_unit_iff.mp (h x).1, ?_⟩
    intro c hc hxc
    obtain ⟨d, hd, hxd⟩ := circleFrameAtlas_compatible.1 (f x)
    obtain ⟨dec, hdec, heq⟩ := (circleFrameChart_extensions d hd).2
    obtain ⟨W, hW, hxW, F, hF, hFd⟩ := (h x).2 c hc d hd hxc hxd
    refine ⟨W, hW, hxW, dec ∘ F, hdec.comp_contDiffOn hF, ?_⟩
    filter_upwards [hFd, (h x).1.preimage_mem_nhds (d.open_source.mem_nhds hxd)] with y hy hyd
    exact (congrArg dec hy).trans (heq _ hyd)

theorem signPrincipalSmooth : SignPrincipalSmoothType.{u} := by
  intro n a M P _ _ S L B
  exact forall_congr' fun i => forall_congr' fun j =>
    signOverlapSmooth S L _ (i.val.isOpen_baseSet.inter j.val.isOpen_baseSet) (i.val.transition j.val)

theorem circlePrincipalSmooth : CirclePrincipalSmoothType.{u} := by
  intro n a M P _ _ S L hL B
  exact forall_congr' fun i => forall_congr' fun j =>
    circleOverlapSmooth S L hL _ (i.val.isOpen_baseSet.inter j.val.isOpen_baseSet)
      (i.val.transition j.val)

end SmoothAtlas

end Geo0702.Spin.Lines
