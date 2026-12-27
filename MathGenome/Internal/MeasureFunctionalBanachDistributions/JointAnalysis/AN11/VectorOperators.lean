import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorOperators
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D04_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.ProductTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_07

noncomputable section
open TopologicalSpace P102.U4 Filter Topology Bornology
open JointAnalysis.AN07 (productTestLinear productOpen productCompact productStageLinear productStage_bound splitCoords outerFun outerFun_partial outerFun_smooth productIndex_surjective productIndex)
open Specs.JointAnalysis.AN11.Schwartz
open scoped ContDiff
namespace JointAnalysis.AN11.VectorOperators
open VectorOperatorsSpec


private theorem evaluations {A B C : Type} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
    (T : A →ₗ[ℂ] B →ₗ[ℂ] C) (h : Separate T) : Evaluations T := by
  intro E _ _ _ _ _ _ _ _ _ K
  refine ⟨(LinearMap.llcomp ℂ B C E K.toLinearMap).comp T, ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · exact fun g => K.continuous.comp (h.1 g)
  · exact fun f => K.continuous.comp (h.2 f)

variable {a b : ℕ}

private lemma liftTest {X : Opens (Space a)} (f : TestSpace ℂ X) :
    ∃ (K : Compacts (Space a)) (hK : (K : Set (Space a)) ⊆ X)
      (v : FixedSupport a ℂ K), stageInclusion ℂ hK v = f :=
  ⟨⟨tsupport f, f.hasCompactSupport⟩, f.tsupport_subset,
    .of_support_subset f.contDiff subset_closure, rfl⟩

theorem compactTensor : VectorOperatorsSpec.compactTensor := by
  intro a b X Y
  let T := productTestLinear ℂ X Y
  suffices hs : Separate T from ⟨T, fun _ _ _ => rfl, hs, evaluations T hs⟩
  have sub {K : Compacts (Space a)} {L : Compacts (Space b)}
      (hK : (K : Set (Space a)) ⊆ X) (hL : (L : Set (Space b)) ⊆ Y) :
      (productCompact K L : Set (Space (a+b))) ⊆ productOpen X Y :=
    fun _ hz => ⟨hK hz.1, hL hz.2⟩
  constructor
  · intro g
    obtain ⟨L,hL,v,rfl⟩ := liftTest g
    apply (TestFunction.continuous_iff_continuous_comp (T.flip (stageInclusion ℂ hL v))).mpr
    intro K hK
    apply (stageInclusion ℂ (sub hK hL)).continuous.comp
      (f := (productStageLinear ℂ K L).flip v)
    apply WithSeminorms.continuous_of_isBounded (coordinateStageTopology a ℂ K)
      (coordinateStageTopology _ ℂ _)
    intro m
    refine ⟨{m}, ⟨_, apply_nonneg (coordinateSupSeminorm ℂ L m) v⟩, ?_⟩
    intro u
    rw [Finset.sup_singleton]
    exact (productStage_bound u v m).trans_eq (mul_comm _ _)
  · intro f
    obtain ⟨K,hK,u,rfl⟩ := liftTest f
    apply (TestFunction.continuous_iff_continuous_comp (T (stageInclusion ℂ hK u))).mpr
    intro L hL
    apply (stageInclusion ℂ (sub hK hL)).continuous.comp
      (f := productStageLinear ℂ K L u)
    apply WithSeminorms.continuous_of_isBounded (coordinateStageTopology b ℂ L)
      (coordinateStageTopology _ ℂ _)
    intro m
    refine ⟨{m}, ⟨_, apply_nonneg (coordinateSupSeminorm ℂ K m) u⟩, ?_⟩
    intro v
    rw [Finset.sup_singleton]
    exact productStage_bound u v m
open scoped ComplexOrder

section Operators
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [ContinuousSMul ℂ B]
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

private def curry (b : A →ₗ[ℂ] B →ₗ[ℂ] E) (h : Separate b) : A →ₗ[ℂ] (B →L[ℂ] E) where
  toFun f := ⟨b f, h.2 f⟩
  map_add' f g := ContinuousLinearMap.ext fun x => by
    change b (f + g) x = b f x + b g x
    rw [map_add]; rfl
  map_smul' c f := ContinuousLinearMap.ext fun x => by
    change b (c • f) x = c • b f x
    rw [map_smul]; rfl

private lemma uncurry (b : A →ₗ[ℂ] B →ₗ[ℂ] E)
    (h : ∃ L : A →L[ℂ] (B →L[ℂ] E), ∀ f g, L f g = b f g) : Separate b := by
  obtain ⟨L,hL⟩ := h
  constructor
  · intro g
    simp_rw [← hL]
    exact L.continuous.eval_const g
  · intro f
    exact (L f).continuous.congr (fun g => hL f g)

variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [LocallyConvexSpace ℝ E]

omit [ContinuousSMul ℂ B] in
private lemma strongContinuous [IsTopologicalAddGroup A] (L : A →ₗ[ℂ] (B →L[ℂ] E))
    (h : ∀ H : Set B, IsVonNBounded ℂ H → ∀ q : Seminorm ℂ E, Continuous q →
      ∃ p : A → ℝ, Continuous p ∧ p 0 = 0 ∧ ∀ f g, g ∈ H → q (L f g) ≤ p f) :
    Continuous L := by
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℂ E := by
    constructor
    intro x
    refine (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x).to_hasBasis ?_ ?_
    · intro s hs
      exact ⟨s, ⟨hs.1, convex_of_nonneg_surjective_algebraMap ℂ
        (by intro z hz; exact (RCLike.nonneg_iff_exists_ofReal (K := ℂ)).mp hz) hs.2⟩, Set.Subset.rfl⟩
    · intro s hs
      exact (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x).mem_iff.mp hs.1
  apply continuous_of_tendsto_nhds_zero L
  rw [ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
  rintro ⟨H,U⟩ ⟨hH,hU⟩
  obtain ⟨q,hq,hsub⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hU
  obtain ⟨p,hp,h0,hb⟩ := h H hH q hq
  filter_upwards [hp.continuousAt (x := 0) (gt_mem_nhds (show p 0 < 1 by simp [h0]))]
    with f hf
  exact fun g hg => hsub (q.mem_ball_zero.mpr ((hb f g hg).trans_lt hf))
end Operators

theorem schwartzOperators : VectorOperatorsSpec.schwartzOperators := by
  intro a b E _ _ _ _ _ _ _ _ _ B
  refine ⟨fun h => ?_, uncurry B⟩
  refine ⟨⟨curry B h, strongContinuous _ ?_⟩, fun _ _ => rfl⟩
  intro H hH q hq
  obtain ⟨m,n,C,hC,hb⟩ := D04_02.schwartz B h.1 h.2 q hq
  obtain ⟨R,hR⟩ := (Schwartz.diagonal b).2.2.isVonNBounded_iff_seminorm_bddAbove.mp hH n
  refine ⟨fun f => C * pValue m m f * R,
    (continuous_const.mul ((Schwartz.diagonal a).2.2.continuous_seminorm m)).mul
      continuous_const, by simp, fun f g hg => ?_⟩
  exact (hb f g).trans (mul_le_mul_of_nonneg_left (hR ⟨g,hg,rfl⟩)
    (mul_nonneg hC.le (apply_nonneg _ _)))

theorem compactOperators : VectorOperatorsSpec.compactOperators := by
  intro a b X Y E _ _ _ _ _ _ _ _ _ B
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  refine ⟨fun h => ?_, uncurry B⟩
  refine ⟨⟨curry B h, ?_⟩, fun _ _ => rfl⟩
  let : ContinuousSMul ℝ (TestSpace ℂ Y →L[ℂ] E) := IsScalarTower.continuousSMul ℂ
  apply (TestFunction.continuous_iff_continuous_comp (curry B h)).mpr
  intro K hK
  apply strongContinuous ((curry B h).comp (stageInclusion ℂ hK).toLinearMap)
  intro H hH q hq
  obtain ⟨L,hL,S,rfl,hS⟩ := (AN07.D02_07.boundedCriterion b ℂ Y H).mp
    ((AN07.BoundedSets.bounded_iff_isVonNBounded ℂ H).mpr hH)
  obtain ⟨m,n,C,hC,hb⟩ := D04_02.fixedSupports B h.1 h.2 hK hL q hq
  obtain ⟨R,hR⟩ := hS n
  refine ⟨fun f => C * coordinateSupSeminorm ℂ K m f * R,
    (continuous_const.mul ((coordinateStageTopology a ℂ K).continuous_seminorm m)).mul
      continuous_const, by simp, ?_⟩
  rintro f _ ⟨g,hg,rfl⟩
  exact (hb f g).trans (mul_le_mul_of_nonneg_left (hR ⟨g,hg,rfl⟩)
    (mul_nonneg hC.le (apply_nonneg _ _)))

private lemma weightedPartial (f : SpaceValue a) (N k : ℕ) (α : MultiIndex a)
    (hα : α.card ≤ k) (x : Space a) :
    (1 + ‖x‖)^N * ‖multiPartial f α x‖ ≤ pValue k N f := by
  let l := α.sort (· ≤ ·)
  have hl : (l : Multiset (Fin a)) = α := Multiset.sort_eq _ _
  let n : Fin (k+1) := ⟨l.length, Nat.lt_succ_of_le (by simpa [l] using hα)⟩
  have h := P102.U3.radialPoint_le_manuscript N k n l.get x f
  rw [P102.U3.radialPoint_apply, P102.U3.coordinatePartial_apply] at h
  change (1 + ‖x‖)^N * ‖iteratedFDeriv ℝ l.length f x
    (fun i => coordinateVector a (l.get i))‖ ≤ _ at h
  rwa [← multiPartial_ofFn (f.smooth ⊤), List.ofFn_get, hl] at h

private def weightConst (a b : ℕ) := 1 + ‖(splitCoords a b).symm.toContinuousLinearMap‖

private lemma weightConst_nonneg : 0 ≤ weightConst a b := by
  unfold weightConst
  positivity

private lemma weight (z : Space (a+b)) :
    1 + ‖z‖ ≤ weightConst a b *
      ((1 + ‖(splitCoords a b z).1‖) * (1 + ‖(splitCoords a b z).2‖)) := by
  let L := (splitCoords a b).symm.toContinuousLinearMap
  let w := splitCoords a b z
  have hz : ‖z‖ ≤ ‖L‖ * ‖w‖ := by
    have e : L w = z := (splitCoords a b).symm_apply_apply z
    exact e ▸ L.le_opNorm w
  have h : 1 + ‖w‖ ≤ (1 + ‖w.1‖) * (1 + ‖w.2‖) := by
    rw [Prod.norm_def, add_mul, one_mul, mul_add, mul_one]
    rcases le_total ‖w.1‖ ‖w.2‖ with ht|ht
    · rw [max_eq_right ht]; exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_left ht]
      linarith [norm_nonneg w.2, mul_nonneg (norm_nonneg w.1) (norm_nonneg w.2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h weightConst_nonneg)
  change 1 + ‖z‖ ≤ (1 + ‖L‖) * _
  linarith [norm_nonneg L, norm_nonneg w]

private lemma tensorBound (f : SpaceValue a) (g : SpaceValue b) (N k : ℕ)
    (n : Fin (k+1)) (β : Fin n.val → Fin (a+b)) (z : Space (a+b)) :
    (1 + ‖z‖)^N * ‖iteratedFDeriv ℝ n.val (outerFun f g) z
      (fun i => coordinateVector (a+b) (β i))‖ ≤
      weightConst a b ^ N * (pValue k N f * pValue k N g) := by
  rw [← multiPartial_ofFn (outerFun_smooth (f.smooth ⊤) (g.smooth ⊤))]
  obtain ⟨u,v,huv⟩ := productIndex_surjective (a := a) (b := b) (List.ofFn β)
  have hc : u.card + v.card = n.val := by
    simpa [productIndex] using congrArg Multiset.card huv.symm
  rw [huv, outerFun_partial (f.smooth ⊤) (g.smooth ⊤), outerFun, norm_mul]
  have hu := weightedPartial f N k u (by omega) (splitCoords a b z).1
  have hv := weightedPartial g N k v (by omega) (splitCoords a b z).2
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (weight z) N)
    (by positivity))
  rw [mul_pow, mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul hu hv (by positivity)
    (apply_nonneg _ _)) (pow_nonneg weightConst_nonneg N))
  exact le_of_eq (by ring)

private lemma existsTensor (f : SpaceValue a) (g : SpaceValue b) :
    ∃ t : SpaceValue (a+b), ⇑t = outerFun f g := by
  apply (P102.U3.manuscript_iff_exists_schwartz _).mp
  exact ⟨outerFun_smooth (f.smooth ⊤) (g.smooth ⊤), fun N k =>
    ⟨_, tensorBound f g N k⟩⟩

def tensor (f : SpaceValue a) (g : SpaceValue b) : SpaceValue (a+b) :=
  (existsTensor f g).choose

theorem tensor_apply (f : SpaceValue a) (g : SpaceValue b) (z : Space (a+b)) :
    tensor f g z = f (splitCoords a b z).1 * g (splitCoords a b z).2 :=
  congrFun (existsTensor f g).choose_spec z

def tensorLinear (a b : ℕ) : SpaceValue a →ₗ[ℂ] SpaceValue b →ₗ[ℂ] SpaceValue (a+b) :=
  LinearMap.mk₂ ℂ tensor
    (fun _ _ _ => SchwartzMap.ext fun z => by simp [tensor_apply, add_mul])
    (fun _ _ _ => SchwartzMap.ext fun z => by simp [tensor_apply, mul_assoc])
    (fun _ _ _ => SchwartzMap.ext fun z => by simp [tensor_apply, mul_add])
    (fun _ _ _ => SchwartzMap.ext fun z => by simp [tensor_apply, mul_left_comm])

private lemma diagonalBound (f : SpaceValue a) (g : SpaceValue b) (m : ℕ) :
    pValue m m (tensor f g) ≤ weightConst a b ^ m * (pValue m m f * pValue m m g) := by
  have hn := mul_nonneg (pow_nonneg (weightConst_nonneg (a := a) (b := b)) m)
    (mul_nonneg (apply_nonneg (pValue m m) f) (apply_nonneg (pValue m m) g))
  rw [pValue, P102.U3.manuscriptSeminorm_apply]
  refine Real.iSup_le (fun n => Real.iSup_le (fun β => Real.iSup_le (fun z => ?_) hn) hn) hn
  rw [P102.U3.coordinatePartial_apply, show ⇑(tensor f g) = outerFun f g from
    (existsTensor f g).choose_spec]
  exact tensorBound f g m m n β z

open private JointAnalysis.AN11.D04_02.fSpaceOfComplete from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D04_02

theorem schwartzTensor : VectorOperatorsSpec.schwartzTensor := by
  intro a b
  let T := tensorLinear a b
  obtain ⟨_,_,ta,ma,ca⟩ := Schwartz.frechet a
  obtain ⟨_,_,tb,mb,_⟩ := Schwartz.frechet b
  have hs : Separate T := by
    constructor
    · intro g
      apply WithSeminorms.continuous_of_isBounded (Schwartz.diagonal a).2.2
        (Schwartz.diagonal (a+b)).2.2 (T.flip g)
      intro m
      refine ⟨{m}, ⟨_, mul_nonneg (pow_nonneg (weightConst_nonneg (a := a) (b := b)) m)
        (apply_nonneg (pValue m m) g)⟩, ?_⟩
      intro f
      rw [Finset.sup_singleton]
      exact (diagonalBound f g m).trans_eq ((congrArg (weightConst a b ^ m * ·)
        (mul_comm _ _)).trans (mul_assoc _ _ _).symm)
    · intro f
      apply WithSeminorms.continuous_of_isBounded (Schwartz.diagonal b).2.2
        (Schwartz.diagonal (a+b)).2.2 (T f)
      intro m
      refine ⟨{m}, ⟨_, mul_nonneg (pow_nonneg (weightConst_nonneg (a := a) (b := b)) m)
        (apply_nonneg (pValue m m) f)⟩, ?_⟩
      intro g
      rw [Finset.sup_singleton]
      exact (diagonalBound f g m).trans_eq (mul_assoc _ _ _).symm
  exact ⟨T, tensor_apply, ExpandedFA.P1.separately_continuous_bilinear_continuous
    (JointAnalysis.AN11.D04_02.fSpaceOfComplete ma ca) T hs.1 hs.2, evaluations T hs⟩

end JointAnalysis.AN11.VectorOperators
