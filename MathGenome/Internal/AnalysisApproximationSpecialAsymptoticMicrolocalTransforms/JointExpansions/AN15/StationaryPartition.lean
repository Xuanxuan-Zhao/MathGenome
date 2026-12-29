import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.StationaryPartition
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_QUADRATIC_CHART
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.DiscreteSubset

open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace JointExpansions.AN15.Stationary
variable {d : ℕ} {φ : Space d → ℝ} {x : Space d}

private theorem smoothDet :
    ContDiff ℝ ∞ (fun A : Op (Space d) => A.det) := by
  classical
  let b := Module.finBasis ℝ (Space d)
  change ContDiff ℝ ∞ (fun A : Op (Space d) => LinearMap.det A.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  generalize (Finset.univ : Finset (Fin (Module.finrank ℝ (Space d)))) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    apply ContDiff.mul _ ih
    exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
      (contDiff_id.clm_apply contDiff_const)

namespace Patch
variable (p : Patch φ x) {a : Space d → ℂ}

theorem det_ne {y : Space d} (hy : y ∈ ball (0 : Space d) p.r) :
    (fderiv ℝ p.X y).det ≠ 0 := by
  have H := ((p.forward _ (mem_image_of_mem _ hy)).differentiableAt (by simp)).hasFDerivAt.comp y
    ((p.smooth y hy).differentiableAt (by simp)).hasFDerivAt
  have he : id =ᶠ[𝓝 y] p.Y ∘ p.X := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using (p.inv z hz).symm
  have h := (H.congr_of_eventuallyEq he).unique (hasFDerivAt_id _)
  have hd := congrArg (fun A : Op (Space d) => LinearMap.det A.toLinearMap) h
  change LinearMap.det ((fderiv ℝ p.Y (p.X y)).toLinearMap.comp
    (fderiv ℝ p.X y).toLinearMap) = LinearMap.det LinearMap.id at hd
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  exact right_ne_zero_of_mul_eq_one hd

theorem pull_support {L : Set (Space d)} (hc : IsCompact L) 
    (ha : ∀ y ∈ ball (0 : Space d) p.r, a (p.X y) ≠ 0 → p.X y ∈ L) :
    tsupport (p.pull a) ⊆ ball 0 p.r := by
  let K := L ∩ tsupport p.χ
  have hk : IsCompact K := hc.inter_right (isClosed_tsupport _)
  have hs : K ⊆ p.X '' ball (0 : Space d) p.r := fun _ hz => p.inside hz.2
  have hY : ContinuousOn p.Y K := fun z hz => (p.forward z (hs hz)).continuousAt.continuousWithinAt
  apply Subset.trans (b := p.Y '' K) (closure_minimal _ (hk.image_of_continuousOn hY).isClosed)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hs hz
    rwa [p.inv y hy]
  · intro y hy
    change p.pull a y ≠ 0 at hy
    by_cases h : y ∈ ball (0 : Space d) p.r
    · refine ⟨p.X y,⟨ha y h ?_,subset_tsupport p.χ ?_⟩,p.inv y h⟩ <;>
        intro e <;> exact hy (by simp [pull,localAmp,h,e])
    · exact (hy (by simp [pull,h])).elim

def jac (y : Space d) := (fderiv ℝ p.X y).det

theorem abs_local {y : Space d} (hy : y ∈ ball (0 : Space d) p.r) :
    ContDiffAt ℝ ∞ p.jac y ∧
    ((fun z => |p.jac z|) =ᶠ[𝓝 y] p.jac ∨ (fun z => |p.jac z|) =ᶠ[𝓝 y] -p.jac) := by
  have h : ContDiffAt ℝ ∞ p.jac y :=
    smoothDet.contDiffAt.comp y ((p.smooth y hy).fderiv_right (by simp))
  refine ⟨h,?_⟩
  rcases lt_or_gt_of_ne (show p.jac y ≠ 0 from p.det_ne hy) with hn|hp
  · right
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds hn)] with z hz using abs_of_neg hz
  · left
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with z hz using abs_of_pos hz

theorem pull_props (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ContDiff ℝ ∞ (p.pull a) ∧ HasCompactSupport (p.pull a) ∧ p.pull a 0 = a x ∧
    tsupport (p.pull a) ⊆ ball 0 p.r := by
  have hs := p.pull_support (a := a) hc.isCompact (fun _ _ h => subset_tsupport a h)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 p.r) ((subset_tsupport _).trans (hs.trans ball_subset_closedBall)),?_,hs⟩
  · intro y
    by_cases hy : y ∈ ball (0 : Space d) p.r
    · obtain ⟨hd,he⟩ := p.abs_local hy
      have hab : ContDiffAt ℝ ∞ (fun z => |p.jac z|) y :=
        he.elim hd.congr_of_eventuallyEq (fun h => hd.neg.congr_of_eventuallyEq h)
      apply (hab.smul ((p.cut.smul ha).contDiffAt.comp y (p.smooth y hy))).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using indicator_of_mem hz _
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs y) hy))
  · rw [pull,indicator_of_mem (mem_ball_self p.pos),p.center,p.tangent,localAmp,
      p.one x (mem_ball_self p.small)]
    change |LinearMap.det (LinearMap.id : Space d →ₗ[ℝ] Space d)| • _ = _
    simp

theorem substitute (a : Space d → ℂ) (t : ℝ) :
    osc φ (p.localAmp a) t = wave t (φ x) * osc (quad φ x) (p.pull a) t := by
  let B := ball (0 : Space d) p.r
  have hi : LeftInvOn p.Y p.X B := p.inv
  unfold osc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := p.X '' B)
    (f := fun z => wave t (φ z) * p.localAmp a z) (by
      intro z hz
      have h : p.χ z = 0 := Classical.byContradiction fun he => hz (p.inside (subset_tsupport _ he))
      simp [localAmp,h]),
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      (f' := fderiv ℝ p.X) (fun y hy =>
        ((p.smooth y hy).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) hi.injOn,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
      (f := fun y => wave t (quad φ x y) * p.pull a y) (by
        intro y hy
        simp [pull,show y ∉ ball (0 : Space d) p.r from hy]),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  dsimp only
  rw [p.phase y hy,pull,indicator_of_mem hy]
  simp only [wave,Complex.ofReal_add,mul_add,Complex.exp_add,Complex.real_smul]
  ring
end Patch

private theorem wave_integrable {a b : Space d → ℂ} (hc : HasCompactSupport a)
    (hφ : ∀ z ∈ tsupport a, ContinuousAt φ z) (hb : Continuous b)
    (hs : Function.support b ⊆ Function.support a) (t : ℝ) :
    Integrable (fun z => wave t (φ z) * b z) := by
  have sub : Function.support (fun z => wave t (φ z) * b z) ⊆ Function.support a := by
    intro z hz
    exact hs (right_ne_zero_of_mul hz)
  refine Continuous.integrable_of_hasCompactSupport ?_ (hc.mono sub)
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport a
  · exact (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hφ z hz)))).mul
        hb.continuousAt
  · apply continuousAt_const.congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp (mt (@closure_mono _ _ _ _ sub z) hz)

theorem stationarySplit : ExpectedSplit := by
  classical
  intro d φ a ha hc hφ S p hd
  let f := fun i : S => (p i i.property).localAmp a
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (p i i.property).cut.smul ha
  have hr : ContDiff ℝ ∞ (rest a S p) := by
    apply ha.sub
    simp only [show (∑ i ∈ S.attach, (p i i.property).localAmp a) =
      fun z => ∑ i ∈ S.attach, f i z from funext fun z => Finset.sum_apply z _ _]
    exact ContDiff.sum (fun i _ => hf i)
  have hs : Function.support (rest a S p) ⊆ Function.support a := by
    intro z hz he
    exact hz (by simp [rest,Finset.sum_apply,Patch.localAmp,he])
  have hball : ∀ i : S, tsupport (rest a S p) ⊆ (ball i.val (p i i.property).s)ᶜ := by
    intro i
    apply closure_minimal _ isOpen_ball.isClosed_compl
    intro z hz he
    apply hz
    rw [rest,Pi.sub_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_attach _ _)]
    · simp [Patch.localAmp,(p i i.property).one z he]
    · intro j _ hj
      have hχ : (p j j.property).χ z = 0 := by
        by_contra hn
        exact disjoint_left.mp (hd j i hj) (subset_tsupport _ hn)
          (subset_tsupport _ (show (p i i.property).χ z ≠ 0 by rw [(p i i.property).one z he]; simp))
      simp [Patch.localAmp,hχ]
  refine ⟨hr,hc.mono hs, fun z hz => ⟨closure_mono hs hz, fun i => hball i hz⟩,
    fun i => (p i i.property).pull_props ha hc,?_⟩
  intro t
  let g := fun (i : S) z => wave t (φ z) * f i z
  have hg : ∀ i ∈ S.attach, Integrable (g i) := by
    intro i _
    apply wave_integrable hc hφ (hf i).continuous
    intro z hz he
    exact hz (by simp [f,Patch.localAmp,he])
  have he : (fun z => wave t (φ z) * a z) =
      fun z => wave t (φ z) * rest a S p z + ∑ i ∈ S.attach, g i z := by
    ext1 z
    simp [rest,Finset.sum_apply,mul_sub,Finset.mul_sum,g,f]
  change (∫ z, wave t (φ z) * a z) = _
  rw [he,integral_add (wave_integrable hc hφ hr.continuous hs t)
    (integrable_finsetSum _ hg), integral_finsetSum _ hg]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (p i i.property).substitute a t)

private theorem finiteCritical {a : Space d → ℂ} (hc : HasCompactSupport a)
    (hφ : ∀ x ∈ tsupport a, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ φ z)
    (hn : ∀ x ∈ critical φ a, RegularCenter (fun z => φ (x+z))) :
    (critical φ a).Finite := by
  have hd : ∀ x ∈ tsupport a, ContDiffAt ℝ ∞ (fderiv ℝ φ) x :=
    fun x hx => (hφ x hx).self_of_nhds.fderiv_right (by simp)
  have hk : IsCompact (critical φ a) := hc.isCompact.of_isClosed_subset
    ((isClosed_tsupport a).isClosed_eq (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      continuousOn_const) (fun _ h => h.1)
  apply hk.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨e,he⟩ := (hn x hx).2.2
  unfold hess at he
  rw [show fderiv ℝ (fun z => φ (x+z)) = (fun z => fderiv ℝ φ (x+z)) from
    funext fun _ => fderiv_comp_add_left _,fderiv_comp_add_left,add_zero] at he
  have ht := (hd x hx.1).hasStrictFDerivAt (by simp)
  rw [← he] at ht
  let T := ht.toOpenPartialHomeomorph (fderiv ℝ φ)
  have h : x ∈ T.source := ht.mem_toOpenPartialHomeomorph_source
  refine ⟨T.source,T.open_source,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨h,hx⟩)⟩
  intro y hy
  exact T.injOn hy.1 h (hy.2.2.trans hx.2.symm)

private theorem makePatch (hφ : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ φ z)
    (hn : RegularCenter (fun z => φ (x+z))) {U : Set (Space d)} (hu : U ∈ 𝓝 x) :
    ∃ p : Patch φ x, p.X '' ball 0 p.r ⊆ U := by
  have ht : Tendsto (fun z => x + z) (𝓝 0) (𝓝 x) := by
    have ht0 : ContinuousAt (fun z => x+z) 0 := by fun_prop
    simpa only [add_zero] using ht0.tendsto
  have hh : ∀ᶠ z in 𝓝 (0 : Space d), ContDiffAt ℝ ∞ (fun w => φ (x+w)) z := by
    filter_upwards [ht.eventually hφ] with z hz using hz.comp z (contDiffAt_const.add contDiffAt_id)
  obtain ⟨b,hb,Y,Z,h0,hY,hZ,_,_⟩ := quadraticChart φ x hh hn
  obtain ⟨hy,hd,hi⟩ := h0 ()
  let X := fun y => x + Z () y
  let W := fun z => Y () (z - x)
  have hz := hZ () 0 (mem_ball_self (half_pos hb))
  have hz0 : Z () 0 = 0 :=
    hi (ball_subset_closedBall hz.1) (mem_closedBall_self hb.le) (hz.2.1.trans hy.symm)
  have hc : X 0 = x := by simp [X,hz0]
  have hx : ContDiffAt ℝ ∞ X 0 := contDiffAt_const.add hz.2.2.1
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0 : Space d) (half_pos hb))
    (hx.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (X 0) by rwa [hc])))
  have hin : ∀ y ∈ ball (0 : Space d) r, W (X y) = y := by
    intro y h
    simpa [W,X] using (hZ () y (hs h).1).2.1
  have hw : ∀ z ∈ X '' ball (0 : Space d) r, ContDiffAt ℝ ∞ W z := by
    rintro _ ⟨y,h,rfl⟩
    apply ContDiffAt.comp _ _ (contDiffAt_id.sub contDiffAt_const)
    simpa [X] using (hY () _ (ball_subset_closedBall (hZ () y (hs h).1).1)).1
  have htan : fderiv ℝ X 0 = ContinuousLinearMap.id ℝ _ := by
    have h1 := ((hY () 0 (mem_closedBall_self hb.le)).1.differentiableAt (by simp)).hasFDerivAt
    rw [hd] at h1
    have h2 := h1
    rw [← hz0] at h2
    have h3 := h2.comp 0 (hz.2.2.1.differentiableAt (by simp)).hasFDerivAt
    have h4 : id =ᶠ[𝓝 (0 : Space d)] Y () ∘ Z () := by
      filter_upwards [ball_mem_nhds _ (half_pos hb)] with y hy' using (hZ () y hy').2.1.symm
    rw [show X = (fun y => x + Z () y) from rfl,fderiv_const_add]
    exact (h3.congr_of_eventuallyEq h4).unique (hasFDerivAt_id _)
  have hnX : X '' ball (0 : Space d) r ∈ 𝓝 x := by
    have hW : ContinuousAt W x := by
      apply (hw x ⟨0,mem_ball_self hr,hc⟩).continuousAt
    have hw0 : W x = 0 := by simp [W,hy]
    filter_upwards [hW.preimage_mem_nhds (show ball 0 r ∈ 𝓝 (W x) by
      rw [hw0]; exact ball_mem_nhds _ hr),ball_mem_nhds x hb] with z h h'
    have hz' := hZ () (W z) (hs h).1
    have he : Z () (W z) = z - x := hi (ball_subset_closedBall hz'.1)
      (by simpa [mem_closedBall,dist_eq_norm] using (mem_ball.mp h').le) hz'.2.1
    exact ⟨W z,h,by simp [X,he]⟩
  obtain ⟨s,hp,hsub⟩ := Metric.mem_nhds_iff.mp hnX
  let κ : ContDiffBump x := ⟨s/2/2,s/2,half_pos (half_pos hp),half_lt_self (half_pos hp)⟩
  refine ⟨⟨r,hr,X,W,hc,htan,fun y h => contDiffAt_const.add (hZ () y (hs h).1).2.2.1,
    hin,hw,?_,κ,κ.contDiff,?_,κ.rIn,κ.rIn_pos,
    fun _ h => κ.one_of_mem_closedBall (ball_subset_closedBall h)⟩,image_subset_iff.mpr
      (fun _ h => (hs h).2)⟩
  · intro y h
    have hz' := hZ () y (hs h).1
    simpa [X,quad,hz'.2.1] using (hY () _ (ball_subset_closedBall hz'.1)).2.2
  · rw [κ.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hp)).trans hsub

theorem stationaryPartition : ExpectedPartition := by
  classical
  intro d φ a ha hc hφ hn
  let S := (finiteCritical hc hφ hn).toFinset
  have he : (S : Set (Space d)) = critical φ a := Set.Finite.coe_toFinset _
  let U := fun i : S => {z : Space d | ∀ j : S, i ≠ j → dist z i.val < dist z j.val}
  have hu : ∀ i : S, U i ∈ 𝓝 i.val := by
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · have hlt : dist i.val i.val < dist i.val j.val := by
        rw [dist_self]
        exact dist_pos.mpr (mt Subtype.ext h)
      have ho : IsOpen {z : Space d | dist z i.val < dist z j.val} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [ho.mem_nhds hlt] with z hz using fun _ => hz
  have hp : ∀ i : S, ∃ p : Patch φ i.val, p.X '' ball 0 p.r ⊆ U i := by
    intro i
    have hi : i.val ∈ critical φ a := he ▸ (show i.val ∈ (S : Set _) from i.property)
    exact makePatch (hφ _ hi.1) (hn _ hi) (hu i)
  choose q hq using hp
  let p := fun z (h : z ∈ S) => q ⟨z,h⟩
  have hd : ∀ i j : S, i ≠ j → Disjoint
      ((q i).X '' ball 0 (q i).r) ((q j).X '' ball 0 (q j).r) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => lt_asymm (hq i hi j hij) (hq j hj i hij.symm)
  refine ⟨S,p,he,hd,?_⟩
  obtain ⟨_,hk,hs,_⟩ := stationarySplit φ a ha hc
    (fun z hz => (hφ z hz).self_of_nhds.continuousAt) S p
    (fun i j hij => (hd i j hij).mono (q i).inside (q j).inside)
  rcases (tsupport (rest a S p)).eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨z,hz,hm⟩ := hk.isCompact.exists_isMinOn h (f := fun w => ‖fderiv ℝ φ w‖)
    (fun w hw => (((hφ w (hs hw).1).self_of_nhds.fderiv_right
      (m := ∞) (by simp)).continuousAt.norm).continuousWithinAt)
  refine ⟨_,norm_pos_iff.mpr ?_,fun _ hw => hm hw⟩
  intro h0
  have hmem : z ∈ (S : Set _) := he.symm ▸ (show z ∈ critical φ a from ⟨(hs hz).1,h0⟩)
  exact (hs hz).2 ⟨z,hmem⟩ (mem_ball_self (p z hmem).small)

open private finiteBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.HessianCongruence

section
variable {ι F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : ι → Set (Space d)}

private theorem chooseBounds {m : ℕ} {P : ℕ → ℝ → Prop}
    (h : ∀ k ≤ m, ∃ C, P k C) : ∃ c : ℕ → ℝ, ∀ k ≤ m, P k (c k) := by
  choose c hc using fun k => h (min k m) (min_le_right _ _)
  exact ⟨c,fun k hk => by simpa only [min_eq_left hk] using hc k⟩

variable {m : ℕ}

private theorem boundsComp {f : ι → Space d → F} {g : ι → F → G}
    (hu : ∀ i, IsOpen (U i)) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (bf : BoundsThrough m f U)
    (bg : ∀ k : ℕ, k ≤ m → ∃ C : ℝ, ∀ i, ∀ y ∈ U i, ‖iteratedFDeriv ℝ k (g i) (f i y)‖ ≤ C) :
    BoundsThrough m (fun i => g i ∘ f i) U := by
  intro n hn
  obtain ⟨c,hc⟩ := chooseBounds bg
  obtain ⟨e,he⟩ := chooseBounds bf
  obtain ⟨C,_,hC⟩ := finiteBound c n
  obtain ⟨D,hD,hD'⟩ := finiteBound e n
  refine ⟨n.factorial * C * D^n,fun i z hz => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen n (hu i) hz]
  apply norm_iteratedFDerivWithin_comp_le (hg i).contDiffOn (hf i) (by simp)
    uniqueDiffOn_univ (hu i).uniqueDiffOn (mapsTo_univ _ _) hz
  · intro k hk
    rw [iteratedFDerivWithin_univ]
    exact (hc k (hk.trans hn) i z hz).trans (hC k hk)
  · intro k hk hk'
    rw [iteratedFDerivWithin_of_isOpen k (hu i) hz]
    exact (he k (hk'.trans hn) i z hz).trans ((hD' k hk').trans (le_self_pow₀ hD (by omega)))

private theorem boundsSmul {f : ι → Space d → ℝ} {g : ι → Space d → ℂ}
    (hu : ∀ i, IsOpen (U i)) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (U i)) (bf : BoundsThrough m f U) (bg : BoundsThrough m g U) :
    BoundsThrough m (fun i y => f i y • g i y) U := by
  intro n hn
  obtain ⟨c,hc⟩ := chooseBounds bf
  obtain ⟨e,he⟩ := chooseBounds bg
  refine ⟨∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * c k * e (n-k),fun i z hz => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen n (hu i) hz]
  apply (norm_iteratedFDerivWithin_smul_le (hf i) (hg i) (hu i).uniqueDiffOn hz
    (n := n) (by simp)).trans
  apply Finset.sum_le_sum
  intro k hmem
  have hk := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
  rw [iteratedFDerivWithin_of_isOpen k (hu i) hz,iteratedFDerivWithin_of_isOpen (n-k) (hu i) hz]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hc k (hk.trans hn) i z hz) (by positivity))
    (he _ ((Nat.sub_le n k).trans hn) i z hz) (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans (hc k (hk.trans hn) i z hz)))
end

theorem stationaryUniformThrough : ExpectedUniformThrough := by
  intro d m ι φ a x p R ha hr ba bc bx
  let U := fun i => ball (0 : Space d) (p i).r
  have hu : ∀ i, IsOpen (U i) := fun _ => isOpen_ball
  have hx : ∀ i, ContDiffOn ℝ ∞ (p i).X (U i) :=
    fun i y hy => ((p i).smooth y hy).contDiffWithinAt
  obtain ⟨L,hL⟩ := bx 0 (Nat.zero_le _)
  have hs : ∀ i, tsupport ((p i).pull (a i)) ⊆ U i := by
    intro i
    apply (p i).pull_support (isCompact_closedBall 0 L)
    intro y hy _
    simpa [mem_closedBall,norm_iteratedFDeriv_zero] using hL i y hy
  refine ⟨fun i => (hs i).trans ((ball_subset_ball (hr i)).trans ball_subset_closedBall),?_⟩
  let D := fun i => fderiv ℝ (p i).X
  have hd : ∀ i, ContDiffOn ℝ ∞ (D i) (U i) :=
    fun i y hy => (((p i).smooth y hy).fderiv_right (by simp)).contDiffWithinAt
  have bd : BoundsThrough m D U := by
    intro n hn
    obtain ⟨C,hC⟩ := bx (n+1) (Nat.succ_le_succ hn)
    exact ⟨C,fun i y hy => by simp only [D,norm_iteratedFDeriv_fderiv]; exact hC i y hy⟩
  have bj : BoundsThrough m (fun i => (p i).jac) U := by
    apply boundsComp (g := fun _ (A : Op (Space d)) => A.det) hu hd (fun _ => smoothDet) bd
    intro k _
    obtain ⟨C,hC⟩ := bd 0 (Nat.zero_le _)
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Op (Space d)) C).exists_bound_of_continuousOn
      ((smoothDet (d := d)).continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
    refine ⟨B,fun i y hy => hB _ ?_⟩
    simpa [mem_closedBall,norm_iteratedFDeriv_zero] using hC i y hy
  let J := fun i y => |(p i).jac y|
  have hj : ∀ i, ContDiffOn ℝ ∞ (J i) (U i) := by
    intro i y hy
    obtain ⟨h,e⟩ := (p i).abs_local hy
    exact (show ContDiffAt ℝ ∞ (J i) y from e.elim h.congr_of_eventuallyEq
      (fun he => h.neg.congr_of_eventuallyEq he)).contDiffWithinAt
  have bJ : BoundsThrough m J U := by
    intro n hn
    obtain ⟨C,hC⟩ := bj n hn
    refine ⟨C,fun i y hy => ?_⟩
    unfold J
    rcases ((p i).abs_local hy).2 with h|h
    · rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]; exact hC i y hy
    · rw [(h.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
      exact hC i y hy
  have bl : BoundsThrough m (fun i => (p i).localAmp (a i)) (fun _ => univ) :=
    boundsSmul (fun _ => isOpen_univ) (fun i => (p i).cut.contDiffOn)
      (fun i => (ha i).contDiffOn) bc ba
  have hl : ∀ i, ContDiff ℝ ∞ ((p i).localAmp (a i)) := fun i => (p i).cut.smul (ha i)
  have bt := boundsComp hu hx hl (m := m) (fun k hk => bx k (Nat.le.step hk)) (fun n hn => by
    obtain ⟨C,hC⟩ := bl n hn
    exact ⟨C,fun i y _ => hC i _ (mem_univ _)⟩)
  have bp := boundsSmul hu hj (fun i => (hl i).comp_contDiffOn (hx i)) bJ bt
  intro n hn
  obtain ⟨C,hC⟩ := bp n hn
  refine ⟨max C 0,fun i y _ => ?_⟩
  by_cases hy : y ∈ U i
  · have eq : (p i).pull (a i) =ᶠ[𝓝 y] fun z =>
        J i z • (p i).localAmp (a i) ((p i).X z) := by
      filter_upwards [(hu i).mem_nhds hy] with z hz using indicator_of_mem hz _
    rw [(eq.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (hC i y hy).trans (le_max_left _ _)
  · have eq := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs i y) hy)
    rw [(eq.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact le_max_right _ _


theorem stationaryUniform : ExpectedUniform := by
  intro d ι φ a x p R ha hr ba bc bx
  have h := fun m => stationaryUniformThrough m ι φ a x p R ha hr
    (fun k _ => ba k) (fun k _ => bc k) (fun k _ => bx k)
  exact ⟨(h 0).1,fun n => (h n).2 n le_rfl⟩

/-- The same exterior constant works for the remainder, independently of the patch count. -/
theorem rest_gradient {a : Space d → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hφ : ∀ z ∈ tsupport a, ContinuousAt φ z)
    (S : Finset (Space d)) (p : ∀ z ∈ S, Patch φ z)
    (hd : ∀ i j : S, i ≠ j → Disjoint (tsupport (p i i.property).χ)
      (tsupport (p j j.property).χ)) {c : ℝ}
    (hg : ∀ z ∈ tsupport a, (∀ i : S, z ∉ ball i.val (p i i.property).s) →
      c ≤ ‖fderiv ℝ φ z‖) :
    ∀ z ∈ tsupport (rest a S p), c ≤ ‖fderiv ℝ φ z‖ := by
  intro z hz
  obtain ⟨hm,he⟩ := (stationarySplit φ a ha hc hφ S p hd).2.2.1 hz
  exact hg z hm he

/-- Pass from displacement coordinates in the quadratic chart lemma to absolute coordinates. -/
theorem translatedBounds {ι : Type} {Z : ι → Space d → Space d} {U : ι → Set (Space d)}
    {c : ι → Space d} {K : Set (Space d)} (hk : IsCompact K) (hc : ∀ i, c i ∈ K)
    (hz : Bounds Z U) : Bounds (fun i y => c i + Z i y) U := by
  rintro (_|n)
  · obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
    obtain ⟨B,hB⟩ := hz 0
    refine ⟨C+B,fun i y hy => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact (norm_add_le _ _).trans (add_le_add (hC _ (hc i))
      (by simpa only [norm_iteratedFDeriv_zero] using hB i y hy))
  · obtain ⟨B,hB⟩ := hz (n+1)
    refine ⟨B,fun i y hy => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (fun z => c i + Z i z) = fderiv ℝ (Z i) from
        funext fun _ => fderiv_const_add _, norm_iteratedFDeriv_fderiv]
    exact hB i y hy

end JointExpansions.AN15.Stationary
