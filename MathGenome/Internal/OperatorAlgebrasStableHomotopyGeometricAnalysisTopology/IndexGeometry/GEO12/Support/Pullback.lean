import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.CkDependence
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pullback
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold ContDiff
open Set IndexGeometry.GEO12.Geometry
namespace IndexGeometry.GEO12.Pullback
variable {M : Manifold} {p q : ℕ}

theorem push_trans (f g : Auto M) (x : M) :
    push (f.trans g) x = (push f x).trans (push g (f x)) := by
  ext v
  exact DFunLike.congr_fun (mfderiv_comp x (g.mdifferentiable (by simp) (f x))
    (f.mdifferentiable (by simp) x)) v

theorem dualPush_trans (f g : Auto M) (x : M) (a : Cotangent M x) :
    dualPush (f.trans g) x a = dualPush g (f x) (dualPush f x a) := by
  unfold dualPush
  rw [push_trans]
  rfl

theorem move_trans (f g : Auto M) (z : Tests M p q) :
    move (f.trans g) z = move g (move f z) := by
  unfold move
  simp only [push_trans, dualPush_trans]
  rfl

theorem move_relative (f g : Auto M) (z : Tests M p q) :
    move (f.symm.trans g) (move f z) = move g z := by
  rw [← move_trans]
  have h : f.trans (f.symm.trans g) = g := by
    ext x
    change g (f.symm (f x)) = g x
    rw [f.symm_apply_apply]
  rw [h]

theorem diagonal_derivative (F : ℝ × ℝ → ℝ) (I : Set ℝ) (t : ℝ)
    (hu : UniqueDiffWithinAt ℝ I t) (ht : t ∈ I)
    (h : DifferentiableWithinAt ℝ F (I ×ˢ I) (t,t)) :
    HasDerivWithinAt (fun u => F (u,u))
      (derivWithin (fun u => F (u,t)) I t + derivWithin (fun u => F (t,u)) I t) I t := by
  have hi : HasDerivWithinAt (fun u => u) 1 I t := hasDerivWithinAt_id t I
  have hc : HasDerivWithinAt (fun _ => t) 0 I t := hasDerivWithinAt_const _ _ _
  have h₁ := h.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun u => (u,t)) t (hi.prodMk hc)
    (fun _ hx => ⟨hx, ht⟩)
  have h₂ := h.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun u => (t,u)) t (hc.prodMk hi)
    (fun _ hx => ⟨ht, hx⟩)
  have hd := h.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun u => (u,u)) t (hi.prodMk hi)
    (fun _ hx => ⟨hx, hx⟩)
  simp only [Function.comp_def] at h₁ h₂ hd
  rw [h₁.derivWithin hu, h₂.derivWithin hu, ← map_add]
  simpa using hd

theorem identity : Specs.IndexGeometry.GEO12.Pullback.identity := by
  intro M p q I hI X φ hφ S hS t ht z
  unfold lie
  simp only [move_relative]
  exact diagonal_derivative (fun r => ev (S r.1) (move (φ r.2) z)) I t (hI t ht) ht
    (hS φ hφ.1 z (t,t) ⟨ht, ht⟩)

/-- A trajectory parametrized by actual time, including one-sided endpoints. -/
def Solves (I : Set ℝ) (X : ℝ → TangentField M) (c : ℝ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c I ∧
    ∀ t ∈ I, velocity c I t = X t (c t)

def SmoothSlices (I : Set ℝ) (F : ℝ → M → M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) M.model ∞
    (fun r : ℝ × M => F r.1 r.2) (I ×ˢ univ)

lemma SmoothSlices.slice {I : Set ℝ} {F : ℝ → M → M}
    (h : SmoothSlices I F) {t : ℝ} (ht : t ∈ I) : Smooth M M (F t) := by
  unfold SmoothSlices at h
  exact h.comp_contMDiff (f := fun x : M => (t, x))
    (contMDiff_const.prodMk contMDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

/-- Starting a trajectory at a later point on it recovers the original one.
The values outside the time interval are set to the identity. -/
theorem flow_of_solutions {I : Set ℝ} {X : ℝ → TangentField M}
    (F : ℝ → ℝ → M → M)
    (off : ∀ s t, t ∉ I → F s t = id)
    (init : ∀ s ∈ I, ∀ x, F s s x = x)
    (sol : ∀ s ∈ I, ∀ x, Solves I X (fun t => F s t x))
    (uniq : ∀ c d, Solves I X c → Solves I X d → ∀ t ∈ I, c t = d t → EqOn c d I)
    (terminal : ∀ s ∈ I, SmoothSlices I (F s))
    (initial : ∀ t ∈ I, SmoothSlices I (fun s => F s t))
    (s : ℝ) (hs : s ∈ I) :
    ∃ φ : ℝ → Auto M, Generates I X φ ∧ (∀ x : M, φ s x = x) ∧
      Family I (fun u => (φ u).symm) := by
  classical
  have inv : ∀ a ∈ I, ∀ b ∈ I, ∀ x, F b a (F a b x) = x := by
    intro a ha b hb x
    have e := uniq _ _ (sol b hb (F a b x)) (sol a ha x) b hb (init b hb _) ha
    exact e.trans (init a ha x)
  let φ : ℝ → Auto M := fun t => if ht : t ∈ I then
    { toEquiv := ⟨F s t, F t s, inv s hs t ht, inv t ht s hs⟩
      contMDiff_toFun := (terminal s hs).slice ht
      contMDiff_invFun := (terminal t ht).slice hs }
    else Diffeomorph.refl M.model M ∞
  have app : ∀ t x, φ t x = F s t x := by
    intro t x
    by_cases ht : t ∈ I
    · simp only [φ, dite_eq_left ht]; rfl
    · simp only [φ, dite_eq_right ht, off s t ht]; rfl
  refine ⟨φ, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ContMDiffOn.congr (terminal s hs) (fun r _ => app r.1 r.2)
  · intro t ht x
    have h : Solves I X (fun u => φ u x) := by
      rw [show (fun u => φ u x) = (fun u => F s u x) from funext (fun u => app u x)]
      exact sol s hs x
    exact h.2 t ht
  · exact fun x => (app s x).trans (init s hs x)
  · apply ContMDiffOn.congr (initial s hs)
    intro r hr
    simp only [φ, dite_eq_left hr.1]
    rfl

open scoped ENNReal Topology
open Filter

/-- Control accumulated path length using the growth bound based at the
starting point. L is the path length and v the (unsigned) speed. -/
lemma length_bound {a b C : ℝ} {L v : ℝ → ℝ}
    (hL : ContinuousOn L (Icc a b)) (h0 : L a = 0)
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt L (v t) (Ici t) t)
    (hv : ∀ t ∈ Ico a b, 0 ≤ v t)
    (hC : 0 ≤ C) (hg : ∀ t ∈ Ico a b, v t ≤ C * (1 + L t)) :
    ∀ t ∈ Icc a b, 1 + L t ≤ Real.exp (C * (t - a)) := by
  let f := fun t => 1 + L t
  have hf : ContinuousOn f (Icc a b) := continuousOn_const.add hL
  have df : ∀ t ∈ Ico a b, HasDerivWithinAt f (v t) (Ici t) t :=
    fun t ht => (hd t ht).const_add 1
  have hfa : ‖f a‖ ≤ 1 := by simp [f, h0]
  have hbound : ∀ t ∈ Ico a b, ‖v t‖ ≤ C * ‖f t‖ + 0 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hv t ht), add_zero]
    exact (hg t ht).trans (mul_le_mul_of_nonneg_left (le_abs_self (f t)) hC)
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hf df hfa hbound t ht
  rw [gronwallBound_ε0, one_mul, Real.norm_eq_abs] at h
  exact (le_abs_self (f t)).trans h

/-- Completeness recovers an endpoint from a sequence of times with a
uniform speed bound in the given Riemannian distance. -/
lemma endpoint_of_bound {g : RiemannianMetric M} (hg : CompleteMetric g)
    {x : ℕ → M} {u : ℕ → ℝ} {b K : ℝ} (hu : Tendsto u atTop (𝓝 b))
    (hb : ∀ i j, distance g (x i) (x j) ≤ ENNReal.ofReal (K * |u i - u j|)) :
    ∃ y : M, Tendsto x atTop (𝓝 y) := by
  apply hg
  intro ε hε
  have h : Tendsto (fun p : ℕ × ℕ => ENNReal.ofReal (K * |u p.1 - u p.2|))
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h' := ((hu.comp tendsto_fst).sub (hu.comp tendsto_snd)).abs
    simpa [Function.comp_def] using
      (ENNReal.tendsto_ofReal (h'.const_mul K))
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp (h.eventually (gt_mem_nhds hε))
  obtain ⟨i, hi⟩ := mem_atTop_sets.mp hs
  obtain ⟨j, hj⟩ := mem_atTop_sets.mp ht
  refine ⟨max i j, fun m hm n hn => (hb m n).trans_lt ?_⟩
  exact hst (a := (m,n)) ⟨hi _ ((le_max_left _ _).trans hm), hj _ ((le_max_right _ _).trans hn)⟩

def fieldSpeed (g : RiemannianMetric M) (X : ℝ → TangentField M)
    (c : ℝ → M) (t : ℝ) := Real.sqrt (g.g (c t) (X t (c t)) (X t (c t)))

/-- The bound is uniform in the length of the portion of trajectory already
constructed. Here L is accumulated length from a, which dominates distance. -/
lemma speed_control {I : Set ℝ} {X : ℝ → TangentField M} {g : RiemannianMetric M}
    (growth : LinearGrowth g I X) (o : M) (a B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b ≤ B, Icc a b ⊆ I → ∀ (c : ℝ → M) (L : ℝ → ℝ),
      ContinuousOn L (Icc a b) → L a = 0 →
      (∀ t ∈ Ico a b, HasDerivWithinAt L (fieldSpeed g X c t) (Ici t) t) →
      (∀ t ∈ Icc a b, distance g o (c t) ≠ ⊤ ∧ (distance g o (c t)).toReal ≤ L t) →
      ∀ t ∈ Icc a b, fieldSpeed g X c t ≤ K := by
  obtain ⟨C, hC, hg⟩ := growth o
  refine ⟨C * Real.exp (C * (B - a)), mul_nonneg hC (Real.exp_pos _).le, ?_⟩
  intro b hb hI c L hL h0 hd hdist
  have step : ∀ t ∈ Icc a b, fieldSpeed g X c t ≤ C * (1 + L t) := by
    intro t ht
    obtain ⟨hf, hl⟩ := hdist t ht
    exact (hg t (hI ht) (c t) hf).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right hl _) hC)
  have h := length_bound hL h0 hd (fun _ _ => Real.sqrt_nonneg _) hC
    (fun t ht => step t (Ico_subset_Icc_self ht))
  intro t ht
  exact (step t ht).trans (mul_le_mul_of_nonneg_left ((h t ht).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (ht.2.trans hb) _) hC))) hC)

open MeasureTheory

def segmentTime (s t r : ℝ) := s + (t - s) * r

lemma segment_maps {I : Set ℝ} (hI : OrdConnected I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : MapsTo (segmentTime s t) Geometry.unitInterval I := by
  intro r hr
  obtain ⟨h0,h1⟩ := hr
  unfold segmentTime
  rcases le_total s t with h|h
  · apply hI.out hs ht
    constructor <;> nlinarith
  · apply hI.out ht hs
    constructor <;> nlinarith

lemma segment_smooth (s t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (segmentTime s t) := by
  rw [contMDiff_iff_contDiff]
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

lemma Solves.segment_velocity {I : Set ℝ} {X : ℝ → TangentField M} {c : ℝ → M}
    (hc : Solves I X c) {s t : ℝ} (hm : MapsTo (segmentTime s t) Geometry.unitInterval I)
    {r : ℝ} (hr : r ∈ Geometry.unitInterval) :
    velocity (c ∘ segmentTime s t) Geometry.unitInterval r =
      (t - s) • X (segmentTime s t r) (c (segmentTime s t r)) := by
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) r hr
  have hd : HasDerivAt (segmentTime s t) (t - s) r := by
    simpa only [mul_one] using! (((hasDerivAt_id' r).const_mul (t - s)).const_add s)
  have he : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (segmentTime s t) Geometry.unitInterval r (1 : ℝ)
      = t - s := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hd.hasDerivWithinAt.derivWithin hu
  rw [← hc.2 _ (hm hr)]
  unfold velocity
  rw [mfderivWithin_comp r (hc.1.mdifferentiableOn (by simp) _ (hm hr))
    ((segment_smooth s t).mdifferentiable (by simp) r |>.mdifferentiableWithinAt)
    hm (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu)]
  erw [ContinuousLinearMap.comp_apply, he, ← map_smul]
  exact congrArg (mfderivWithin 𝓘(ℝ, ℝ) M.model c I (segmentTime s t r)) (mul_one (t-s)).symm

lemma Solves.segment_distance {I : Set ℝ} {X : ℝ → TangentField M} {c : ℝ → M}
    (hc : Solves I X c) (g : RiemannianMetric M) (hI : OrdConnected I)
    (hv : ContinuousOn (fieldSpeed g X c) I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    distance g (c s) (c t) ≤ ENNReal.ofReal |∫ r in s..t, fieldSpeed g X c r| := by
  have hm := segment_maps hI hs ht
  have hd : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 (c ∘ segmentTime s t) Geometry.unitInterval := (hc.1.comp (segment_smooth s t).contMDiffOn hm).of_le
    (by simp)
  refine iInf_le_of_le (c ∘ segmentTime s t) (iInf_le_of_le hd
    (iInf_le_of_le (by simp [segmentTime]) (iInf_le_of_le (by simp [segmentTime]) ?_)))
  let w := fun r => fieldSpeed g X c (segmentTime s t r)
  have hw : ContinuousOn w (Icc 0 1) :=
    hv.comp (segment_smooth s t).continuous.continuousOn hm
  have hn : ∀ r, 0 ≤ w r := fun _ => Real.sqrt_nonneg _
  have e : (∫ r in s..t, fieldSpeed g X c r) = (t - s) * ∫ r in (0:ℝ)..1, w r := by
    simp [w, segmentTime]
  have hw' : IntegrableOn (fun r => |t - s| * w r) (Icc 0 1) volume :=
    (continuousOn_const.mul hw).integrableOn_Icc
  rw [e, abs_mul, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun r _ => hn r)),
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hw'
      (Eventually.of_forall (fun r => mul_nonneg (abs_nonneg _) (hn r)))]
  apply le_of_eq
  unfold length Geometry.unitInterval
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  erw [hc.segment_velocity hm hr]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

/-- On every initial segment of a solution the same constant works, even
when the terminal time approaches a finite limit. -/
lemma forward_bound {I : Set ℝ} {X : ℝ → TangentField M} {g : RiemannianMetric M}
    (growth : LinearGrowth g I X) (o : M) (a B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b ≤ B, Icc a b ⊆ I → ∀ c : ℝ → M,
      c a = o → Solves (Icc a b) X c → ContinuousOn (fieldSpeed g X c) (Icc a b) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        distance g (c s) (c t) ≤ ENNReal.ofReal (K * |s - t|) := by
  obtain ⟨K, hK, bound⟩ := speed_control growth o a B
  refine ⟨K, hK, ?_⟩
  intro b hb hi c he hc hv s hs t ht
  have hab := hs.1.trans hs.2
  let v := (Icc a b).domRestrict (fieldSpeed g X c) ∘ projIcc a b hab
  have hvc : Continuous v := (continuousOn_iff_continuous_domRestrict.mp hv).comp continuous_projIcc
  have hv' : EqOn v (fieldSpeed g X c) (Icc a b) := by
    intro x hx
    simp [v, projIcc_of_mem _ hx, domRestrict]
  let L := fun x => ∫ r in a..x, v r
  have hL : Continuous L := (intervalIntegral.differentiable_integral_of_continuous hvc).continuous
  have h0 : L a = 0 := by simp [L]
  have hd : ∀ x ∈ Ico a b, HasDerivWithinAt L (fieldSpeed g X c x) (Ici x) x := by
    intro x hx
    rw [← hv' (Ico_subset_Icc_self hx)]
    exact (intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable _ _)
      hvc.aestronglyMeasurable.stronglyMeasurableAtFilter hvc.continuousAt).hasDerivWithinAt
  have hd' : ∀ x ∈ Icc a b, distance g o (c x) ≠ ⊤ ∧ (distance g o (c x)).toReal ≤ L x := by
    intro x hx
    have h := hc.segment_distance g ordConnected_Icc hv (left_mem_Icc.mpr hab) hx
    have hnn : 0 ≤ ∫ r in a..x, fieldSpeed g X c r :=
      intervalIntegral.integral_nonneg hx.1 (fun _ _ => Real.sqrt_nonneg _)
    have heq : L x = ∫ r in a..x, fieldSpeed g X c r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx.1]
      exact hv'.mono (Icc_subset_Icc_right hx.2)
    rw [he, abs_of_nonneg hnn] at h
    rw [heq]
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hnn)⟩
  have hk := bound b hb hi c L hL.continuousOn h0 hd hd'
  refine (hc.segment_distance g ordConnected_Icc hv hs ht).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_sub_comm s t, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ fieldSpeed g X c x from Real.sqrt_nonneg _)]
  exact hk x (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hx))

open TensorCalculus Transport.Native

lemma continuous_speed {I J : Set ℝ} {X : ℝ → TangentField M} {c : ℝ → M}
    (g : RiemannianMetric M) (hX : SmoothField I X) (hc : ContinuousOn c J)
    (hj : J ⊆ I) : ContinuousOn (fieldSpeed g X c) J := by
  intro t ht
  let a := c t
  let U := (extChartAt M.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  have ha : c t ∈ U := mem_extChartAt_source a
  have hct := hc t ht
  let f := fun r => (⟨c r, X r (c r)⟩ : TangentBundle M.model M)
  have hf : ContinuousWithinAt f J t := by
    unfold SmoothField at hX
    exact (hX.continuousOn.comp (continuousOn_id.prodMk hc)
      (fun r hr => ⟨hj hr, mem_univ _⟩)) t ht
  let w := fun i r => coframe a i (c r) (X r (c r))
  have hw (i) : ContinuousWithinAt (w i) J t := by
    have he : ContMDiffAt M.model 𝓘(ℝ, Model M) (↑(⊤ : ℕ∞)) (extChartAt M.model a) (c t) :=
      contMDiffAt_extChartAt' (by simpa [U] using ha)
    have htan := he.contMDiffAt_tangentMap (X := f t) (m := (↑(⊤ : ℕ∞))) (by simp)
    have hco := (contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
      (n := (↑(⊤ : ℕ∞)))).contMDiffAt.comp (f t) htan
    exact ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp
      (f t) hco).continuousAt.comp_continuousWithinAt hf
  let G := fun i j r => g.g (c r) (coordField a i (c r)) (coordField a j (c r))
  have hG (i j) : ContinuousWithinAt (G i j) J t := by
    have h := g.smooth U ho _ _ (extend_smooth a (basis a i)) (extend_smooth a (basis a j))
    exact (h.continuousOn.continuousAt (ho.mem_nhds ha)).comp_continuousWithinAt hct
  let v := fun r => ∑ i, ∑ j, w i r * (w j r * G j i r)
  have hv : ContinuousWithinAt v J t := by
    unfold ContinuousWithinAt v
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hw i).mul ((hw j).mul (hG j i))
  have eq (r) (hr : c r ∈ U) : fieldSpeed g X c r = Real.sqrt (v r) := by
    have hex := coframe_span hr (X r (c r))
    unfold fieldSpeed
    conv_lhs =>
      arg 1
      rw [← hex]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, v, w, G]
  apply hv.sqrt.congr_of_eventuallyEq _ (eq t ha)
  filter_upwards [hct (ho.mem_nhds ha)] with r hr
  exact eq r hr

lemma Solves.restrict_interval {I : Set ℝ} {X : ℝ → TangentField M} {c : ℝ → M}
    (hc : Solves I X c) {a b : ℝ} (hab : a < b) (h : Icc a b ⊆ I) :
    Solves (Icc a b) X c := by
  refine ⟨hc.1.mono h, fun t ht => ?_⟩
  have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc hab t ht)
  rw [← hc.2 t (h ht)]
  unfold velocity
  rw [(hc.1.mdifferentiableOn (by simp) t (h ht)).mfderivWithin_mono hu h]

def reverseField (X : ℝ → TangentField M) : ℝ → TangentField M :=
  fun t x => -X (-t) x

lemma negate_maps (a b : ℝ) : MapsTo (fun t => -t) (Icc (-b) (-a)) (Icc a b) := by
  rintro t ⟨h₁,h₂⟩
  exact ⟨by linarith, by linarith⟩

lemma Solves.reverse {X : ℝ → TangentField M} {c : ℝ → M}
    {a b : ℝ} (hc : Solves (Icc a b) X c) (hab : a < b) :
    Solves (Icc (-b) (-a)) (reverseField X) (fun t => c (-t)) := by
  have hn : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞)) (fun t : ℝ => -t) :=
    contMDiff_iff_contDiff.mpr contDiff_id.neg
  have hm := negate_maps a b
  refine ⟨hc.1.comp hn.contMDiffOn hm, fun t ht => ?_⟩
  have hu := uniqueDiffOn_Icc (neg_lt_neg hab) t ht
  have he : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => -r) (Icc (-b) (-a)) t
      (1 : ℝ) = (-1 : ℝ) := by
    rw [mfderivWithin_eq_fderivWithin]
    exact (hasDerivAt_id' t).neg.hasDerivWithinAt.derivWithin hu
  change velocity (c ∘ (fun r => -r)) _ _ = -X (-t) (c (-t))
  rw [← hc.2 _ (hm ht)]
  unfold velocity
  rw [mfderivWithin_comp t (hc.1.mdifferentiableOn (by simp) _ (hm ht))
    ((hn.mdifferentiable (by simp) t).mdifferentiableWithinAt) hm
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu)]
  erw [ContinuousLinearMap.comp_apply, he, map_neg]

lemma backward_bound {I : Set ℝ} {X : ℝ → TangentField M} {g : RiemannianMetric M}
    (growth : LinearGrowth g I X) (o : M) (A b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a ≥ A, a < b → Icc a b ⊆ I → ∀ c : ℝ → M,
      c b = o → Solves (Icc a b) X c → ContinuousOn (fieldSpeed g X c) (Icc a b) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        distance g (c s) (c t) ≤ ENNReal.ofReal (K * |s - t|) := by
  have hr : LinearGrowth g ((fun t => -t) ⁻¹' I) (reverseField X) := by
    intro y
    obtain ⟨C,hC,hg⟩ := growth y
    refine ⟨C,hC, fun t ht x hx => ?_⟩
    simpa [reverseField] using hg (-t) ht x hx
  obtain ⟨K,hK,h⟩ := forward_bound hr o (-b) (-A)
  refine ⟨K,hK, ?_⟩
  intro a ha hab hi c ho hc hv s hs t ht
  have hv' : ContinuousOn (fieldSpeed g (reverseField X) (fun r => c (-r))) (Icc (-b) (-a)) := by
    apply (hv.comp continuous_neg.continuousOn (negate_maps a b)).congr
    intro x _
    simp [fieldSpeed, reverseField]
  have hu (u : ℝ) (hu : u ∈ Icc a b) : -u ∈ Icc (-b) (-a) :=
    ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
  have hst := h (-a) (neg_le_neg ha) (fun _ hx => hi (negate_maps a b hx))
    _ (by simpa using ho) (hc.reverse hab) hv' _ (hu s hs) _ (hu t ht)
  rw [show -s - -t = t - s by ring, abs_sub_comm t s] at hst
  simpa only [neg_neg] using hst

private lemma approach {J U : Set ℝ} {r : ℝ} (hr : r ∈ closure J) (ho : IsOpen U)
    (hu : r ∈ U) : ∃ u : ℕ → ℝ, (∀ i, u i ∈ J ∩ U) ∧ Tendsto u atTop (𝓝 r) := by
  apply mem_closure_iff_seq_limit.mp
  refine mem_closure_iff.mpr fun V hv h => ?_
  obtain ⟨x, ⟨hx, hxu⟩, hxj⟩ := mem_closure_iff.mp hr (V ∩ U) (hv.inter ho) ⟨h, hu⟩
  exact ⟨x, hx, hxj, hxu⟩

/-- An unfinished solution has a graph accumulation point over each finite
endpoint. Only a subsequence is needed for a local restart. -/
theorem graph_endpoint {a b s r : ℝ} {J : Set ℝ} {X : ℝ → TangentField M}
    (hX : SmoothField (Icc a b) X)
    (hM : CompactSpace M ∨ ∃ g : RiemannianMetric M,
      CompleteMetric g ∧ LinearGrowth g (Icc a b) X)
    (hJ : OrdConnected J) (hi : J ⊆ Icc a b) (hs : s ∈ J)
    {c : ℝ → M} (hc : Solves J X c) (hr : r ∈ closure J) :
    ∃ (u : ℕ → ℝ) (y : M), (∀ i, u i ∈ J) ∧ Tendsto u atTop (𝓝 r) ∧
      Tendsto (c ∘ u) atTop (𝓝 y) := by
  rcases hM with hM | ⟨g, hg, growth⟩
  · obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hr
    obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq (c ∘ u)
    exact ⟨u ∘ φ, y, fun i => hu (φ i), ht.comp hφ.tendsto_atTop, hy⟩
  have hv := continuous_speed g hX hc.1.continuousOn hi
  rcases lt_trichotomy s r with h|h|h
  · obtain ⟨u,hu,ht⟩ := approach hr isOpen_Ioi h
    obtain ⟨K,_,hk⟩ := forward_bound growth (c s) s b
    have hd (i j : ℕ) : distance g ((c ∘ u) i) ((c ∘ u) j) ≤
        ENNReal.ofReal (K * |u i - u j|) := by
      have hj : max (u i) (u j) ∈ J := max_rec (fun _ => (hu i).1) (fun _ => (hu j).1)
      have hl : s < max (u i) (u j) := lt_max_of_lt_left (hu i).2
      have hsub := hJ.out hs hj
      exact hk _ (hi hj).2 (hsub.trans hi) c rfl (hc.restrict_interval hl hsub)
        (hv.mono hsub) _ ⟨le_of_lt (hu i).2, le_max_left _ _⟩ _
        ⟨le_of_lt (hu j).2, le_max_right _ _⟩
    obtain ⟨y, hy⟩ := endpoint_of_bound hg ht hd
    exact ⟨u, y, fun i => (hu i).1, ht, hy⟩
  · subst r
    exact ⟨fun _ => s, c s, fun _ => hs, tendsto_const_nhds, tendsto_const_nhds⟩
  · obtain ⟨u,hu,ht⟩ := approach hr isOpen_Iio h
    obtain ⟨K,_,hk⟩ := backward_bound growth (c s) a s
    have hd (i j : ℕ) : distance g ((c ∘ u) i) ((c ∘ u) j) ≤
        ENNReal.ofReal (K * |u i - u j|) := by
      have hj : min (u i) (u j) ∈ J := min_rec (fun _ => (hu i).1) (fun _ => (hu j).1)
      have hl : min (u i) (u j) < s := min_lt_of_left_lt (hu i).2
      have hsub := hJ.out hj hs
      exact hk _ (hi hj).1 hl (hsub.trans hi) c rfl (hc.restrict_interval hl hsub)
        (hv.mono hsub) _ ⟨min_le_left _ _, le_of_lt (hu i).2⟩ _
        ⟨min_le_right _ _, le_of_lt (hu j).2⟩
    obtain ⟨y, hy⟩ := endpoint_of_bound hg ht hd
    exact ⟨u, y, fun i => (hu i).1, ht, hy⟩

section Continuation
variable {I J K : Set ℝ} {X : ℝ → TangentField M} {s : ℝ} {x : M}

/-- Local solutions use derivatives relative to the original time interval,
including at its endpoints. -/
structure Patch (I : Set ℝ) (X : ℝ → TangentField M) (J : Set ℝ) (c : ℝ → M) : Prop where
  sub : J ⊆ I
  interval : OrdConnected J
  around : ∀ t ∈ J, J ∈ 𝓝[I] t
  regular : ∀ t ∈ J, ContMDiffWithinAt 𝓘(ℝ, ℝ) M.model (↑(⊤ : ℕ∞)) c I t
  ode : ∀ t ∈ J, velocity c I t = X t (c t)

variable {c d : ℝ → M}

lemma Patch.solves (h : Patch I X J c) : Solves J X c := by
  refine ⟨fun t ht => (h.regular t ht).mono h.sub, fun t ht => ?_⟩
  have e := mem_nhdsWithin_iff_eventuallyEqSet.mp (h.around t ht)
  rw [inter_eq_self_of_subset_right h.sub] at e
  unfold velocity
  rw [← mfderivWithin_congr_set e]
  exact h.ode t ht

lemma Patch.congr (h : Patch I X J c) (e : EqOn d c J) : Patch I X J d := by
  have he (t) (ht : t ∈ J) : d =ᶠ[𝓝[I] t] c := e.eventuallyEq_of_mem (h.around t ht)
  refine ⟨h.sub, h.interval, h.around, fun t ht =>
    (h.regular t ht).congr_of_eventuallyEq (he t ht) (e ht), ?_⟩
  intro t ht
  have castX (u v : M) (h : u = v) :
      tangentSpaceCast M.model u v (X t u) = X t v := by subst v; rfl
  unfold velocity
  rw [(he t ht).mfderivWithin_eq_of_mem (h.sub ht)]
  change tangentSpaceCast M.model (c t) (d t) (velocity c I t) = _
  rw [h.ode t ht, castX _ _ (e ht).symm]

def LocalUniqueness (I : Set ℝ) (X : ℝ → TangentField M) : Prop :=
  ∀ J K c d, Patch I X J c → Patch I X K d →
    ∀ t ∈ J ∩ K, c t = d t → c =ᶠ[𝓝[I] t] d

lemma Patch.agree (h : Patch I X J c) (k : Patch I X K d)
    (uniq : LocalUniqueness I X) (hs : s ∈ J ∩ K) (he : c s = d s) :
    EqOn c d (J ∩ K) := by
  have hp := isPreconnected_iff_ordConnected.mpr (h.interval.inter k.interval)
  have near (t : ℝ) (ht : t ∈ J ∩ K) : ∀ᶠ u in 𝓝[J ∩ K] t, (c t = d t ↔ c u = d u) := by
    by_cases e : c t = d t
    · filter_upwards [(uniq J K c d h k t ht e).filter_mono
        (nhdsWithin_mono t (inter_subset_left.trans h.sub))] with u hu
      exact iff_of_true e hu
    · have hc := (h.regular t ht.1).continuousWithinAt.mono
        (show J ∩ K ⊆ I from inter_subset_left.trans h.sub)
      have hd := (k.regular t ht.2).continuousWithinAt.mono
        (show J ∩ K ⊆ I from inter_subset_left.trans h.sub)
      filter_upwards [(hc.prodMk_nhds hd) (isClosed_diagonal.isOpen_compl.mem_nhds e)]
        with u hu
      exact iff_of_false e hu
  intro t ht
  exact (hp.induction₂ (fun a b => c a = d a ↔ c b = d b) near
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hs ht).mp he

lemma Patch.join (h : Patch I X J c) (k : Patch I X K d)
    (uniq : LocalUniqueness I X) (hs : s ∈ J ∩ K) (he : c s = d s) :
    ∃ f, Patch I X (J ∪ K) f ∧ EqOn f c J := by
  classical
  let f := J.piecewise c d
  have hf : EqOn f c J := piecewise_eqOn _ _ _
  have hf' : EqOn f d K := by
    intro t ht
    by_cases hj : t ∈ J
    · exact (hf hj).trans (h.agree k uniq hs he ⟨hj,ht⟩)
    · simp [f,hj]
  have h₁ := h.congr hf
  have h₂ := k.congr hf'
  have hc := IsPreconnected.union s hs.1 hs.2
    (isPreconnected_iff_ordConnected.mpr h.interval)
    (isPreconnected_iff_ordConnected.mpr k.interval)
  refine ⟨f, ⟨union_subset h.sub k.sub, isPreconnected_iff_ordConnected.mp hc, ?_, ?_, ?_⟩, hf⟩
  · exact fun t ht => ht.elim (fun hj => mem_of_superset (h.around t hj) subset_union_left)
      (fun hk => mem_of_superset (k.around t hk) subset_union_right)
  · exact fun t ht => ht.elim (h₁.regular t) (h₂.regular t)
  · exact fun t ht => ht.elim (h₁.ode t) (h₂.ode t)

/-- A neighborhood of each initial condition admits solutions reaching
the center time, with the time and space coordinates both allowed to vary. -/
def LocalRestart (I : Set ℝ) (X : ℝ → TangentField M) : Prop :=
  ∀ r ∈ I, ∀ y : M, ∀ᶠ z in 𝓝[I ×ˢ univ] (r,y),
    ∃ J c, Patch I X J c ∧ z.1 ∈ J ∧ r ∈ J ∧ c z.1 = z.2

def reachable (I : Set ℝ) (X : ℝ → TangentField M) (s : ℝ) (x : M) : Set ℝ :=
  {t | ∃ J c, Patch I X J c ∧ s ∈ J ∧ c s = x ∧ t ∈ J}

lemma maximal_patch (restart : LocalRestart I X) (uniq : LocalUniqueness I X)
    (hs : s ∈ I) (x : M) :
    s ∈ reachable I X s x ∧ ∃ c, Patch I X (reachable I X s x) c ∧ c s = x := by
  classical
  let R := reachable I X s x
  have h₀ : s ∈ R := by
    obtain ⟨J,c,h,hj,_,he⟩ := mem_of_mem_nhdsWithin
      (show (s,x) ∈ I ×ˢ (univ : Set M) from ⟨hs,mem_univ _⟩) (restart s hs x)
    exact ⟨J,c,h,hj,he,hj⟩
  have sub {J c} (h : Patch I X J c) (hj : s ∈ J) (he : c s = x) : J ⊆ R :=
    fun _ ht => ⟨J,c,h,hj,he,ht⟩
  have ho : OrdConnected R := by
    apply (ordConnected_iff_uIcc_subset_left h₀).mpr
    rintro t ⟨J,c,h,hj,he,ht⟩
    exact (h.interval.uIcc_subset hj ht).trans (sub h hj he)
  have each : ∀ t ∈ R, ∃ J c, Patch I X J c ∧ s ∈ J ∧ c s = x ∧ t ∈ J :=
    fun _ ht => ht
  let : Nonempty M := ⟨x⟩
  choose! J f hf hsj he ht using each
  let u := fun r => f r r
  have agree (t) (h : t ∈ R) : EqOn u (f t) (J t) := by
    intro r hr
    have h' := sub (hf t h) (hsj t h) (he t h) hr
    exact (hf r h').agree (hf t h) uniq ⟨hsj r h', hsj t h⟩
      ((he r h').trans (he t h).symm) ⟨ht r h', hr⟩
  have loc (t) (h : t ∈ R) := (hf t h).congr (agree t h)
  exact ⟨h₀, u, ⟨fun t h => (hf t h).sub (ht t h), ho,
    fun t h => mem_of_superset ((hf t h).around t (ht t h))
      (sub (hf t h) (hsj t h) (he t h)),
    fun t h => (loc t h).regular t (ht t h), fun t h => (loc t h).ode t (ht t h)⟩,
    he s h₀⟩

theorem global_solution {a b : ℝ} (hX : SmoothField (Icc a b) X)
    (hM : CompactSpace M ∨ ∃ g : RiemannianMetric M,
      CompleteMetric g ∧ LinearGrowth g (Icc a b) X)
    (restart : LocalRestart (Icc a b) X) (uniq : LocalUniqueness (Icc a b) X)
    (hs : s ∈ Icc a b) (x : M) :
    ∃ c, Solves (Icc a b) X c ∧ c s = x := by
  let I := Icc a b
  let R := reachable I X s x
  obtain ⟨hsR,c,hc,he⟩ := maximal_patch restart uniq hs x
  have closed : closure R ⊆ R := by
    intro r hr
    have hrI := closure_minimal hc.sub isClosed_Icc hr
    obtain ⟨u,y,hu,ht,hy⟩ := graph_endpoint hX hM hc.interval hc.sub hsR hc.solves hr
    have hz : Tendsto (fun i => (u i, c (u i))) atTop (𝓝[I ×ˢ univ] (r,y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht.prodMk_nhds hy,
        Eventually.of_forall (fun i => ⟨hc.sub (hu i), mem_univ _⟩)⟩
    obtain ⟨i,J,d,hd,hij,hrj,hi⟩ := (hz.eventually (restart r hrI y)).exists
    obtain ⟨f,hf,hfc⟩ := hc.join hd uniq ⟨hu i,hij⟩ hi.symm
    exact ⟨R ∪ J, f, hf, Or.inl hsR, (hfc hsR).trans he, Or.inr hrj⟩
  have hIR : I ⊆ R := by
    intro t ht
    have near (r) (hr : r ∈ I) : ∀ᶠ u in 𝓝[I] r, (r ∈ R ↔ u ∈ R) := by
      by_cases h : r ∈ R
      · filter_upwards [hc.around r h] with u hu
        exact iff_of_true h hu
      · have h' : r ∈ Rᶜ := h
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isClosed_of_closure_subset closed).isOpen_compl.mem_nhds h')] with u hu
        exact iff_of_false h hu
    exact (isPreconnected_Icc.induction₂ (fun r u => r ∈ R ↔ u ∈ R) near
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hs ht).mp hsR
  exact ⟨c, ⟨fun t ht => hc.regular t (hIR ht), fun t ht => hc.ode t (hIR ht)⟩, he⟩

/-- Local evolution on a time neighborhood and a spatial neighborhood. -/
def LocalIVP (I : Set ℝ) (X : ℝ → TangentField M) : Prop :=
  ∀ r ∈ I, ∀ y : M, ∃ J ∈ 𝓝[I] r, ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
    ∃ f : ℝ → ℝ → M → M,
      (∀ s ∈ J, ∀ x ∈ U, Patch I X J (fun t => f s t x) ∧ f s s x = x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) M.model (↑(⊤ : ℕ∞))
        (fun z : ℝ × M => f r z.1 z.2) (J ×ˢ U) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) M.model (↑(⊤ : ℕ∞))
        (fun z : ℝ × M => f z.1 r z.2) (J ×ˢ U)

lemma LocalIVP.restart (h : LocalIVP I X) : LocalRestart I X := by
  intro r hr y
  obtain ⟨J,hJ,U,ho,hy,f,hf,_⟩ := h r hr y
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  filter_upwards [prod_mem_prod hJ (ho.mem_nhds hy)] with z hz
  exact ⟨J, _, (hf _ hz.1 _ hz.2).1, hz.1, mem_of_mem_nhdsWithin hr hJ,
    (hf _ hz.1 _ hz.2).2⟩

variable {F : ℝ → ℝ → M → M}

structure Evolution (I : Set ℝ) (X : ℝ → TangentField M) (F : ℝ → ℝ → M → M) : Prop where
  interval : OrdConnected I
  uniq : LocalUniqueness I X
  init : ∀ s ∈ I, ∀ x, F s s x = x
  sol : ∀ s ∈ I, ∀ x, Solves I X (fun t => F s t x)

lemma Solves.patch (h : Solves I X c) (hi : OrdConnected I) : Patch I X I c :=
  ⟨Subset.rfl, hi, fun _ _ => self_mem_nhdsWithin, h.1, h.2⟩

lemma Evolution.cocycle (h : Evolution I X F) {r t : ℝ}
    (hs : s ∈ I) (hr : r ∈ I) (ht : t ∈ I) (x : M) :
    F r t (F s r x) = F s t x :=
  ((h.sol r hr (F s r x)).patch h.interval).agree ((h.sol s hs x).patch h.interval)
    h.uniq (s := r) ⟨hr,hr⟩ (h.init r hr _) ⟨ht,ht⟩

def SmoothAtPair (I : Set ℝ) (f : ℝ → M → M) (r : ℝ) (y : M) :=
  ContMDiffWithinAt (𝓘(ℝ, ℝ).prod M.model) M.model (↑(⊤ : ℕ∞))
    (fun z : ℝ × M => f z.1 z.2) (I ×ˢ univ) (r,y)

lemma SmoothAtPair.spatial {f : ℝ → M → M} (h : SmoothAtPair I f s x)
    (hs : s ∈ I) : ContMDiffAt M.model M.model (↑(⊤ : ℕ∞)) (f s) x := by
  unfold SmoothAtPair at h
  apply contMDiffWithinAt_univ.mp
  exact h.comp x (f := fun y : M => (s,y))
    (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id) (fun _ _ => ⟨hs,mem_univ _⟩)

lemma Evolution.near (h : Evolution I X F) (hl : LocalIVP I X)
    (hs : s ∈ I) (x : M) :
    ∀ᶠ z in 𝓝[I ×ˢ univ] (s,x), SmoothAtPair I (F s) z.1 z.2 ∧
      SmoothAtPair I (fun r => F r s) z.1 z.2 := by
  obtain ⟨J,hJ,U,ho,hx,f,hf,h₁,h₂⟩ := hl s hs x
  have hsJ := mem_of_mem_nhdsWithin hs hJ
  have sub := (hf s hsJ x hx).1.sub
  have agree (u) (hu : u ∈ J) (v) (hv : v ∈ J) (y) (hy : y ∈ U) :
      F u v y = f u v y :=
    ((h.sol u (sub hu) y).patch h.interval).agree (hf u hu y hy).1 h.uniq
      (s := u) ⟨sub hu,hu⟩ ((h.init u (sub hu) y).trans (hf u hu y hy).2.symm) ⟨sub hv,hv⟩
  have hn (z : ℝ × M) (hz : z ∈ J ×ˢ U) : J ×ˢ U ∈ 𝓝[I ×ˢ univ] z := by
    rw [nhdsWithin_prod_eq z.1 z.2, nhdsWithin_univ]
    exact prod_mem_prod ((hf s hsJ x hx).1.around _ hz.1) (ho.mem_nhds hz.2)
  filter_upwards [hn (s,x) ⟨hsJ,hx⟩] with z hz
  have hz' : z ∈ I ×ˢ (univ : Set M) := ⟨sub hz.1,mem_univ _⟩
  constructor
  · apply ((h₁ z hz).mono_of_mem_nhdsWithin (hn z hz)).congr_of_eventuallyEq_of_mem _ hz'
    filter_upwards [hn z hz] with p hp
    exact agree _ hsJ _ hp.1 _ hp.2
  · apply ((h₂ z hz).mono_of_mem_nhdsWithin (hn z hz)).congr_of_eventuallyEq_of_mem _ hz'
    filter_upwards [hn z hz] with p hp
    exact agree _ hp.1 _ hsJ _ hp.2

lemma Evolution.spatial (h : Evolution I X F) (hl : LocalIVP I X)
    (hs : s ∈ I) {t : ℝ} (ht : t ∈ I) (x : M) :
    ContMDiffAt M.model M.model (↑(⊤ : ℕ∞)) (F s t) x := by
  let c := fun r => F s r x
  let P := fun r u => ContMDiffAt M.model M.model (↑(⊤ : ℕ∞)) (F r u) (c r)
  have near (r) (hr : r ∈ I) : ∀ᶠ u in 𝓝[I] r, P r u ∧ P u r := by
    have hv : Tendsto (fun u => (u,c u)) (𝓝[I] r) (𝓝[I ×ˢ univ] (r,c r)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuousWithinAt_id.prodMk_nhds ((h.sol s hs x).1.continuousOn r hr),
          eventually_mem_nhdsWithin.mono (fun _ hu => ⟨hu,mem_univ _⟩)⟩
    have hw : Tendsto (fun u => (u,c r)) (𝓝[I] r) (𝓝[I ×ˢ univ] (r,c r)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.prodMk_nhds tendsto_const_nhds,
        eventually_mem_nhdsWithin.mono (fun _ hu => ⟨hu,mem_univ _⟩)⟩
    filter_upwards [eventually_mem_nhdsWithin, hv.eventually (h.near hl hr (c r)),
      hw.eventually (h.near hl hr (c r))] with u hu h₁ h₂
    exact ⟨h₂.1.spatial hu, h₁.2.spatial hu⟩
  have step (r u v) (hr : r ∈ I) (hu : u ∈ I) (hv : v ∈ I)
      (ha : P r u) (hb : P u v) : P r v := by
    have he : F u v ∘ F r u = F r v := funext (h.cocycle hr hu hv)
    have hc := ContMDiffAt.comp_of_eq hb ha (h.cocycle hs hr hu x)
    rw [he] at hc
    exact hc
  have e := (isPreconnected_iff_ordConnected.mpr h.interval).induction₂' P near step hs ht
  unfold P c at e
  rwa [h.init s hs x] at e

lemma Evolution.smooth (h : Evolution I X F) (hl : LocalIVP I X)
    (hs : s ∈ I) : SmoothSlices I (F s) ∧ SmoothSlices I (fun t => F t s) := by
  constructor
  · rintro ⟨t,x⟩ ⟨ht,_⟩
    have hv := (mem_of_mem_nhdsWithin
      (show (t,F s t x) ∈ I ×ˢ (univ : Set M) from ⟨ht,mem_univ _⟩)
      (h.near hl ht (F s t x))).1
    have hw : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) (𝓘(ℝ, ℝ).prod M.model)
        (↑(⊤ : ℕ∞)) (fun z : ℝ × M => (z.1, F s t z.2)) (t,x) :=
      contMDiffAt_fst.prodMk ((h.spatial hl hs ht x).comp (t,x) contMDiffAt_snd)
    unfold SmoothAtPair at hv
    have hu := hv.comp (t,x) (f := fun z : ℝ × M => (z.1, F s t z.2))
      (s := I ×ˢ univ) hw.contMDiffWithinAt (fun z hz => ⟨hz.1, mem_univ _⟩)
    exact hu.congr (fun z hz => (h.cocycle hs ht hz.1 z.2).symm) (h.cocycle hs ht ht x).symm
  · rintro ⟨t,x⟩ ⟨ht,_⟩
    have hv := (mem_of_mem_nhdsWithin
      (show (t,x) ∈ I ×ˢ (univ : Set M) from ⟨ht,mem_univ _⟩) (h.near hl ht x)).2
    unfold SmoothAtPair at hv
    have hu := (h.spatial hl ht hs (F t t x)).comp_contMDiffWithinAt (t,x) hv
    exact hu.congr (fun z hz => (h.cocycle hz.1 ht hs z.2).symm) (h.cocycle ht ht hs x).symm

theorem existence_of_local {a b : ℝ} (hX : SmoothField (Icc a b) X)
    (hM : CompactSpace M ∨ ∃ g : RiemannianMetric M,
      CompleteMetric g ∧ LinearGrowth g (Icc a b) X)
    (hl : LocalIVP (Icc a b) X) (uniq : LocalUniqueness (Icc a b) X)
    (hs : s ∈ Icc a b) :
    ∃ φ : ℝ → Auto M, Generates (Icc a b) X φ ∧ (∀ x : M, φ s x = x) ∧
      Family (Icc a b) (fun u => (φ u).symm) := by
  classical
  let I := Icc a b
  have ex (r : ℝ) (x : M) : ∃ c : ℝ → M, r ∈ I → Solves I X c ∧ c r = x := by
    by_cases h : r ∈ I
    · obtain ⟨c,hc⟩ := global_solution hX hM hl.restart uniq h x
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => x, fun hr => (h hr).elim⟩
  choose f hf using ex
  let F := fun r t (x : M) => if t ∈ I then f r x t else x
  have h : Evolution I X F := by
    refine ⟨ordConnected_Icc, uniq, ?_, ?_⟩
    · intro r hr x
      simpa only [F, ite_eq_left hr] using (hf r x hr).2
    · intro r hr x
      apply Patch.solves (I := I)
      apply ((hf r x hr).1.patch ordConnected_Icc).congr
      intro t ht
      exact ite_eq_left ht
  refine flow_of_solutions F (fun r t ht => funext fun x => ite_eq_right ht) h.init h.sol
    ?_ (fun _ hr => (h.smooth hl hr).1) (fun _ hr => (h.smooth hl hr).2) s hs
  intro c d hc hd t ht e u hu
  exact (hc.patch h.interval).agree (hd.patch h.interval) uniq (s := t) ⟨ht,ht⟩ e ⟨hu,hu⟩

end Continuation
section Charts
variable {I J : Set ℝ} {X : ℝ → TangentField M} {c : ℝ → M}

def rhs (X : ℝ → TangentField M) (p : M) (z : ℝ × Model M) : Model M :=
  let y := (extChartAt M.model p).symm z.2
  components p y (X z.1 y)

lemma rhs_regular (hX : SmoothField I X) (p : M) {z : ℝ × Model M}
    (ht : z.1 ∈ I) (hz : (extChartAt M.model p).target ∈ 𝓝 z.2) :
    ContDiffWithinAt ℝ (↑(⊤ : ℕ∞)) (rhs X p) (I ×ˢ univ) z := by
  let e := extChartAt M.model p
  let y := e.symm z.2
  have hy : y ∈ e.source := e.map_target (mem_of_mem_nhds hz)
  have hinv : ContMDiffAt 𝓘(ℝ, Model M) M.model (↑(⊤ : ℕ∞)) e.symm z.2 :=
    (contMDiffWithinAt_extChartAt_symm_target p (mem_of_mem_nhds hz)).contMDiffAt hz
  have Hin : ContMDiffAt 𝓘(ℝ, ℝ × Model M) (𝓘(ℝ, ℝ).prod M.model) (↑(⊤ : ℕ∞))
      (fun u : ℝ × Model M => (u.1,e.symm u.2)) z :=
    contDiffAt_fst.contMDiffAt.prodMk (hinv.comp z contDiffAt_snd.contMDiffAt)
  unfold SmoothField at hX
  have h := (hX (z.1,y) ⟨ht,mem_univ _⟩).comp z
    (f := fun u : ℝ × Model M => (u.1,e.symm u.2)) (s := I ×ˢ univ)
    Hin.contMDiffWithinAt (fun u hu => ⟨hu.1,mem_univ _⟩)
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) (↑(⊤ : ℕ∞)) e y :=
    contMDiffAt_extChartAt' (by simpa [e] using hy)
  have hv := he.contMDiffAt_tangentMap
    (X := (⟨y,X z.1 y⟩ : TangentBundle M.model M)) (m := (↑(⊤ : ℕ∞))) (by simp)
  have hco := (contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
    (n := (↑(⊤ : ℕ∞)))).contMDiffAt.comp _ hv
  exact (hco.comp_contMDiffWithinAt z h).contDiffWithinAt

lemma Patch.chart_derivative (hc : Patch I X J c) (hu : UniqueDiffOn ℝ I)
    (p : M) {t : ℝ} (ht : t ∈ J) (hy : c t ∈ (extChartAt M.model p).source) :
    HasDerivWithinAt ((extChartAt M.model p) ∘ c)
      (rhs X p (t,extChartAt M.model p (c t))) I t := by
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) (↑(⊤ : ℕ∞)) (extChartAt M.model p) (c t) :=
    contMDiffAt_extChartAt' (by simpa using hy)
  have hd := (he.comp_contMDiffWithinAt t (hc.regular t ht)).contDiffWithinAt
  have e : rhs X p (t,extChartAt M.model p (c t)) = components p (c t) (X t (c t)) := by
    exact congrArg (fun y => components p y (X t y)) ((extChartAt M.model p).left_inv hy)
  rw [e, ← hc.ode t ht]
  have H := (hd.differentiableWithinAt (by simp)).hasFDerivWithinAt.hasDerivWithinAt
  have H₁ : HasDerivWithinAt ((extChartAt M.model p) ∘ c) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Model M) ((extChartAt M.model p) ∘ c) I t (1 : ℝ) : Model M) I t := by
    rw [mfderivWithin_eq_fderivWithin]
    exact H
  rw [mfderiv_comp_mfderivWithin t
    (he.mdifferentiableAt (by simp)) ((hc.regular t ht).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hu t (hc.sub ht)))] at H₁
  exact H₁

private lemma euclidean_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b r : ℝ} (hr : r ∈ Icc a b) {f g : ℝ → E} (he : f r = g r)
    {v : ℝ × E → E} (hv : ContDiffWithinAt ℝ 1 v (Icc a b ×ˢ univ) (r,f r))
    (hf : ∀ᶠ t in 𝓝[Icc a b] r, HasDerivWithinAt f (v (t,f t)) (Icc a b) t)
    (hg : ∀ᶠ t in 𝓝[Icc a b] r, HasDerivWithinAt g (v (t,g t)) (Icc a b) t) :
    f =ᶠ[𝓝[Icc a b] r] g := by
  obtain ⟨K,S,hS,hL⟩ := hv.exists_lipschitzOnWith ((convex_Icc a b).prod (convex_univ))
  let W := fun t => {x : E | (t,x) ∈ S}
  have lip (t : ℝ) : LipschitzOnWith K (fun x => v (t,x)) (W t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [Prod.dist_eq] using hL.dist_le_mul (x := (t,x)) (y := (t,y)) hx hy
  have mem (c : ℝ → E) (hc : ContinuousWithinAt c (Icc a b) r) (e : c r = f r) :
      ∀ᶠ t in 𝓝[Icc a b] r, c t ∈ W t := by
    have h : Tendsto (fun t => (t,c t)) (𝓝[Icc a b] r) (𝓝[Icc a b ×ˢ univ] (r,c r)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.prodMk_nhds hc,
        eventually_mem_nhdsWithin.mono (fun _ h => ⟨h,mem_univ _⟩)⟩
    rw [e] at h
    exact h hS
  have hfs := mem f (mem_of_mem_nhdsWithin hr hf).continuousWithinAt rfl
  have hgs := mem g (mem_of_mem_nhdsWithin hr hg).continuousWithinAt he.symm
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp ((hf.and hg).and (hfs.and hgs))
  filter_upwards [inter_mem_nhdsWithin (Icc a b) (Metric.ball_mem_nhds r hε)] with t ht
  have sub := uIcc_subset_Icc hr ht.1
  have ok : uIcc r t ⊆ Metric.ball r ε ∩ Icc a b :=
    subset_inter ((convex_ball r ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) ht.2) sub
  have good := ok.trans hsub
  rcases le_total r t with h|h
  · rw [uIcc_of_le h] at good sub
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t x => v (t,x)) (s := W)
      (fun t _ => lip t)
      (fun _ hu => (good hu).1.1.continuousWithinAt.mono sub)
      (fun _ hu => (good (Ico_subset_Icc_self hu)).1.1.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE_of_mem hu) sub))
      (fun _ hu => (good (Ico_subset_Icc_self hu)).2.1)
      (fun _ hu => (good hu).1.2.continuousWithinAt.mono sub)
      (fun _ hu => (good (Ico_subset_Icc_self hu)).1.2.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE_of_mem hu) sub))
      (fun _ hu => (good (Ico_subset_Icc_self hu)).2.2) he (right_mem_Icc.mpr h)
  · rw [uIcc_of_ge h] at good sub
    exact ODE_solution_unique_of_mem_Icc_left (v := fun t x => v (t,x)) (s := W)
      (fun t _ => lip t)
      (fun _ hu => (good hu).1.1.continuousWithinAt.mono sub)
      (fun _ hu => (good (Ioc_subset_Icc_self hu)).1.1.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE_of_mem hu) sub))
      (fun _ hu => (good (Ioc_subset_Icc_self hu)).2.1)
      (fun _ hu => (good hu).1.2.continuousWithinAt.mono sub)
      (fun _ hu => (good (Ioc_subset_Icc_self hu)).1.2.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE_of_mem hu) sub))
      (fun _ hu => (good (Ioc_subset_Icc_self hu)).2.2) he (left_mem_Icc.mpr h)

theorem local_uniqueness (hM : M.model.boundary M = ∅) {a b : ℝ} (hab : a < b)
    (hX : SmoothField (Icc a b) X) : LocalUniqueness (Icc a b) X := by
  intro J K c d hc hd t ht he
  let p := c t
  let e := extChartAt M.model p
  have hi := hc.sub ht.1
  have : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hM
  have hz : e.target ∈ 𝓝 (e p) := mem_interior_iff_mem_nhds.mp
    (ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  have hv := rhs_regular hX p (z := (t,e p)) hi hz
  have hmem {L : Set ℝ} {f : ℝ → M} (h : Patch (Icc a b) X L f)
      (hl : t ∈ L) (hft : f t = p) :
      ∀ᶠ u in 𝓝[Icc a b] t, u ∈ L ∧ f u ∈ e.source := by
    have hs : e.source ∈ 𝓝 (f t) := hft.symm ▸ extChartAt_source_mem_nhds p
    exact (eventually_mem_set.mpr (h.around t hl)).and ((h.regular t hl).continuousWithinAt hs)
  have mc := hmem hc ht.1 rfl
  have md := hmem hd ht.2 he.symm
  have eq := euclidean_unique (f := e ∘ c) (g := e ∘ d) hi (congrArg e he)
    (hv.of_le (by simp)) (mc.mono fun _ hu => hc.chart_derivative (uniqueDiffOn_Icc hab) p hu.1 hu.2)
    (md.mono fun _ hu => hd.chart_derivative (uniqueDiffOn_Icc hab) p hu.1 hu.2)
  filter_upwards [mc,md,eq] with u hu hv heq
  exact e.injOn hu.2 hv.2 heq

lemma SmoothFieldOnStrip.within (h : SmoothFieldOnStrip I X) : SmoothField I X := by
  intro z hz
  obtain ⟨Y,hY,he⟩ := h z hz
  exact hY.self_of_nhds.contMDiffWithinAt.congr_of_eventuallyEq_of_mem
    (he.mono (fun _ h => h.symm)) hz

open D13Unified D13Unified.Ch06.C1Dependence
open Specs.D13Unified.Ch04.MaximalSolutionMap Specs.D13Unified.Ch01.AutonomousParameters
/-- A small Euclidean evolution box for an ODE defined on an open domain. -/
lemma euclidean_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set (ℝ × E)} (ho : IsOpen D)
    {v : ℝ × E → E} (hv : ContDiffOn ℝ (↑(⊤ : ℕ∞)) v D)
    {r : ℝ} {x : E} (hx : (r,x) ∈ D) :
    ∃ T : Set ℝ, IsOpen T ∧ OrdConnected T ∧ r ∈ T ∧
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ f : ℝ × (ℝ × E) → E,
      (∀ t ∈ T, ∀ s ∈ T, ∀ y ∈ U, (t,f (t,s,y)) ∈ D ∧
        ContDiffAt ℝ (↑(⊤ : ℕ∞)) f (t,s,y) ∧
        HasDerivAt (fun u => f (u,s,y)) (v (t,f (t,s,y))) t) ∧
      ∀ s ∈ T, ∀ y ∈ U, f (s,s,y) = y := by
  let F : ParameterODE E ℝ :=
    { domain := Prod.fst ⁻¹' D
      isOpen_domain := ho.preimage continuous_fst
      field := fun q => v q.1.1
      continuous_field := hv.continuousOn.comp_continuous
        (continuous_fst.comp continuous_subtype_val) (fun q => q.2) }
  have val (q : (ℝ × E) × ℝ) (hq : q ∈ F.domain) : field F q = v q.1 := by
    unfold field parameterEvalValue
    rw [dite_eq_left hq]
  have hF : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (field F) F.domain :=
    (hv.comp contDiffOn_fst (fun _ h => h)).congr val
  have lip := F.locallyLipschitzInState_of_contDiffOn (hF.of_le (by simp))
  obtain ⟨hop, hsm⟩ := D13Unified.Ch06.CkDependence.joint_smooth F hF
  let k := fun q : ℝ × (ℝ × E) => (q.1,(q.2,(0 : ℝ)))
  have hk : ContDiff ℝ (↑(⊤ : ℕ∞)) k :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hd : k (r,r,x) ∈ parameterSolutionDomainValue F :=
    ⟨hx, (ParameterODE.solutionValue_ivp F lip r x 0 hx).2.1⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    ((hop.preimage hk.continuous).mem_nhds (show (r,r,x) ∈ k ⁻¹' parameterSolutionDomainValue F from hd))
  let T := Metric.ball r δ
  let U := Metric.ball x δ
  have box {t s y} (ht : t ∈ T) (hs : s ∈ T) (hy : y ∈ U) :
      k (t,s,y) ∈ parameterSolutionDomainValue F := by
    apply hsub
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using
      (show dist t r < δ ∧ dist s r < δ ∧ dist y x < δ from ⟨ht,hs,hy⟩)
  refine ⟨T, Metric.isOpen_ball, (convex_ball _ _).ordConnected, Metric.mem_ball_self hδ,
    U, Metric.isOpen_ball, Metric.mem_ball_self hδ, solution F ∘ k, ?_, ?_⟩
  · intro t ht s hs y hy
    have hm := box ht hs hy
    have h := (ParameterODE.solutionValue_ivp F lip s y 0 hm.1).1
    have hmem := h.2.1 t hm.2
    refine ⟨hmem, (hsm.contDiffAt (hop.mem_nhds hm)).comp _ hk.contDiffAt, ?_⟩
    have H := h.2.2 t hm.2
    erw [← val _ hmem]
    exact H
  · intro s hs y hy
    exact (ParameterODE.solutionValue_ivp F lip s y 0 (box hs hs hy).1).2.2

lemma chart_extension (hM : M.model.boundary M = ∅) (hX : SmoothFieldOnStrip I X)
    (p : M) {r : ℝ} (hr : r ∈ I) :
    ∃ (D : Set (ℝ × Model M)) (v : ℝ × Model M → Model M), IsOpen D ∧
      (r,extChartAt M.model p p) ∈ D ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞)) v D ∧
      ∀ z ∈ D, (extChartAt M.model p).target ∈ 𝓝 z.2 ∧
        (z.1 ∈ I → v z = rhs X p z) := by
  let e := extChartAt M.model p
  let q := (r,e p)
  have : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hM
  have ht : e p ∈ interior e.target :=
    ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  let k := fun z : ℝ × Model M => (z.1,e.symm z.2)
  have hk {z} (hz : z ∈ (Prod.snd ⁻¹' interior e.target : Set (ℝ × Model M))) :
      ContMDiffAt 𝓘(ℝ, ℝ × Model M) (𝓘(ℝ, ℝ).prod M.model) (↑(⊤ : ℕ∞)) k z := by
    have h := (contMDiffWithinAt_extChartAt_symm_target (n := (↑(⊤ : ℕ∞))) p
      (show z.2 ∈ e.target from interior_subset hz)).contMDiffAt (mem_interior_iff_mem_nhds.mp hz)
    exact contDiffAt_fst.contMDiffAt.prodMk (h.comp z contDiffAt_snd.contMDiffAt)
  obtain ⟨Y,hY,he⟩ := hX (r,p) ⟨hr,mem_univ _⟩
  have ke : k q = (r,p) := Prod.ext rfl (e.left_inv (mem_extChartAt_source _))
  have hkq : Tendsto k (𝓝 q) (𝓝 (r,p)) := ke ▸ (hk (z := q) ht).continuousAt
  let v := fun z => (tangentMap M.model 𝓘(ℝ, Model M) e (Y (k z))).2
  have hp : (Y (r,p)).proj ∈ e.source := by
    rw [mem_of_mem_nhdsWithin (show (r,p) ∈ I ×ˢ (univ : Set M) from ⟨hr,mem_univ _⟩) he]
    exact mem_extChartAt_source _
  have hproj : ContinuousAt (fun u => (Y u).proj) (r,p) :=
    (FiberBundle.continuous_proj (Model M) (TangentSpace M.model : M → Type)).continuousAt.comp hY.self_of_nhds.continuousAt
  have all : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ (↑(⊤ : ℕ∞)) v z ∧
      e.target ∈ 𝓝 z.2 ∧ (z.1 ∈ I → v z = rhs X p z) := by
    filter_upwards [(isOpen_interior.preimage continuous_snd).mem_nhds
      (show q ∈ Prod.snd ⁻¹' interior e.target from ht),
      hkq.eventually hY, hkq.eventually (eventually_nhdsWithin_iff.mp he),
      hkq (hproj ((isOpen_extChartAt_source p).mem_nhds hp))] with z hz hy ha hb
    refine ⟨?_,mem_interior_iff_mem_nhds.mp hz,?_⟩
    · have hchart : ContMDiffAt M.model 𝓘(ℝ, Model M) (↑(⊤ : ℕ∞)) e (Y (k z)).proj :=
        contMDiffAt_extChartAt' (by simpa [e] using
          (show (Y (k z)).proj ∈ e.source from hb))
      have H := hchart.contMDiffAt_tangentMap (X := Y (k z)) (m := (↑(⊤ : ℕ∞))) (by simp)
      exact ((contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
        (n := (↑(⊤ : ℕ∞)))).contMDiffAt.comp z (H.comp z (hy.comp z (hk hz)))).contDiffAt
    · intro hi
      unfold v
      rw [ha ⟨hi,mem_univ _⟩]
      rfl
  obtain ⟨D,hD,ho,hq⟩ := mem_nhds_iff.mp all
  exact ⟨D,v,ho,hq,fun z hz => (hD hz).1.contDiffWithinAt,fun z hz => (hD hz).2⟩

lemma lift_velocity (hu : UniqueDiffOn ℝ I) (p : M) {t : ℝ} (ht : t ∈ I)
    {f : ℝ → Model M} (htg : (extChartAt M.model p).target ∈ 𝓝 (f t))
    (hf : HasDerivAt f (rhs X p (t,f t)) t) :
    velocity ((extChartAt M.model p).symm ∘ f) I t =
      X t ((extChartAt M.model p).symm (f t)) := by
  have he := (contMDiffWithinAt_extChartAt_symm_target (n := (↑(⊤ : ℕ∞))) p
    (mem_of_mem_nhds htg)).contMDiffAt htg
  have H := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (x := p)
    (I := M.model) (mem_of_mem_nhds htg)
  rw [mfderivWithin_of_mem_nhds (mem_of_superset htg (extChartAt_target_subset_range p))] at H
  have hD : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Model M) f I t (1 : ℝ) = rhs X p (t,f t) := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hf.hasDerivWithinAt.derivWithin (hu t ht)
  unfold velocity
  rw [mfderiv_comp_mfderivWithin t (he.mdifferentiableAt (by simp))
    (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hf.differentiableAt.differentiableWithinAt)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hu t ht))]
  erw [ContinuousLinearMap.comp_apply, hD]
  exact DFunLike.congr_fun H _

theorem local_ivp (hM : M.model.boundary M = ∅) (hX : SmoothFieldOnStrip I X)
    (hu : UniqueDiffOn ℝ I) (hi : OrdConnected I) : LocalIVP I X := by
  intro r hr p
  let e := extChartAt M.model p
  obtain ⟨D,v,ho,hq,hv,agree⟩ := chart_extension hM hX p hr
  obtain ⟨T,hT,hord,hrT,U,hU,hpU,f,hf,hinit⟩ := euclidean_box ho hv hq
  let J := I ∩ T
  let V := e.source ∩ e ⁻¹' U
  have hV : IsOpen V := by
    exact (continuousOn_extChartAt (I := M.model) p).isOpen_inter_preimage (isOpen_extChartAt_source p) hU
  let F := fun s t (x : M) => e.symm (f (t,s,e x))
  refine ⟨J, inter_mem_nhdsWithin I (hT.mem_nhds hrT), V,hV,
    ⟨mem_extChartAt_source _,hpU⟩, F, ?_, ?_, ?_⟩
  · intro s hs x hx
    let u := fun t => f (t,s,e x)
    have data (t : ℝ) (ht : t ∈ J) := hf t ht.2 s hs.2 (e x) hx.2
    refine ⟨⟨inter_subset_left,hi.inter hord,fun t ht =>
      inter_mem_nhdsWithin I (hT.mem_nhds ht.2), ?_, ?_⟩, ?_⟩
    · intro t ht
      have htg := (agree _ (data t ht).1).1
      have he := (contMDiffWithinAt_extChartAt_symm_target (n := (↑(⊤ : ℕ∞))) p
        (mem_of_mem_nhds htg)).contMDiffAt htg
      have hsm : ContDiffAt ℝ (↑(⊤ : ℕ∞)) u t :=
        (data t ht).2.1.comp t (f := fun t => (t,s,e x)) (contDiffAt_id.prodMk contDiffAt_const)
      exact (he.comp t (f := u) hsm.contMDiffAt).contMDiffWithinAt
    · intro t ht
      obtain ⟨hm,_,hd⟩ := data t ht
      rw [(agree _ hm).2 ht.1] at hd
      exact lift_velocity hu p ht.1 (f := u) (agree _ hm).1 hd
    · unfold F
      rw [hinit _ hs.2 _ hx.2]
      exact e.left_inv hx.1
  · rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain ⟨hm,hsm,_⟩ := hf t ht.2 r hrT (e x) hx.2
    have htg := (agree _ hm).1
    have he := (contMDiffWithinAt_extChartAt_symm_target (n := (↑(⊤ : ℕ∞))) p
      (mem_of_mem_nhds htg)).contMDiffAt htg
    have hc : ContMDiffAt M.model 𝓘(ℝ,Model M) (↑(⊤ : ℕ∞)) e x :=
      contMDiffAt_extChartAt' (by simpa [V,e] using hx.1)
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × (ℝ × Model M))
        (↑(⊤ : ℕ∞)) (fun z : ℝ × M => (z.1,r,e z.2)) (t,x) :=
      contMDiffAt_fst.prodMk_space
        (contMDiffAt_const.prodMk_space (hc.comp (t,x) contMDiffAt_snd))
    exact (he.comp (t,x) (hsm.contMDiffAt.comp (t,x) hcomp)).contMDiffWithinAt
  · rintro ⟨s,x⟩ ⟨hs,hx⟩
    obtain ⟨hm,hsm,_⟩ := hf r hrT s hs.2 (e x) hx.2
    have htg := (agree _ hm).1
    have he := (contMDiffWithinAt_extChartAt_symm_target (n := (↑(⊤ : ℕ∞))) p
      (mem_of_mem_nhds htg)).contMDiffAt htg
    have hc : ContMDiffAt M.model 𝓘(ℝ,Model M) (↑(⊤ : ℕ∞)) e x :=
      contMDiffAt_extChartAt' (by simpa [V,e] using hx.1)
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × (ℝ × Model M))
        (↑(⊤ : ℕ∞)) (fun z : ℝ × M => (r,z.1,e z.2)) (s,x) :=
      contMDiffAt_const.prodMk_space
        (contMDiffAt_fst.prodMk_space (hc.comp (s,x) contMDiffAt_snd))
    exact (he.comp (s,x) (hsm.contMDiffAt.comp (s,x) hcomp)).contMDiffWithinAt

theorem existence : Specs.IndexGeometry.GEO12.Pullback.existence := by
  intro M hM a b hab X hX hgeo s hs
  exact existence_of_local hX.within hgeo
    (local_ivp hM hX (uniqueDiffOn_Icc hab) ordConnected_Icc)
    (local_uniqueness hM hab hX.within) hs

/-- The relative motion used for the Lie derivative solves the original
nonautonomous equation with prescribed position at the reference time. -/
lemma Generates.relative {φ : ℝ → Auto M} (h : Generates I X φ) (r : ℝ) (y : M) :
    let c := fun u => ((φ r).symm.trans (φ u)) y
    Solves I X c ∧ c r = y := by
  refine ⟨⟨?_, fun t ht => h.2 t ht ((φ r).symm y)⟩, (φ r).apply_symm_apply y⟩
  have hf := h.1
  unfold Family at hf
  exact hf.comp (f := fun u => (u,(φ r).symm y))
    (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hu => ⟨hu,mem_univ _⟩)

/-- Changing the initial diffeomorphism of a motion does not change
the Lie derivative evaluated at a given point and list of arguments. -/
theorem lie_eq_of_generates {φ ψ : ℝ → Auto M} {a b : ℝ} (hab : a < b)
    (hM : M.model.boundary M = ∅) (hX : SmoothField (Icc a b) X)
    (h : Generates (Icc a b) X φ) (k : Generates (Icc a b) X ψ)
    {r : ℝ} (hr : r ∈ Icc a b) (S : Mixed M p q) (z : Tests M p q) :
    lie (Icc a b) φ r S z = lie (Icc a b) ψ r S z := by
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      (φ r).symm.trans (φ t) = (ψ r).symm.trans (ψ t) := by
    ext y
    obtain ⟨hc,ec⟩ := h.relative r y
    obtain ⟨hd,ed⟩ := k.relative r y
    exact (hc.patch ordConnected_Icc).agree (hd.patch ordConnected_Icc)
      (local_uniqueness hM hab hX) (s := r) ⟨hr,hr⟩ (ec.trans ed.symm) ⟨ht,ht⟩
  apply Filter.EventuallyEq.derivWithin_eq_of_mem _ hr
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [he t ht]

end Charts
end IndexGeometry.GEO12.Pullback
