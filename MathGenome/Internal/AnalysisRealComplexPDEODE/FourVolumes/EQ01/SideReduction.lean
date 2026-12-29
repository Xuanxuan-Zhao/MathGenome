import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SideReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SobolevPatch
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.PhaseChart
import Batteries.Tactic.OpenPrivate

noncomputable section
open P102.U4 Filter MeasureTheory Set
open scoped ContDiff Topology
namespace FourVolumes.EQ01.SideReduction
open Spatial.Spec hiding Space MultiIndex multiPartial
open Symbols.Spec Spec
set_option maxHeartbeats 1200000
variable {d m N : ℕ} {U : Domain d}
local notation "D" => distributionPartial
local notation "M" => distributionMultiplier
local notation "E" => coordinateVector _
variable {φ : Level U} {Y : Spec.Field U} {F G : Spec.Dist U}

private theorem commute (a b : Coef U) (F : Spec.Dist U) :
    M a (M b F) = M b (M a F) := by
  ext ψ
  simp only [distributionMultiplier_apply]
  congr 1
  ext x
  simp only [coefficientTestProduct_apply, mul_left_comm]

private def NullSeq (s : ℕ → Spec.Dist U) :=
  ∀ ψ : TestSpace ℂ U, Tendsto (fun k => s k ψ) atTop (𝓝 0)

private theorem NullSeq.mul {s : ℕ → Spec.Dist U} (h : NullSeq s) (a : Coef U) :
    NullSeq (fun k => M a (s k)) := fun ψ => h (coefficientTestProduct a ψ)

private theorem NullSeq.sub {s t : ℕ → Spec.Dist U} (h : NullSeq s) (g : NullSeq t) :
    NullSeq (fun k => s k - t k) := by
  intro ψ
  simpa using (h ψ).sub (g ψ)

private theorem NullSeq.sum {ι : Type} [Fintype ι] {s : ι → ℕ → Spec.Dist U}
    (h : ∀ i, NullSeq (s i)) : NullSeq (fun k => ∑ i, s i k) := by
  intro ψ
  simp only [sum_apply]
  simpa using tendsto_finsetSum Finset.univ (fun i _ => h i ψ)

private theorem NullSeq.diff {s : ℕ → Spec.Dist U} (h : NullSeq s) (i : Fin d) :
    NullSeq (fun k => D {i} (s k)) := by
  intro ψ
  simp only [distributionPartial_singleton_apply]
  simpa using (h (testPartialWord U [i] ψ)).neg

private def grad (φ : Level U) (i : Fin d) : Coef U :=
  ⟨fun x => Complex.ofReal ((coefficientPartial i φ).val x),
    Complex.ofRealCLM.contDiff.comp_contDiffOn (coefficientPartial i φ).property⟩

private def speed (φ : Level U) (Y : Spec.Field U) : Coef U :=
  ⟨fun x => ∑ i, (Y i).val x * (grad φ i).val x,
    ContDiffOn.sum (fun i _ => (Y i).property.mul (grad φ i).property)⟩

private theorem speed_apply (F : Spec.Dist U) :
    M (speed φ Y) F = ∑ i, M (Y i) (M (grad φ i) F) := by
  ext ψ
  simp only [sum_apply, distributionMultiplier_apply, ← map_sum]
  congr 1
  ext x
  simp [speed, Finset.sum_mul, mul_assoc, mul_left_comm]


private def compReal (φ : Level U) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Coef U :=
  ⟨fun x => Complex.ofReal (f (φ.val x)),
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hf.comp_contDiffOn φ.property)⟩

private theorem dcomp (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    M (coefficientPartial i (compReal φ f hf)) F =
      M (grad φ i) (M (compReal φ (deriv f) (contDiff_infty_iff_deriv.mp hf).2) F) := by
  ext ψ
  simp only [distributionMultiplier_apply]
  congr 1
  ext x
  simp only [coefficientTestProduct_apply]
  by_cases hx : x ∈ U
  · have h := ((hf.differentiable (by simp) (φ.val x)).hasDerivAt.comp_hasFDerivAt x
      ((φ.property.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
    have hc := Complex.ofRealCLM.hasFDerivAt.comp x h
    symm
    change Complex.ofReal (deriv f (φ.val x)) *
      (Complex.ofReal (fderiv ℝ φ.val x (E i)) * ψ x) =
      fderiv ℝ (Complex.ofRealCLM ∘ f ∘ φ.val) x (E i) * ψ x
    rw [hc.fderiv]
    simp [mul_comm, mul_left_comm]
  · simp [image_eq_zero_of_notMem_tsupport (f := ⇑ψ) (fun h => hx (ψ.tsupport_subset h))]

private theorem rampSmooth (k : ℕ) : ContDiff ℝ ∞ (ramp k) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem stepTrace (ht : transverse φ Y) (h : ZeroTrace φ F)
    (g : ZeroTrace φ (along Y F)) (i : Fin d) : ZeroTrace φ (D {i} F) := by
  let H k := compReal φ (deriv (deriv (ramp k)))
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (rampSmooth k)).2).2
  have rule (k : ℕ) (j : Fin d) :
      D {j} (M (layer φ k) F) = M (grad φ j) (M (H k) F) + M (layer φ k) (D {j} F) := by
    rw [distributionMultiplier_productRule]
    exact congrArg (· + _) (dcomp (deriv (ramp k))
      (contDiff_infty_iff_deriv.mp (rampSmooth k)).2 j)
  have hz : NullSeq (fun k => M (layer φ k) F) := h
  have hz' : NullSeq (fun k => M (layer φ k) (along Y F)) := g
  have hn : NullSeq (fun k => M (speed φ Y) (M (H k) F)) := by
    have ha := (NullSeq.sum fun j => (hz.diff j).mul (Y j)).sub hz'
    convert ha using 1
    funext k
    simp only [speed_apply, rule, map_add, Finset.sum_add_distrib, along, map_sum,
      commute (layer φ k), add_sub_cancel_right]
  let a : Coef U := ⟨fun x => ((speed φ Y).val x)⁻¹, (speed φ Y).property.inv ht⟩
  have inv (T : Spec.Dist U) : M a (M (speed φ Y) T) = T := by
    ext ψ
    rw [distributionMultiplier_apply, distributionMultiplier_apply]
    congr 1
    ext x
    simp only [coefficientTestProduct_apply]
    by_cases hx : x ∈ U
    · rw [← mul_assoc, show (speed φ Y).val x * a.val x = 1 from mul_inv_cancel₀ (ht x hx), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport (f := ⇑ψ) (fun h => hx (ψ.tsupport_subset h))]
  have he := (hz.diff i).sub ((hn.mul a).mul (grad φ i))
  simp only [rule, inv, add_sub_cancel_left] at he
  exact he

private def Good (φ : Level U) : ℕ → Spec.Dist U → Prop
  | 0, _ => True
  | k+1, T => ZeroTrace φ T ∧ ∀ i : Fin d, Good φ k (D {i} T)

private theorem dsub (i : Fin d) : D {i} (F-G) = D {i} F - D {i} G := by
  ext ψ
  simp [distributionPartial_singleton_apply]
  abel

private theorem dsum (i : Fin d) (s : Fin d → Spec.Dist U) :
    D {i} (∑ j, s j) = ∑ j, D {i} (s j) := by
  ext ψ
  simp [distributionPartial_singleton_apply, sum_apply]

private theorem Good.sub (h : Good φ m F) (g : Good φ m G) : Good φ m (F-G) := by
  induction m generalizing F G with
  | zero => trivial
  | succ m ih =>
    rw [Good] at *
    constructor
    · intro ψ
      simpa using (h.1 ψ).sub (g.1 ψ)
    · intro i
      rw [dsub]
      exact ih (h.2 i) (g.2 i)

private theorem Good.sum {s : Fin d → Spec.Dist U} (h : ∀ i, Good φ m (s i)) :
    Good φ m (∑ i, s i) := by
  induction m generalizing s with
  | zero => trivial
  | succ m ih =>
    simp only [Good] at h ⊢
    constructor
    · intro ψ
      simp only [map_sum, sum_apply]
      simpa using tendsto_finsetSum Finset.univ (fun i _ => (h i).1 ψ)
    · intro i
      rw [dsum]
      exact ih fun j => (h j).2 i

private theorem Good.down (h : Good φ (m+1) F) : Good φ m F := by
  induction m generalizing F with
  | zero => trivial
  | succ m ih =>
    rw [Good] at h ⊢
    exact ⟨h.1, fun i => ih (h.2 i)⟩

private theorem Good.mul (h : Good φ m F) (a : Coef U) : Good φ m (M a F) := by
  induction m generalizing F a with
  | zero => trivial
  | succ m ih =>
    have hd := h.down
    rw [Good] at h ⊢
    constructor
    · intro ψ
      simp only [commute (layer φ _) a]
      exact h.1 (coefficientTestProduct a ψ)
    · intro i
      rw [distributionMultiplier_productRule, ← sub_neg_eq_add]
      have neg (T : Spec.Dist U) (ht : Good φ m T) : Good φ m (-T) := by
        simpa using ((ht.sub ht).sub ht)
      exact (ih hd _).sub (neg _ (ih (h.2 i) _))

private theorem raise (ht : transverse φ Y) (h : Good φ m F) (z : ZeroTrace φ F)
    (g : Good φ m (along Y F)) : Good φ (m+1) F := by
  induction m generalizing F with
  | zero => exact ⟨z, fun _ => trivial⟩
  | succ m ih =>
    rw [Good] at h g ⊢
    refine ⟨z, fun i => ih (h.2 i) (stepTrace ht z g.1 i) ?_⟩
    have e : D {i} (along Y F) =
        (∑ j, M (coefficientPartial i (Y j)) (D {j} F)) + along Y (D {i} F) := by
      unfold along
      rw [dsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [distributionMultiplier_productRule, ← derivative_add, add_comm ({i} : MultiIndex d),
        derivative_add]
    have a := (g.2 i).sub (Good.sum (fun j => (h.2 j).mul (coefficientPartial i (Y j))))
    rwa [e, add_sub_cancel_left] at a

private theorem triangular (ht : transverse φ Y)
    (h : ∀ j < m, ZeroTrace φ ((along Y)^[j] F)) : Good φ m F := by
  induction m generalizing F with
  | zero => trivial
  | succ m ih =>
    apply raise ht (ih fun j hj => h j (by omega)) (h 0 (by omega))
    apply ih
    intro j hj
    exact h (j+1) (by omega)

private theorem Good.partial (h : Good φ m F) (α : MultiIndex d) (ha : α.card < m) :
    ZeroTrace φ (D α F) := by
  induction α using Multiset.induction_on generalizing m F with
  | empty =>
    cases m with
    | zero => omega
    | succ m =>
      rw [derivative_zero]
      exact h.1
  | @cons i α ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [← Multiset.singleton_add, add_comm, derivative_add]
      exact ih (h.2 i) (by simpa using ha)

private def side (φ : Level U) : Set (Space d) := {x | x ∈ U ∧ 0 < φ.val x}
private theorem sideMeas (φ : Level U) : MeasurableSet (side φ) :=
  (φ.property.continuousOn.isOpen_inter_preimage U.isOpen isOpen_Ioi).measurableSet

private def cut (φ : Level U) (u : DomainLp ℂ U 2) : DomainLp ℂ U 2 :=
  ((Lp.memLp u).indicator (sideMeas φ).nullMeasurableSet).toLp _

private theorem cutEq (φ : Level U) (u : DomainLp ℂ U 2) :
    cut φ u =ᵐ[domainMeasure U] {x | 0 < φ.val x}.indicator u := by
  filter_upwards [((Lp.memLp u).indicator (sideMeas φ).nullMeasurableSet).coeFn_toLp,
    ae_restrict_mem U.isOpen.measurableSet] with x hx hu
  rw [show cut φ u x = _ from hx]
  change x ∈ U at hu
  simp [indicator, side, hu]

private def stepFn (φ : Level U) (k : ℕ) := compReal φ (ramp k) (rampSmooth k)

private theorem cutLimit (φ : Level U) (u : DomainLp ℂ U 2) (ψ : TestSpace ℂ U) :
    Tendsto (fun k => M (stepFn φ k) (regularDistribution U u) ψ)
      atTop (𝓝 (regularDistribution U (cut φ u) ψ)) := by
  simp only [distributionMultiplier_apply, regular_pairing d ℂ U _ (domainLp_locallyIntegrable U 2 _),
    coefficientTestProduct_apply]
  have hi (t : TestSpace ℂ U) : Integrable (fun x => u x * t x) (domainMeasure U) := by
    simp_rw [mul_comm (u _)]
    exact (t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ)
      (domainLp_locallyIntegrable U 2 u)).restrict
  refine tendsto_integral_of_dominated_convergence (fun x => ‖u x * ψ x‖)
    (fun k => (hi (coefficientTestProduct (stepFn φ k) ψ)).aestronglyMeasurable)
    (hi ψ).norm (fun k => Eventually.of_forall fun x => ?_) ?_
  · have h : ‖(stepFn φ k).val x‖ ≤ 1 := by
      change ‖Complex.ofReal (Real.smoothTransition _)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    rw [← mul_assoc, mul_comm (u x), mul_assoc, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  · filter_upwards [cutEq φ u] with x hx
    apply tendsto_const_nhds.congr'
    by_cases h : 0 < φ.val x
    · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (1 / φ.val x))] with k hk
      simp [hx, indicator, h, stepFn, compReal, ramp,
        Real.smoothTransition.one_of_one_le ((div_le_iff₀ h).mp hk)]
    · filter_upwards with k
      simp [hx, indicator, h, stepFn, compReal, ramp, Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (le_of_not_gt h))]

private theorem cutDeriv (u v : DomainLp ℂ U 2) (i : Fin d)
    (he : D {i} (regularDistribution U u) = regularDistribution U v)
    (hz : ZeroTrace φ (regularDistribution U u)) :
    D {i} (regularDistribution U (cut φ u)) = regularDistribution U (cut φ v) := by
  ext ψ
  rw [distributionPartial_singleton_apply]
  have h := (hz (coefficientTestProduct (grad φ i) ψ)).add (cutLimit φ v ψ)
  rw [zero_add] at h
  apply tendsto_nhds_unique (cutLimit φ u (testPartialWord U [i] ψ)).neg
  apply h.congr'
  filter_upwards with k
  rw [← distributionPartial_singleton_apply, distributionMultiplier_productRule, he]
  unfold stepFn
  rw [dcomp]
  rfl

private theorem cutSobolev (u : W ℂ U m 2) (h : Good φ m (base u)) :
    ∃ v : W ℂ U m 2, ∀ α, sobolevDerivative v α =ᵐ[domainMeasure U]
      {x | 0 < φ.val x}.indicator (sobolevDerivative u α) := by
  let w := fun α : SobolevIndex d m => cut φ (sobolevDerivative u α)
  have eq (α : MultiIndex d) (ha : α.card ≤ m) :
      D α (regularDistribution U (w (zeroSobolevIndex d m))) =
        regularDistribution U (w ⟨α,ha⟩) := by
    induction α using Multiset.induction_on with
    | empty => exact derivative_zero _ _ _ _
    | @cons i β ih =>
      have hb : β.card < m := by simpa using ha
      conv_lhs => rw [← Multiset.singleton_add, derivative_add, ih hb.le]
      apply cutDeriv
      · erw [← sobolev_derivative_distribution U m 2 u ⟨β,hb.le⟩, ← derivative_add]
        exact sobolev_derivative_distribution U m 2 u ⟨i ::ₘ β,ha⟩
      · erw [← sobolev_derivative_distribution]
        exact h.partial β hb
  have hw : WithLp.toLp 1 w ∈ sobolevSubmodule ℂ U m 2 := by
    rw [mem_sobolevSubmodule_iff]
    intro α
    exact (distributionPartial_eq_regularLp_iff U 2 _ _ _).mp (eq α.val α.property)
  exact ⟨⟨_,hw⟩, fun α => cutEq φ _⟩

theorem extension : Spec.Extension := by
  intro d N m U φ Y ht A u hu h
  have good i := triangular ht (h i)
  choose v hv using fun i => cutSobolev (u i) (good i)
  refine ⟨fun i => (good i).partial, v, ?_, hv⟩
  filter_upwards [hu, ae_all_iff.mpr fun i => ae_all_iff.mpr fun α => hv i α] with x hx he
  by_cases hpos : 0 < φ.val x
  · simpa only [he, indicator_of_mem (show x ∈ {x | 0 < φ.val x} from hpos)] using
      (show (∑ a, (A x a).mulVec (fun i => sobolevDerivative (u i) (idx a) x)) = 0 from hx)
  · simp [he, indicator, hpos, show (fun _ : Fin N => (0 : ℂ)) = 0 from rfl]
open private wa wl productChain wd wc ws permW chartSymbol nice from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.PhaseChart
open private chartBound from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SobolevPatch


variable {κ g : Space d → Space d}
private theorem expandWord (hk : ∀ x, AnalyticAt ℝ κ x)
    (l r : List (Fin d)) (hl : l.length + r.length ≤ m)
    (a : Space d → ℂ) (ha : ∀ x, AnalyticAt ℝ a x) :
    ∃ b : Index d m → Space d → ℂ, (∀ q x, AnalyticAt ℝ (b q) x) ∧
      ∀ x (f : Space d → ℂ), ContDiffAt ℝ m f (κ x) →
        partialWord (fun z => a z * partialWord f r (κ z)) l x =
          ∑ q, b q x * multiPartial f q.2.val (κ x) := by
  classical
  induction l using List.reverseRec generalizing a r with
  | nil =>
    have hr : r.length ≤ m := by simpa using hl
    let p : Index d m := ⟨⟨r.length, Nat.lt_succ_of_le hr⟩, ⟨↑r,rfl⟩⟩
    refine ⟨fun q => if q = p then a else 0, fun q x => ?_, fun x f hf => ?_⟩
    · dsimp only; split
      · exact ha x
      · exact analyticAt_const
    · simp only [ite_apply, Pi.zero_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, partialWord]
      exact congrArg (a x * ·) (permW (l := r) (r := (↑r : Multiset (Fin d)).sort (· ≤ ·))
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _).symm) (hf.of_le (by exact_mod_cast hr)))
  | append_singleton l i ih =>
    simp only [List.length_append, List.length_singleton] at hl
    let b := fun x => fderiv ℝ a x (E i)
    let c := fun (j : Fin d) x => a x * Complex.ofReal (fderiv ℝ κ x (E i) j)
    have hb (x) : AnalyticAt ℝ b x :=
      ((ContinuousLinearMap.apply ℝ ℂ (E i)).analyticAt _).comp (ha x).fderiv
    have hc (j x) : AnalyticAt ℝ (c j) x := (ha x).fun_mul
      ((Complex.ofRealCLM.analyticAt _).comp
        (((EuclideanSpace.proj j : Space d →L[ℝ] ℝ).analyticAt _).comp
          (((ContinuousLinearMap.apply ℝ (Space d) (E i)).analyticAt _).comp (hk x).fderiv)))
    obtain ⟨B,hB,eB⟩ := ih r (by omega) b hb
    choose C hC eC using fun j => ih (j::r) (by simp; omega) (c j) (hc j)
    refine ⟨fun q x => B q x + ∑ j, C j q x, fun q x =>
      (hB q x).fun_add (Finset.analyticAt_fun_sum _ fun j _ => hC j q x), ?_⟩
    intro x f hf
    let u := partialWord f r
    have hu : ContDiffAt ℝ (↑(l.length+1)) u (κ x) :=
      wd r (hf.of_le (by exact_mod_cast hl))
    have hκ : ContDiffAt ℝ l.length κ x := (hk x).contDiffAt
    have hd (j) : ContDiffAt ℝ l.length
        (fun z => c j z * fderiv ℝ u (κ z) (E j)) x :=
      (hc j x).contDiffAt.mul (((hu.fderiv_right (m := l.length) (by simp)).clm_apply
        contDiffAt_const).comp x hκ)
    have e : (fun z => fderiv ℝ (fun y => a y * u (κ y)) z (E i)) =ᶠ[𝓝 x]
        fun z => b z * u (κ z) + ∑ j, c j z * fderiv ℝ u (κ z) (E j) := by
      filter_upwards [hκ.continuousAt.eventually (hu.eventually (by simp))] with z hz
      exact productChain a u i (ha z).differentiableAt (hz.differentiableAt (by simp))
        (hk z).differentiableAt
    rw [wa, wc l e]
    have h := wl l (fun z => b z * u (κ z)) (fun z => ∑ j, c j z * fderiv ℝ u (κ z) (E j))
      1 ((hb x).contDiffAt.mul ((hu.of_le (by simp)).comp x hκ))
      (ContDiffAt.sum (fun j _ => hd j))
    simp only [one_mul] at h
    rw [h, ws Finset.univ l _ hd]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact eB x f hf
    · rw [Finset.sum_comm (s := (Finset.univ : Finset (Index d m)))]
      exact Finset.sum_congr rfl fun j _ => eC j x f hf

private def Related (A B : System d N m) (κ : Space d → Space d) :=
  ∀ x, ∀ f : Space d → Fin N → ℂ, (∀ i, ContDiffAt ℝ m (fun y => f y i) (κ x)) →
    action B f (κ x) = action A (f ∘ κ) x

private theorem analyticChange (A : System d N m) (hA : analyticSystem A U)
    (hk : ∀ x, AnalyticAt ℝ κ x) (hg : ∀ y, AnalyticAt ℝ g y)
    (h : Function.LeftInverse g κ) {V : Domain d} (hv : MapsTo g V U) :
    ∃ B : System d N m, analyticSystem B V ∧ Related A B κ := by
  choose b hb eb using fun a : Index d m =>
    expandWord (m := m) hk (a.2.val.sort (· ≤ ·)) [] (by
      simpa [a.2.property] using Nat.le_of_lt_succ a.1.isLt) (fun _ => 1) (fun _ => analyticAt_const)
  let B : System d N m := fun y q => Matrix.of fun i j =>
    ∑ a, A (g y) a i j * b a q (g y)
  refine ⟨B, fun q i j y hy => ?_, fun x f hf => ?_⟩
  · exact Finset.analyticAt_fun_sum _ (fun a _ =>
      ((hA a i j _ (hv hy)).comp (hg y)).fun_mul ((hb a q _).comp (hg y)))
  · have chain (a : Index d m) (j : Fin N) :
        jet m (f ∘ κ) x a j = ∑ q, b a q x * jet m f (κ x) q j := by
      have t := eb a x (fun y => f y j) (hf j)
      simp only [partialWord, one_mul] at t
      exact t
    funext i
    simp only [action, Finset.sum_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
      h x, chain, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    calc
      _ = ∑ q, ∑ a, ∑ j, A x a i j * (b a q x * jet m f (κ x) q j) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem symbolChange {A B : System d N m} (h : Related A B κ)
    (x η : Space d) (hk : AnalyticAt ℝ κ x) :
    principalSymbol B (κ x) η = principalSymbol A x (PhaseChart.Spec.pull κ x η) := by
  have e := chartSymbol A B (fun _ => 1) 1 hk.contDiffAt
    (fun _ _ => contDiffAt_const) (fun f hf => by
      simp only [Matrix.one_mulVec]
      exact h x f hf) η
  simpa using e

private theorem simultaneous {α ι : Type} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] (f : ι → ℕ → MeasureTheory.Lp ℂ 2 μ) (u : ι → MeasureTheory.Lp ℂ 2 μ)
    (h : ∀ i, Tendsto (f i) atTop (𝓝 (u i))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, ∀ i, Tendsto (fun k => f i (σ k) x) atTop (𝓝 (u i x)) := by
  classical
  suffices ∀ s : Finset ι, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, ∀ i ∈ s, Tendsto (fun k => f i (σ k) x) atTop (𝓝 (u i x)) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨σ,hσ,e⟩ := ih
    obtain ⟨τ,hτ,g⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((h i).comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    filter_upwards [e,g] with x hx hg
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hg
    · exact (hx j hj).comp hτ.tendsto_atTop

private theorem jetLimit {v : ℕ → W ℂ U m 2} {u : W ℂ U m 2} (h : Tendsto v atTop (𝓝 u))
    (a : Index d m) : Tendsto (fun k => sobolevDerivative (v k) (idx a)) atTop
      (𝓝 (sobolevDerivative u (idx a))) :=
  ((PiLp.continuous_apply 1 (fun _ : SobolevIndex d m => DomainLp ℂ U 2) (idx a)).comp
    continuous_subtype_val).continuousAt.tendsto.comp h

private def weakValue (A : System d N m) (u : SectionW U N m) (x : Space d) :=
  ∑ a, (A x a).mulVec (fun i => sobolevDerivative (u i) (idx a) x)

private theorem valueLimit (A : System d N m) (u : SectionW U N m)
    (v : ℕ → SectionW U N m) (x : Space d)
    (h : ∀ i a, Tendsto (fun k => sobolevDerivative (v k i) (idx a) x) atTop
      (𝓝 (sobolevDerivative (u i) (idx a) x))) :
    Tendsto (fun k => weakValue A (v k) x) atTop (𝓝 (weakValue A u x)) := by
  apply tendsto_finsetSum
  intro a _
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_finsetSum Finset.univ fun i _ => (tendsto_const_nhds (x := A x a j i)).mul (h i a)

private theorem smoothValue (A : System d N m) (u : SectionW U N m)
    (f : Space d → Fin N → ℂ) (hf : ∀ i, RepresentsSobolevOn (fun x => f x i) (u i)) :
    weakValue A u =ᵐ[domainMeasure U] action A f := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => hf i (idx a)] with x hx
  exact Finset.sum_congr rfl fun a _ => congrArg (A x a).mulVec (funext fun i => hx i a)

variable {V : Domain d}

private theorem weakChange (hd : 0 < d) (hU : IsCompact (closure (U : Set (Space d))))
    (hV : IsCompact (closure (V : Set (Space d))))
    (hk : ∀ x, AnalyticAt ℝ κ x) (hg : ∀ y, AnalyticAt ℝ g y)
    (h : Function.LeftInverse g κ) (h' : Function.LeftInverse κ g)
    (hv : MapsTo g V U) (hu : MapsTo κ U V)
    {A B : System d N m} (hr : Related A B κ) (u : SectionW U N m) (hs : solves A u) :
    (∀ P : Space d → Prop, (∀ᵐ x ∂domainMeasure U, P x) →
      ∀ᵐ y ∂domainMeasure V, P (g y)) ∧
    ∃ w : SectionW V N m, solves B w ∧ ∀ i,
      sobolevUnderlying (w i) =ᵐ[domainMeasure V] (sobolevUnderlying (u i) ∘ g) := by
  obtain ⟨L,hL⟩ := chartBound hV (fun y _ => (hg y).contDiffAt)
  obtain ⟨K,hK⟩ := chartBound hU (fun x _ => (hk x).contDiffAt)
  let G : BiLipschitzChart U V L K := ⟨g,κ,hv,hu,fun y _ => h' y,fun x _ => h x,hL,hK⟩
  have transfer {P : Space d → Prop} (hp : ∀ᵐ x ∂domainMeasure U, P x) :
      ∀ᵐ y ∂domainMeasure V, P (g y) := G.ae_comp hp
  obtain ⟨T,hT,hf,_⟩ := SobolevPatch.chartRule (m := m) (𝕜 := ℂ) hd U V g κ hV hU
    (fun y _ => (hg y).contDiffAt) (fun x _ => (hk x).contDiffAt) hv hu
    (fun y _ => h' y) (fun x _ => h x)
  refine ⟨fun _ => transfer, fun i => T (u i), ?_, fun i => hT (u i)⟩
  choose f v hf' hv' _ using fun i => meyersSerrin_smoothDensity U m 2 (by simp) (u i)
  have approx (k : ℕ) :
      ∀ᵐ y ∂domainMeasure V, weakValue B (fun i => T (v i k)) y =
        weakValue A (fun i => v i k) (g y) := by
    let F := fun x i => f i k x
    have t := smoothValue A (fun i => v i k) F (fun i => (hf' i k).2)
    have s := smoothValue B (fun i => T (v i k)) (F ∘ g) (fun i =>
      hf _ _ (hf' i k).1 (by
        have e := (hf' i k).2 (zeroSobolevIndex d m)
        simpa [zeroSobolevIndex, multiPartial, partialWord, sobolevUnderlying] using e))
    filter_upwards [transfer t,s,ae_restrict_mem V.isOpen.measurableSet] with y hy he hyV
    rw [he,hy]
    have e := hr (g y) (F ∘ g) (fun i => by
      rw [h' y]
      exact (((hf' i k).1.contDiffAt (U.isOpen.mem_nhds (hv hyV))).of_le
        (by simp)).comp y (hg y).contDiffAt)
    rwa [h' y, Function.comp_assoc, h.comp_eq_id, Function.comp_id] at e
  obtain ⟨σ,hσ,e⟩ := simultaneous
    (fun z : Fin N × Index d m => fun k => sobolevDerivative (v z.1 k) (idx z.2))
    (fun z => sobolevDerivative (u z.1) (idx z.2)) (fun z => jetLimit (hv' z.1) z.2)
  obtain ⟨τ,hτ,e'⟩ := simultaneous
    (fun z : Fin N × Index d m => fun k => sobolevDerivative (T (v z.1 (σ k))) (idx z.2))
    (fun z => sobolevDerivative (T (u z.1)) (idx z.2))
    (fun z => jetLimit ((T.continuous.tendsto _).comp ((hv' z.1).comp hσ.tendsto_atTop)) z.2)
  filter_upwards [transfer e,e',ae_all_iff.mpr approx, transfer hs] with y hy hy' he hz
  have l := valueLimit B (fun i => T (u i)) (fun k i => T (v i (σ (τ k)))) y
    (fun i a => hy' (i,a))
  have r := valueLimit A u (fun k i => v i (σ (τ k))) (g y)
    (fun i a => (hy (i,a)).comp hτ.tendsto_atTop)
  exact (tendsto_nhds_unique_of_eventuallyEq l r (Eventually.of_forall fun k => he _)).trans hz


variable {n : ℕ}

private theorem shearAnalytic (b : ℝ) (x : Space (n+1)) : AnalyticAt ℝ (shear b) x := by
  have h : AnalyticAt ℝ radiusSq x :=
    Finset.analyticAt_fun_sum _ fun j _ =>
      ((EuclideanSpace.proj j.succ : Space (n+1) →L[ℝ] ℝ).analyticAt x).fun_pow 2
  exact analyticAt_id.fun_add ((analyticAt_const.fun_mul h).fun_smul analyticAt_const)

private theorem shearLeft (b : ℝ) (x : Space (n+1)) : shear (-b) (shear b x) = x := by
  have h : radiusSq (shear b x) = radiusSq x := by
    simp [radiusSq, shear, coordinateVector, EuclideanSpace.basisFun_apply]
  unfold shear at *
  rw [h, neg_mul, neg_smul, add_neg_cancel_right]

private theorem shearDeriv (b : ℝ) :
    HasFDerivAt (shear (n := n) b) (ContinuousLinearMap.id ℝ _) 0 := by
  have h : HasFDerivAt (radiusSq (n := n)) (0 : Space (n+1) →L[ℝ] ℝ) 0 := by
    simpa [radiusSq] using! (HasFDerivAt.fun_sum (u := Finset.univ) fun j : Fin n => fun _ =>
      ((EuclideanSpace.proj j.succ : Space (n+1) →L[ℝ] ℝ).hasFDerivAt
        (x := (0 : Space (n+1)))).pow 2)
  simpa [shear, id] using! (hasFDerivAt_id (𝕜 := ℝ) (0 : Space (n+1))).add
    ((h.const_mul b).smul_const (coordinateVector (n+1) 0))

private theorem shearZero (b : ℝ) : shear (n := n) b 0 = 0 := by
  simp [shear,radiusSq]

private theorem height (b : ℝ) (x : Space (n+1)) :
    shear b x 0 = x 0 + b * radiusSq x := by
  simp [shear, coordinateVector, EuclideanSpace.basisFun_apply]

theorem cap : Spec.Cap := by
  intro n N m U p hp R C A v hU hA hn hs hz
  let κ := fun x => shear (C+1) (R (x-p))
  let g := fun y => p + R.symm (shear (-(C+1)) y)
  have hk (x) : AnalyticAt ℝ κ x :=
    (shearAnalytic _ _).comp ((R.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_id.fun_sub analyticAt_const))
  have hg (y) : AnalyticAt ℝ g y :=
    analyticAt_const.fun_add ((R.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
      (shearAnalytic _ _))
  have h : Function.LeftInverse g κ := by
    intro x
    simp only [κ,g,shearLeft,R.symm_apply_apply,add_sub_cancel]
  have h' : Function.LeftInverse κ g := by
    intro y
    simpa [κ,g] using shearLeft (-(C+1)) y
  have kp : κ p = 0 := by simp [κ,shearZero]
  let V : Domain (n+1) := ⟨g ⁻¹' U, U.isOpen.preimage (continuous_iff_continuousAt.mpr
    fun y => (hg y).continuousAt)⟩
  have hv : MapsTo g V U := fun _ hy => hy
  have hu : MapsTo κ U V := fun x hx => show g (κ x) ∈ U from (h x).symm ▸ hx
  have hV : IsCompact (closure (V : Set (Space (n+1)))) := by
    apply (hU.image (continuous_iff_continuousAt.mpr fun x => (hk x).continuousAt)).closure_of_subset
    exact fun y hy => ⟨g y, subset_closure (hv hy), h' y⟩
  obtain ⟨B,hB,hr⟩ := analyticChange A hA hk hg h hv
  obtain ⟨transfer,w,hw,he⟩ := weakChange (by omega) hU hV hk hg h h' hv hu hr v hs
  refine ⟨V,B,w,kp ▸ hu hp,rfl,h,h',hB,?_,fun x _ => hr x,hw,fun i => ⟨he i,?_⟩⟩
  · have hd : fderiv ℝ κ p = fderiv ℝ R 0 := by
      have h₁ := R.hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const p)
      have h₂ := shearDeriv (n := n) (C+1)
      rw [← show (R ∘ fun x => id x - p) p = 0 by simp] at h₂
      exact (h₂.comp p h₁).fderiv.trans R.hasFDerivAt.fderiv.symm
    have e := symbolChange hr p (coordinateVector _ 0) (hk p)
    rw [kp] at e
    unfold PhaseChart.Spec.pull at e
    rw [hd] at e
    unfold Noncharacteristic
    rw [e]
    exact hn
  · filter_upwards [he i,transfer _ (hz i)] with y hy hy'
    intro hlt
    rw [hy]
    apply hy'
    have r : radiusSq (shear (-(C+1)) y) = radiusSq y := by
      simp [radiusSq,shear,coordinateVector,EuclideanSpace.basisFun_apply]
    simp only [g, add_sub_cancel_left, R.apply_symm_apply, height, r]
    linarith


/-- Quadratic separation on a small patch, directly for a defining
function. Rigid coordinates point toward the chosen side. This also
allows a non-unit defining differential. -/
theorem sideBound (p : Space (n+1)) (φ : Space (n+1) → ℝ)
    (R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1)) (c : ℝ) (hc : 0 < c)
    (hφ : ContDiffAt ℝ 2 φ p) (h0 : φ p = 0)
    (hd : ∀ v, fderiv ℝ φ p v = c * R v 0) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 p, (R (x-p)) 0 < -C * radiusSq (R (x-p)) → φ x < 0 := by
  obtain ⟨K,s,hs,hK⟩ := (hφ.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨δ,hδ,hs'⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (hφ.eventually (by simp)))
  have sm : ∀ᶠ x in 𝓝 p, -(K : ℝ) * R (x-p) 0 < c / 2 := by
    have ht : Continuous (fun x => -(K : ℝ) * R (x-p) 0) :=
      continuous_const.mul (((EuclideanSpace.proj 0 : Space (n+1) →L[ℝ] ℝ).continuous).comp
        (R.continuous.comp (continuous_id.sub continuous_const)))
    exact ht.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hc))
  refine ⟨2 * K / c, ?_⟩
  filter_upwards [sm, Metric.ball_mem_nhds p hδ] with x hx hδx
  intro hlt
  have sub := (Metric.closedBall_subset_ball (Metric.mem_ball.mp hδx)).trans hs'
  have hbd (y) (hy : y ∈ Metric.closedBall p (dist x p)) :
      ‖fderiv ℝ φ y - fderiv ℝ φ p‖ ≤ (K : ℝ) * ‖x-p‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hK.dist_le_mul y (sub hy).1 p (mem_of_mem_nhds hs)).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) K.coe_nonneg)
  have hest := (convex_closedBall p (dist x p)).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (show ContDiffAt ℝ 2 φ y from (sub hy).2).differentiableAt (by norm_num))
    hbd (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl)
  have hh : ‖x-p‖ ^ 2 = (R (x-p) 0)^2 + radiusSq (R (x-p)) := by
    rw [← R.norm_map (x-p), EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [Real.norm_eq_abs, radiusSq]
  rw [h0,sub_zero,hd,mul_assoc,← sq,hh,Real.norm_eq_abs] at hest
  have hn : 0 ≤ radiusSq (R (x-p)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : R (x-p) 0 < 0 := hlt.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hn)
  rw [neg_mul, div_mul_eq_mul_div, ← neg_div] at hlt
  nlinarith [(abs_le.mp hest).2, (lt_div_iff₀ hc).mp hlt, mul_lt_mul_of_neg_right hx hz]

/-- Feed the bound on the chosen patch into the cap construction. -/
theorem cutSupport {U : Domain (n+1)} (φ : Level U)
    (p : Space (n+1)) (R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1)) (C : ℝ)
    (h : ∀ x ∈ U, R (x-p) 0 < -C * radiusSq (R (x-p)) → φ.val x < 0)
    {u v : SectionW U N m} (he : ∀ i α, sobolevDerivative (v i) α =ᵐ[domainMeasure U]
        {x | 0 < φ.val x}.indicator (sobolevDerivative (u i) α)) :
    ∀ i, ∀ᵐ x ∂domainMeasure U, R (x-p) 0 < -C * radiusSq (R (x-p)) →
      sobolevUnderlying (v i) x = 0 := by
  intro i
  filter_upwards [he i (zeroSobolevIndex _ m), ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
  intro hlt
  exact hx.trans (indicator_of_notMem (show x ∉ {x | 0 < φ.val x} from not_lt_of_ge (h x hxU hlt).le) _)

open P102.Trace.Ordinary
open private firstCut cutLp cutLp_ae from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SobolevPatch

/-- Commutation of first derivatives with cutting recovers the layer
limit by contracting the product rule with the transverse field. -/
private theorem layer_of_cut (ht : transverse φ Y) (w z : W ℂ U 1 2)
    (he : ∀ α, sobolevDerivative z α = cut φ (sobolevDerivative w α)) :
    ZeroTrace φ (base w) := by
  have hz : sobolevUnderlying z = cut φ (sobolevUnderlying w) := he (zeroSobolevIndex d 1)
  have h (i : Fin d) : NullSeq (fun k => M (grad φ i) (M (layer φ k) (base w))) := by
    intro ψ
    have hd := sobolev_derivative_distribution U 1 2 z (firstSobolevIndex i)
    rw [hz, he] at hd
    have eq := congrArg (fun R : Spec.Dist U => R ψ) hd
    change D {i} _ ψ = _ at eq
    rw [distributionPartial_singleton_apply] at eq
    have a := (cutLimit φ (sobolevUnderlying w) (testPartialWord U [i] ψ)).neg.sub
      (cutLimit φ (sobolevDerivative w (firstSobolevIndex i)) ψ)
    rw [eq, sub_self] at a
    apply a.congr'
    filter_upwards with k
    have hw : D {i} (base w) = regularDistribution U
        (sobolevDerivative w (firstSobolevIndex i)) :=
      sobolev_derivative_distribution U 1 2 w (firstSobolevIndex i)
    change -(M (stepFn φ k) (base w) (testPartialWord U [i] ψ)) - _ = _
    rw [← distributionPartial_singleton_apply, distributionMultiplier_productRule, hw,
      add_apply, add_sub_cancel_right]
    unfold stepFn
    rw [dcomp]
    rfl
  have hn : NullSeq (fun k => M (speed φ Y) (M (layer φ k) (base w))) := by
    simp only [speed_apply]
    exact NullSeq.sum fun i => (h i).mul (Y i)
  let a : Coef U := ⟨fun x => ((speed φ Y).val x)⁻¹, (speed φ Y).property.inv ht⟩
  have inv (T : Spec.Dist U) : M a (M (speed φ Y) T) = T := by
    ext ψ
    rw [distributionMultiplier_apply, distributionMultiplier_apply]
    congr 1
    ext x
    simp only [coefficientTestProduct_apply]
    by_cases hx : x ∈ U
    · rw [← mul_assoc, show (speed φ Y).val x * a.val x = 1 from mul_inv_cancel₀ (ht x hx), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport (f := ⇑ψ) (fun h => hx (ψ.tsupport_subset h))]
  have hl := hn.mul a
  simp only [inv] at hl
  exact hl

section
variable {U L O B : Domain (n+1)} {φ : Level U} {Y : Spec.Field U}
  {T : W ℂ L 1 2 →L[ℂ] BoundaryLp ℂ L 2}

open P102.Sobolev.Extension in
private theorem matchJets (w : W ℂ U 1 2) (q : W ℂ L 1 2)
    (h : sobolevUnderlying q =ᵐ[domainMeasure (L ⊓ U)] sobolevUnderlying w)
    (α : SobolevIndex (n+1) 1) :
    sobolevDerivative q α =ᵐ[domainMeasure (L ⊓ U)] sobolevDerivative w α := by
  let i : L ⊓ U ≤ L := inf_le_left
  let j : L ⊓ U ≤ U := inf_le_right
  have hh : P102.Sobolev.Extension.sobolevRestrict i 1 2 q =
      P102.Sobolev.Extension.sobolevRestrict j 1 2 w := by
    apply sobolevUnderlying_injective _ 1 2
    exact Lp.ext ((sobolevRestrict_derivative_ae i 1 2 q (zeroSobolevIndex _ 1)).trans
      (h.trans (sobolevRestrict_derivative_ae j 1 2 w (zeroSobolevIndex _ 1)).symm))
  have a := sobolevRestrict_derivative_ae i 1 2 q α
  rw [hh] at a
  exact a.symm.trans (sobolevRestrict_derivative_ae j 1 2 w α)

private theorem traceLayer (ht : transverse φ Y) (hL : P201.IsBoundedLipschitzOpen L)
    (hU : CompactlyContained U O) (hs : ∀ x ∈ U, x ∈ L ↔ 0 < φ.val x)
    (hT : IsTrace T) {R : Spec.Dist U} (h : TraceOn L O T R) : ZeroTrace φ R := by
  obtain ⟨w,q,rfl,hw,hq⟩ := h
  obtain ⟨z,hz⟩ := firstCut hL hU T hT q hq
  apply layer_of_cut ht w z
  intro α
  rw [hz]
  apply Lp.ext
  refine (cutLp_ae _).trans (EventuallyEq.trans ?_ (cutEq φ _).symm)
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet,
    ae_restrict_of_ae ((ae_restrict_iff' (L ⊓ U).isOpen.measurableSet).mp
      (matchJets w q hw α))] with x hx he
  by_cases hl : x ∈ L
  · rw [indicator_of_mem hl, indicator_of_mem (show x ∈ {y | 0 < φ.val y} from
      (hs x hx).mp hl), he ⟨hl,hx⟩]
  · rw [indicator_of_notMem hl, indicator_of_notMem (show x ∉ {y | 0 < φ.val y} from
      mt (hs x hx).mpr hl)]

private theorem localTrace (hL : P201.IsBoundedLipschitzOpen L)
    (hU : IsCompact (closure (U : Set (Space (n+1)))))
    (hB : CompactlyContained B U) (hT : IsTrace T)
    (w : W ℂ U 1 2) (f : DomainLp ℂ U 2)
    (hw : sobolevUnderlying w =ᵐ[domainMeasure U] (L : Set (Space (n+1))).indicator f) :
    ∃ q : W ℂ L 1 2, sobolevUnderlying q =ᵐ[domainMeasure (L ⊓ B)] f ∧ T q = 0 := by
  obtain ⟨χ,_,G,hG,_,hχ⟩ := P102.U4.cutoff _ U ⟨_,hB.1⟩ hB.2
  obtain ⟨v,hv⟩ := SobolevPatch.smoothProduct hU (fun x => Complex.ofReal (χ x))
    (fun x _ => (Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt) w
  have hc : HasCompactSupportIn (sobolevUnderlying v) := by
    refine ⟨⟨tsupport (⇑χ),χ.hasCompactSupport⟩,χ.tsupport_subset,?_⟩
    filter_upwards [hv] with x hx
    intro hn
    rw [hx, image_eq_zero_of_notMem_tsupport (f := ⇑χ) hn, Complex.ofReal_zero, zero_mul]
  obtain ⟨z,hz,_,_⟩ := zeroExtension_compact U 1 2 (by simp) v hc
  have he : sobolevUnderlying z =ᵐ[volume] (U : Set (Space (n+1))).indicator
      (sobolevUnderlying v) := by
    rw [hz]
    exact lpZeroExtension_ae U 2 _
  let q := sobolevRestrict L z
  have hq : sobolevUnderlying q =ᵐ[domainMeasure L] sobolevUnderlying z :=
    domainLpRestrict_ae L _
  have hsub : L ⊓ B ≤ U := fun _ hx => hB.2 (subset_closure hx.2)
  refine ⟨q, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (L ⊓ B).isOpen.measurableSet,
      hq.filter_mono (ae_mono (Measure.restrict_mono
        (show L ⊓ B ≤ L from inf_le_left) le_rfl)),
      ae_restrict_of_ae he, hv.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      hw.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with x hx a b c e
    rw [a,b,indicator_of_mem (hsub hx),c,e,indicator_of_mem hx.1,
      hχ x (hG (subset_closure hx.2)), Complex.ofReal_one,one_mul]
  · apply (ordinary_trace.2.2.1 n (P201.graphFrame n) L hL ℂ 2 (by simp) T hT q).mpr
    refine ⟨z,Lp.ext ?_⟩
    change sobolevUnderlying z =ᵐ[volume.restrict (Set.univ : Set (Space (n+1)))] _
    rw [Measure.restrict_univ]
    refine EventuallyEq.trans ?_ (lpZeroExtension_ae L 2 _).symm
    filter_upwards [he, (ae_restrict_iff' L.isOpen.measurableSet).mp hq,
      (ae_restrict_iff' U.isOpen.measurableSet).mp hv,
      (ae_restrict_iff' U.isOpen.measurableSet).mp hw] with x a b c e
    by_cases hl : x ∈ L
    · rw [indicator_of_mem hl, b hl]
    rw [indicator_of_notMem hl,a]
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu,c hu,e hu,indicator_of_notMem hl,mul_zero]
    exact indicator_of_notMem hu _
end

theorem ordinaryExtension : Spec.OrdinaryExtension := by
  intro n N m U L O φ Y ht hL hU hs T hT A u hu h
  obtain ⟨_,v,hv,he⟩ := extension φ Y ht A u hu
    (fun i j hj => traceLayer ht hL hU hs hT (h i j hj))
  constructor
  · intro i α ha B hB
    let w := SobolevPatch.lowerJet (r := 1) (m := m) U α.val ha (v i)
    apply localTrace hL hU.1 hB hT w
    rw [show sobolevUnderlying w = sobolevDerivative (v i) α from
      SobolevPatch.lowerJet_zero α ha (v i)]
    filter_upwards [he i α,ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
    rw [hx]
    simp only [indicator, mem_ofPred_eq, SetLike.mem_coe, hs x hxU]
  · intro s hmem
    rcases hmem with rfl | hmem
    · exact ⟨v,hv,he⟩
    obtain rfl := Set.mem_singleton_iff.mp hmem
    have e (i : Fin N) (α : SobolevIndex (n+1) m) :
        sobolevDerivative (u i - v i) α =ᵐ[domainMeasure U]
          {x | φ.val x ≤ 0}.indicator (sobolevDerivative (u i) α) := by
      change (⇑(sobolevDerivative (u i) α - sobolevDerivative (v i) α)) =ᵐ[_] _
      filter_upwards [Lp.coeFn_sub (sobolevDerivative (u i) α) (sobolevDerivative (v i) α),
        he i α] with x hx hy
      rw [hx, Pi.sub_apply, hy]
      by_cases hpos : 0 < φ.val x
      · simp [indicator,hpos,not_le.mpr hpos]
      · simp [indicator,hpos,le_of_not_gt hpos]
    refine ⟨fun i => u i - v i, ?_, e⟩
    filter_upwards [hu, ae_all_iff.mpr fun i => ae_all_iff.mpr fun α => e i α] with x hx he'
    by_cases hneg : φ.val x ≤ 0
    · simpa only [he', indicator_of_mem (show x ∈ {x | φ.val x ≤ 0} from hneg)] using
        (show (∑ a, (A x a).mulVec (fun i => sobolevDerivative (u i) (idx a) x)) = 0 from hx)
    · simp [he', indicator, hneg, show (fun _ : Fin N => (0 : ℂ)) = 0 from rfl]

end FourVolumes.EQ01.SideReduction
