import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SymbolStationary
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_QUADRATIC_STATIONARY
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Complex MeasureTheory Filter
open scoped Real ContDiff Topology
namespace JointExpansions.AN19.SymbolStationary
open JointExpansions.AN15
open private remExp remDeriv sharp phaseArg termEq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_QUADRATIC_STATIONARY
open private FourierMoments.decay from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.FourierMoments

variable {S D : Type} {d : ℕ} {c : Chart S D} {K : Set (E d)}
    {b : List D → S → E d → ℂ}

private lemma support (h : Amplitude c K b) (w s) : HasCompactSupport (b w s) :=
  h.compact.of_isClosed_subset isClosed_closure (h.supp w s)

theorem uniformMoments : Expected.uniformMoments := by
  intro S D d c K b h w k
  obtain ⟨m,A,_,ha⟩ := FourierMoments.momentBound K h.compact k
  obtain ⟨B,hB,hb⟩ := h.bounds w m
  exact ⟨A*B, fun s => ⟨FourierMoments.absoluteMoment _ (h.smooth w s) (support h w s) k,
    ha _ (h.smooth w s) (h.supp w s) B hB (hb s)⟩⟩

private def M (L : ℕ) : ℕ → ℕ → ℝ → ℂ
  | 0, k, v => (-I * v) ^ k * remExp (-I) (L-k) v
  | j+1, k, v => -(k : ℂ) * M L j k v - M L j (k+1) v

private lemma remD (n : ℕ) (v : ℝ) :
    HasDerivAt (remExp (-I) n) (remExp (-I) (n-1) v * -I) v := by
  cases n with
  | succ n => exact remDeriv _ _ _
  | zero =>
    unfold remExp
    simpa [remExp] using (((hasDerivAt_id' v).ofReal_comp.const_mul (-I)).cexp)

private lemma MD (L j k : ℕ) {g : ℝ → ℝ} {T : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g (-g t) T t) :
    HasDerivWithinAt (fun u => M L j k (g u)) (M L (j+1) k (g t)) T t := by
  induction j generalizing k with
  | zero =>
    have a := (hg.ofReal_comp.const_mul (-I)).pow k
    have e := (remD (L-k) (g t)).scomp_hasDerivWithinAt t hg
    simp only [M]
    convert a.mul e using 1 <;> try rfl
    simp only [Complex.real_smul, Pi.pow_apply, Function.comp_apply]
    rw [show L - (k+1) = L-k-1 by omega, ofReal_neg]
    cases k with
    | zero => simp; ring
    | succ k => rw [Nat.add_sub_cancel, pow_succ, pow_succ]; ring
  | succ j ih =>
    simpa only [M, Pi.sub_apply, Pi.sub_def] using ((ih k).const_mul (-(k : ℂ))).sub (ih (k+1))

private lemma MB (L j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, ‖M L j k v‖ ≤
      C * |v| ^ k * |v| ^ (L-k) * (1+|v|)^j := by
  induction j generalizing k with
  | zero =>
    refine ⟨((L-k).factorial : ℝ)⁻¹, by positivity, fun v => ?_⟩
    have a := sharp (-I * v) (by simp) (L-k) 1 zero_le_one
    simp only [remExp, ofReal_one, mul_one, one_pow, norm_mul, norm_neg, norm_I,
      one_mul, norm_real, Real.norm_eq_abs] at a
    simp only [M, norm_mul, norm_pow, norm_neg, norm_I, one_mul, norm_real,
      Real.norm_eq_abs, pow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ |v| ^ k)).trans_eq (by ring)
  | succ j ih =>
    obtain ⟨A,hA,ha⟩ := ih k
    obtain ⟨B,hB,hb⟩ := ih (k+1)
    refine ⟨k*A+B, by positivity, fun v => ?_⟩
    rw [M]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_natCast]
    have aux : |v| ^ (k+1) * |v| ^ (L-(k+1)) ≤ |v|^k * |v|^(L-k) * (1+|v|) := by
      rw [← pow_add, ← pow_add]
      by_cases h : k < L
      · rw [show k+1+(L-(k+1)) = k+(L-k) by omega]
        nlinarith [show 0 ≤ |v| ^ (k+(L-k)) * |v| by positivity]
      · rw [show k+1+(L-(k+1)) = k+(L-k)+1 by omega, pow_succ]
        gcongr
        linarith
    refine (add_le_add (mul_le_mul_of_nonneg_left (ha v) (by positivity : 0 ≤ (k : ℝ)))
      (hb v)).trans ?_
    rw [pow_succ (1+|v|)]
    linarith only [show 0 ≤ (k : ℝ)*A*|v|^k*|v|^(L-k)*(1+|v|)^j*|v| by positivity,
      mul_le_mul_of_nonneg_right aux (by positivity : 0 ≤ B*(1+|v|)^j)]

theorem multiplier : Expected.multiplier := by
  intro L
  refine ⟨fun j => M L j 0, fun v => by simp [M, remExp], ?_, ?_⟩
  · intro j v
    have a : HasDerivAt (fun t : ℝ => v * Real.exp (-t)) (-(v * Real.exp (-0))) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).neg.exp.const_mul v)
    simpa using hasDerivWithinAt_univ.mp (MD L j 0 a.hasDerivWithinAt)
  · intro j
    simpa using MB L j 0

private lemma integralD {T : Set ℝ} (hT : Convex ℝ T) {t : ℝ} (ht : t ∈ T)
    {F G : ℝ → E d → ℂ} (hi : ∀ u, Integrable (F u))
    {B : E d → ℝ} (hb : Integrable B) (bound : ∀ u x, ‖G u x‖ ≤ B x)
    (hd : ∀ x u, u ∈ T → HasDerivWithinAt (fun v => F v x) (G u x) T u) :
    HasDerivWithinAt (fun u => ∫ x, F u x) (∫ x, G t x) T t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let Q := fun u x => slope (fun v => F v x) t u
  have iq (u) : Integrable (Q u) := by
    simp only [Q, slope_def_module]
    exact ((hi u).sub (hi t)).smul _
  have h := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[T \ {t}] t) (F := Q) (f := G t) B
    (.of_forall fun u => (iq u).aestronglyMeasurable) (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      filter_upwards with x
      have a := hT.norm_image_sub_le_of_norm_hasDerivWithin_le (hd x)
        (fun v _ => bound v x) ht hu.1
      have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (show u ≠ t from hu.2))
      simp only [Q, slope_def_module, norm_smul, norm_inv]
      rw [inv_mul_le_iff₀ hn, mul_comm]
      exact a) hb (.of_forall fun x => hasDerivWithinAt_iff_tendsto_slope.mp (hd x t ht))
  convert h using 1
  funext u
  simp only [Q, slope_def_module, integral_smul, integral_sub (hi _) (hi _)]

private lemma fourierD (h : Amplitude c K b) (w : List D) (i : D) (s : S)
    (t : ℝ) (ht : t ∈ c.interval i s) (ξ : E d) :
    HasDerivWithinAt (fun u => fourier (b w (c.path i s u)) ξ)
      (fourier (b (i::w) (c.path i s t)) ξ) (c.interval i s) t := by
  let a := fun x => exp (-I * (dot x ξ : ℂ))
  have ha : Continuous a := by unfold a dot; fun_prop
  obtain ⟨B,hB,hb⟩ := h.bounds (i::w) 0
  have hi : Integrable (K.indicator (fun _ => B)) (volume : Measure (E d)) :=
    (integrableOn_const h.compact.measure_lt_top.ne).integrable_indicator h.compact.measurableSet
  refine integralD (c.convex i s) ht
    (F := fun u x => a x * b w (c.path i s u) x)
    (G := fun u x => a x * b (i::w) (c.path i s u) x)
    (fun u => (ha.mul (h.smooth w _).continuous).integrable_of_hasCompactSupport
      ((support h w _).mul_left (f := a))) hi ?_
    (fun x u hu => (h.jets x w i s u hu).const_mul _)
  intro u x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, norm_mul, show ‖a x‖ = 1 by simp [a, norm_exp], one_mul]
    simpa using hb (c.path i s u) 0 le_rfl x hx
  · have he : b (i::w) (c.path i s u) x = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun z => hx (h.supp _ _ z)) |>.eq_of_nhds
    simp [he,hx]

private lemma envelope (h : Amplitude c K b) (w : List D) (k : ℕ) :
    ∃ B : E d → ℝ, Integrable B ∧ ∀ s x, ‖x‖ ^ k * ‖fourier (b w s) x‖ ≤ B x := by
  have decay (n : ℕ) : ∃ C : ℝ, ∀ s x, ‖x‖ ^ n * ‖fourier (b w s) x‖ ≤ C := by
    obtain ⟨A,_,ha⟩ := FourierMoments.decay K h.compact n
    obtain ⟨B,hB,hb⟩ := h.bounds w n
    exact ⟨A*B, fun s => ha _ (h.smooth w s) (h.supp w s) B hB (hb s)⟩
  let μ : Measure (E d) := volume
  obtain ⟨A,ha⟩ := decay 0
  obtain ⟨B,hb⟩ := decay (k+μ.integrablePower)
  simp only [pow_zero, one_mul] at ha
  exact ⟨_, (Measure.integrable_pow_neg_integrablePower μ).const_mul
    (2 ^ μ.integrablePower * (A+B)), fun s x =>
    pow_mul_le_of_le_of_pow_mul_le (norm_nonneg _) (norm_nonneg _) (ha s x) (hb s x)⟩

private lemma polyEnv (h : Amplitude c K b) (w : List D) (A : ℝ) (hA : 0 ≤ A)
    (j k : ℕ) :
    ∃ B : E d → ℝ, Integrable B ∧ ∀ s x,
      (1+A*‖x‖^2)^j * ‖x‖ ^ k * ‖fourier (b w s) x‖ ≤ B x := by
  induction j generalizing k with
  | zero => simpa using envelope h w k
  | succ j ih =>
    obtain ⟨B,hi,hb⟩ := ih k
    obtain ⟨C,hc,he⟩ := ih (k+2)
    refine ⟨_, hi.add (hc.const_mul A), fun s x => ?_⟩
    refine le_trans (le_of_eq ?_) (add_le_add (hb s x) (mul_le_mul_of_nonneg_left (he s x) hA))
    rw [pow_succ, pow_add]
    ring

private lemma diffM (L j k : ℕ) : Differentiable ℝ (M L j k) := by
  induction j generalizing k with
  | zero =>
    change Differentiable ℝ (fun v => M L 0 k v)
    simp only [M, remExp]
    fun_prop
  | succ j ih =>
    change Differentiable ℝ (fun v => -(k : ℂ) * M L j k v - M L j (k+1) v)
    exact ((ih k).const_mul (-(k : ℂ))).sub (ih (k+1))

private lemma pos (c : Chart S D) (s : S) : 0 < c.R s := zero_lt_one.trans_le (c.lower s)

variable (H : Matrix (Fin d) (Fin d) ℝ)

private def v (c : Chart S D) (s : S) (x : E d) :=
  dot x ((H⁻¹).toEuclideanLin x) / 2 / c.R s

private lemma vB (c : Chart S D) (s : S) (x : E d) :
    |v H c s x| ≤ ‖(H⁻¹).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖^2 * (c.R s)⁻¹ := by
  let A := (H⁻¹).toEuclideanLin.toContinuousLinearMap
  rw [v, abs_div, abs_of_pos (pos c s), div_eq_mul_inv, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pos c s).le)
  have h := (abs_real_inner_le_norm x (A x)).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _))
  change |inner ℝ x (A x)| / 2 ≤ ‖A‖ * ‖x‖ ^ 2
  linarith [abs_nonneg (inner ℝ x (A x))]

private def atom (c : Chart S D) (b : List D → S → E d → ℂ) (L j : ℕ) (w : List D)
    (s : S) (x : E d) := M L j 0 (v H c s x) * fourier (b w s) x

private lemma atomBound (h : Amplitude c K b) (L j : ℕ) (w : List D) :
    ∃ B : E d → ℝ, Integrable B ∧ ∀ s x,
      ‖atom H c b L j w s x‖ ≤ B x * (c.R s ^ L)⁻¹ := by
  let A := ‖(H⁻¹).toEuclideanLin.toContinuousLinearMap‖
  have hA : 0 ≤ A := norm_nonneg _
  obtain ⟨C,hC,hc⟩ := MB L j 0
  simp only [pow_zero, mul_one, Nat.sub_zero] at hc
  obtain ⟨B,hi,hb⟩ := polyEnv h w A hA j (2*L)
  refine ⟨_, hi.const_mul (C*A^L), fun s x => ?_⟩
  have hr := pos c s
  have hv : |v H c s x| ≤ A*‖x‖^2 :=
    (vB H c s x).trans (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (c.lower s)))
  rw [atom, norm_mul]
  calc
    _ ≤ C * (A * ‖x‖^2 * (c.R s)⁻¹)^L * (1+A*‖x‖^2)^j * ‖fourier (b w s) x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (hc _).trans ?_
      have h' := vB H c s x
      gcongr
    _ = C*A^L * ((1+A*‖x‖^2)^j * ‖x‖^(2*L) * ‖fourier (b w s) x‖) * (c.R s ^ L)⁻¹ := by
      rw [pow_mul, mul_pow, mul_pow, inv_pow]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb s x) (by positivity)) (by positivity)

private inductive Term (c : Chart S D) (b : List D → S → E d → ℂ) (L : ℕ) :
    (S → E d → ℂ) → Prop
  | base (j w) : Term c b L (atom H c b L j w)
  | add {f g} : Term c b L f → Term c b L g → Term c b L (fun s x => f s x + g s x)

variable {H} {L : ℕ} {f : S → E d → ℂ}

private lemma Term.bound (hf : Term H c b L f) (h : Amplitude c K b) :
    ∃ B : E d → ℝ, Integrable B ∧ ∀ s x, ‖f s x‖ ≤ B x * (c.R s ^ L)⁻¹ := by
  induction hf with
  | base j w => exact atomBound H h L j w
  | add _ _ ih ik =>
    obtain ⟨A,ha,fa⟩ := ih
    obtain ⟨B,hb,fb⟩ := ik
    refine ⟨_,ha.add hb,fun s x => (norm_add_le _ _).trans ?_⟩
    simp only [Pi.add_apply, add_mul]
    exact add_le_add (fa s x) (fb s x)

private lemma Term.cont (hf : Term H c b L f) (h : Amplitude c K b) (s : S) :
    Continuous (f s) := by
  induction hf with
  | base j w =>
    have hc := (FourierScale.l1 _ ((h.smooth w s).continuous.integrable_of_hasCompactSupport
      (support h w s))).1
    exact ((diffM L j 0).continuous.comp (show Continuous (v H c s) by
      unfold v dot; fun_prop)).mul hc
  | add _ _ ih ik => exact ih.add ik

private lemma Term.step (hf : Term H c b L f) (h : Amplitude c K b) (i : D) :
    ∃ g, Term H c b L g ∧ ∀ s t, t ∈ c.interval i s → ∀ x,
      HasDerivWithinAt (fun u => f (c.path i s u) x) (g (c.path i s t) x)
        (c.interval i s) t := by
  induction hf with
  | add _ _ ih ik =>
    obtain ⟨_,ha,fa⟩ := ih
    obtain ⟨_,hb,fb⟩ := ik
    exact ⟨_,ha.add hb,fun s t ht x => (fa s t ht x).add (fb s t ht x)⟩
  | base j w =>
    have vd (s t) (ht : t ∈ c.interval i s) (x : E d) :
        HasDerivWithinAt (fun u => v H c (c.path i s u) x)
          (if c.radial i then -v H c (c.path i s t) x else 0) (c.interval i s) t := by
      have hp := (pos c (c.path i s t)).ne'
      unfold v
      convert (hasDerivWithinAt_const t (c.interval i s)
        (dot x ((H⁻¹).toEuclideanLin x) / 2)).fun_div (c.speed i s t ht) hp using 1
      split <;> field_simp <;> ring
    by_cases hr : c.radial i = true
    · refine ⟨_, .add (.base (j+1) w) (.base j (i::w)), ?_⟩
      intro s t ht x
      have a := vd s t ht x
      rw [ite_eq_left hr] at a
      exact (MD L j 0 a).mul (fourierD h w i s t ht x)
    · refine ⟨_, .base j (i::w), ?_⟩
      intro s t ht x
      have a := vd s t ht x
      rw [ite_eq_right hr] at a
      have q := ((diffM L j 0 _).hasDerivAt.scomp_hasDerivWithinAt t a).mul
        (fourierD h w i s t ht x)
      simp only [zero_smul, zero_mul, zero_add, Function.comp_apply] at q
      exact q

private lemma Term.integrable (hf : Term H c b L f) (h : Amplitude c K b) (s : S) :
    Integrable (f s) := by
  obtain ⟨B,hi,hb⟩ := hf.bound h
  exact (hi.mul_const _).mono' (hf.cont h s).aestronglyMeasurable (.of_forall (hb s))

private lemma Term.integralStep (hf : Term H c b L f) (h : Amplitude c K b) (i : D) :
    ∃ g : {g // Term H c b L g}, ∀ s t, t ∈ c.interval i s →
      HasDerivWithinAt (fun u => ∫ x, f (c.path i s u) x)
        (∫ x, g.val (c.path i s t) x) (c.interval i s) t := by
  obtain ⟨g,hg,hd⟩ := hf.step h i
  obtain ⟨B,hi,hb⟩ := hg.bound h
  refine ⟨⟨g,hg⟩, fun s t ht => integralD (c.convex i s) ht
    (F := fun u => f (c.path i s u)) (G := fun u => g (c.path i s u))
    (fun _ => hf.integrable h _) hi.norm ?_ (fun x u hu => hd s u hu x)⟩
  intro u x
  have hp := pos c (c.path i s u)
  refine (hb _ x).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀
      (one_le_pow₀ (c.lower _))))

private lemma family (h : Amplitude c K b) (L : ℕ) (H : Matrix (Fin d) (Fin d) ℝ)
    (a : ℂ) : ∃ r : List D → S → ℂ, Jets c r ∧
    (∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖r w s‖ ≤ C * (c.R s ^ L)⁻¹) ∧
    ∀ s, r [] s = a * ∫ x, atom H c b L 0 [] s x := by
  let T := {g // Term H c b L g}
  let step := fun (i : D) (g : T) => (g.property.integralStep h i).choose
  let A := fun w : List D => w.foldr step (⟨_, .base 0 []⟩ : T)
  refine ⟨fun w s => a * ∫ x, (A w).val s x, ?_, ?_, fun _ => rfl⟩
  · intro w i s t ht
    exact (((A w).property.integralStep h i).choose_spec s t ht).const_mul _
  · intro w
    obtain ⟨B,hi,hb⟩ := (A w).property.bound h
    refine ⟨‖a‖ * |∫ x, B x|, by positivity, fun s => ?_⟩
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_integral_le_of_norm_le (hi.mul_const _) (.of_forall (hb s))).trans ?_
    rw [integral_mul_const]
    have hp := pos c s
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

private lemma arg (c : Chart S D) (H : Matrix (Fin d) (Fin d) ℝ) (s : S) (x : E d) :
    -I * (v H c s x : ℂ) = phaseArg H (c.R s) x := by
  unfold phaseArg v
  push_cast
  ring

/-- Two successive remainders differ by exactly the next Fourier moment.
Both are integrable by the same bounds used for differentiation. -/
private lemma successive (h : Amplitude c K b) (hH : H.IsHermitian) (hd : H.det ≠ 0)
    (s : S) (j : ℕ) :
    ((2 * (π : ℂ)) ^ d)⁻¹ * (∫ x, atom H c b j 0 [] s x) =
    (I / 2) ^ j / (j.factorial * (c.R s : ℂ) ^ j) *
       quadraticOpIterate H j (b [] s) 0 +
    ((2 * (π : ℂ)) ^ d)⁻¹ * (∫ x, atom H c b (j+1) 0 [] s x) := by
  have hi (n : ℕ) : Integrable (atom H c b n 0 [] s) :=
    Term.integrable (.base 0 []) h s
  rw [← sub_eq_iff_eq_add, ← mul_sub, ← integral_sub (hi j) (hi (j+1)),
    FourierMoments.coefficient H (Matrix.isHermitian_iff_isSymm.mp hH)
      (isUnit_iff_ne_zero.mpr hd) _ (h.smooth [] s) (support h [] s) j,
    mul_left_comm ((I / 2) ^ j / _)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [atom, M, pow_zero, one_mul, Nat.sub_zero, remExp, Finset.sum_range_succ,
    arg, termEq]
  ring

theorem expansion : Expected.expansion := by
  intro S D d c K b h H hH hd L
  obtain ⟨r,hr,hb,he⟩ := family h L H (((2 * (π : ℂ)) ^ d)⁻¹)
  refine ⟨r,hr,hb,fun s => ?_⟩
  rw [fresnelMultiplier H hH hd _ (h.smooth [] s) (support h [] s) _ (pos c s), he]
  congr 1
  clear r hr hb he
  induction L with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [atom, M, pow_zero, one_mul, Nat.sub_zero, remExp, Finset.range_zero,
      Finset.sum_empty, sub_zero, arg, phaseArg]
    exact mul_comm _ _
  | succ j ih =>
    rw [ih, successive h hH hd s j, Finset.sum_range_succ, add_assoc]

end JointExpansions.AN19.SymbolStationary
