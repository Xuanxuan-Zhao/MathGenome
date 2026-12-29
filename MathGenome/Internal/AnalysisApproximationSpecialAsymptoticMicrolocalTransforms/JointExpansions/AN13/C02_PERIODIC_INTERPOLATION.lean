import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_PERIODIC_INTERPOLATION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.ProjectionBound
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.TrigDegree
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.DirichletLower
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.OddGridBound
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory
namespace JointExpansions.AN13.Periodic
open Specs.JointExpansions.AN13.Periodic.Odd
open private eval_injective from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.TrigDegree
open Real
local notation "T" => (2 * Real.pi)
local notation "J" n:max => Fin (2*n+1)

private lemma nodes (n : ℕ) : Function.Injective (node n) := by
  have h (i : J n) : T * i.val / ↑(2*n+1 : ℕ) ∈ Set.Ico 0 (0 + T) := by
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast i.isLt) (by positivity)
  intro i j e
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (h i) (h j)).mp e
  have hm : (↑(2*n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact Fin.ext (Nat.cast_injective (R := ℝ)
    (mul_left_cancel₀ (by positivity : T ≠ 0) ((div_left_inj' hm).mp he)))

private lemma cardinal (n : ℕ) (i j : J n) :
    dirichletKernel n (node n i - node n j) =
      if i = j then ↑(2*n+1 : ℕ) else (0 : ℂ) := by
  split
  · subst j
    rw [sub_self, dirichletKernel, P102.Periodic.dirichletKernel_zero]
    push_cast
    rfl
  next hij =>
    have ht (a : J n) : (2*n+1) • node n a = 0 := by
      unfold node
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨a.val, ?_⟩
      rw [zsmul_eq_mul, nsmul_eq_mul, Int.cast_natCast]
      field_simp
    obtain ⟨⟨v,hv⟩, e⟩ := (AddCircle.equivIco T (-π)).symm.surjective (node n i - node n j)
    change (v : Circle) = node n i - node n j at e
    have h0 : v ≠ 0 := by
      intro he
      apply hij
      apply nodes n
      rw [← sub_eq_zero, ← e, he]
      rfl
    have hz : (2*n+1) • (v : Circle) = 0 := by rw [e, smul_sub, ht, ht, sub_zero]
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨k,hk⟩ := hz
    rw [zsmul_eq_mul, nsmul_eq_mul] at hk
    push_cast at hk
    rw [← e, dirichletKernel, P102.Periodic.dirichletKernel_sine_quotient n v hv.1 (by linarith [hv.2]) h0,
      show ((n : ℝ) + 1/2)*v = k * π by linarith, Real.sin_int_mul_pi, zero_div,
      Complex.ofReal_zero]

private lemma dw (n : ℕ) (j : J n) (x : Circle) :
    (weight n j x : ℂ) = dirichletKernel n (x - node n j) / ↑(2*n+1 : ℕ) := by
  unfold weight
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  exact congrArg (· / (↑(2*n+1 : ℕ) : ℂ))
    (P102.Periodic.dirichletKernel_ofReal_re T n _)

private lemma delta (n : ℕ) (i j : J n) :
    weight n j (node n i) = if i = j then 1 else 0 := by
  apply Complex.ofReal_injective
  rw [dw, cardinal]
  split
  · rw [div_self (Nat.cast_ne_zero.mpr (by omega)), Complex.ofReal_one]
  · simp

private lemma leb (n : ℕ) (x : Circle) :
    lebesgue n x = ∑ j : J n, |weight n j x| := by
  unfold lebesgue
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, dw, norm_div, Complex.norm_natCast]
  rfl

private lemma cw (n : ℕ) (j : J n) : Continuous (weight n j) := by
  have hd : Continuous (Specs.JointExpansions.AN13.Periodic.dirichletKernel n) :=
    P102.Periodic.continuous_dirichletKernel T n
  unfold weight
  fun_prop

private def W (K : Type) [RCLike K] (n : ℕ) (j : J n) : C(Circle,K) :=
  ⟨fun x => ↑(weight n j x), RCLike.continuous_ofReal.comp (cw n j)⟩

private lemma wc (n : ℕ) (j : J n) : W ℂ n j ∈ complexTrigDegree n := by
  let a (k : ℤ) := mode k (-node n j) / ↑(2*n+1 : ℕ)
  have h : W ℂ n j = ∑ k ∈ frequencies n, a k • mode k := by
    apply ContinuousMap.ext
    intro x
    change (weight n j x : ℂ) = _
    rw [dw, ContinuousMap.sum_apply]
    unfold dirichletKernel P102.Periodic.dirichletKernel
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    change fourier k (x - node n j) / ↑(2*n+1 : ℕ) =
      fourier k (-node n j) / ↑(2*n+1 : ℕ) * fourier k x
    rw [sub_eq_add_neg, fourier_apply, zsmul_add, AddCircle.toCircle_add,
      Circle.coe_mul, ← fourier_apply, ← fourier_apply]
    ring
  rw [h]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨k, Finset.mem_Icc.mp hk, rfl⟩

private lemma wr (n : ℕ) (j : J n) : W ℝ n j ∈ realTrigDegree n := by
  obtain ⟨f,hf⟩ := realPart_trig n ⟨_, wc n j⟩
  have e : f.val = W ℝ n j := ContinuousMap.ext fun x => hf x
  rw [← e]
  exact f.property

private def gridMap (K : Type) [RCLike K] (n : ℕ) :
    C(Circle,K) →ₗ[K] C(Circle,K) where
  toFun f := ∑ j : J n, f (node n j) • W K n j
  map_add' f g := by simp only [ContinuousMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a f := by simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul,
    RingHom.id_apply, Finset.smul_sum]

variable {K : Type} [RCLike K]

private lemma formula (n : ℕ) (f : C(Circle,K)) (x : Circle) :
    gridMap K n f x = ∑ j : J n, (weight n j x : K) * f (node n j) := by
  change (∑ j : J n, f (node n j) • W K n j) x = _
  rw [ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma sample (n : ℕ) (f : C(Circle,K)) (i : J n) :
    gridMap K n f (node n i) = f (node n i) := by
  rw [formula]
  simp [delta, apply_ite]

private lemma bound (n : ℕ) (f : C(Circle,K)) (x : Circle) :
    ‖gridMap K n f x‖ ≤ lebesgue n x * ‖f‖ := by
  rw [formula, leb, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, RCLike.norm_ofReal]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)

private lemma peak (n : ℕ) (x : Circle) : ∃ f : C(Circle,K),
    ‖f‖ ≤ 1 ∧ gridMap K n f x = (lebesgue n x : K) := by
  let a (j : J n) : ℝ := if 0 ≤ weight n j x then 1 else -1
  let g (y : Circle) : ℝ := ∑ j : J n, weight n j y * a j
  have cg : Continuous g := continuous_finsetSum _ fun j _ => (cw n j).mul continuous_const
  let b (y : Circle) := max (-1 : ℝ) (min 1 (g y))
  have cb : Continuous b := continuous_const.max (continuous_const.min cg)
  let f : C(Circle,K) := ⟨fun y => ↑(b y), RCLike.continuous_ofReal.comp cb⟩
  refine ⟨f, (ContinuousMap.norm_le _ zero_le_one).mpr ?_, ?_⟩
  · intro y
    change ‖(b y : K)‖ ≤ 1
    rw [RCLike.norm_ofReal, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · rw [formula, leb, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hg : g (node n j) = a j := by simp [g, delta]
    change (weight n j x : K) * (b (node n j) : K) = _
    rw [← RCLike.ofReal_mul]
    congr 1
    unfold b
    rw [hg]
    unfold a
    split
    next h => rw [abs_of_nonneg h]; norm_num
    next h => rw [abs_of_neg (lt_of_not_ge h)]; norm_num

private lemma build (n : ℕ) (V : Submodule K C(Circle,K))
    (hz : ∀ v : V, v ≠ 0 → {y : Circle | v.val y = 0}.encard ≤ ↑(2 * n))
    (hw : ∀ j, W K n j ∈ V)
    (x : Circle) (hm : ∀ y, lebesgue n y ≤ lebesgue n x)
    (B : ℝ) (hB : 1 + lebesgue n x ≤ B) :
    interpolates K n V (lebesgue n x) B := by
  have hn : 0 ≤ lebesgue n x := by rw [leb]; positivity
  have hb (f : C(Circle,K)) : ‖gridMap K n f‖ ≤ lebesgue n x * ‖f‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hn (norm_nonneg f))).mpr
    intro y
    exact (bound n f y).trans (mul_le_mul_of_nonneg_right (hm y) (norm_nonneg f))
  let P := (gridMap K n).mkContinuous _ hb
  have hp : ‖P‖ = lebesgue n x := by
    refine le_antisymm (P.opNorm_le_bound hn hb) ?_
    obtain ⟨f,hf,he⟩ := peak (K := K) n x
    calc
      lebesgue n x = ‖gridMap K n f x‖ := by rw [he, RCLike.norm_ofReal, abs_of_nonneg hn]
      _ ≤ ‖P f‖ := (P f).norm_coe_le_norm x
      _ ≤ ‖P‖ * ‖f‖ := P.le_opNorm f
      _ ≤ ‖P‖ := mul_le_of_le_one_right (norm_nonneg P) hf
  have mem (f) : P f ∈ V := by
    change (∑ j : J n, f (node n j) • W K n j) ∈ V
    exact
      V.sum_mem fun j _ => V.smul_mem (f (node n j)) (hw j)
  let E : V →ₗ[K] (J n → K) :=
    { toFun := fun v i => v.val (node n i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi := eval_injective _ (nodes n) V hz E (fun _ _ => rfl)
  have uniq (f g : C(Circle,K)) (hg : g ∈ V)
      (e : ∀ j, g (node n j) = f (node n j)) : g = P f := by
    exact congrArg Subtype.val (hi (a₁ := ⟨g,hg⟩) (a₂ := ⟨P f,mem f⟩)
      (funext fun j => (e j).trans (sample n f j).symm))
  have proj : LinearMap.IsProj V P := ⟨mem, fun f hf => (uniq f f hf fun _ => rfl).symm⟩
  refine ⟨P,hp,proj,fun f => ⟨formula n f, sample n f, uniq f, ?_⟩⟩
  apply (projectionBound V P proj f).trans
  rw [hp]
  exact mul_le_mul_of_nonneg_right hB Metric.infDist_nonneg

private lemma continuousLeb (n : ℕ) : Continuous (lebesgue n) := by
  simp_rw [show lebesgue n = fun x => ∑ j : J n, |weight n j x| from funext (leb n)]
  exact continuous_finsetSum _ fun j _ => (cw n j).abs

private lemma mean (n : ℕ) :
    (∫ x, lebesgue n x ∂haar) = ∫ x, ‖dirichletKernel n x‖ ∂haar := by
  let d := fun x => ‖dirichletKernel n x‖
  have cd : Continuous d := (P102.Periodic.continuous_dirichletKernel T n).norm
  have hi (j : J n) (_ : j ∈ Finset.univ) :
      Integrable (fun x => d (x - node n j)) haar :=
    (cd.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ x, (∑ j : J n, d (x - node n j)) / ↑(2*n+1 : ℕ) ∂haar) = ∫ x, d x ∂haar
  rw [integral_div, integral_finsetSum _ hi]
  simp_rw [integral_sub_right_eq_self (μ := haar) d]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity)]

theorem periodicInterpolation :
    Specs.JointExpansions.AN13.Periodic.Odd.periodicInterpolation := by
  obtain ⟨c,hc,hd⟩ := DirichletLower.dirichletLower
  obtain ⟨C,hC,hu⟩ := oddGridBound
  refine ⟨min 1 c / 2,C,by positivity,hC,fun n => ?_⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuousLeb n).continuousOn
  have hm (y) : lebesgue n y ≤ lebesgue n x := hx (Set.mem_univ y)
  have hlog : 0 ≤ log (n+1) := Real.log_nonneg (by simp)
  have upper : lebesgue n x ≤ C * (1 + log (n+1)) := by
    have he := Fin.sum_univ_eq_sum_range
      (fun j : ℕ => ‖dirichletKernel n (x - ((T * j / ↑(2*n+1 : ℕ) : ℝ) : Circle))‖)
      (2*n+1)
    rw [show lebesgue n x = _ from congrArg (· / (↑(2*n+1 : ℕ) : ℝ)) he]
    exact hu n x
  have hB : 1 + lebesgue n x ≤ (1+C)*(1+log (n+1)) := by linarith
  refine ⟨nodes n, dw n, cardinal n, lebesgue n x,
    ⟨⟨x,rfl⟩, ?_⟩, ?_, upper,
    build n _ (realTrig_zeros n) (wr n) x hm _ hB,
    build n _ (complexTrig_zeros n) (wc n) x hm _ hB⟩
  · rintro _ ⟨y,rfl⟩
    exact hm y
  · have h1 : 1 ≤ lebesgue n x := by
      apply le_trans _ (hm (node n 0))
      rw [leb]
      simp [delta, apply_ite abs]
    obtain ⟨_,_,_,_,_,_,S,_,hs,hl⟩ := hd n
    have h2 : c * log (n+1) ≤ lebesgue n x := by
      apply hl.trans
      rw [hs]
      change (∫ y, ‖dirichletKernel n y‖ ∂haar) ≤ _
      rw [← mean]
      have hh := integral_mono (μ := haar)
        ((continuousLeb n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const (lebesgue n x)) (show lebesgue n ≤ fun _ => lebesgue n x from hm)
      simpa using hh
    linarith [min_le_left (1 : ℝ) c, mul_le_mul_of_nonneg_right (min_le_right 1 c) hlog]

end JointExpansions.AN13.Periodic
