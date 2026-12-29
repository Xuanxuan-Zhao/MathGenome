import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BoundaryRemainder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BoundaryJets
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelLimit
import Batteries.Tactic.OpenPrivate

/- AN19 D01-01, the Taylor remainder in the base normal coordinate.

First integrate by parts in the normal frequency at a fixed base point. For
the Taylor difference this operation commutes with subtraction of the jets.
We estimate that difference directly, without introducing a quotient symbol
at the boundary. The factor from integration by parts is absorbed before
differentiating in the output variables. -/
noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.BoundaryRemainder
open Flat Transmission BoundaryJets
open private splitMeas split_volume split_symm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BoundaryJets
variable {n : ℕ} {m : ℤ} {u : E (n+1) → ℂ} {p : Sym (n+1)}

def ft (u : E (n+1) → ℂ) := fourier (ePlus (rPlus u))

lemma ft_smooth (hu : compactSmoothUpTo u) : ContDiff ℝ ∞ (ft u) := by
  have hf := Real.contDiff_fourier (N := ⊤) (f := ePlus (rPlus u))
    (fun j _ => weighted_integrable hu (fun x z => ‖x‖ ^ j * ‖z‖)
      (by unfold Function.uncurry; fun_prop) (by simp))
  have he : ft u = fun ξ => Specs.AN06.Fourier.integralFourier (ePlus (rPlus u))
      ((2 * Real.pi)⁻¹ • ξ) := funext fun ξ => (FourierScale.scaling _ _).1
  rw [he]
  apply hf.comp
  fun_prop

lemma normal_smooth {f : E (n+1) → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (normal^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact KernelLimit.smooth_dir ih _

lemma normal_line {f : E (n+1) → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (η : E n) :
    (fun t => normal^[k] f (point η t)) = iteratedDeriv k (fun t => f (point η t)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ← ih, Function.iterate_succ_apply']
    funext t
    have h := ((normal_smooth hf k).differentiable (by simp) (point η t)).hasFDerivAt.comp_hasDerivAt
      t (point_deriv η t)
    rw [point_normal] at h
    exact h.deriv.symm

lemma input_small (hu : compactSmoothUpTo u) (B k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η t, ‖iteratedDeriv k (input u η) t‖ * rho η ^ B ≤ C := by
  obtain ⟨hd,hb⟩ := slices u hu
  obtain ⟨R,hR,hz⟩ := jet_support hu
  obtain ⟨C,hC,hc⟩ := hb 0 B
  refine ⟨R ^ k * C * R, by positivity, fun η t => ?_⟩
  have hw : 0 < rho η ^ B := pow_pos (rho_pos _) _
  rw [← show tailIntegral u R 0 η = input u η from funext (tail_zero hu hR hz η),
    tail_deriv (hd η) hR, moment, ← intervalIntegral.integral_of_le hR.le]
  have hi : ‖∫ s in (0 : ℝ)..R, osc t s * (-Complex.I * s) ^ k * sliceJet u 0 η s‖ ≤
      R ^ k * (C / rho η ^ B) * |R - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le hR.le] at hs
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, norm_osc, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
    exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 k)
      ((le_div_iff₀ hw).mpr (hc η s hs.1.le)) (norm_nonneg _) (by positivity)
  rw [sub_zero, abs_of_pos hR, ← mul_div_assoc, div_mul_eq_mul_div] at hi
  exact (le_div_iff₀ hw).mp hi

lemma one_rho (η : E n) : 1 ≤ rho η := by
  unfold rho
  exact Real.one_le_sqrt.mpr (by simp)

/- Trade k powers of the tangential bracket for a uniform estimate with
the full bracket. This combines the bounded and large normal frequencies. -/
lemma input_weight (hu : compactSmoothUpTo u) (B k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η t,
      ‖normal^[k] (ft u) (point η t)‖ * rho η ^ B * rho (point η t) ^ k ≤ C := by
  obtain ⟨C,hC,hc⟩ := input_small hu (B+k) k
  obtain ⟨D,hD,hd⟩ := (inputExpansion u hu).2 0 k (B+k)
  refine ⟨(C+D)*2^k, by positivity, fun η t => ?_⟩
  rw [congrFun (normal_line (ft_smooth hu) k η) t]
  change ‖iteratedDeriv k (input u η) t‖ * _ * _ ≤ _
  have he := one_rho η
  have h : rho (point η t) ≤ 2 * rho η * max 1 |t| := by
    have h1 : rho (point η t) ≤ rho η + |t| := by
      nlinarith [rho_point_sq η t, abs_nonneg t, mul_nonneg (rho_pos η).le (abs_nonneg t)]
    rcases le_total 1 |t| with ht | ht
    · rw [max_eq_right ht]; nlinarith
    · rw [max_eq_left ht]; linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rho_pos _).le h k)
    (mul_nonneg (norm_nonneg _) (pow_nonneg (rho_pos _).le _))).trans ?_
  rw [mul_pow,mul_pow,show ∀ a b c d e : ℝ, a*b*(c*d*e) = a*(b*d)*e*c by intros; ring, ← pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_total 1 |t| with ht | ht
  · rw [max_eq_right ht]
    have hg := hd η t ht
    rw [show inputError u 0 η = input u η by ext; simp [inputError]] at hg
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega : k ≤ 0+1+k))
      (mul_nonneg (norm_nonneg _) (pow_nonneg (rho_pos _).le _))).trans (hg.trans (by linarith))
  · rw [max_eq_left ht,one_pow,mul_one]
    exact (hc η t).trans (by linarith)



lemma slice_smooth (hp : IsClosedSymbol m p) {x} (hx : x ∈ Xclosed n) :
    ContDiff ℝ ∞ (fun ξ => p (x,ξ)) :=
  hp.1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨hx,trivial⟩)

def np (p : Sym (n+1)) (j : ℕ) :=
  closedPartials (List.replicate j ((0 : E (n+1)), KernelLimit.axis (Fin.last n))) p

lemma np_eq (hp : IsClosedSymbol m p) {x} (hx : x ∈ Xclosed n) (j : ℕ) :
    normal^[j] (fun ξ => p (x,ξ)) = fun ξ => np p j (x,ξ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext ξ
    have h : ContDiffOn ℝ ∞ (np p j) (Xclosed n ×ˢ Set.univ) :=
      smooth_closedPartials isOpen_univ hp.1 _
    have d := (h.differentiableOn (by simp) (x,ξ) ⟨hx,trivial⟩).hasFDerivWithinAt
    have e := d.comp_hasFDerivAt ξ ((hasFDerivAt_const x ξ).prodMk
      (ContinuousLinearMap.id ℝ (E (n+1))).hasFDerivAt)
      (Filter.Eventually.of_forall (fun _ => ⟨hx,trivial⟩))
    unfold np
    rw [List.replicate_succ]
    exact congrArg (fun L : E (n+1) →L[ℝ] ℂ => L (KernelLimit.axis (Fin.last n))) e.fderiv

lemma np_bound (hp : IsClosedSymbol m p) {S} (hs : S ⊆ Xclosed n) (hc : IsCompact S)
    (j : ℕ) (α : MI (n+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ ξ,
      ‖closedMixed α 0 (np p j) (x,ξ)‖ ≤ C * rho ξ ^ ((m:ℝ) - j) := by
  obtain ⟨C,hC,h⟩ := hp.2 S hs hc α (Pi.single (Fin.last n) j)
  have hz : coords (0 : MI (n+1)) = [] := by simp [coords]
  have he : ∑ i, (Pi.single (Fin.last n) j : MI (n+1)) i = j := by
    simp [Pi.single_apply]
  refine ⟨C,hC,fun x hx ξ => ?_⟩
  simpa only [closedMixed, hz, List.map_nil, List.append_nil, KernelLimit.coords_single,
    List.map_replicate, he, np, closedPartials, List.foldr_append] using h x hx ξ

lemma product_smooth (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    {x} (hx : x ∈ Xclosed n) : ContDiff ℝ ∞ (product p u x) :=
  (slice_smooth hp hx).mul (ft_smooth hu)

lemma product_rule (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    {x} (hx : x ∈ Xclosed n) (r : ℕ) (η : E n) (t : ℝ) :
    normal^[r] (product p u x) (point η t) =
      ∑ i ∈ Finset.range (r+1), (r.choose i : ℂ) * np p i (x,point η t) *
        normal^[r-i] (ft u) (point η t) := by
  have hf := slice_smooth hp hx
  rw [congrFun (normal_line (product_smooth hp hu hx) r η) t]
  have h := iteratedDeriv_mul (n := r) (x := t)
    ((hf.comp (point_smooth η)).contDiffAt.of_le (by simp))
    (((ft_smooth hu).comp (point_smooth η)).contDiffAt.of_le (by simp))
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Function.comp_def, ← normal_line hf, ← normal_line (ft_smooth hu), np_eq hp hx]

lemma product_bound (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    {S} (hs : S ⊆ Xclosed n) (hc : IsCompact S) (r B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ η t,
      ‖normal^[r] (product p u x) (point η t)‖ * rho η ^ B ≤
        C * rho (point η t) ^ ((m:ℝ) - r) := by
  choose A hA ha using fun j => np_bound hp hs hc j 0
  choose D hD hd using input_weight hu B
  refine ⟨∑ i ∈ Finset.range (r+1), ‖(r.choose i : ℂ)‖ * A i * D (r-i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (norm_nonneg _) (hA _)) (hD _)),
    fun x hx η t => ?_⟩
  rw [product_rule hp hu (hs hx)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (rho_pos _).le _)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ r := by simp at hi; omega
  have he : ‖np p i (x,point η t)‖ ≤ A i * rho (point η t) ^ ((m:ℝ) - i) := by
    have hz : coords (0 : MI (n+1)) = [] := by simp [coords]
    simpa only [closedMixed,hz,List.map_nil,List.append_nil,closedPartials,List.foldr_nil]
      using ha i x hx (point η t)
  have hr := rho_pos (point η t)
  rw [norm_mul,norm_mul,mul_assoc _ ‖normal^[r-i] (ft u) (point η t)‖]
  have hd' := (le_div_iff₀ (pow_pos hr _)).mpr (hd (r-i) η t)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (norm_nonneg _)) hd'
    (mul_nonneg (norm_nonneg _) (pow_nonneg (rho_pos _).le _))
    (mul_nonneg (norm_nonneg _) (mul_nonneg (hA _) (Real.rpow_nonneg hr.le _)))).trans ?_
  rw [show (m:ℝ) - r = ((m:ℝ)-i) - ↑(r-i : ℕ) by rw [Nat.cast_sub hi']; ring,
    Real.rpow_sub hr ((m:ℝ)-i) (↑(r-i : ℕ)), Real.rpow_natCast]
  exact le_of_eq (by ring)



def B (n : ℕ) := Module.finrank ℝ (E n) + 1

/- Keeping the tangential factor separate makes the remaining integrability
condition one-dimensional, including when there are no tangential variables. -/
def major (z : E n × ℝ) : ℝ := (rho z.1 ^ B n)⁻¹ * (1 + |z.2| ^ 2)⁻¹

lemma major_int (n : ℕ) : Integrable (major (n := n)) := by
  have h1 : Integrable (fun η : E n => (rho η ^ B n)⁻¹) := by
    have h := KernelLimit.rho_int (n := n) (s := -(B n : ℝ)) (by unfold B; push_cast; linarith)
    simpa only [Real.rpow_neg (rho_pos _).le, Real.rpow_natCast] using h
  have h2 : Integrable (fun t : ℝ => (1 + |t| ^ 2)⁻¹) := by
    have h : Integrable (fun t : ℝ => (1 + ‖t‖ ^ 2) ^ (-(2:ℝ) / 2)) :=
      integrable_rpow_neg_one_add_norm_sq (by simp)
    simpa [show -(2:ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Real.norm_eq_abs] using h
  exact h1.mul_prod h2

lemma major_bound (η : E n) (t : ℝ) {C z : ℝ} (hc : 0 ≤ C)
    (h : z * rho η ^ B n ≤ C * rho (point η t) ^ ((-2):ℝ)) :
    z ≤ C * major (η,t) := by
  have hr := rho_pos (point η t)
  have he := one_rho η
  rw [Real.rpow_neg hr.le, Real.rpow_two] at h
  unfold major
  dsimp
  rw [← mul_assoc,mul_right_comm, ← div_eq_mul_inv,le_div_iff₀ (pow_pos (rho_pos η) _)]
  refine h.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hc)
  rw [rho_point_sq]; nlinarith

lemma weighted_int (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    {x} (hx : x ∈ Xclosed n) (r a k : ℕ) (hm : m + a + 2 ≤ (r:ℤ) + k) :
    Integrable (fun ξ => rho ξ ^ a * ‖normal^[r] (product p u x) ξ‖ / rho ξ ^ k) := by
  obtain ⟨C,hC,h⟩ := product_bound hp hu (Set.singleton_subset_iff.mpr hx)
    isCompact_singleton r (B n)
  apply ((MeasurePreserving.symm _ (split_volume n)).integrable_comp_emb
    (splitMeas n).symm.measurableEmbedding).mp
  have hf := (normal_smooth (product_smooth hp hu hx) r).continuous
  have hr : Continuous (rho (n := n+1)) := by unfold rho; fun_prop
  have ht := ((hr.pow a).mul hf.norm).div (hr.pow k) (fun ξ => (pow_pos (rho_pos ξ) _).ne')
  apply ((major_int n).const_mul C).mono'
    ((ht.measurable.comp (splitMeas n).symm.measurable).aestronglyMeasurable)
  filter_upwards with z
  obtain ⟨η,t⟩ := z
  simp only [Function.comp_apply,split_symm,Pi.div_apply,Pi.pow_apply,Pi.mul_apply]
  have hρ := rho_pos (point η t)
  rw [Real.norm_of_nonneg (by positivity)]
  apply major_bound η t hC
  rw [div_mul_eq_mul_div,mul_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h x rfl η t)
    (pow_nonneg hρ.le _)) (pow_nonneg hρ.le _)).trans ?_
  rw [mul_left_comm, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hρ, ← Real.rpow_sub hρ]
  apply Real.rpow_le_rpow_of_exponent_le (one_rho _)
  have he : (m:ℝ) + a + 2 ≤ (r:ℝ) + k := by exact_mod_cast hm
  linarith

def cut (f χ : E (n+1) → ℂ) (x : E (n+1)) (ε : ℝ) :=
  inverseFourier (fun ξ => f ξ * χ (ε • ξ)) x

lemma cut_step {f χ : E (n+1) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (x : E (n+1)) {ε : ℝ} (he : ε ≠ 0) :
    (-Complex.I * (x (Fin.last n) : ℂ)) * cut f χ x ε =
      cut (normal f) χ x ε + (ε:ℂ) * cut f (normal χ) x ε := by
  let a : E (n+1) × E (n+1) × E (n+1) → ℂ := fun z => f z.2.2
  have ha : KernelLimit.smoothAmp ⊤ a :=
    (hf.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hz : (x,0) ∈ kernelDomain (⊤ : Opens (E (n+1))) := ⟨trivial,trivial⟩
  have h := KernelLimit.cutoff_ibp ha hz hc hs he (Fin.last n)
  have hd (ξ) : KernelLimit.freqDer (Fin.last n) a (x,0,ξ) = normal f ξ :=
    (KernelLimit.slice_dir ha hz (Fin.last n) ξ).symm
  simpa only [KernelLimit.disp, sub_zero, cutoffKernel, hd, cut, a, KernelLimit.dir, normal, KernelLimit.axis] using h

lemma cut_base {f χ : E (n+1) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (x : E (n+1)) (k : ℕ) (hi : Integrable (fun ξ => ‖f ξ‖ / rho ξ ^ k)) :
    Tendsto (fun ε : ℝ => (ε:ℂ)^k * cut f χ x ε) (𝓝[>] 0)
      (𝓝 ((0:ℂ)^k * cut f χ x 0)) := by
  let g := fun ε : ℝ => fun ξ => KernelLimit.wave x ξ * f ξ * KernelLimit.scaled χ k ε ξ
  have he (ε : ℝ) : (ε:ℂ)^k * cut f χ x ε = KernelLimit.coeff (n+1) * ∫ ξ, g ε ξ := by
    unfold cut inverseFourier euclideanVolume KernelLimit.coeff
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    unfold g KernelLimit.wave KernelLimit.scaled
    ring
  rw [← Complex.ofReal_zero, he]
  simp_rw [he]
  apply Tendsto.const_mul
  obtain ⟨C,hC,h⟩ := KernelLimit.scaled_bound hc.continuous hs k
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (hi.mul_const C)
  · filter_upwards with ξ
    have hh : Continuous (fun ε => g ε ξ) := by unfold g KernelLimit.scaled; fun_prop
    exact hh.continuousWithinAt.tendsto
  · filter_upwards with ε
    have hh : Continuous (g ε) := by
      unfold g KernelLimit.scaled
      have hw := (KernelLimit.wave_freq x).continuous
      have hf' := hf.continuous
      have hc' := hc.continuous
      fun_prop
    exact hh.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (show (0:ℝ) < 1 by simp))] with ε hε hε'
    filter_upwards with ξ
    unfold g KernelLimit.wave KernelLimit.scaled
    rw [norm_mul,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul,
      div_mul_eq_mul_div,le_div_iff₀ (pow_pos (rho_pos _) _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (h ε (le_of_lt hε) hε' ξ) (norm_nonneg _)


/- After k derivatives have hit the cutoff, the scale supplies k inverse
powers of the bracket. Each subsequent integration branches according to
which factor is differentiated. Only the branch with k = 0 survives. -/
lemma cut_power {f χ : E (n+1) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (x : E (n+1)) (k r : ℕ)
    (hi : ∀ i j : ℕ, i+j = k+r → Integrable (fun ξ => ‖normal^[i] f ξ‖ / rho ξ ^ j)) :
    Tendsto (fun ε : ℝ => (-Complex.I * (x (Fin.last n) : ℂ))^r * (ε:ℂ)^k * cut f χ x ε)
      (𝓝[>] 0) (𝓝 ((0:ℂ)^k * cut (normal^[r] f) χ x 0)) := by
  induction r generalizing f χ k with
  | zero =>
    simpa using cut_base hf hc hs x k (hi 0 k (by omega))
  | succ r ih =>
    have h1 := ih (f := normal f) (KernelLimit.smooth_dir hf _) hc hs k
      (fun i j h => by simpa only [Function.iterate_succ_apply] using hi (i+1) j (by omega))
    have h2 := ih hf (χ := normal χ) (KernelLimit.smooth_dir hc _)
      (KernelLimit.compact_dir hs _) (k+1) (fun i j h => hi i j (by omega))
    have h := h1.add h2
    rw [zero_pow (Nat.succ_ne_zero k),zero_mul,add_zero,← Function.iterate_succ_apply] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [pow_succ, pow_succ, mul_right_comm _ (-Complex.I * _),
      mul_assoc _ (-Complex.I * _), cut_step hf hc hs x (ne_of_gt hε)]
    ring

theorem integrations : Expected.integrations := by
  intro n m q u hp hu a N hN x hx
  constructor
  · simpa only [pow_zero,div_one] using weighted_int hp hu hx N a 0 (by omega)
  intro χ hχ
  have h := cut_power (product_smooth hp hu hx) hχ.1 hχ.2.1 x 0 N (by
    intro i j hij
    simpa only [pow_zero,one_mul] using weighted_int hp hu hx i 0 j (by omega))
  have he : χ 0 = 1 := hχ.2.2.self_of_nhds
  simpa only [pow_zero,mul_one,one_mul,cut,zero_smul,he] using h


/- The base derivatives of the integrated-by-parts amplitude R are again
of the same form with the differentiated symbol. Use symmetry on the
closed side, since the values of p on the negative side are unrestricted. -/
abbrev dom (n : ℕ) := Xclosed n ×ˢ (Set.univ : Set (E (n+1)))
abbrev ax {d : ℕ} (i : Fin d) := KernelLimit.axis i
def dx (i : Fin (n+1)) (p : Sym (n+1)) := closedPartials [(ax i,0)] p

lemma perm_full (hp : IsClosedSymbol m p) {ds es : Word n} (h : ds.Perm es) :
    Set.EqOn (closedPartials ds p) (closedPartials es p) (dom n) := by
  have hu := (closed_unique n).prod (isOpen_univ (X := E (n+1))).uniqueDiffOn
  induction h with
  | nil => exact Set.eqOn_refl _ _
  | trans _ _ a b => exact a.trans b
  | cons v _ ih =>
    intro z hz
    exact congrArg (fun L : E (n+1) × E (n+1) →L[ℝ] ℂ => L v)
      (ih.eventuallyEq_nhdsWithin.fderivWithin_eq (ih hz))
  | swap v w ds =>
    intro z hz
    have hd := smooth_closedPartials isOpen_univ hp.1 ds
    have he (v w : E (n+1) × E (n+1)) :
        closedPartials (v :: w :: ds) p z =
        fderivWithin ℝ (fderivWithin ℝ (closedPartials ds p) (dom n)) (dom n) z v w := by
      have hg := (hd.fderivWithin hu (m := ∞) (by simp)).differentiableOn (by simp) z hz
      change fderivWithin ℝ (fun a => fderivWithin ℝ (closedPartials ds p) (dom n) a w)
        (dom n) z v = _
      rw [fderivWithin_clm_apply (hu z hz) hg (differentiableWithinAt_const _)]
      simp
    have hcl : z ∈ closure (interior (dom n)) := by
      have hc : Convex ℝ (Xclosed n) := fun x hx y hy a b ha hb _ =>
        add_nonneg (mul_nonneg ha (show 0 ≤ x (Fin.last n) from hx))
          (mul_nonneg hb (show 0 ≤ y (Fin.last n) from hy))
      have ho : IsOpen (X n) := isOpen_lt continuous_const (by fun_prop)
      have hs : X n ⊆ Xclosed n := fun x hx => (show 0 < x (Fin.last n) from hx).le
      have hn : (interior (Xclosed n)).Nonempty := ⟨point 0 1, interior_maximal hs ho
        (by simp [X, point_last])⟩
      rw [dom,interior_prod_eq,interior_univ,closure_prod_eq,
        hc.closure_interior_eq_closure_of_nonempty_interior hn]
      exact ⟨subset_closure hz.1,subset_closure hz.2⟩
    rw [he,he]
    exact (hd z hz).isSymmSndFDerivWithinAt (by simp) hu hcl hz w v

lemma dx_sym (hp : IsClosedSymbol m p) (i : Fin (n+1)) : IsClosedSymbol m (dx i p) := by
  refine ⟨smooth_closedPartials isOpen_univ hp.1 _, ?_⟩
  intro S hs hc α β
  obtain ⟨C,hC,h⟩ := hp.2 S hs hc (KernelLimit.inc α i) β
  refine ⟨C,hC,fun x hx ξ => ?_⟩
  have he : ∀ γ : MI (n+1), coords γ =
      (KernelLimit.blocks (List.finRange (n+1)) γ).map KernelLimit.axis :=
    fun γ => by simp [coords,KernelLimit.blocks,List.map_flatMap,KernelLimit.axis]
  have ht := (KernelLimit.blocks_insert _ (List.nodup_finRange (n+1)) α i (by simp)).map
    KernelLimit.axis
  rw [List.map_cons, ← he, ← he] at ht
  refine le_trans (le_of_eq (congrArg norm ?_)) (h x hx ξ)
  unfold closedMixed dx
  rw [← cp_append]
  apply perm_full hp _ (show (x,ξ) ∈ dom n from ⟨hs hx,trivial⟩)
  refine (List.perm_append_comm).trans ?_
  exact (ht.map (fun v => (v,(0:E (n+1))))).append_right _

def R (p : Sym (n+1)) (u : E (n+1) → ℂ) (N : ℕ) (ξ x : E (n+1)) :=
  normal^[N] (product p u x) ξ

lemma exists_pair (ξ : E (n+1)) : ∃ η t, point η t = ξ :=
  ⟨((splitMeas n) ξ).1, ((splitMeas n) ξ).2, by rw [← split_symm]; simp⟩

lemma R_diff (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u) (N : ℕ) (ξ : E (n+1))
    {x} (hx : x ∈ Xclosed n) :
    DifferentiableWithinAt ℝ (R p u N ξ) (Xclosed n) x ∧
    ∀ i, fderivWithin ℝ (R p u N ξ) (Xclosed n) x (ax i) = R (dx i p) u N ξ x := by
  obtain ⟨η,t,rfl⟩ := exists_pair ξ
  let ξ := point η t
  let L := ContinuousLinearMap.inl ℝ (E (n+1)) (E (n+1))
  let T := fun j => (fderivWithin ℝ (np p j) (dom n) (x,ξ)).comp L
  let A := fun j => (N.choose j : ℂ) * normal^[N-j] (ft u) ξ
  have d : HasFDerivWithinAt (R p u N ξ) (∑ j ∈ Finset.range (N+1), A j • T j)
      (Xclosed n) x := by
    have hd (j : ℕ) : HasFDerivWithinAt (fun y => A j * np p j (y,ξ)) (A j • T j)
        (Xclosed n) x := by
      have h : ContDiffOn ℝ ∞ (np p j) (dom n) := smooth_closedPartials isOpen_univ hp.1 _
      exact ((h.differentiableOn (by simp) (x,ξ) ⟨hx,trivial⟩).hasFDerivWithinAt.comp x
        (((ContinuousLinearMap.id ℝ (E (n+1))).hasFDerivAt.prodMk
          (hasFDerivAt_const ξ x)).hasFDerivWithinAt)
        (show Set.MapsTo (fun y => (y,ξ)) (Xclosed n) (dom n) from fun y hy => ⟨hy,trivial⟩)).const_mul (A j)
    have e (y) (hy : y ∈ Xclosed n) : R p u N ξ y =
        ∑ j ∈ Finset.range (N+1), A j * np p j (y,ξ) := by
      rw [R,product_rule hp hu hy]
      exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
    exact (HasFDerivWithinAt.sum (fun j _ => hd j)).congr (fun y hy => by simpa using e y hy) (by simpa using e x hx)
  refine ⟨d.differentiableWithinAt, fun i => ?_⟩
  rw [d.fderivWithin (closed_unique n x hx),R,product_rule (dx_sym hp i) hu hx,
    sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have e : T j (ax i) = np (dx i p) j (x,ξ) := by
    unfold np dx
    rw [← cp_append]
    exact perm_full (ds := [(ax i,0)] ++ List.replicate j (0,ax (Fin.last n))) hp List.perm_append_comm (show (x,ξ) ∈ dom n from ⟨hx,trivial⟩)
  rw [smul_apply,smul_eq_mul,e]
  exact mul_right_comm _ _ _


def dt (p : Sym (n+1)) := dx (Fin.last n) p

lemma dt_sym (hp : IsClosedSymbol m p) (j : ℕ) : IsClosedSymbol m (dt^[j] p) := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [Function.iterate_succ_apply']; exact dx_sym ih _

lemma dt_word (j : ℕ) (p : Sym (n+1)) :
    dt^[j] p = closedPartials (normalWord n j) p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    unfold normalWord
    rw [List.replicate_succ,point_normal]
    rfl

lemma R_comm (hp : IsClosedSymbol m p) (i : Fin (n+1)) (j N : ℕ) (ξ : E (n+1))
    {x} (hx : x ∈ Xclosed n) :
    R (dx i (dt^[j] p)) u N ξ x = R (dt^[j] (dx i p)) u N ξ x := by
  suffices product (dx i (dt^[j] p)) u x = product (dt^[j] (dx i p)) u x by rw [R,R,this]
  funext ζ
  unfold product dx
  rw [dt_word,dt_word,← cp_append,← cp_append]
  exact congrArg (· * _) (perm_full hp List.perm_append_comm
    (show (x,ζ) ∈ dom n from ⟨hx,trivial⟩))

def height (n : ℕ) : E (n+1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last n)
def zeta (n : ℕ) : E (n+1) →L[ℝ] ℂ := Complex.ofRealCLM.comp (height n)
def foot (n : ℕ) : E (n+1) →L[ℝ] E (n+1) :=
  ContinuousLinearMap.id ℝ _ - (height n).smulRight (ax (Fin.last n))

lemma foot_point (y : E n) (t : ℝ) : foot n (point y t) = point y 0 := by
  change point y t - (point y t (Fin.last n)) • ax (Fin.last n) = _
  rw [point_last, point_affine y t, point_normal, ax, KernelLimit.axis, add_sub_cancel_right]

lemma foot_mem (x : E (n+1)) : foot n x ∈ Xclosed n := by
  obtain ⟨y,t,rfl⟩ := exists_pair x
  simp [foot_point,Xclosed,point_last]

lemma za (i : Fin (n+1)) : zeta n (ax i) = if i = Fin.last n then 1 else 0 := by
  simp [zeta, height, ax, KernelLimit.axis, eq_comm, apply_ite]

lemma fa (i : Fin (n+1)) : foot n (ax i) = if i = Fin.last n then 0 else ax i := by
  by_cases h : i = Fin.last n
  · subst i; simp [foot,height,ax,KernelLimit.axis]
  · simp [foot,height,ax,KernelLimit.axis,h,Ne.symm h]

def face (p : Sym (n+1)) (u : E (n+1) → ℂ) (N : ℕ) (ξ x : E (n+1)) :=
  R p u N ξ (foot n x)

lemma face_diff (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u) (N : ℕ)
    (ξ x : E (n+1)) :
    DifferentiableAt ℝ (face p u N ξ) x ∧ ∀ i, fderiv ℝ (face p u N ξ) x (ax i) =
      if i = Fin.last n then 0 else face (dx i p) u N ξ x := by
  obtain ⟨hd,he⟩ := R_diff hp hu N ξ (foot_mem x)
  have h := hd.hasFDerivWithinAt.comp_hasFDerivAt x (foot n).hasFDerivAt
    (Eventually.of_forall foot_mem)
  refine ⟨h.differentiableAt, fun i => ?_⟩
  change fderiv ℝ (R p u N ξ ∘ foot n) x (ax i) = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply,fa]
  split
  · exact map_zero _
  · exact he i

def term (p : Sym (n+1)) (u : E (n+1) → ℂ) (N : ℕ) (ξ : E (n+1)) (j : ℕ)
    (x : E (n+1)) := (zeta n x)^j * ((j.factorial : ℂ)⁻¹ * face (dt^[j] p) u N ξ x)

/- Subtract the Taylor polynomial after taking the normal frequency
derivatives. A normal base derivative lowers K by one, while a tangential
derivative leaves K unchanged. -/
def remF (p : Sym (n+1)) (u : E (n+1) → ℂ) (N K : ℕ) (ξ x : E (n+1)) :=
  R p u N ξ x - ∑ j ∈ Finset.range K, term p u N ξ j x

lemma term_diff (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (N : ℕ) (ξ : E (n+1)) (j : ℕ) (x : E (n+1)) :
    DifferentiableAt ℝ (term p u N ξ j) x :=
  ((zeta n).differentiableAt.pow _).mul
    (((face_diff (dt_sym hp j) hu N ξ x).1).const_mul _)

lemma term_der (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (N : ℕ) (ξ : E (n+1)) (j : ℕ) (x : E (n+1)) (i : Fin (n+1)) :
    fderiv ℝ (term p u N ξ j) x (ax i) =
      if i = Fin.last n then (if j = 0 then 0 else term (dt p) u N ξ (j-1) x)
      else term (dx i p) u N ξ j x := by
  obtain ⟨hf,hd⟩ := face_diff (dt_sym hp j) hu N ξ x
  unfold term
  rw [fderiv_fun_mul (show DifferentiableAt ℝ (fun x => (zeta n x)^j) x from (zeta n).differentiableAt.pow j) (hf.const_mul _),
    fderiv_const_mul hf, fderiv_fun_pow _ (zeta n).differentiableAt, (zeta n).hasFDerivAt.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,hd,za]
  split
  · cases j with
    | zero => simp
    | succ j =>
      simp [Function.iterate_succ_apply, Nat.factorial_succ]
      field_simp
  · simp [face,R_comm hp i j N ξ (foot_mem x)]


def dropK (i : Fin (n+1)) (K : ℕ) := if i = Fin.last n then K-1 else K

lemma rem_diff (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u) (N K : ℕ)
    (ξ : E (n+1)) {x} (hx : x ∈ Xclosed n) :
    DifferentiableWithinAt ℝ (remF p u N K ξ) (Xclosed n) x ∧
    ∀ i, fderivWithin ℝ (remF p u N K ξ) (Xclosed n) x (ax i) =
      remF (dx i p) u N (dropK i K) ξ x := by
  obtain ⟨hd,he⟩ := R_diff hp hu N ξ hx
  have hf := HasFDerivAt.fun_sum (u := Finset.range K)
    (fun j _ => (term_diff hp hu N ξ j x).hasFDerivAt)
  have h := hd.hasFDerivWithinAt.fun_sub hf.hasFDerivWithinAt
  refine ⟨h.differentiableWithinAt, fun i => ?_⟩
  unfold remF
  rw [h.fderivWithin (closed_unique n _ hx),sub_apply,he, sum_apply]
  simp only [term_der hp hu, dropK]
  by_cases hi : i = Fin.last n
  · subst i
    cases K with
    | zero => simp
    | succ k => simp [Finset.sum_range_succ',dt]
  · simp [hi]

lemma rem_zero (N K : ℕ) (ξ : E (n+1)) (y : E n) :
    remF p u N (K+1) ξ (point y 0) = 0 := by
  simp [remF,Finset.sum_range_succ',term,zeta,height,point_last,face,foot_point]

def wt (ξ : E (n+1)) := major (splitMeas n ξ)

lemma wt_int (n : ℕ) : Integrable (wt (n := n)) :=
  ((split_volume n).integrable_comp_emb (splitMeas n).measurableEmbedding).mpr (major_int n)

lemma wt_pos (ξ : E (n+1)) : 0 < wt ξ := by
  unfold wt major
  have h := rho_pos ((splitMeas n ξ).1)
  positivity

lemma base_bound (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (a N : ℕ) (hm : m + a + 2 ≤ (N:ℤ)) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Xclosed n, ‖x‖ ≤ L → ∀ ξ,
      rho ξ ^ a * ‖R p u N ξ x‖ ≤ C * wt ξ := by
  have hi : IsClosed (Xclosed n) := isClosed_le continuous_const (by fun_prop)
  obtain ⟨C,hC,h⟩ := product_bound hp hu Set.inter_subset_right
    ((isCompact_closedBall (0 : E (n+1)) L).inter_right hi) N (B n)
  refine ⟨C,hC,fun x hx hl ξ => ?_⟩
  obtain ⟨η,t,rfl⟩ := exists_pair ξ
  rw [wt, ← split_symm η t, MeasurableEquiv.apply_symm_apply,split_symm]
  apply major_bound η t hC
  rw [mul_assoc]
  have hr := rho_pos (point η t)
  refine (mul_le_mul_of_nonneg_left (h x ⟨by simpa using hl,hx⟩ η t)
    (pow_nonneg hr.le _)).trans ?_
  rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hr]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_le (one_rho _)
  have he : (m:ℝ) + a + 2 ≤ (N:ℝ) := by exact_mod_cast hm
  linarith

lemma along_le (y : E n) {t s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    ‖point y s‖ ≤ ‖point y t‖ := by
  have h := rho_point_sq y s
  have h' := rho_point_sq y t
  simp only [rho,Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖point y s‖ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖point y t‖ ^ 2),sq_abs] at h h'
  nlinarith [hs.1,hs.2,norm_nonneg (point y t)]


lemma height_point (y : E n) (t : ℝ) : height n (point y t) = t := point_last y t

/- Iterate the mean value bound from zero along the inward segment.
All segments stay inside the ball used for the uniform symbol estimate. -/
lemma rem_bound (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (a N : ℕ) (hm : m + a + 2 ≤ (N:ℤ)) (L : ℝ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Xclosed n, ‖x‖ ≤ L → ∀ ξ,
      rho ξ ^ a * ‖remF p u N K ξ x‖ ≤ C * wt ξ * (height n x)^K := by
  induction K generalizing p with
  | zero => simpa [remF] using base_bound hp hu a N hm L
  | succ K ih =>
    obtain ⟨C,hC,h⟩ := ih (dx_sym hp (Fin.last n))
    refine ⟨C,hC,fun x hx hl ξ => ?_⟩
    obtain ⟨y,t,rfl⟩ := exists_pair x
    have ht : 0 ≤ t := by simpa [Xclosed,point_last] using hx
    let f := fun s => remF p u N (K+1) ξ (point y s)
    let g := fun s => remF (dx (Fin.last n) p) u N K ξ (point y s)
    have hm' : Set.MapsTo (point y) (Set.Icc 0 t) (Xclosed n) :=
      fun s hs => by simpa [Xclosed,point_last] using hs.1
    have hd (s) (hs : s ∈ Set.Icc 0 t) : HasDerivWithinAt f (g s) (Set.Icc 0 t) s := by
      obtain ⟨hd,he⟩ := rem_diff hp hu N (K+1) ξ (hm' hs)
      have h' := hd.hasFDerivWithinAt.comp_hasDerivWithinAt s
        (point_deriv y s).hasDerivWithinAt hm'
      rw [point_normal] at h'
      specialize he (Fin.last n)
      simp only [dropK, ite_true,Nat.add_sub_cancel] at he
      unfold g; rw [← he]; exact h'
    have hr := pow_pos (rho_pos ξ) a
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' (C := C * wt ξ * t^K / rho ξ ^ a)
      hd (by
        intro s hs
        have hst := Set.Ico_subset_Icc_self hs
        rw [le_div_iff₀ hr,mul_comm]
        refine (h _ (hm' hst) ((along_le y hst).trans hl) ξ).trans ?_
        simp only [height_point]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2.le K)
          (mul_nonneg hC (wt_pos ξ).le)) t ⟨ht,le_rfl⟩
    simp only [f,rem_zero,sub_zero,div_mul_eq_mul_div,le_div_iff₀ hr] at hh
    rw [mul_comm, height_point,pow_succ,← mul_assoc]
    exact hh


abbrev FieldFn (n : ℕ) := E (n+1) → E (n+1) → ℂ

/- A pointwise bound for the integrand extended by zero. The truncated
power in the estimate gives both local domination and vanishing at the
boundary. With exponent at least two it implies differentiability there. -/
structure Basic (b : ℕ) (F : FieldFn n) : Prop where
  freq : ∀ x, Continuous (F x)
  inside : ∀ x ∈ X n, ∀ ξ, ContinuousAt (fun y => F y ξ) x
  away : ∀ x ∉ X n, ∀ ξ, F x ξ = 0
  bound : ∀ L : ℝ, 1 ≤ L → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ L → ∀ ξ,
    ‖F x ξ‖ ≤ C * wt ξ * min 1 (max 0 (height n x)) ^ b

variable {F G : FieldFn n} {b : ℕ}

lemma Basic.add (hf : Basic b F) (hg : Basic b G) : Basic b (F + G) := by
  refine ⟨fun x => (hf.freq x).add (hg.freq x),
    fun x hx ξ => (hf.inside x hx ξ).add (hg.inside x hx ξ),
    fun x hx ξ => by simp [hf.away x hx,hg.away x hx],fun L hL => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bound L hL
  obtain ⟨D,hD,d⟩ := hg.bound L hL
  refine ⟨C+D,by positivity,fun x hx ξ => ?_⟩
  rw [add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h x hx ξ) (d x hx ξ))

lemma hle (x : E (n+1)) : height n x ≤ ‖x‖ :=
  (le_abs_self _).trans (PiLp.norm_apply_le x (Fin.last n))

lemma Basic.outside (hf : Basic b F) (hb : 2 ≤ b) {x} (hx : x ∉ X n) (ξ) :
    HasFDerivAt (fun y => F y ξ) (0 : E (n+1) →L[ℝ] ℂ) x := by
  obtain ⟨C,hC,h⟩ := hf.bound (‖x‖+1) (by simp)
  have hw := wt_pos ξ
  have hn : height n x ≤ 0 := le_of_not_gt hx
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ y : E (n+1) in 𝓝 0, C * wt ξ * ‖y‖ < ε :=
    (show Continuous (fun y : E (n+1) => C * wt ξ * ‖y‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [he, Metric.ball_mem_nhds (0 : E (n+1)) one_pos] with y hy hy'
  simp only [hf.away x hx,sub_zero,zero_apply]
  have h1 : ‖y‖ ≤ 1 := by simpa using (Metric.mem_ball.mp hy').le
  refine (h (x+y) ((norm_add_le _ _).trans (by gcongr)) ξ).trans ?_
  have hh : min 1 (max 0 (height n (x+y))) ≤ ‖y‖ := by
    rw [map_add]
    exact min_le_of_right_le (max_le (norm_nonneg _) (by linarith [hle y]))
  have hp : min 1 (max 0 (height n (x+y))) ^ b ≤ ‖y‖ ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hh b).trans
      (pow_le_pow_of_le_one (norm_nonneg _) h1 hb)
  rw [sq] at hp
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C * wt ξ)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))

lemma Basic.cont (hf : Basic b F) (hb : 2 ≤ b) (ξ) : Continuous (fun y => F y ξ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ X n
  · exact hf.inside x hx ξ
  · exact (hf.outside hb hx ξ).continuousAt

lemma Basic.domination (hf : Basic b F) (L : ℝ) (hL : 1 ≤ L) :
    ∃ g : E (n+1) → ℝ, Integrable g ∧ ∀ x, ‖x‖ ≤ L → ∀ ξ, ‖F x ξ‖ ≤ g ξ := by
  obtain ⟨C,hC,h⟩ := hf.bound L hL
  refine ⟨_,(wt_int n).const_mul C, fun x hx ξ => (h x hx ξ).trans ?_⟩
  exact mul_le_of_le_one_right (mul_nonneg hC (wt_pos _).le)
    (pow_le_one₀ (by positivity) (min_le_left _ _))

lemma Basic.int (hf : Basic b F) (x) : Integrable (F x) := by
  obtain ⟨g,hg,h⟩ := hf.domination (‖x‖ + 1) (by simp)
  exact hg.mono' (hf.freq x).aestronglyMeasurable (Eventually.of_forall (h x (by simp)))

def total (F : FieldFn n) (x : E (n+1)) := ∫ ξ, F x ξ

lemma Basic.total_cont (hf : Basic b F) (hb : 2 ≤ b) : Continuous (total F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨g,hg,h⟩ := hf.domination (‖x‖ + 1) (by simp)
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun y => (hf.freq y).aestronglyMeasurable) ?_ hg
    (Eventually.of_forall fun ξ => (hf.cont hb ξ).continuousAt.tendsto)
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖x‖ < ‖x‖ + 1 by linarith))] with y hy
  exact Eventually.of_forall (h y hy.le)



def coord (i : Fin (n+1)) (F : FieldFn n) : FieldFn n :=
  fun x ξ => fderiv ℝ (fun y => F y ξ) x (ax i)

/- Record one power of height for each remaining output derivative,
in addition to the b powers retained in the final estimate. -/
def Good (b : ℕ) (F : FieldFn n) : ℕ → Prop
  | 0 => Basic b F
  | a+1 => Basic (b+a+1) F ∧ (∀ ξ, Differentiable ℝ (fun y => F y ξ)) ∧
      ∀ i, Good b (coord i F) a

variable {a : ℕ}
lemma Good.basic (h : Good b F a) : Basic (b+a) F := by
  cases a <;> simp only [Good,Nat.add_zero,Nat.add_succ] at *
  · exact h
  · exact h.1

lemma Good.add (h : Good b F a) (g : Good b G a) : Good b (F+G) a := by
  induction a generalizing F G with
  | zero => exact Basic.add h g
  | succ a ih =>
    rw [Good] at *
    refine ⟨h.1.add g.1, fun ξ => (h.2.1 ξ).add (g.2.1 ξ), fun i => ?_⟩
    have he : coord i (F+G) = coord i F + coord i G := by
      funext x ξ
      simp only [coord,Pi.add_apply,fderiv_fun_add (h.2.1 ξ x) (g.2.1 ξ x),add_apply]
    rw [he]
    exact ih (h.2.2 i) (g.2.2 i)

def insert (i : Fin (n+1)) : ℂ →L[ℝ] E (n+1) →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ _ ℂ (EuclideanSpace.proj i)

lemma insert_sum (T : E (n+1) →L[ℝ] ℂ) :
    (∑ i, insert i (T (ax i))) = T := by
  ext x : 1
  have he : (∑ i, x i • ax i) = x := by
    simpa [ax,KernelLimit.axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]
      using (EuclideanSpace.basisFun (Fin (n+1)) ℝ).sum_repr x
  conv_rhs => rw [← he]
  rw [map_sum,sum_apply]
  exact Finset.sum_congr rfl fun i _ => (map_smul T (x i) (ax i)).symm

lemma Good.diff (hf : Good b F (a+1)) (x : E (n+1)) :
    HasFDerivAt (total F) (∑ i, insert i (total (coord i F) x)) x := by
  rw [Good] at hf
  let D := fun y ξ => ∑ i, insert i (coord i F y ξ)
  have hd (y ξ) : HasFDerivAt (fun z => F z ξ) (D y ξ) y := by
    unfold D coord
    rw [insert_sum]
    exact (hf.2.1 ξ y).hasFDerivAt
  have hc (y) : Continuous (D y) :=
    continuous_finsetSum _ fun i _ => (insert i).continuous.comp ((hf.2.2 i).basic.freq y)
  have hi (i : Fin (n+1)) : Integrable (fun ξ => insert i (coord i F x ξ)) :=
    (insert i).integrable_comp ((hf.2.2 i).basic.int x)
  have he : (∫ ξ, D x ξ) = ∑ i, insert i (total (coord i F) x) := by
    rw [show D x = fun ξ => ∑ i, insert i (coord i F x ξ) by rfl,
      integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_congr rfl fun i _ => ((insert i).integral_comp_comm
      ((hf.2.2 i).basic.int x))
  rw [← he]
  choose g hg h using fun i => ((hf.2.2 i).basic.domination (‖x‖+1) (by simp))
  have hs : {y : E (n+1) | ‖y‖ < ‖x‖ + 1} ∈ 𝓝 x :=
    continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simp))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
    (bound := fun ξ => ∑ i, ‖insert i‖ * g i ξ) hs
    (.of_forall fun y => (hf.1.freq y).aestronglyMeasurable)
    (hf.1.int x) (hc x).aestronglyMeasurable (.of_forall fun ξ y hy => ?_)
    (integrable_finsetSum _ fun i _ => (hg i).const_mul _)
    (.of_forall fun ξ y _ => hd y ξ)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    ((insert i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (h i y (le_of_lt hy) ξ) (norm_nonneg _)))

lemma Good.smooth (hf : Good b F a) (hb : 2 ≤ b) : ContDiff ℝ a (total F) := by
  induction a generalizing F with
  | zero => rw [Nat.cast_zero,contDiff_zero]; exact Basic.total_cont hf hb
  | succ a ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hf.diff x).differentiableAt,by simp,?_⟩
    have he : fderiv ℝ (total F) = fun x => ∑ i, insert i (total (coord i F) x) :=
      funext fun x => (hf.diff x).fderiv
    rw [he]
    rw [Good] at hf
    exact ContDiff.sum (fun i _ => (insert i).contDiff.comp (ih (hf.2.2 i)))



lemma Good.rate (hf : Good b F a) (hb : 2 ≤ b) (L : ℝ) (hL : 1 ≤ L)
    (j : ℕ) (hj : j ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E (n+1), ‖x‖ ≤ L → height n x ∈ Set.Icc (0:ℝ) 1 →
      ‖iteratedFDeriv ℝ j (total F) x‖ ≤ C * height n x ^ b := by
  induction j generalizing a F with
  | zero =>
    obtain ⟨C,hC,h⟩ := hf.basic.bound L hL
    have hw : 0 ≤ ∫ ξ : E (n+1), wt ξ :=
      integral_nonneg fun ξ => (wt_pos ξ).le
    refine ⟨C * ∫ ξ : E (n+1), wt ξ, by positivity, fun x hx ht => ?_⟩
    rw [norm_iteratedFDeriv_zero,total,← integral_const_mul,← integral_mul_const]
    apply norm_integral_le_of_norm_le (((wt_int n).const_mul C).mul_const _)
    filter_upwards with ξ
    have hh := h x hx ξ
    rw [max_eq_right ht.1,min_eq_right ht.2] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1 ht.2 (by omega))
      (mul_nonneg hC (wt_pos ξ).le))
  | succ j ih =>
    cases a with
    | zero => omega
    | succ a =>
      have he : fderiv ℝ (total F) = fun x => ∑ i, (insert i ∘ total (coord i F)) x :=
        funext fun x => (hf.diff x).fderiv
      rw [Good] at hf
      choose C hC h using fun i => ih (hf.2.2 i) (by omega)
      refine ⟨∑ i, ‖insert i‖ * C i, Finset.sum_nonneg fun i _ =>
        mul_nonneg (norm_nonneg (insert i)) (hC i),fun x hx ht => ?_⟩
      have hd (i) : ContDiffAt ℝ j (total (coord i F)) x :=
        ((hf.2.2 i).smooth hb).contDiffAt.of_le (by exact_mod_cast Nat.le_of_succ_le_succ hj)
      rw [← norm_iteratedFDeriv_fderiv,he,iteratedFDeriv_fun_sum_apply
        (f := fun i => insert i ∘ total (coord i F))
        (fun i _ => (insert i).contDiff.contDiffAt.comp x (hd i)),Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [(insert i).iteratedFDeriv_comp_left (hd i) le_rfl,mul_assoc]
      exact ((insert i).norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left (h i x hx ht) (norm_nonneg (insert i)))

/- A typical term after output differentiation. The multiplier c tracks
frequency factors from the phase and d counts inverse powers of height.
The three terms in packet_der differentiate the phase, power and remainder. -/
def packet (p : Sym (n+1)) (u : E (n+1) → ℂ) (N K d : ℕ) (c : E (n+1) → ℂ) :
    FieldFn n := fun x ξ => if 0 < height n x then
      c ξ * KernelLimit.wave ξ x * (zeta n x)^(-(d:ℤ)) * remF p u N K ξ x else 0

def Mult (r : ℕ) (c : E (n+1) → ℂ) :=
  Continuous c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖c ξ‖ ≤ C * rho ξ ^ r

variable {r N K d : ℕ} {c : E (n+1) → ℂ}

lemma rem_cont (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u) {x} (hx : x ∈ Xclosed n)
    (N K : ℕ) : Continuous (fun ξ => remF p u N K ξ x) := by
  apply Continuous.sub (normal_smooth (product_smooth hp hu hx) N).continuous
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (continuous_const.mul
    (normal_smooth (product_smooth (dt_sym hp j) hu (foot_mem x)) N).continuous)

lemma packet_local (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (N K d : ℕ) (c : E (n+1) → ℂ) (ξ : E (n+1)) {x} (hx : x ∈ X n) :
    (fun y => packet p u N K d c y ξ) =ᶠ[𝓝 x]
      fun y => c ξ * KernelLimit.wave ξ y * (zeta n y)^(-(d:ℤ)) * remF p u N K ξ y := by
  filter_upwards [(show IsOpen (X n) from isOpen_lt continuous_const
    (height n).continuous).mem_nhds hx] with y hy
  exact if_pos (show 0 < height n y from hy)

lemma rem_inside (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (N K : ℕ) (ξ : E (n+1)) {x} (hx : x ∈ X n) :
    DifferentiableAt ℝ (remF p u N K ξ) x ∧ ∀ i,
      fderiv ℝ (remF p u N K ξ) x (ax i) = remF (dx i p) u N (dropK i K) ξ x := by
  have hs : X n ⊆ Xclosed n := fun x h => (show 0 < height n x from h).le
  have ho : IsOpen (X n) := isOpen_lt continuous_const (height n).continuous
  have hh := mem_of_superset (ho.mem_nhds hx) hs
  obtain ⟨h,e⟩ := rem_diff hp hu N K ξ (hs hx)
  rw [fderivWithin_of_mem_nhds hh] at e
  exact ⟨h.differentiableAt hh,e⟩

lemma zne {x} (hx : x ∈ X n) : zeta n x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < height n x from hx))

set_option maxHeartbeats 600000 in
lemma packet_basic (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (hc : Mult r c) (hm : m + r + 2 ≤ (N:ℤ)) (hk : b+d ≤ K) :
    Basic b (packet p u N K d c) := by
  refine ⟨fun x => ?_,fun x hx ξ => ?_,fun x hx ξ => if_neg hx,fun L hL => ?_⟩
  · unfold packet
    by_cases hx : 0 < height n x
    · simp only [if_pos hx]
      exact ((hc.1.mul ((KernelLimit.wave_x x).continuous)).mul continuous_const).mul
        (rem_cont hp hu (show x ∈ Xclosed n from hx.le) N K)
    · simp [hx,continuous_const]
  · apply ContinuousAt.congr _ (packet_local hp hu N K d c ξ hx).symm
    exact ((continuousAt_const.mul (KernelLimit.wave_freq ξ).continuous.continuousAt).mul
      (((hasDerivAt_zpow (-(d:ℤ)) _ (Or.inl (zne hx))).comp_hasFDerivAt x (zeta n).hasFDerivAt).continuousAt)).mul
      (rem_inside hp hu N K ξ hx).1.continuousAt
  obtain ⟨D,hD,g⟩ := hc.2
  obtain ⟨C,hC,h⟩ := rem_bound hp hu r N hm L K
  have hL' : 0 < L := by linarith
  refine ⟨D*C*L^K,by positivity, fun x hx ξ => ?_⟩
  have hw := wt_pos ξ
  unfold packet
  split
  next ht =>
    have hz : ‖zeta n x‖ = height n x := by
      change ‖((height n x : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [norm_mul,norm_mul,norm_mul,KernelLimit.wave,mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I,mul_one,norm_zpow,hz,zpow_neg,zpow_natCast,
      mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (pow_pos ht _),max_eq_right ht.le]
    refine (mul_le_mul_of_nonneg_right (g ξ) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (h x ht.le hx ξ) hD).trans ?_
    have hh : height n x ^ K ≤ L^K * min 1 (height n x)^b * height n x ^ d := by
      rcases le_total (height n x) 1 with he|he
      · rw [min_eq_right he,mul_assoc,← pow_add]
        exact (pow_le_pow_of_le_one ht.le he hk).trans
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL))
      · rw [min_eq_left he,one_pow,mul_one]
        exact (pow_le_pow_left₀ ht.le ((hle x).trans hx) K).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ he))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (mul_nonneg hC hw.le)) hD).trans_eq (by ring)
  next => rw [norm_zero]; positivity


def phaseMul (i : Fin (n+1)) (c : E (n+1) → ℂ) (ξ : E (n+1)) :=
  c ξ * (Complex.I * (ξ i : ℂ))

def powMul (i : Fin (n+1)) (d : ℕ) (c : E (n+1) → ℂ) (ξ : E (n+1)) :=
  c ξ * ((↑(-(d:ℤ)) : ℂ) * zeta n (ax i))

lemma Mult.phase (hc : Mult r c) (i) : Mult (r+1) (phaseMul i c) := by
  obtain ⟨hc,C,hC,h⟩ := hc
  refine ⟨by unfold phaseMul; fun_prop,C,hC,fun ξ => ?_⟩
  have hρ : ‖ξ‖ ≤ rho ξ := by
    unfold rho
    exact Real.le_sqrt_of_sq_le (by linarith)
  rw [phaseMul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,pow_succ,← mul_assoc]
  exact mul_le_mul (h ξ) ((PiLp.norm_apply_le ξ i).trans hρ) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg (rho_pos _).le _))

lemma Mult.power (hc : Mult r c) (i d) : Mult r (powMul i d c) := by
  obtain ⟨hc,C,hC,h⟩ := hc
  refine ⟨hc.mul continuous_const,C * ‖(↑(-(d:ℤ)) : ℂ) * zeta n (ax i)‖, by positivity,
    fun ξ => ?_⟩
  rw [powMul,norm_mul,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _)

set_option maxHeartbeats 600000 in
lemma packet_der (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (N K d : ℕ) (c : E (n+1) → ℂ) (ξ : E (n+1)) {x} (hx : x ∈ X n) :
    DifferentiableAt ℝ (fun y => packet p u N K d c y ξ) x ∧
    ∀ i : Fin (n+1), coord i (packet p u N K d c) x ξ =
      packet p u N K d (phaseMul i c) x ξ + packet p u N K (d+1) (powMul i d c) x ξ +
        packet (dx i p) u N (dropK i K) d c x ξ := by
  have hw := ((KernelLimit.wave_freq ξ).differentiable (by simp) x).hasFDerivAt
  have hz := (hasDerivAt_zpow (-(d:ℤ)) _ (Or.inl (zne hx))).comp_hasFDerivAt x
    (zeta n).hasFDerivAt
  obtain ⟨hr,he⟩ := rem_inside hp hu N K ξ hx
  have hh := (((hw.const_mul (c ξ)).mul hz).mul hr.hasFDerivAt).congr_of_eventuallyEq
    (packet_local hp hu N K d c ξ hx)
  refine ⟨hh.differentiableAt, fun i => ?_⟩
  rw [coord,hh.fderiv]
  have ha : fderiv ℝ (KernelLimit.wave ξ) x (ax i) =
      KernelLimit.wave ξ x * (Complex.I * (ξ i : ℂ)) := KernelLimit.wave_dir ξ i x
  have ht : 0 < height n x := hx
  simp only [packet,if_pos ht,Pi.mul_apply,add_apply,smul_apply,smul_eq_mul,Function.comp_apply,ha,he,
    phaseMul,powMul,show -((↑(d+1 : ℕ)):ℤ) = -(d:ℤ)-1 by omega]
  ring

lemma packet_good (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u) (hb : 2 ≤ b)
    (hc : Mult r c) (hm : m + r + a + 2 ≤ (N:ℤ)) (hk : b+a+d ≤ K) :
    Good b (packet p u N K d c) a := by
  induction a generalizing r c p K d with
  | zero => exact packet_basic hp hu hc (by omega) (by omega)
  | succ a ih =>
    have h := packet_basic (b := b+a+1) hp hu hc (N := N) (d := d) (K := K)
      (by omega) (by omega)
    rw [Good]
    refine ⟨h, fun ξ x => ?_,fun i => ?_⟩
    · by_cases hx : x ∈ X n
      · exact (packet_der hp hu N K d c ξ hx).1
      · exact (h.outside (by omega) hx ξ).differentiableAt
    have he : coord i (packet p u N K d c) =
        packet p u N K d (phaseMul i c) + packet p u N K (d+1) (powMul i d c) +
        packet (dx i p) u N (dropK i K) d c := by
      funext x ξ
      by_cases hx : x ∈ X n
      · exact (packet_der hp hu N K d c ξ hx).2 i
      · rw [coord,(h.outside (by omega) hx ξ).fderiv]
        simp [packet,show ¬0 < height n x from hx]
    rw [he]
    exact ((ih hp (hc.phase i) (by omega) (by omega)).add
      (ih hp (hc.power i d) (by omega) (by omega))).add
      (ih (dx_sym hp i) hc (by omega) (by unfold dropK; split <;> omega))


/- Identify remF with the normal frequency derivatives of the actual
Taylor difference times the Fourier transform of the zero extension. -/
lemma rem_next (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u) {x} (hx : x ∈ Xclosed n)
    (K i : ℕ) : normal (fun ξ => remF p u i K ξ x) =
      fun ξ => remF p u (i+1) K ξ x := by
  funext ξ
  have h (q : Sym (n+1)) (hq : IsClosedSymbol m q) (z) (hz : z ∈ Xclosed n) :
      DifferentiableAt ℝ (fun η => R q u i η z) ξ :=
    (normal_smooth (product_smooth hq hu hz) i).differentiable (by simp) ξ
  have ht (j : ℕ) : DifferentiableAt ℝ (fun η => term p u i η j x) ξ :=
    ((h _ (dt_sym hp j) _ (foot_mem x)).const_mul _).const_mul _
  unfold normal remF
  rw [fderiv_fun_sub (h p hp x hx) (DifferentiableAt.fun_sum (fun j _ => ht j)),
    fderiv_fun_sum (fun j _ => ht j),sub_apply,sum_apply]
  unfold term face R
  simp only [Function.iterate_succ_apply']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hh := h _ (dt_sym hp j) _ (foot_mem x)
  unfold R at hh
  rw [fderiv_const_mul (hh.const_mul _), fderiv_const_mul hh,smul_apply,smul_apply]
  rfl

lemma rem_normal (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u) {x} (hx : x ∈ Xclosed n)
    (K i : ℕ) : normal^[i] (fun ξ => remF p u 0 K ξ x) =
      fun ξ => remF p u i K ξ x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,rem_next hp hu hx]

lemma rem_int (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u) {x} (hx : x ∈ Xclosed n)
    (K i j : ℕ) (hm : m + 2 ≤ (i : ℤ)+j) :
    Integrable (fun ξ => ‖remF p u i K ξ x‖ / rho ξ ^ j) := by
  have h {q : Sym (n+1)} (hq : IsClosedSymbol m q) {z} (hz : z ∈ Xclosed n) :
      Integrable (fun ξ => ‖R q u i ξ z‖ / rho ξ ^ j) := by
    simpa only [R,pow_zero,one_mul] using weighted_int hq hu hz i 0 j (by omega)
  have ht (k : ℕ) : Integrable (fun ξ => ‖term p u i ξ k x‖ / rho ξ ^ j) := by
    simpa only [term,face,norm_mul,mul_div_assoc] using
      (((h (dt_sym hp k) (foot_mem x)).const_mul ‖(k.factorial : ℂ)⁻¹‖).const_mul ‖(zeta n x)^k‖)
  have hd : Continuous (fun ξ : E (n+1) => rho ξ ^ j) := by unfold rho; fun_prop
  have hf := (rem_cont hp hu hx i K).norm.div hd (fun ξ => (pow_pos (rho_pos _) _).ne')
  apply ((h hp hx).add (integrable_finsetSum (Finset.range K) fun k _ => ht k)).mono'
    hf.aestronglyMeasurable
  filter_upwards with ξ
  have hr := pow_pos (rho_pos ξ) j
  simp only [Pi.add_apply,Pi.div_apply,remF]
  rw [Real.norm_of_nonneg (by positivity),← Finset.sum_div,← add_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add le_rfl (norm_sum_le _ _))) hr.le

lemma rem_cut (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u) {x} (hx : x ∈ Xclosed n)
    (K N : ℕ) (hm : m + 2 ≤ (N:ℤ)) {χ} (hχ : FrequencyCutoff (n := n+1) χ) :
    Tendsto (fun ε : ℝ => (-Complex.I * zeta n x)^N *
      cut (fun ξ => remF p u 0 K ξ x) χ x ε) (𝓝[>] 0)
      (𝓝 (inverseFourier (fun ξ => remF p u N K ξ x) x)) := by
  have hf : ContDiff ℝ ∞ (fun ξ => remF p u 0 K ξ x) := by
    refine (product_smooth hp hu hx).sub (ContDiff.sum (fun j _ => ?_))
    exact contDiff_const.mul (contDiff_const.mul (product_smooth (dt_sym hp j) hu (foot_mem x)))
  have h := cut_power hf hχ.1 hχ.2.1 x 0 N (by
    intro i j hij
    rw [rem_normal hp hu hx]
    exact rem_int hp hu hx K i j (by omega))
  have he : χ 0 = 1 := hχ.2.2.self_of_nhds
  rw [rem_normal hp hu hx] at h
  simpa only [pow_zero,mul_one,one_mul,cut,zero_smul,he] using! h

lemma raw_eq (p : Sym (n+1)) (u : E (n+1) → ℂ) (K : ℕ) (y : E n) (t : ℝ) (ξ : E (n+1)) :
    remF p u 0 K ξ (point y t) =
      rest p K y (WithLp.toLp 2 (fun i : Fin n => ξ i.castSucc)) t (ξ (Fin.last n)) *
      fourier (ePlus (rPlus u)) ξ := by
  have he : point (WithLp.toLp 2 (fun i : Fin n => ξ i.castSucc)) (ξ (Fin.last n)) = ξ := by
    ext i
    induction i using Fin.lastCases <;> simp [point_cast,point_last]
  have hz : zeta n (point y t) = (t:ℂ) := congrArg Complex.ofReal (point_last y t)
  simp only [remF,term,face,foot_point,R,Function.iterate_zero_apply,product,
    rest,BoundaryJets.jet,he,dt_word,normalWord,hz,sub_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring


def prefactor (n N : ℕ) : ℂ := ((-Complex.I)^N)⁻¹ * KernelLimit.coeff (n+1)

def output (p : Sym (n+1)) (u : E (n+1) → ℂ) (N K : ℕ) :=
  total (packet p u N K N (fun _ => prefactor n N))

lemma output_eq (p : Sym (n+1)) (u : E (n+1) → ℂ) (N K : ℕ)
    {x} (hx : x ∈ X n) :
    output p u N K x = ((-Complex.I * zeta n x)^N)⁻¹ *
      inverseFourier (fun ξ => remF p u N K ξ x) x := by
  unfold output total inverseFourier euclideanVolume
  rw [← mul_assoc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [packet,if_pos (show 0 < height n x from hx),KernelLimit.wave,dot,real_inner_comm,
    zpow_neg,zpow_natCast,mul_pow,mul_inv_rev]
  unfold prefactor KernelLimit.coeff dot
  ring

lemma output_limit (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (K N : ℕ) (hm : m + 2 ≤ (N:ℤ)) {χ} (hχ : FrequencyCutoff (n := n+1) χ)
    (y : E n) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun ε : ℝ => inverseFourier (fun ξ =>
      rest p K y (WithLp.toLp 2 (fun i : Fin n => ξ i.castSucc)) t (ξ (Fin.last n)) *
        fourier (ePlus (rPlus u)) ξ * χ (ε • ξ)) (point y t))
      (𝓝[>] 0) (𝓝 (output p u N K (point y t))) := by
  have hx : point y t ∈ X n := by simpa [X,point_last] using ht
  have hx' : point y t ∈ Xclosed n := by simpa [Xclosed,point_last] using ht.le
  have hn : (-Complex.I * zeta n (point y t))^N ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (zne hx))
  rw [output_eq p u N K hx]
  have h := (rem_cut hp hu hx' K N hm hχ).const_mul (((-Complex.I * zeta n (point y t))^N)⁻¹)
  simpa only [inv_mul_cancel_left₀ hn,cut,raw_eq] using h

theorem estimate : Expected.estimate := by
  intro n m p u hp hu a N K hN hK
  let b := K-N-a
  have hb : 2 ≤ b := by unfold b; omega
  have hc : Mult 0 (fun _ : E (n+1) => prefactor n N) :=
    ⟨continuous_const,‖prefactor n N‖,norm_nonneg _,fun ξ => by simp⟩
  have hg : Good b (packet p u N K N (fun _ => prefactor n N)) a :=
    packet_good hp hu hb hc (by omega) (by unfold b; omega)
  refine ⟨output p u N K,hg.smooth hb,?_,?_,fun χ hχ => output_limit hp hu K N (by omega) hχ⟩
  · intro y j hj
    obtain ⟨C,_,h⟩ := hg.rate hb (‖point y 0‖ + 1) (by simp) j hj
    have he := h (point y 0) (by simp) (by simp [height_point])
    rw [height_point,zero_pow (by omega : b ≠ 0),mul_zero] at he
    exact norm_le_zero_iff.mp he
  · intro S hs
    have hcont : Continuous (fun z : E n × ℝ => point z.1 z.2) := by
      rw [show (fun z : E n × ℝ => point z.1 z.2) = fun z =>
          point z.1 0 + z.2 • point (0 : E n) 1 from funext fun z => point_affine _ _]
      exact ((point_base_smooth n).continuous.comp continuous_fst).add
        (continuous_snd.smul continuous_const)
    obtain ⟨L,hL⟩ := (hs.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
      hcont.continuousOn
    choose C hC h using fun j : Fin (a+1) =>
      hg.rate hb (max 1 L) (le_max_left _ _) j.val (by omega)
    refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,fun y hy t ht j hj => ?_⟩
    have ht' := Set.Ioc_subset_Icc_self ht
    have he := h ⟨j,by omega⟩ (point y t)
      ((hL (y,t) ⟨hy,ht'⟩).trans (le_max_right _ _)) (by rw [height_point]; exact ht')
    rw [height_point] at he
    exact he.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := C) (fun i _ => hC i) (Finset.mem_univ _)) (pow_nonneg ht.1.le _))

end JointExpansions.AN19.BoundaryRemainder
