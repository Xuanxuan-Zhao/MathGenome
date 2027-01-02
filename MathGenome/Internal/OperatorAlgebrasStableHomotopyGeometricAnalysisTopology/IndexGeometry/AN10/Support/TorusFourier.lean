import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TorusFourier
import Mathlib.Analysis.Normed.Module.HahnBanach
noncomputable section
open MeasureTheory UnitAddTorus
open scoped ContDiff ComplexConjugate
namespace IndexGeometry.AN10.Torus

theorem density : Specs.density := fun _ => span_mFourier_closure_eq_top

theorem scalar : Specs.scalar := fun _ =>
  ⟨mFourierBasis, coe_mFourierBasis, mFourierBasis_repr⟩

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
instance prob : IsProbabilityMeasure (haar d) := by
  let : IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle) := inferInstance
  unfold haar
  infer_instance

lemma uniform_of_abs (f : C(T d, E)) (h : Summable (fun k => ‖mFourierCoeff f k‖)) :
    HasSum (fun k : Freq d => (⟨fun x => mFourier k x • mFourierCoeff f k,
      by fun_prop⟩ : C(T d, E))) f := by
  let g : Freq d → C(T d, E) := fun k => ⟨fun x => mFourier k x • mFourierCoeff f k, by fun_prop⟩
  have hg : Summable g := h.of_norm_bounded fun k =>
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
      change ‖mFourier k x • mFourierCoeff f k‖ ≤ _
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((mFourier k).norm_coe_le_norm x |>.trans
        mFourier_norm.le)
  suffices (∑' k, g k) = f by exact show HasSum g f from this ▸ hg.hasSum
  ext x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
  intro L
  let u : C(T d, ℂ) := ⟨fun t => L (f t), by fun_prop⟩
  have hc (k : Freq d) : mFourierCoeff u k = L (mFourierCoeff f k) := by
    have hi : Integrable (fun t => mFourier (-k) t • f t) (haar d) :=
      (show Continuous (fun t => mFourier (-k) t • f t) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (L.map_smul (mFourier (-k) t) (f t)).symm)).trans (L.integral_comp_comm hi)
  have hu : Summable (mFourierCoeff u) :=
    (h.mul_left ‖L‖).of_norm_bounded fun k => by rw [hc]; exact L.le_opNorm _
  apply ((ContinuousMap.hasSum_apply hg.hasSum x).mapL L).unique
  convert hasSum_mFourier_series_apply_of_summable hu x using 1
  ext k
  simp [g, hc, mul_comm]

section Spin
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
local instance : CompleteSpace S := FiniteDimensional.complete ℂ S

omit [FiniteDimensional ℂ S] in
lemma integrable_mode (f : Lp S 2 (haar d)) (k : Freq d) :
    Integrable (fun x => mFourier (-k) x • f x) (haar d) :=
  ((Lp.memLp f).integrable (by norm_num)).bdd_smul 1
    (mFourier (-k)).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ((mFourier (-k)).norm_coe_le_norm x).trans mFourier_norm.le)

lemma parseval (f : Lp S 2 (haar d)) :
    HasSum (fun k => ‖mFourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  let b := stdOrthonormalBasis ℂ S
  let L := fun i => innerSL ℂ (b i)
  have h (i) : HasSum (fun k => ‖inner ℂ (b i) (mFourierCoeff f k)‖ ^ 2)
      (∫ x, ‖inner ℂ (b i) (f x)‖ ^ 2 ∂haar d) := by
    convert hasSum_sq_mFourierCoeff ((L i).compLp f) using 1
    · funext k
      have he : mFourierCoeff ((L i).compLp f) k = L i (mFourierCoeff f k) := by
        refine (integral_congr_ae ?_).trans ((L i).integral_comp_comm (integrable_mode f k))
        filter_upwards [(L i).coeFn_compLp f] with x hx
        rw [hx, map_smul]
      rw [he]; rfl
    · apply integral_congr_ae
      filter_upwards [(L i).coeFn_compLp f] with x hx
      rw [hx]; rfl
  have hi (i) : Integrable (fun x => ‖inner ℂ (b i) (f x)‖ ^ 2) (haar d) := by
    have hh : MemLp ((L i).compLp f) (↑(2 : ℕ)) (haar d) := by
      simpa using Lp.memLp ((L i).compLp f)
    apply (hh.integrable_norm_pow (by decide)).congr
    filter_upwards [(L i).coeFn_compLp f] with x hx
    rw [hx]; rfl
  have hs := hasSum_sum (s := Finset.univ) (fun i _ => h i)
  rw [← integral_finsetSum _ (fun i _ => hi i)] at hs
  simp only [b.sum_sq_norm_inner_right] at hs
  have he := integral_re (L2.integrable_inner (𝕜 := ℂ) f f)
  rw [← L2.inner_def] at he
  simp only [inner_self_eq_norm_sq] at he
  rwa [he] at hs

def analysisMap : Lp S 2 (haar d) →ₗᵢ[ℂ] lp (fun _ : Freq d => S) 2 where
  toFun f := ⟨mFourierCoeff f, (memℓp_gen_iff (by norm_num)).2 (by
    simpa using (parseval f).summable)⟩
  map_add' f g := by
    apply lp.ext
    funext k
    change mFourierCoeff (f + g) k = mFourierCoeff f k + mFourierCoeff g k
    refine (integral_congr_ae ?_).trans (integral_add (integrable_mode f k) (integrable_mode g k))
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply, smul_add]
  map_smul' c f := by
    apply lp.ext
    funext k
    change mFourierCoeff (c • f) k = c • mFourierCoeff f k
    refine (integral_congr_ae ?_).trans (integral_smul c _)
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, smul_comm]
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := lp.norm_rpow_eq_tsum (E := fun _ : Freq d => S) (p := 2) (by norm_num)
    norm_num at h
    rw [h]
    exact (parseval f).tsum_eq

lemma analysis_single (k : Freq d) (v : S) :
    lp.single (E := fun _ : Freq d => S) 2 k v ∈
      LinearMap.range (analysisMap (d := d) (S := S)).toLinearMap := by
  let g : C(T d, S) := ⟨fun x => mFourier k x • v, by fun_prop⟩
  refine ⟨g.toLp 2 (haar d) ℂ, lp.ext ?_⟩
  funext j
  change mFourierCoeff (g.toLp 2 (haar d) ℂ) j = _
  have he : mFourierCoeff (g.toLp 2 (haar d) ℂ) j = mFourierCoeff (mFourier k) j • v := by
    unfold mFourierCoeff
    rw [← integral_smul_const]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haar d) g] with x hx
    rw [hx]
    exact (smul_assoc _ _ _).symm
  have hc := mFourierBasis.repr_self k
  rw [he, ← mFourierCoeff_toLp, ← mFourierBasis_repr]
  rw [coe_mFourierBasis] at hc
  change mFourierBasis.repr (mFourierLp 2 k) j • v = _
  rw [hc, lp.single_apply, lp.single_apply]
  by_cases h : j = k <;> simp [h]

theorem unitary : Specs.unitary := by
  intro d S _ _ _
  let U := analysisMap (d := d) (S := S)
  have surj : Function.Surjective U := by
    intro y
    have hc : IsClosed (Set.range U) := U.isometry.isClosedEmbedding.isClosed_range
    apply hc.mem_of_tendsto (lp.hasSum_single (by simp) y)
    exact Filter.Eventually.of_forall fun s =>
      (LinearMap.range U.toLinearMap).sum_mem fun k _ => analysis_single k (y k)
  exact ⟨LinearIsometryEquiv.ofSurjective U surj, fun _ _ => rfl⟩
end Spin

private def diff {X V : Type} [Add X] [Sub V] (h : X) (g : X → V) : ℕ → X → V
  | 0 => g
  | n+1 => fun x => diff h g n (x+h) - diff h g n x

private lemma deriv_diff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : (Fin d → ℝ) → V} (hg : ContDiff ℝ ∞ g) (h : Fin d → ℝ) (n : ℕ) (x) :
    HasFDerivAt (diff h g n) (diff h (fderiv ℝ g) n x) x := by
  induction n generalizing x with
  | zero => exact (hg.differentiable (by simp) x).hasFDerivAt
  | succ n ih =>
    exact ((ih (x+h)).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const h)).sub (ih x)

private lemma diff_bound (n : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : (Fin d → ℝ) → V} (hg : ContDiff ℝ ∞ g) (R C : ℝ)
    (bound : ∀ x, ‖x‖ ≤ R + n → ‖iteratedFDeriv ℝ n g x‖ ≤ C)
    (h : Fin d → ℝ) (hh : ‖h‖ ≤ 1) (x) (hx : ‖x‖ ≤ R) :
    ‖diff h g n x‖ ≤ C * ‖h‖ ^ n := by
  induction n generalizing V R x with
  | zero =>
    simpa [diff] using bound x (by simpa using hx)
  | succ n ih =>
    have H := ih (hg.fderiv_right (m := ∞) (by simp)) (R+1)
      (fun y hy => by rw [norm_iteratedFDeriv_fderiv]; apply bound; push_cast; linarith)
    have h1 : ‖x+h‖ ≤ R+1 := (norm_add_le _ _).trans (add_le_add hx hh)
    have h2 : ‖x‖ ≤ R+1 := hx.trans (le_add_of_nonneg_right zero_le_one)
    have he := (convex_closedBall (0 : Fin d → ℝ) (R+1)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (deriv_diff hg h n y).hasFDerivWithinAt)
      (fun y hy => H y (by simpa using hy))
      (x := x) (y := x+h) (by simpa using h2) (by simpa using h1)
    rw [add_sub_cancel_left, mul_assoc, ← pow_succ] at he
    exact he

private lemma shift (k : Freq d) (hk : k ≠ 0) :
    ∃ h : Fin d → ℝ, (1 + ‖k‖) * ‖h‖ ≤ 1 ∧
      ∀ x : T d, mFourier (-k) (x + project h) = -mFourier (-k) x := by
  have : Nonempty (Fin d) := by
    by_contra! he
    exact hk (funext fun i => isEmptyElim i)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (fun i => ‖k i‖₊)
  have hn : ‖k‖ = ‖k i‖ := by rw [Pi.norm_def, hi]; rfl
  have hne : k i ≠ 0 := fun h => hk (norm_eq_zero.mp (hn.trans (by rw [h,norm_zero])))
  refine ⟨Pi.single i ((1 : ℝ) / 2 / ↑((-k) i)), ?_, fun x => ?_⟩
  · have ha : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hn, Pi.norm_single, Int.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Pi.neg_apply, Int.cast_neg, abs_neg,
      ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < |(k i : ℝ)|)]
    linarith
  · simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, project]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => fourier ((-k) j) (x j)) (Finset.mem_univ i),
        Pi.single_eq_same, fourier_add_half_inv_index (by simpa using hne) zero_lt_one, neg_mul]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]

omit [NormedSpace ℂ E] [CompleteSpace E] in
private lemma cont_diff (g : T d → E) (hg : Continuous g) (a : T d) (n : ℕ) :
    Continuous (diff a g n) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact (ih.comp (continuous_id.add continuous_const)).sub ih

omit [CompleteSpace E] in
private lemma coeff_diff (g : T d → E) (hg : Continuous g) (k : Freq d) (a : T d)
    (ha : ∀ x, mFourier (-k) (x+a) = -mFourier (-k) x) :
    mFourierCoeff (fun x => g (x+a) - g x) k = -mFourierCoeff g k - mFourierCoeff g k := by
  let : Measure.IsAddHaarMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle) := inferInstance
  have : Measure.IsAddRightInvariant (haar d) := by unfold haar; infer_instance
  let u := fun x => mFourier (-k) x • g x
  have hu : Continuous u := by unfold u; fun_prop
  have hv : Integrable u (haar d) := hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : Integrable (fun x => -u (x+a)) (haar d) :=
    (hu.comp (continuous_id.add continuous_const)).neg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change _ = -(∫ x, u x ∂haar d) - ∫ x, u x ∂haar d
  refine (integral_congr_ae ?_).trans ((integral_sub hw hv).trans ?_)
  · filter_upwards with x
    simp [u, ha, smul_sub]
  · rw [integral_neg, integral_add_right_eq_self]

omit [NormedSpace ℂ E] [CompleteSpace E] in
private lemma lift_diff (f : C(T d, E)) (h : Fin d → ℝ) (n : ℕ) (x : Fin d → ℝ) :
    diff (project h) f n (project x) = diff h (fun y => f (project y)) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e : project x + project h = project (x+h) := by
      funext i
      exact (QuotientAddGroup.mk_add _ _ _).symm
    simp only [diff, e, ih]

omit [CompleteSpace E] in
private lemma coeff_le (g : T d → E) (k : Freq d) {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) :
    ‖mFourierCoeff g k‖ ≤ C := by
  have h : ∀ᵐ x ∂haar d, ‖mFourier (-k) x • g x‖ ≤ C := by
    filter_upwards with x
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (((mFourier (-k)).norm_coe_le_norm x).trans mFourier_norm.le)).trans (hg x)
  simpa [mFourierCoeff, haar] using! norm_integral_le_of_norm_le_const h

omit [CompleteSpace E] in
private lemma decay_of_diff (f : C(T d, E)) (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (H : ∀ h : Fin d → ℝ, ‖h‖ ≤ 1 → ∀ x, ‖x‖ ≤ 1 →
      ‖diff h (fun y => f (project y)) n x‖ ≤ C * ‖h‖^n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Freq d, (1 + ‖k‖)^n * ‖mFourierCoeff f k‖ ≤ C := by
  refine ⟨max C ‖f‖, hC.trans (le_max_left _ _), fun k => ?_⟩
  by_cases hk : k = 0
  · subst k
    simp only [norm_zero, add_zero, one_pow, one_mul]
    exact (coeff_le f _ f.norm_coe_le_norm).trans (le_max_right _ _)
  obtain ⟨h,hh,ha⟩ := shift k hk
  have hh' : ‖h‖ ≤ 1 := by nlinarith [norm_nonneg k, norm_nonneg h]
  have lower (m : ℕ) :
      ‖mFourierCoeff f k‖ ≤ ‖mFourierCoeff (diff (project h) f m) k‖ := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [diff, coeff_diff _ (cont_diff f f.continuous _ m) k _ ha,
        sub_eq_add_neg, ← neg_add, norm_neg, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
  have upper : ‖mFourierCoeff (diff (project h) f n) k‖ ≤ C * ‖h‖^n := by
    apply coeff_le
    intro t
    let y := measurableEquivPiIoc (0 : Fin d → ℝ) t
    have ey : project y.val = t := (measurableEquivPiIoc (0 : Fin d → ℝ)).symm_apply_apply t
    rw [← ey, lift_diff]
    apply H h hh'
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    have hy : 0 < y.val i ∧ y.val i ≤ 1 := by simpa using y.property i
    exact (Real.norm_of_nonneg hy.1.le).le.trans hy.2
  calc
    _ ≤ (1 + ‖k‖)^n * (C * ‖h‖^n) := mul_le_mul_of_nonneg_left ((lower n).trans upper) (by positivity)
    _ = C * ((1 + ‖k‖) * ‖h‖)^n := by rw [mul_pow]; ring
    _ ≤ C := mul_le_of_le_one_right hC (pow_le_one₀ (by positivity) hh)
    _ ≤ _ := le_max_left _ _

private lemma summable_int_weight : Summable fun z : ℤ => 1 / (1 + ‖z‖)^2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [Int.norm_eq_abs, add_comm] using h

lemma summable_weight (d : ℕ) : Summable fun k : Freq d => 1 / (1 + ‖k‖)^(2*d) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    apply e.summable_iff.mp
    apply Summable.of_nonneg_of_le _ _ (summable_int_weight.mul_of_nonneg ih
      (fun _ => by dsimp; positivity) (fun _ => by dsimp; positivity))
    · intro p
      simp only [Function.comp_apply]
      positivity
    intro p
    have h0 : ‖p.1‖ ≤ ‖e p‖ := by
      simpa [e] using norm_le_pi_norm (e p) 0
    have ht : ‖p.2‖ ≤ ‖e p‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      simpa [e] using norm_le_pi_norm (e p) i.succ
    simp only [Function.comp_apply, div_mul_div_comm, one_mul, Nat.mul_succ, pow_add]
    rw [mul_comm ((1 + ‖e p‖) ^ (2 * d))]
    gcongr

omit [CompleteSpace E] in
lemma decay (f : C(T d, E)) (hf : Smooth f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Freq d, (1 + ‖k‖)^n * ‖mFourierCoeff f k‖ ≤ C := by
  unfold Smooth at hf
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (1+n : ℝ)).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := n) (by simp)).continuousOn
  exact decay_of_diff f n (max C 0) (le_max_right _ _) (diff_bound n hf 1 _ fun x hx =>
    (hC x (by simpa using hx)).trans (le_max_left _ _))

omit [CompleteSpace E] in
private lemma weighted (f : C(T d, E)) (r : ℕ)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Freq d, (1 + ‖k‖)^(2*d+r) * ‖mFourierCoeff f k‖ ≤ C) :
    Summable (fun k => (1 + ‖k‖)^r * ‖mFourierCoeff f k‖) := by
  obtain ⟨C,_,h⟩ := hb
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_weight d).mul_left C)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm _ ((1 + ‖k‖)^(2*d)),
    ← mul_assoc, ← pow_add]
  exact h k

theorem rapid : Specs.rapid := by
  intro d E _ _ _ f hf r
  exact weighted f r (decay f hf _)

theorem inversion : Specs.inversion := by
  intro d E _ _ _ f hf
  apply uniform_of_abs
  simpa using rapid d E f hf 0

omit [NormedSpace ℂ E] [CompleteSpace E] in
private lemma diff_eval {P : Type} [TopologicalSpace P] (a : C(T d × P, E))
    (h : Fin d → ℝ) (n : ℕ) (x : Fin d → ℝ) (p : P) :
    diff h (fun y => a.curry (project y)) n x p =
    diff h (fun y => a (project y,p)) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [diff, ContinuousMap.sub_apply, ih]

theorem parameters : Specs.parameters := by
  intro d P _ _ E _ _ _ a hs hc
  have summ (r : ℕ) : Summable (fun k : Freq d => (1 + ‖k‖)^r * ‖mFourierCoeff a.curry k‖) := by
    let n := 2*d+r
    obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : Fin d → ℝ) (1+n : ℝ)).prod
      (isCompact_univ (X := P))).exists_bound_of_continuousOn (hc n).continuousOn
    apply weighted
    apply decay_of_diff a.curry n (max C 0) (le_max_right _ _)
    intro h hh x hx
    apply (ContinuousMap.norm_le _ (mul_nonneg (le_max_right _ _) (by positivity))).2
    intro p
    rw [diff_eval]
    exact diff_bound n (hs p) 1 _ (fun y hy =>
      (hC (y,p) ⟨by simpa using hy, Set.mem_univ _⟩).trans (le_max_left _ _)) h hh x hx
  refine ⟨?_, summ, uniform_of_abs _ (by simpa using summ 0)⟩
  intro k p
  have hi : Integrable (fun t => mFourier (-k) t • a.curry t) (haar d) :=
    (show Continuous (fun t => mFourier (-k) t • a.curry t) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact ((ContinuousMap.evalCLM ℂ p).integral_comp_comm hi).symm

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- Transfer the polynomial estimates (including those for the parameter
supremum norm) to the Euclidean length used in the Dirac symbol. -/
lemma weighted_euclidean {b : Freq d → E} {r : ℕ}
    (hb : Summable (fun k => (1 + ‖k‖)^r * ‖b k‖)) :
    Summable (fun k => (1 + ‖(WithLp.toLp 2 (fun i => (k i : ℝ)) :
      EuclideanSpace ℝ (Fin d))‖)^r * ‖b k‖) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (hb.mul_left ((1 + ‖L‖)^r))
  have h : ‖(fun i => (k i : ℝ))‖ ≤ ‖k‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simpa [Int.norm_eq_abs] using norm_le_pi_norm k i
  rw [← mul_assoc, ← mul_pow]
  have ht : ‖L (fun i => (k i : ℝ))‖ ≤ ‖L‖ * ‖k‖ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  exact (add_le_add le_rfl ht).trans (by nlinarith [norm_nonneg L, norm_nonneg k])

end IndexGeometry.AN10.Torus
