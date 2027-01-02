import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceClass
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace IndexGeometry.GEO12.Heat.C03_01
open Spectrum Filter Set
open scoped InnerProductSpace Topology
open ExpandedFA.TraceIdeals.TraceClassDefinitions
open IndexGeometry.AN10

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : HilbertBasis ι ℂ H) (e : ι → ℝ)

theorem expSummable {a t : ℝ} {n : ℕ} (ht : 0 < t) (hl : ∀ i, 1 ≤ e i + a)
    (hs : Summable fun i => ((e i + a)^n)⁻¹) (k : ℕ) :
    Summable fun i => Real.exp (-t * e i) * (e i + a)^k := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (zero_le_one.trans (hl i)) _)) ?_
    (hs.mul_left (Real.exp (t*a) * (Nat.factorial (k+n) : ℝ) / t^(k+n)))
  intro i
  have hp : 0 < e i + a := zero_lt_one.trans_le (hl i)
  have hh := Real.pow_div_factorial_le_exp _ (mul_pos ht hp).le (k+n)
  rw [mul_pow, div_le_iff₀ (by positivity)] at hh
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity),
    mul_assoc (Real.exp _), ← pow_add]
  calc
    _ = Real.exp (-t * e i) * (t ^ (k+n) * (e i + a) ^ (k+n)) := by ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
      rw [← mul_assoc, ← Real.exp_add, show -t * e i + t * (e i + a) = t*a by ring]

theorem traceMultiplier {w : ι → ℂ} (hw : Summable fun i => ‖w i‖) :
    ∃ T : H →L[ℂ] H, (∀ x i, pairing (T x) (b i) = w i * pairing x (b i)) ∧
      IsTraceClass T ∧ HasSum w (trace T) ∧ HasTrace T (trace T) := by
  classical
  let F := fun i => w i • TraceClass.theta (b i) (b i)
  have hs : Summable F := by
    apply Summable.of_norm
    simpa only [F, norm_smul, (TraceClass.rankFormula H _ _ 1).1, b.orthonormal.1,
      mul_one] using hw
  let T := TraceClass.op (∑' i, F i)
  have hc (x : H) (i : ι) : pairing (T x) (b i) = w i * pairing x (b i) := by
    have h := ((hs.hasSum.mapL TraceClass.inclusion).mapL (ContinuousLinearMap.apply ℂ H x)).mapL (innerSL ℂ (b i))
    apply h.unique
    convert! hasSum_ite_eq i (w i * pairing x (b i)) using 1
    funext j
    change ⟪b i, w j • (⟪b j, x⟫_ℂ • b j)⟫_ℂ = _
    rw [inner_smul_right, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j <;> simp [hij, Ne.symm, pairing]
  have ht : IsTraceClass T := TraceClass.mem _
  refine ⟨T, hc, ht, ?_, fun κ c => diagonal_trace ℂ H T ht κ c⟩
  convert! (diagonal_trace ℂ H T ht ι b).2 using 1
  funext i
  change _ = pairing (T (b i)) (b i)
  rw [hc, pairing, orthonormal_iff_ite.mp b.orthonormal]; simp [mul_one]

omit [CompleteSpace H] in
theorem strongAtZero {a : ℝ} (hl : ∀ i, 1 ≤ e i + a) (T : ℝ → H →L[ℂ] H)
    (hc : ∀ t, 0 ≤ t → ∀ x i, pairing (T t x) (b i) =
      (Real.exp (-t * e i) : ℂ) * pairing x (b i)) (x : H) :
    Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x) := by
  let f := fun t i => ⟪T t x - x, b i⟫_ℂ * ⟪b i, T t x - x⟫_ℂ
  let w := fun (t : ℝ) i => (Real.exp (-t * e i) : ℂ) - 1
  have he (t) (ht : 0 ≤ t) (i) :
      f t i = w t i ^ 2 * (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) := by
    have h : ⟪b i, T t x - x⟫_ℂ = w t i * ⟪b i, x⟫_ℂ := by
      rw [inner_sub_right, show ⟪b i, T t x⟫_ℂ = _ from hc t ht x i]
      simp [w, sub_mul, pairing]
    unfold f
    rw [← inner_conj_symm, h, map_mul, inner_conj_symm]
    simp only [w, map_sub, Complex.conj_ofReal, map_one]
    ring
  have hz : Tendsto (fun t => ∑' i, f t i) (𝓝[>] 0) (𝓝 (∑' _i : ι, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((b.summable_inner_mul_inner x x).norm.mul_left ((Real.exp |a| + 1)^2)) ?_ ?_
    · intro i
      have h : Tendsto (fun t => w t i ^ 2 * (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ))
          (𝓝[>] 0) (𝓝 0) := by
        have hh : Continuous (fun t => w t i ^ 2 * (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ)) := by
          unfold w
          fun_prop
        simpa [w] using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
      exact h.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (he t (le_of_lt ht) i).symm)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht' i
      have ht0 : 0 ≤ t := le_of_lt ht
      have ht1 : t ≤ 1 := le_of_lt ht'
      have hw : ‖w t i‖ ≤ Real.exp |a| + 1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 := mul_le_mul_of_nonneg_left (hl i) ht0
        have h2 := mul_le_mul_of_nonneg_left (le_abs_self a) ht0
        have h3 := mul_le_mul_of_nonneg_right ht1 (abs_nonneg a)
        exact add_le_add_left (Real.exp_le_exp.mpr (by linarith)) _
      rw [he t ht0, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)
  simp only [f, b.tsum_inner_mul_inner, tsum_zero] at hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (Complex.continuous_re.continuousAt.tendsto.comp hz).sqrt
  simpa only [Complex.zero_re, Real.sqrt_zero, Function.comp_apply, norm_eq_sqrt_re_inner (𝕜 := ℂ)] using! h

theorem dynamics {a : ℝ} {n : ℕ} (hl : ∀ i, 1 ≤ e i + a)
    (hs : Summable fun i => ((e i + a)^n)⁻¹) :
    ∃ T, Dynamics b e T := by
  classical
  have ht (t : ℝ) (h : 0 < t) := traceMultiplier b
    (w := fun i => (Real.exp (-t * e i) : ℂ)) (by
      simpa only [pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)] using expSummable e h hl hs 0)
  let T : ℝ → H →L[ℂ] H := fun t => if h : 0 < t then (ht t h).choose else 1
  have hc (t : ℝ) (h : 0 ≤ t) (x : H) (i : ι) :
      pairing (T t x) (b i) = (Real.exp (-t * e i) : ℂ) * pairing x (b i) := by
    rcases h.eq_or_lt with h|h
    · subst t
      simp [T]
    · simp only [T, dite_eq_left h]
      exact (ht t h).choose_spec.1 x i
  refine ⟨T, fun t h => ⟨by fun_prop, hc t h⟩, by simp [T], ?_,
    strongAtZero b e hl T hc, ?_⟩
  · intro s t h k
    ext x
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    change pairing (T (s+t) x) (b i) = pairing (T s (T t x)) (b i)
    rw [hc _ (add_nonneg h k), hc s h, hc t k, neg_add, add_mul, Real.exp_add,
      Complex.ofReal_mul, mul_assoc]
  · intro t h
    simp only [T, dite_eq_left h]
    exact (ht t h).choose_spec.2

open MeasureTheory
attribute [local instance] baseMeas
variable {M : Manifold} {E : SmoothBundle M ℂ} {A : Data E} {μ : Volume A.g}
  {Q : Presentation A μ H} {φ : ι → E.sections}

theorem diagonalTerm (j : ι) (t : ℝ) (x : M) :
    diagonal (term A e φ j) t x =
      (Real.exp (-t * e j) : ℂ) * A.h.h x ((φ j).val x) ((φ j).val x) := by
  let _ : FiniteDimensional ℂ (E.fiber x) := Module.Finite.of_injective
    (E.coord x x).toLinearMap (E.coord x x).injective
  unfold diagonal term
  rw [map_smul, LinearMap.trace_smulRight]
  rfl

theorem entryLimit {K : Kernel E} (h : SmoothLimit atTop
    (fun F : Finset ι => ∑ j ∈ F, term A e φ j) K)
    {t : ℝ} (ht : 0 < t) (x y : M) (i j : Fin E.rank) :
    HasSum (fun l => E.coord x x (term A e φ l t x y
      ((E.coord y y).symm (Pi.single j 1))) i)
      (E.coord x x (K t x y ((E.coord y y).symm (Pi.single j 1))) i) := by
  have hd (p : M) : {Sobolev.chart p p} ⊆ Sobolev.domain E p univ :=
    singleton_subset_iff.mpr ⟨p, ⟨⟨mem_extChartAt_source p, E.covers p⟩, mem_univ _⟩, rfl⟩
  have H := (h.2.2 x y i j t t ht le_rfl _ _ isCompact_singleton (hd x)
    isCompact_singleton (hd y) 0).tendsto_at
      (x := (t, Sobolev.chart x x, Sobolev.chart y y))
      ⟨⟨le_rfl, le_rfl⟩, rfl, rfl⟩
  have h' := (continuousMultilinearCurryFin0 ℝ (SpaceTime M) ℂ).continuous.continuousAt.tendsto.comp H
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply,
    entry, Sobolev.chart, Finset.sum_apply, LinearMap.sum_apply, map_sum] at h'
  rw [extChartAt_to_inv x, extChartAt_to_inv y] at h'
  exact h'

theorem diagonalSeries {K : Kernel E} (h : SmoothLimit atTop
    (fun F : Finset ι => ∑ j ∈ F, term A e φ j) K)
    {t : ℝ} (ht : 0 < t) (x : M) :
    HasSum (fun j => diagonal (term A e φ j) t x) (diagonal K t x) := by
  simp only [diagonal, LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun (E.coord x x)),
    Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun]
  exact hasSum_sum fun i _ => entryLimit e h ht x x i i

theorem integratedTrace [Countable ι] {T : ℝ → H →L[ℂ] H}
    (hr : ∀ j, Represents A μ (φ j).val (Q.dist (b j)).val)
    (hd : Dynamics b e T) {K : Kernel E}
    (h : SmoothLimit atTop (fun F : Finset ι => ∑ j ∈ F, term A e φ j) K)
    {t : ℝ} (ht : 0 < t) : Integrable (diagonal K t) μ.ν.μ ∧
      trace (T t) = ∫ x, diagonal K t x ∂μ.ν.μ := by
  let g := fun j x => A.h.h x ((φ j).val x) ((φ j).val x)
  have hg (i) : ∫ x, g i x ∂μ.ν.μ = 1 := by
    have hh := Q.inner _ _ _ _ (hr i) (hr i)
    simpa [g, Sobolev.l2Pair, pairing, inner_self_eq_norm_sq_to_K,
      b.orthonormal.norm_eq_one] using hh.symm
  have hi (i) : Integrable (g i) μ.ν.μ := by
    by_contra hn
    exact one_ne_zero ((hg i).symm.trans (integral_undef hn))
  have hnorm (i x) : ‖g i x‖ = (g i x).re := by
    have hh : ((g i x).re : ℂ) = g i x :=
      Complex.conj_eq_iff_re.mp (A.h.hermitian x _ _).symm
    refine (congrArg norm hh.symm).trans (Complex.norm_of_nonneg ?_)
    by_cases hz : (φ i).val x = 0
    · have h0 : A.h.h x 0 0 = 0 := by simpa using A.h.linear x 0 0 0
      simp [g, hz, h0]
    exact (A.h.positive _ _ hz).le
  let w := fun i => Real.exp (-t * e i)
  have hw := (hd.2.2.2.2 t ht).2.1
  have hs : Summable w := by
    simpa only [Complex.norm_of_nonneg (Real.exp_pos _).le] using hw.summable.norm
  have he : diagonal K t = fun x => ∑' i, (w i : ℂ) * g i x := by
    funext x
    simpa only [diagonalTerm] using (diagonalSeries e h ht x).tsum_eq.symm
  rw [he]
  have hint := hasSum_integral_of_summable_integral_norm
    (fun i => (hi i).const_mul (w i : ℂ)) (by
      have hre (i) : ∫ x, (g i x).re ∂μ.ν.μ = 1 := by simpa [hg i] using integral_re (hi i)
      have hw' (i) : ‖(w i : ℂ)‖ = w i := Complex.norm_of_nonneg (Real.exp_pos _).le
      simpa only [norm_mul, hnorm, integral_const_mul, hre, mul_one, hw'] using hs)
  simp only [integral_const_mul, hg, mul_one] at hint
  have eq := hw.unique hint
  refine ⟨?_, eq⟩
  cases isEmpty_or_nonempty ι with
  | inl hι => simp
  | inr hι =>
    by_contra hn
    have hn' := eq.trans (integral_undef hn)
    have hz : (∑' i, w i) = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_tsum, hw.tsum_eq, hn', Complex.ofReal_zero]
    exact (hs.tsum_pos (fun i => (Real.exp_pos _).le) hι.some (Real.exp_pos _)).ne' hz

open Sobolev.Scale
variable {P : Sobolev.Partition E univ} {T : ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem coords_ext (x y : H) (h : ∀ i, pairing x (b i) = pairing y (b i)) : x = y := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  exact h i

theorem inverseCoeff (hd : Diagonalizes A μ Q P b e) {a : ℝ}
    {R : H →L[ℂ] H} (hg : ∀ x y, Graph A μ Q P x y ↔ R (y + (a : ℂ) • x) = x)
    (x : H) (i : ι) :
    pairing x (b i) = ((e i + a : ℝ) : ℂ) * pairing (R x) (b i) := by
  have h := (hd.2.2 _ _).mp ((hg (R x) (x - (a : ℂ) • R x)).mpr (by rw [sub_add_cancel])) i
  unfold pairing at *
  rw [inner_sub_right, inner_smul_right, sub_eq_iff_eq_add] at h
  rw [h, Complex.ofReal_add, add_mul]

theorem smoothImage (W : Resolution Q P) (hd : Diagonalizes A μ Q P b e)
    (ht : Dynamics b e T) {a : ℝ} (ha : Shift A a) (hs : Estimates e φ a)
    {t : ℝ} (h : 0 < t) (x : H) :
    ∃ u : E.sections, Represents A μ u.val (Q.dist (T t x)).val := by
  obtain ⟨R,_,_,_,hg⟩ := W.inverse a ha
  have hsum := hs.2.1 (M.dim+1) (by omega)
  have all (k : ℕ) : (Q.dist (T t x)).val ∈ Sobolev.H P k := by
    let w := fun i => (Real.exp (-t * e i) * (e i + a)^k : ℝ)
    have hw : Summable fun i => ‖(w i : ℂ)‖ := by
      have hn (i) : 0 ≤ w i := mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (zero_le_one.trans (hs.1 i)) _)
      simp_rw [Complex.norm_of_nonneg (hn _)]
      exact expSummable e h hs.1 hsum k
    obtain ⟨B,hB,_⟩ := traceMultiplier b hw
    have hp (m : ℕ) (y : H) (i : ι) :
        pairing y (b i) = ((e i + a : ℝ) : ℂ)^m * pairing ((R^m) y) (b i) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ' R, mul_apply_eq_comp, pow_succ, mul_assoc,
          ← inverseCoeff b e hd hg, ← ih]
    have he : T t x = (R^k) (B x) := by
      apply coords_ext b
      intro i
      have hn : ((e i + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (zero_lt_one.trans_le (hs.1 i)).ne'
      apply mul_left_cancel₀ (pow_ne_zero k hn)
      rw [← hp, hB, (ht.1 t h.le).2]
      simp only [w, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [he]
    exact (inclusion P (show (k:ℝ) ≤ 2 * k by linarith [Nat.cast_nonneg (α := ℝ) k])).1
      (W.inversePowerMem hg k _)
  obtain ⟨f,hf⟩ := ((regularity M A.closed ℂ E μ.d μ.ν P).2.1 _).mp all
  exact ⟨⟨f.val,f.property⟩, smoothRep _ hf⟩

open scoped ContDiff
theorem localSmooth (hc : Closed M) (f : E.sections) (p : M) (i : Fin E.rank)
    {z : Sobolev.X M} (hz : z ∈ Sobolev.domain E p univ) :
    ContDiffAt ℝ ∞ (localEntry f p i) z := by
  obtain ⟨x,hx,rfl⟩ := hz
  have hd := (contMDiffOn_iff.mp (f.property p i)).2 p (0 : ℂ)
  rw [extChartAt_model_space_eq_id] at hd
  let c := openChart hc p
  have ht := c.map_source hx.1.1
  apply hd.contDiffAt
  refine inter_mem (c.open_target.mem_nhds ht) ?_
  have h := c.continuousAt_symm ht
  apply h.preimage_mem_nhds
  rw [c.left_inv hx.1.1]
  exact inter_mem ((isOpen_univ.inter (E.opened p)).mem_nhds ⟨trivial,hx.1.2⟩) univ_mem

theorem inverseRange (W : Resolution Q P) {a : ℝ} {R : H →L[ℂ] H}
    (hg : ∀ x y, Graph A μ Q P x y ↔ R (y + (a : ℂ) • x) = x)
    (m : ℕ) (g : E.sections) : ∃ y : H, (R^m) y = W.j g := by
    induction m generalizing g with
    | zero => exact ⟨W.j g, by simp⟩
    | succ m ih =>
      obtain ⟨y,hy⟩ := ih (W.B.D g + (a : ℂ) • g)
      refine ⟨y,?_⟩
      rw [pow_succ', mul_apply_eq_comp, hy, map_add, map_smul]
      exact (hg _ _).mp (W.smooth g)

theorem smoothInitial (W : Resolution Q P) (hd : Diagonalizes A μ Q P b e)
    (ht : Dynamics b e T) {a : ℝ} (ha : Shift A a) (hl : ∀ i, 1 ≤ e i + a)
    {x : H} {u : ℝ → E.sections} (hu : ∀ t, 0 < t → Represents A μ (u t).val (Q.dist (T t x)).val)
    (f : E.sections) (hf : Represents A μ f.val (Q.dist x).val) : InitialSmooth u f := by
  obtain ⟨R,_,_,_,hg⟩ := W.inverse a ha
  have comm (t : ℝ) (h : 0 < t) (y : H) : T t (R y) = R (T t y) := by
    apply coords_ext b
    intro i
    have hn : ((e i + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (zero_lt_one.trans_le (hl i)).ne'
    apply mul_left_cancel₀ hn
    rw [← inverseCoeff b e hd hg, (ht.1 t h.le).2, (ht.1 t h.le).2, mul_left_comm,
      ← inverseCoeff b e hd hg]
  have cp (t : ℝ) (h : 0 < t) (y : H) (m : ℕ) : T t ((R^m) y) = (R^m) (T t y) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, comm t h, ih]
  intro p i B hB hdB k
  obtain ⟨m,hm⟩ := exists_nat_gt ((k : ℝ) + M.dim / 2)
  obtain ⟨X⟩ := model_exists (d := μ.d) A.closed P (2 * (m : ℝ))
  obtain ⟨C,hC,hb⟩ := localBounds A μ P _ X k (by linarith [Nat.cast_nonneg (α := ℝ) m])
    p i B hB hdB
  obtain ⟨S,hs⟩ := W.liftBounded (by positivity) X (R^m) (W.inversePowerMem hg m)
  obtain ⟨y,hy⟩ := inverseRange W hg m f
  have hy' : (R^m) y = x := hy.trans ((W.regular f x).mp hf.2.2)
  have lim : Tendsto (fun t => C * ‖S (y - T t y)‖) (𝓝[>] 0) (𝓝 0) := by
    have h := S.continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := y)).sub (ht.2.2.2.1 y))
    simpa [Function.comp_def] using h.norm.const_mul C
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [lim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with t he ht' z hz
  have ht0 : 0 < t := ht'
  have hr : Regular μ.ν (f - u t).val (X.e.symm (S (y - T t y))).val := by
    rw [hs, map_sub, ← cp t ht0, hy', W.regular, map_sub, (W.regular f x).mp hf.2.2,
      (W.regular _ _).mp (hu t ht0).2.2]
  have hdiff : localEntry (f - u t) p i = localEntry f p i - localEntry (u t) p i := by
    funext w
    change E.coord p _ (f.val _ - (u t).val _) i = _
    rw [map_sub]
    rfl
  have hi := hb _ _ hr z hz
  rw [hdiff, iteratedFDeriv_sub_apply ((localSmooth A.closed f p i (hdB hz)).of_le
    (by simp)) ((localSmooth A.closed (u t) p i (hdB hz)).of_le (by simp))] at hi
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hi he

theorem ode {r : ℝ} (f : ℝ → ℂ) (c : ℂ)
    (hf : ∀ t, 0 < t → HasDerivAt f (-(r : ℂ) * f t) t)
    (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) (t : ℝ) (ht : 0 < t) :
    f t = (Real.exp (-t*r) : ℂ) * c := by
  let g := fun s => (Real.exp (s*r) : ℂ) * f s
  have hg (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt g 0 s := by
    convert! (((hasDerivAt_id' s).mul_const r).exp.ofReal_comp.mul (hf s hs)) using 1
    push_cast
    ring
  have he (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : g s = g t :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hg z hz).deriv) hs ht
  have hc' : Tendsto g (𝓝[>] 0) (𝓝 c) := by
    have hh : Continuous (fun s : ℝ => (Real.exp (s*r) : ℂ)) := by fun_prop
    simpa [g] using ((hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul hc)
  have eq : c = g t := tendsto_nhds_unique hc'
    (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (he s hs).symm))
  rw [eq, neg_mul, Real.exp_neg, Complex.ofReal_inv]
  exact (inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') _).symm


theorem metricExpansion (A : Data E) (p x : M) (u v : E.fiber x) :
    A.h.h x u v = ∑ i, E.coord p x u i * A.h.h x (basisField E p i x) v := by
  let F : E.fiber x →ₗ[ℂ] ℂ :=
    ⟨⟨fun w => A.h.h x w v, fun w z => A.h.add x w z v⟩, fun c w => A.h.linear x c w v⟩
  have he := (Module.Basis.ofEquivFun (E.coord p x)).sum_repr u
  simpa only [map_sum, map_smul, Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply,
    smul_eq_mul] using! (congrArg F he).symm

theorem domainOpen (hc : Closed M) (E : SmoothBundle M ℂ) (p : M) :
    IsOpen (Sobolev.domain E p univ) := by
  let c := openChart hc p
  exact c.isOpen_image_of_subset_source ((c.open_source.inter (E.opened p)).inter isOpen_univ)
    (fun _ h => h.1.1)

theorem timeColumn {u : ℝ → E.sections} (hc : Closed M) (hu : JointSmooth u)
    (p : M) (i : Fin E.rank) (t : ℝ) (ht : 0 < t) (x : M) (hx : x ∈ Sobolev.patch E p) :
    ContinuousAt (fun q : ℝ × M => deriv (fun r => E.coord p q.2 ((u r).val q.2) i) q.1)
      (t,x) := by
  let c := openChart hc p
  let G := fun z : ℝ × Sobolev.X M => localEntry (u z.1) p i z.2
  have hc' : ContinuousAt (fun q : ℝ × M => (q.1,c q.2)) (t,x) :=
    continuousAt_fst.prodMk ((c.continuousAt hx.1).comp continuousAt_snd)
  have hh : ContDiffAt ℝ ∞ G (t,c x) := (hu p i).contDiffAt
    ((isOpen_Ioi.prod (domainOpen hc E p)).mem_nhds ⟨ht, x, ⟨hx,trivial⟩, rfl⟩)
  have hv := (hh.continuousAt_fderiv (by simp)).comp (f := fun q : ℝ × M => (q.1,c q.2)) hc'
  refine (hv.clm_apply (continuousAt_const (y := (1,(0 : Sobolev.X M))))).congr ?_
  have ho : IsOpen (Ioi (0 : ℝ) ×ˢ Sobolev.patch E p) := isOpen_Ioi.prod
    (c.open_source.inter (E.opened p))
  filter_upwards [ho.mem_nhds (show (t,x) ∈ _ from ⟨ht,hx⟩)] with q hq
  have hd : ContDiffAt ℝ ∞ G (q.1,c q.2) := (hu p i).contDiffAt
    ((isOpen_Ioi.prod (domainOpen hc E p)).mem_nhds ⟨hq.1, q.2, ⟨hq.2,trivial⟩, rfl⟩)
  have hder := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 (c q.2)))
  have he : G ∘ (fun s : ℝ => (s,c q.2)) =
      (fun s => E.coord p q.2 ((u s).val q.2) i) := by
    funext s
    change E.coord p (c.symm (c q.2)) ((u s).val _) i = _
    rw [c.left_inv hq.2.1]
  rw [he] at hder
  exact hder.deriv.symm

theorem columnEquation {u : ℝ → E.sections} (hu : Solves A (fun t => (u t).val))
    (p x : M) (i : Fin E.rank) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => E.coord p x ((u r).val x) i)
      (-E.coord p x (L A (u t).val x) i) t := by
  have he (v : E.fiber x) : E.coord p x v i =
      ∑ j, E.coord x x v j * E.coord p x (basisField E x j x) i := by
    have h := congrArg (E.coord p x) ((Module.Basis.ofEquivFun (E.coord x x)).sum_repr v)
    simpa only [map_sum, map_smul, Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using! (congrFun h i).symm
  rw [funext (fun r => he ((u r).val x)), he (L A (u t).val x), ← Finset.sum_neg_distrib]
  simp only [← neg_mul]
  exact HasDerivAt.fun_sum fun j _ => ((hu t ht).2 x j).mul_const _

theorem timeMetric {u : ℝ → E.sections} (hu : Solves A (fun t => (u t).val))
    (v : E.sections) (x : M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => A.h.h x ((u r).val x) (v.val x))
      (-A.h.h x (L A (u t).val x) (v.val x)) t := by
  rw [funext (fun r => metricExpansion A x x ((u r).val x) (v.val x)),
    metricExpansion A x x (L A (u t).val x), ← Finset.sum_neg_distrib]
  simp only [← neg_mul]
  exact HasDerivAt.fun_sum fun j _ => ((hu t ht).2 x j).mul_const _

theorem timeMetricContinuous {u : ℝ → E.sections} (hj : JointSmooth u)
    (hu : Solves A (fun t => (u t).val)) (v : E.sections) :
    ContinuousOn (fun q : ℝ × M => -A.h.h q.2 (L A (u q.1).val q.2) (v.val q.2))
      (Ioi 0 ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  apply ContinuousAt.continuousWithinAt
  let F := fun i (q : ℝ × M) => deriv (fun r => E.coord x q.2 ((u r).val q.2) i) q.1 *
    A.h.h q.2 (basisField E x i q.2) (v.val q.2)
  have hc (i) : ContinuousAt (F i) (t,x) := by
    have hb : E.SectionOn (E.patch x) (basisField E x i) := by
      intro a l
      exact (E.transition a x _ l).mono fun _ h => ⟨h.2,h.1⟩
    have hv : E.SectionOn (E.patch x) v.val := fun a j =>
      (v.property a j).mono fun _ h => ⟨trivial,h.2⟩
    have hg := (A.h.smooth _ (E.opened x) _ _ hb hv).continuousOn.continuousAt
      ((E.opened x).mem_nhds (E.covers x))
    exact (timeColumn A.closed hj x i t ht x ⟨mem_extChartAt_source x,E.covers x⟩).mul
      (hg.comp (f := fun q : ℝ × M => q.2) (x := (t,x)) continuousAt_snd)
  have hh : ContinuousAt (fun q => ∑ i, F i q) (t,x) := tendsto_finsetSum _ fun i _ => (hc i).tendsto
  refine hh.congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds ht)] with q hq
  rw [metricExpansion A x, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    unfold F
    rw [(columnEquation hu x q.2 i (show 0 < q.1 from hq)).deriv, neg_mul]

attribute [local instance] baseMeas
local instance baseBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩
open private pairInt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatSpectrum

theorem timePair (W : Resolution Q P) {u : ℝ → E.sections} (hj : JointSmooth u)
    (hu : Solves A (fun t => (u t).val)) (v : E.sections) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => Sobolev.l2Pair μ.ν A.h univ (u r).val v.val)
      (-Sobolev.l2Pair μ.ν A.h univ (W.B.D (u t)).val v.val) t := by
  let _ : CompactSpace M := A.closed.1
  let _ := finiteDensity A.closed μ.ν
  let s := Icc (t/2) (t+1)
  have hs : s ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hp (r) (hr : r ∈ s) : 0 < r := lt_of_lt_of_le (by linarith : 0 < t/2) hr.1
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    ((timeMetricContinuous hj hu v).mono (Set.prod_mono (show s ⊆ Ioi 0 from fun r => hp r)
      (Set.Subset.refl _)))
  have hn := (pairInt A μ (W.B.D (u t)) v).neg.aestronglyMeasurable
  rw [W.B.value] at hn
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.ν.μ)
    (F := fun r x => A.h.h x ((u r).val x) (v.val x))
    (F' := fun r x => -A.h.h x (L A (u r).val x) (v.val x))
    hs (Eventually.of_forall fun r => (pairInt A μ (u r) v).aestronglyMeasurable)
    (pairInt A μ (u t) v) hn
    (ae_of_all _ fun x r hr => hC (r,x) ⟨hr,trivial⟩)
    (integrable_const C) (ae_of_all _ fun x r hr => timeMetric hu v x (hp r hr))
  simpa only [Sobolev.l2Pair, Measure.restrict_univ, integral_neg, W.B.value] using h.2

theorem uniqueness (W : Resolution Q P) (hd : Diagonalizes A μ Q P b e)
    (hr : ∀ j, Represents A μ (φ j).val (Q.dist (b j)).val)
    (ht : Dynamics b e T) (x : H) (u : ℝ → E.sections) (v : ℝ → H)
    (hj : JointSmooth u) (hu : Solves A (fun t => (u t).val))
    (hv : ∀ t, 0 < t → Represents A μ (u t).val (Q.dist (v t)).val)
    (hx : Tendsto v (𝓝[>] 0) (𝓝 x)) (t : ℝ) (h : 0 < t) : v t = T t x := by
  apply coords_ext b
  intro i
  rw [(ht.1 t h.le).2]
  apply ode (fun r => pairing (v r) (b i)) _ _ _ t h
  · intro r hr'
    have he := (hd.2.2 _ _).mp (W.smooth (u r)) i
    rw [(W.regular _ _).mp (hv r hr').2.2] at he
    have hm := Q.inner _ _ _ _
      (smoothRep (W.B.D (u r)) ((W.regular _ _).mpr rfl)) (hr i)
    have hh := timePair W hj hu (φ i) hr'
    rw [← hm, he, ← neg_mul] at hh
    exact hh.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hr'] with z hz using Q.inner _ _ _ _ (hv z hz) (hr i))
  · exact tendsto_const_nhds.inner hx

section Series
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {U B : Set X} {f : ι → X → Y}

def Majorized (f : ι → X → Y) (B : Set X) : Prop :=
  ∀ k : ℕ, ∃ v : ι → ℝ, Summable v ∧ ∀ i x, x ∈ B →
    ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v i

theorem localSeries (ho : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hm : ∀ x ∈ U, ∃ B ∈ 𝓝 x, Majorized f B) :
    ContDiffOn ℝ ∞ (fun x => ∑' i, f i x) U ∧
    ∀ k : ℕ, ∀ x ∈ U, iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x =
      ∑' i, iteratedFDeriv ℝ k (f i) x := by
  have hd (k : ℕ) (x) (hx : x ∈ U) : HasFDerivAt
      (fun y => ∑' i, iteratedFDeriv ℝ k (f i) y)
      (∑' i, fderiv ℝ (iteratedFDeriv ℝ k (f i)) x) x := by
    obtain ⟨B,hB,h⟩ := hm x hx
    obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (ho.mem_nhds hx))
    obtain ⟨v,hv,hv'⟩ := h (k+1)
    obtain ⟨w,hw,hw'⟩ := h k
    have hx' := Metric.mem_ball_self (x := x) he
    refine hasFDerivAt_tsum_of_isPreconnected (f := fun i => iteratedFDeriv ℝ k (f i))
      (f' := fun i => fderiv ℝ (iteratedFDeriv ℝ k (f i)))
      hv Metric.isOpen_ball (convex_ball x ε).isPreconnected ?_ ?_ hx'
      (.of_norm_bounded hw fun i => hw' i x (hε hx').1) hx'
    · intro i y hy
      exact (((hf i).contDiffAt (ho.mem_nhds (hε hy).2)).differentiableAt_iteratedFDeriv
        (m := k) (by exact_mod_cast ENat.natCast_lt_top k)).hasFDerivAt
    · intro i y hy
      simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
        using hv' i y (hε hy).1
  have eq (k : ℕ) (x) (hx : x ∈ U) : iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x =
      ∑' i, iteratedFDeriv ℝ k (f i) x := by
    induction k generalizing x with
    | zero =>
      simp_rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ X Y).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      have he : iteratedFDeriv ℝ k (fun y => ∑' i, f i y) =ᶠ[𝓝 x]
          fun y => ∑' i, iteratedFDeriv ℝ k (f i) y :=
        by filter_upwards [ho.mem_nhds hx] with y hy using ih y hy
      simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      rw [he.fderiv_eq, (hd k x hx).fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X)
        Y).symm.toContinuousLinearEquiv.map_tsum
  refine ⟨?_,eq⟩
  have hdiff (m : ℕ) : DifferentiableOn ℝ
      (iteratedFDerivWithin ℝ m (fun y => ∑' i, f i y) U) U := by
    refine DifferentiableOn.congr (f := fun y => ∑' i, iteratedFDeriv ℝ m (f i) y)
      (fun x hx => (hd m x hx).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [iteratedFDerivWithin_of_isOpen m ho hx, eq m x hx]
  exact (contDiffOn_iff_continuousOn_differentiableOn ho.uniqueDiffOn).mpr
    ⟨fun m _ => (hdiff m).continuousOn, fun m _ => hdiff m⟩

theorem uniformSeries (ho : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hm : ∀ x ∈ U, ∃ B ∈ 𝓝 x, Majorized f B)
    (hb : B ⊆ U) (h : Majorized f B) (k : ℕ) :
    TendstoUniformlyOn (fun F : Finset ι => iteratedFDeriv ℝ k (fun x => ∑ i ∈ F, f i x))
      (iteratedFDeriv ℝ k (fun x => ∑' i, f i x)) atTop B := by
  obtain ⟨v,hv,hv'⟩ := h k
  have ht := tendstoUniformlyOn_tsum hv hv'
  intro s hs
  filter_upwards [ht s hs] with F hF x hx
  rw [(localSeries ho hf hm).2 k x (hb hx), iteratedFDeriv_fun_sum_apply
    (fun i _ => ((hf i).contDiffAt (ho.mem_nhds (hb hx))).of_le (by simp))]
  exact hF x hx
end Series

section Growth
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U B : Set X} {ρ w : ι → ℝ} {f g : ι → X → ℂ}

def Bound (ρ w : ι → ℝ) (B : Set X) (u : ι → X → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ B → u i x ≤ C * ρ i ^ N * w i

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma boundSum {κ : Type} (s : Finset κ) (hr : ∀ i, 1 ≤ ρ i) (hw : ∀ i, 0 ≤ w i)
    {u : ι → X → ℝ} {v : κ → ι → X → ℝ} (hv : ∀ j, Bound ρ w B (v j))
    (h : ∀ i x, x ∈ B → u i x ≤ ∑ j ∈ s, v j i x) : Bound ρ w B u := by
  choose C N hc hn using hv
  refine ⟨∑ j ∈ s, C j, s.sup N, Finset.sum_nonneg (fun j _ => hc j), fun i x hx => ?_⟩
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (h i x hx).trans (Finset.sum_le_sum fun j hj => (hn j i x hx).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (hr i) (Finset.le_sup hj)) (hc j)) (hw i)

structure Growth (ρ w : ι → ℝ) (U B : Set X) (f : ι → X → ℂ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) U
  bound : ∀ k : ℕ, Bound ρ w B fun i x => ‖iteratedFDeriv ℝ k (f i) x‖

lemma Growth.mul (hf : Growth ρ w U B f) (hg : Growth ρ 1 U B g)
    (hr : ∀ i, 1 ≤ ρ i) (hw : ∀ i, 0 ≤ w i) (ho : IsOpen U) (hb : B ⊆ U) :
    Growth ρ w U B (fun i x => f i x * g i x) := by
  refine ⟨fun i => (hf.smooth i).mul (hg.smooth i), fun k => ?_⟩
  refine boundSum (Finset.range (k+1)) hr hw (v := fun j i x =>
    (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j (f i) x‖ * ‖iteratedFDeriv ℝ (k-j) (g i) x‖)
    ?_ ?_
  · intro j
    obtain ⟨C,N,hC,hf'⟩ := hf.bound j
    obtain ⟨D,L,hD,hg'⟩ := hg.bound (k-j)
    refine ⟨k.choose j * C * D,N+L,by positivity,fun i x hx => ?_⟩
    have hg'' := hg' i x hx
    simp only [Pi.one_apply, mul_one] at hg''
    calc
      _ ≤ (k.choose j : ℝ) * (C * ρ i ^ N * w i) * (D * ρ i ^ L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf' i x hx) (by positivity)) hg''
          (norm_nonneg _) (by have := hw i; have := hr i; positivity)
      _ = _ := by rw [pow_add]; ring
  · intro i x hx
    have h := norm_iteratedFDerivWithin_mul_le (hf.smooth i) (hg.smooth i) ho.uniqueDiffOn
      (hb hx) (n := k) (by simp)
    simpa only [iteratedFDerivWithin_of_isOpen _ ho (hb hx)] using h

lemma Growth.precomp (hf : Growth ρ w U B f) (ho : IsOpen U) (L : Y →L[ℝ] X)
    {V C : Set Y} (hv : MapsTo L V U) (hc : MapsTo L C B) (hb : B ⊆ U) :
    Growth ρ w V C (fun i => f i ∘ L) := by
  refine ⟨fun i => (hf.smooth i).comp L.contDiff.contDiffOn hv, fun k => ?_⟩
  obtain ⟨D,n,hD,h⟩ := hf.bound k
  refine ⟨D * ‖L‖^k,n,by positivity,fun i y hy => ?_⟩
  have ht := ho.preimage L.continuous
  have hx := hb (hc hy)
  dsimp only
  rw [← iteratedFDerivWithin_of_isOpen k ht (show y ∈ L ⁻¹' U from hx),
    L.iteratedFDerivWithin_comp_right (hf.smooth i) ho.uniqueDiffOn ht.uniqueDiffOn hx (by simp),
    iteratedFDerivWithin_of_isOpen k ho hx]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_right (h i _ (hc hy)) (by positivity)).trans_eq (by ring)


lemma growthSum {κ : Type} [Fintype κ] (hr : ∀ i, 1 ≤ ρ i) (ho : IsOpen U) (hb : B ⊆ U)
    {F : κ → ι → X → ℂ} (h : ∀ j, Growth ρ 1 U B (F j)) :
    Growth ρ 1 U B (fun i x => ∑ j, F j i x) := by
  refine ⟨fun i => ContDiffOn.sum fun j _ => (h j).smooth i, fun k => ?_⟩
  refine boundSum Finset.univ hr (fun i => zero_le_one)
    (v := fun j i x => ‖iteratedFDeriv ℝ k (F j i) x‖) (fun j => (h j).bound k) ?_
  intro i x hx
  rw [iteratedFDeriv_fun_sum_apply (fun j _ =>
    (((h j).smooth i).contDiffAt (ho.mem_nhds (hb hx))).of_le (by simp))]
  exact norm_sum_le _ _

lemma fixedGrowth {g : X → ℂ} (hg : ContDiffOn ℝ ∞ g U) (ho : IsOpen U)
    (hc : IsCompact B) (hb : B ⊆ U) : Growth ρ 1 U B (fun _ => g) := by
  refine ⟨fun _ => hg, fun k => ?_⟩
  have h : ContinuousOn (iteratedFDeriv ℝ k g) B := fun x hx =>
    (((hg.contDiffAt (ho.mem_nhds (hb hx))).differentiableAt_iteratedFDeriv
      (m := k) (by exact_mod_cast ENat.natCast_lt_top k)).continuousAt.continuousWithinAt)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn h
  exact ⟨max C 0,0,le_max_right _ _,fun i x hx => by simpa using (hC x hx).trans (le_max_left C 0)⟩

lemma Growth.conj (hf : Growth ρ w U B f) :
    Growth ρ w U B (fun i => Complex.conjLIE ∘ f i) := by
  refine ⟨fun i => Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hf.smooth i), fun k => ?_⟩
  simpa only [Bound, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left] using hf.bound k

lemma heatGrowth {a s r : ℝ} (hr : ∀ i, 1 ≤ e i + a) (_hs : 0 < s) :
    Growth (fun i => e i + a) (fun i => Real.exp (-s * e i)) (Ioi 0) (Icc s r)
      (fun i t => (Real.exp (-t * e i) : ℂ)) := by
  refine ⟨fun i => by fun_prop, fun k => ?_⟩
  refine ⟨(1 + |a|)^k * Real.exp ((r-s)*|a|), k, by positivity, fun i t ht => ?_⟩
  have hp : 0 < e i + a := zero_lt_one.trans_le (hr i)
  have hn : ‖-e i‖ ≤ (1 + |a|) * (e i + a) := by
    rw [norm_neg, Real.norm_eq_abs]
    have hz := mul_le_mul_of_nonneg_left (hr i) (abs_nonneg a)
    rw [abs_le]
    constructor <;> linarith [le_abs_self a,neg_le_abs a,hr i]
  have he : Real.exp (-e i * t) ≤ Real.exp ((r-s)*|a|) * Real.exp (-s * e i) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) hp.le, mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg a),
      mul_le_mul_of_nonneg_left (le_abs_self a) (sub_nonneg.mpr ht.1)]
  have heq : (fun t : ℝ => (Real.exp (-t * e i) : ℂ)) =
      Complex.ofRealLI ∘ (fun t => Real.exp (-e i * t)) := by
    funext z
    simp [mul_comm]
  dsimp only
  rw [heq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    (show ContDiff ℝ ∞ (fun t => Real.exp (-e i * t)) by fun_prop).contDiffAt (by simp),
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul, norm_mul,
    norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn k) he (Real.exp_pos _).le
    (by positivity)).trans_eq (by rw [mul_pow]; ring)

lemma Growth.majorized {a s : ℝ} {n : ℕ} (hs : 0 < s) (hr : ∀ i, 1 ≤ e i + a)
    (hsum : Summable fun i => ((e i + a)^n)⁻¹)
    (hf : Growth (fun i => e i + a) (fun i => Real.exp (-s * e i)) U B f) :
    Majorized f B := by
  intro k
  obtain ⟨C,N,_,h⟩ := hf.bound k
  refine ⟨_,(expSummable e hs hr hsum N).mul_left C,fun i x hx => (h i x hx).trans_eq ?_⟩
  ring
end Growth

theorem spatialGrowth {a : ℝ} (hc : Closed M) (hs : Estimates e φ a)
    (p : M) (i : Fin E.rank) {B : Set (Sobolev.X M)}
    (hb : IsCompact B) (hd : B ⊆ Sobolev.domain E p univ) :
    Growth (fun l => e l + a) 1 (Sobolev.domain E p univ) B
      (fun l => localEntry (φ l) p i) := by
  refine ⟨fun l x hx => (localSmooth hc _ _ _ hx).contDiffWithinAt,fun k => ?_⟩
  obtain ⟨C,N,hC,h⟩ := hs.2.2 p i B hb hd k
  exact ⟨C,N,hC.le,fun l z hz => by simpa using h l z hz⟩

def dualEntry (A : Data E) (v : E.sections) (p : M) (j : Fin E.rank) (z : Sobolev.X M) :=
  let y := (Sobolev.chart p).symm z
  A.h.h y (basisField E p j y) (v.val y)

theorem dualGrowth (A : Data E) {a : ℝ} (hs : Estimates e φ a)
    (p : M) (j : Fin E.rank) {B : Set (Sobolev.X M)}
    (hb : IsCompact B) (hd : B ⊆ Sobolev.domain E p univ) :
    Growth (fun l => e l + a) 1 (Sobolev.domain E p univ) B
      (fun l => dualEntry A (φ l) p j) := by
  let G := fun i (z : Sobolev.X M) =>
    let y := (Sobolev.chart p).symm z
    A.h.h y (basisField E p i y) (basisField E p j y)
  have he : (fun l => dualEntry A (φ l) p j) = fun l => Complex.conjLIE ∘
      (fun z => ∑ i, localEntry (φ l) p i z * G i z) := by
    funext l z
    unfold dualEntry
    dsimp only [Function.comp_apply, G, localEntry]
    rw [A.h.hermitian, metricExpansion A p]
    rfl
  have hsm (i) : ContDiffOn ℝ ∞ (G i) (Sobolev.domain E p univ) := by
    have hb' (k) : E.SectionOn (E.patch p) (basisField E p k) :=
      fun q l => (E.transition q p _ l).mono fun _ h => ⟨h.2,h.1⟩
    have hh := (contMDiffOn_iff.mp (A.h.smooth _ (E.opened p) _ _ (hb' i) (hb' j))).2 p (0 : ℂ)
    rw [extChartAt_model_space_eq_id] at hh
    apply hh.mono
    rintro z ⟨x,hx,rfl⟩
    refine ⟨(Sobolev.chart p).map_source hx.1.1, ?_,trivial⟩
    change (Sobolev.chart p).symm (Sobolev.chart p x) ∈ E.patch p
    rw [(Sobolev.chart p).left_inv hx.1.1]; exact hx.1.2
  rw [he]
  apply Growth.conj
  refine growthSum hs.1 (domainOpen A.closed E p) hd
    (F := fun i l z => localEntry (φ l) p i z * G i z) fun i => ?_
  exact (spatialGrowth e A.closed hs p i hb hd).mul
    (fixedGrowth (hsm i) (domainOpen A.closed E p) hb hd) hs.1 (fun _ => zero_le_one)
    (domainOpen A.closed E p) hd

abbrev Region (E : SmoothBundle M ℂ) (p q : M) :=
  Ioi (0 : ℝ) ×ˢ Sobolev.domain E p univ ×ˢ Sobolev.domain E q univ

theorem kernelGrowth (A : Data E) {a s r : ℝ} (hs : Estimates e φ a)
    (p q : M) (i j : Fin E.rank) (ht : 0 < s)
    {B C : Set (Sobolev.X M)} (hb : IsCompact B) (hd : B ⊆ Sobolev.domain E p univ)
    (hc : IsCompact C) (he : C ⊆ Sobolev.domain E q univ) :
    Growth (fun l => e l + a) (fun l => Real.exp (-s * e l)) (Region E p q)
      (Icc s r ×ˢ B ×ˢ C) (fun l => entry (term A e φ l) p q i j) := by
  let fst := ContinuousLinearMap.fst ℝ ℝ (Sobolev.X M × Sobolev.X M)
  let snd := ContinuousLinearMap.snd ℝ ℝ (Sobolev.X M × Sobolev.X M)
  let X := (ContinuousLinearMap.fst ℝ (Sobolev.X M) (Sobolev.X M)).comp snd
  let Y := (ContinuousLinearMap.snd ℝ (Sobolev.X M) (Sobolev.X M)).comp snd
  let U := Region E p q
  let D := Icc s r ×ˢ B ×ˢ C
  have hst : Icc s r ⊆ Ioi 0 := fun _ h => ht.trans_le h.1
  have ho : IsOpen U := isOpen_Ioi.prod ((domainOpen A.closed E p).prod (domainOpen A.closed E q))
  have hD : D ⊆ U := Set.prod_mono hst (Set.prod_mono hd he)
  have h1 := (heatGrowth e hs.1 ht).precomp isOpen_Ioi fst (V := U) (C := D)
    (fun _ h => h.1) (fun _ h => h.1) hst
  have h2 := (dualGrowth e A hs q j hc he).precomp (domainOpen A.closed E q) Y
    (V := U) (C := D) (fun _ h => h.2.2) (fun _ h => h.2.2) he
  have h3 := (spatialGrowth e A.closed hs p i hb hd).precomp (domainOpen A.closed E p) X
    (V := U) (C := D) (fun _ h => h.2.1) (fun _ h => h.2.1) hd
  have h := h1.mul (h2.mul h3 hs.1 (fun _ => zero_le_one) ho hD)
    hs.1 (fun _ => (Real.exp_pos _).le) ho hD
  convert! h using 1
  funext l z
  simp only [entry, term, LinearMap.smul_apply, LinearMap.smulRight_apply, map_smul,
    Pi.smul_apply, smul_eq_mul]
  rfl

theorem kernelMajorant (A : Data E) {a : ℝ} (hs : Estimates e φ a)
    (p q : M) (i j : Fin E.rank) (z : SpaceTime M) (hz : z ∈ Region E p q) :
    ∃ D ∈ 𝓝 z, Majorized (fun l => entry (term A e φ l) p q i j) D := by
  obtain ⟨B,hb,hd,hB⟩ := local_compact_nhds ((domainOpen A.closed E p).mem_nhds hz.2.1)
  obtain ⟨C,hc,he,hC⟩ := local_compact_nhds ((domainOpen A.closed E q).mem_nhds hz.2.2)
  have ht : 0 < z.1 := hz.1
  refine ⟨Icc (z.1/2) (z.1+1) ×ˢ B ×ˢ C, prod_mem_nhds
    (Icc_mem_nhds (by linarith) (by linarith)) (prod_mem_nhds hb hc), ?_⟩
  exact (kernelGrowth e A hs p q i j (half_pos ht) hB hd hC he).majorized e (half_pos ht)
    hs.1 (hs.2.1 (M.dim+1) (by omega))

theorem kernelSummable (A : Data E) {a : ℝ} (hs : Estimates e φ a)
    {t : ℝ} (ht : 0 < t) (x y : M) (v : E.fiber y) :
    Summable (fun l => E.coord x x (term A e φ l t x y v)) := by
  have h (j : Fin E.rank) : Summable fun l =>
      E.coord x x (term A e φ l t x y (basisField E y j y)) := by
    apply Pi.summable.mpr
    intro i
    have hx (p : M) : Sobolev.chart p p ∈ Sobolev.domain E p univ :=
      ⟨p,⟨⟨mem_extChartAt_source p,E.covers p⟩,trivial⟩,rfl⟩
    let z := (t, Sobolev.chart x x, Sobolev.chart y y)
    obtain ⟨D,hD,h⟩ := kernelMajorant e A hs x y i j z ⟨ht,hx x,hx y⟩
    obtain ⟨u,hu,hb⟩ := h 0
    refine .of_norm_bounded hu ?_
    intro l
    have he := hb l z (mem_of_mem_nhds hD)
    rw [norm_iteratedFDeriv_zero] at he
    simp only [entry, z, Sobolev.chart] at he
    rw [extChartAt_to_inv x, extChartAt_to_inv y] at he
    exact he
  have he : v = ∑ j, E.coord y y v j • basisField E y j y := by
    simpa only [Module.Basis.coe_ofEquivFun,Module.Basis.ofEquivFun_repr_apply] using!
      ((Module.Basis.ofEquivFun (E.coord y y)).sum_repr v).symm
  rw [he]
  simp only [map_sum, map_smul]
  exact summable_sum fun j _ => (h j).const_smul _

def seriesKernel (A : Data E) {a : ℝ} (hs : Estimates e φ a) : Kernel E := fun t x y =>
  if ht : 0 < t then
    (E.coord x x).symm.toLinearMap.comp
      (show E.fiber y →ₗ[ℂ] (Fin E.rank → ℂ) from
        { toFun := fun v => ∑' l, E.coord x x (term A e φ l t x y v)
          map_add' := fun v w => by
            simp only [map_add]
            exact (kernelSummable e A hs ht x y v).tsum_add (kernelSummable e A hs ht x y w)
          map_smul' := fun c v => by
            simp only [map_smul, RingHom.id_apply]
            exact (kernelSummable e A hs ht x y v).tsum_const_smul c })
  else 0

theorem kernelWeak (A : Data E) {a : ℝ} (hs : Estimates e φ a) {t : ℝ} (ht : 0 < t)
    (x y : M) (v : E.fiber y) (F : Module.Dual ℂ (E.fiber x)) :
    HasSum (fun l => F (term A e φ l t x y v)) (F (seriesKernel e A hs t x y v)) := by
  let L := (F.comp (E.coord x x).symm.toLinearMap).toContinuousLinearMap
  have h := (kernelSummable e A hs ht x y v).hasSum.mapL L
  simp only [seriesKernel, dite_eq_left ht, LinearMap.comp_apply, LinearEquiv.coe_coe]
  simpa only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using! h

theorem kernelLimit (A : Data E) {a : ℝ} (hs : Estimates e φ a) :
    SmoothLimit atTop (fun F : Finset ι => ∑ l ∈ F, term A e φ l) (seriesKernel e A hs) := by
  have ho (p q : M) : IsOpen (Region E p q) :=
    isOpen_Ioi.prod ((domainOpen A.closed E p).prod (domainOpen A.closed E q))
  have hf (p q : M) (i j : Fin E.rank) (l) :
      ContDiffOn ℝ ∞ (entry (term A e φ l) p q i j) (Region E p q) :=
    (kernelGrowth e A hs p q i j (r := 1) zero_lt_one isCompact_empty (empty_subset _)
      isCompact_empty (empty_subset _)).smooth l
  have he (p q : M) (i j : Fin E.rank) :
      EqOn (entry (seriesKernel e A hs) p q i j)
        (fun z => ∑' l, entry (term A e φ l) p q i j z) (Region E p q) := by
    intro z hz
    let x := (Sobolev.chart p).symm z.2.1
    let y := (Sobolev.chart q).symm z.2.2
    let F := (LinearMap.proj i).comp (E.coord p x).toLinearMap
    exact (kernelWeak e A hs (show 0 < z.1 from hz.1) x y (basisField E q j y) F).tsum_eq.symm
  have hp (p q : M) (i j : Fin E.rank) (s : Finset ι) :
      entry (∑ l ∈ s, term A e φ l) p q i j =
        fun z => ∑ l ∈ s, entry (term A e φ l) p q i j z := by
    funext z
    simp only [entry, Finset.sum_apply, LinearMap.sum_apply, map_sum]
  refine ⟨fun p q i j => (localSeries (ho p q) (hf p q i j)
    (kernelMajorant e A hs p q i j)).1.congr (he p q i j), ?_, ?_⟩
  · intro s p q i j
    rw [hp]
    exact ContDiffOn.sum fun l _ => hf p q i j l
  intro p q i j s r ht _ B C hb hd hc hh k
  have hsub : Icc s r ×ˢ B ×ˢ C ⊆ Region E p q :=
    Set.prod_mono (fun _ h => ht.trans_le h.1) (Set.prod_mono hd hh)
  have hm := (kernelGrowth e A hs p q i j (r := r) ht hb hd hc hh).majorized e ht
    hs.1 (hs.2.1 (M.dim+1) (by omega))
  simp_rw [hp]
  refine (uniformSeries (ho p q) (hf p q i j) (kernelMajorant e A hs p q i j)
    hsub hm k).congr_right ?_
  intro z hz
  have heq : entry (seriesKernel e A hs) p q i j =ᶠ[𝓝 z]
      fun w => ∑' l, entry (term A e φ l) p q i j w := by
    filter_upwards [(ho p q).mem_nhds (hsub hz)] with w hw using he p q i j hw
  exact (heq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds.symm

open scoped ComplexConjugate
open private metricNonneg from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatSpectrum

lemma pairBound (A : Data E) (x : M) (u v : E.fiber x) :
    ‖A.h.h x u v‖ ≤ (A.h.h x u u).re + (A.h.h x v v).re := by
  let z := A.h.h x u v
  have hu := metricNonneg A.h x u
  have hv := metricNonneg A.h x v
  by_cases hz : z = 0
  · exact (show ‖z‖ ≤ _ by rw [hz, norm_zero]; exact add_nonneg hu hv)
  let c := -(‖z‖ : ℂ)⁻¹ * z
  have hc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn : ‖c‖ = 1 := by
      simp [c, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    simp [hn]
  have he : c * conj z = -(‖z‖ : ℂ) := by
    unfold c
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
      neg_mul, sq, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
  have he' : conj c * z = -(‖z‖ : ℂ) := by simpa using congrArg (starRingEnd ℂ) he
  have add (w a b : E.fiber x) : A.h.h x w (a+b) = A.h.h x w a + A.h.h x w b := by
    rw [A.h.hermitian, A.h.add, star_add, ← A.h.hermitian, ← A.h.hermitian]
  have mul (w : E.fiber x) : A.h.h x w (c • v) = conj c * A.h.h x w v := by
    rw [A.h.hermitian, A.h.linear, star_mul, ← A.h.hermitian, mul_comm]
    rfl
  have h := metricNonneg A.h x (u + c • v)
  have hsym : A.h.h x v u = conj z := A.h.hermitian x u v
  rw [A.h.add, add, add, A.h.linear, A.h.linear, mul, mul, ← mul_assoc, hc, one_mul,
    hsym, he, show A.h.h x u v = z from rfl, he'] at h
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h
  change ‖z‖ ≤ _
  linarith

lemma pairMeasurable {u : Sobolev.Field E} (hm : Sobolev.MeasSection μ.ν univ u)
    (v : E.sections) : AEStronglyMeasurable (fun y => A.h.h y (u y) (v.val y)) μ.ν.μ := by
  let _ : CompactSpace M := A.closed.1
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover E.patch E.opened
    (fun x _ => mem_iUnion.mpr ⟨x,E.covers x⟩)
  have he : (⋃ p : ↥s, E.patch p.val) = univ := by
    rw [iUnion_subtype]
    exact Set.eq_univ_of_univ_subset hs
  rw [← Measure.restrict_univ (μ := μ.ν.μ), ← he]
  apply AEStronglyMeasurable.iUnion
  intro p
  have hc (i) : ContinuousOn (fun x => A.h.h x (basisField E p i x) (v.val x)) (E.patch p) :=
    (A.h.smooth _ (E.opened p) _ _ (fun a j =>
      (E.transition a p _ j).mono fun _ h => ⟨h.2,h.1⟩)
      (fun a j => (v.property a j).mono fun _ h => ⟨trivial,h.2⟩)).continuousOn
  rw [funext (fun y => metricExpansion A p y (u y) (v.val y))]
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  exact (show AEStronglyMeasurable (fun x => E.coord p x (u x) i) (μ.ν.μ.restrict (E.patch p))
    by simpa using hm p i).mul ((hc i).aestronglyMeasurable (E.opened p).measurableSet)


lemma integrableSeries {α : Type} [MeasurableSpace α] {ν : Measure α} [Countable ι]
    {f : ι → α → ℂ} (hi : ∀ i, Integrable (f i) ν)
    (hs : Summable fun i => ∫ x, ‖f i x‖ ∂ν) :
    Integrable (fun x => ∑' i, f i x) ν := by
  refine ⟨AEStronglyMeasurable.tsum (fun i => (hi i).1), hasFiniteIntegral_iff_enorm.mpr ?_⟩
  refine lt_of_le_of_lt (lintegral_mono (fun x => enorm_tsum_le_tsum_enorm
    (f := fun i => f i x))) ?_
  rw [lintegral_tsum (fun i => (hi i).1.enorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun x => norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

lemma actionIntegrals [Countable ι] {u : Sobolev.Field E} {x : H}
    (hu : Represents A μ u (Q.dist x).val)
    (hr : ∀ l, Represents A μ (φ l).val (Q.dist (b l)).val)
    {a : ℝ} (hs : Estimates e φ a) {t : ℝ} (ht : 0 < t)
    (p : M) (i : Fin E.rank) :
    Integrable (fun y => E.coord p p (seriesKernel e A hs t p y (u y)) i) μ.ν.μ ∧
    HasSum (fun l => (Real.exp (-t * e l) : ℂ) * E.coord p p ((φ l).val p) i * pairing x (b l))
      (∫ y, E.coord p p (seriesKernel e A hs t p y (u y)) i ∂μ.ν.μ) := by
  let g := fun l y => A.h.h y (u y) ((φ l).val y)
  let d := fun y => (A.h.h y (u y) (u y)).re
  let r := fun l y => (A.h.h y ((φ l).val y) ((φ l).val y)).re
  have hd : Integrable d μ.ν.μ := by
    have h := hu.2.1.integrable_sq
    rw [Measure.restrict_univ] at h
    convert! h using 1
    funext y
    exact (Real.sq_sqrt (metricNonneg A.h y (u y))).symm
  have hri (l) : Integrable (r l) μ.ν.μ := (pairInt A μ (φ l) (φ l)).re
  have hgg (l) : Integrable (g l) μ.ν.μ :=
    (hd.add (hri l)).mono' (pairMeasurable hu.1 (φ l)) (ae_of_all _ fun _ => pairBound A _ _ _)
  have hb (l) : (∫ y, ‖g l y‖ ∂μ.ν.μ) ≤ (∫ y, d y ∂μ.ν.μ) + 1 := by
    have hr' : ∫ y, r l y ∂μ.ν.μ = 1 := by
      have h := Q.inner _ _ _ _ (hr l) (hr l)
      simp only [Sobolev.l2Pair, Measure.restrict_univ, pairing, inner_self_eq_norm_sq_to_K,
        b.orthonormal.norm_eq_one] at h
      simpa [r, ← h] using integral_re (pairInt A μ (φ l) (φ l))
    rw [← hr', ← integral_add hd (hri l)]
    exact integral_mono (hgg l).norm (hd.add (hri l)) fun y => pairBound A y _ _
  let c := fun l => (Real.exp (-t * e l) : ℂ) * E.coord p p ((φ l).val p) i
  have hc : Summable fun l => ‖c l‖ := by
    have hz : Sobolev.chart p p ∈ Sobolev.domain E p univ :=
      ⟨p,⟨⟨mem_extChartAt_source p,E.covers p⟩,trivial⟩,rfl⟩
    obtain ⟨C,N,_,h⟩ := hs.2.2 p i _ isCompact_singleton (singleton_subset_iff.mpr hz) 0
    refine Summable.of_nonneg_of_le (fun l => norm_nonneg _) ?_
      ((expSummable e ht hs.1 (hs.2.1 (M.dim+1) (by omega)) N).mul_left C)
    intro l
    have h' := h l _ (mem_singleton _)
    rw [norm_iteratedFDeriv_zero,localEntry] at h'
    simp only [Sobolev.chart] at h'
    rw [extChartAt_to_inv p] at h'
    unfold c
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
  have he : (fun y => E.coord p p (seriesKernel e A hs t p y (u y)) i) =
      fun y => ∑' l, c l * g l y := by
    funext y
    have h := kernelWeak e A hs ht p y (u y) ((LinearMap.proj i).comp (E.coord p p).toLinearMap)
    rw [← show (∑' l, E.coord p p (term A e φ l t p y (u y)) i) = E.coord p p (seriesKernel e A hs t p y (u y)) i from h.tsum_eq]
    apply tsum_congr
    intro l
    simp only [term,LinearMap.smul_apply,LinearMap.smulRight_apply,map_smul,Pi.smul_apply,
      smul_eq_mul,c,g]
    rw [mul_assoc, mul_comm (E.coord _ _ _ _)]
    rfl
  have hi (l) := (hgg l).const_mul (c l)
  have hn : Summable fun l => ∫ y, ‖c l * g l y‖ ∂μ.ν.μ := by
    refine Summable.of_nonneg_of_le (fun l => integral_nonneg fun _ => norm_nonneg _)
      ?_ (hc.mul_right ((∫ y, d y ∂μ.ν.μ) + 1))
    intro l
    simp only [norm_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb l) (norm_nonneg _)
  have hpair (l) : ∫ y, g l y ∂μ.ν.μ = pairing x (b l) := by
    simpa [g, Sobolev.l2Pair] using (Q.inner _ _ _ _ hu (hr l)).symm
  rw [he]
  refine ⟨integrableSeries hi hn, ?_⟩
  simpa only [integral_const_mul,hpair] using hasSum_integral_of_summable_integral_norm hi hn

theorem smoothExpansion (W : Resolution Q P) (hd : Diagonalizes A μ Q P b e)
    (hr : ∀ j, Represents A μ (φ j).val (Q.dist (b j)).val)
    {a : ℝ} (ha : Shift A a) (hl : ∀ i, 1 ≤ e i + a)
    (f : E.sections) (p : M) (i : Fin E.rank) {z} (hz : z ∈ Sobolev.domain E p univ) :
    HasSum (fun l => pairing (W.j f) (b l) * localEntry (φ l) p i z) (localEntry f p i z) := by
  classical
  obtain ⟨R,_,_,_,hg⟩ := W.inverse a ha
  obtain ⟨m,hm⟩ := exists_nat_gt ((0 : ℝ) + M.dim / 2)
  obtain ⟨X⟩ := model_exists (d := μ.d) A.closed P (2 * (m : ℝ))
  obtain ⟨C,hC,hb⟩ := localBounds A μ P _ X 0 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
    p i _ isCompact_singleton (singleton_subset_iff.mpr hz)
  obtain ⟨S,hs⟩ := W.liftBounded (by positivity) X (R^m) (W.inversePowerMem hg m)
  obtain ⟨y,hy⟩ := inverseRange W hg m f
  have he (l) : Graph A μ Q P (b l) ((e l : ℂ) • b l) := by
    apply (hd.2.2 _ _).mpr
    intro j
    unfold pairing
    rw [inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : j = l <;> simp [h]
  have hp (m : ℕ) (l) :
      pairing y (b l) = ((e l + a : ℝ) : ℂ)^m * pairing ((R^m) y) (b l) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' R, mul_apply_eq_comp, pow_succ, mul_assoc, ← inverseCoeff b e hd hg, ← ih]
  let F := fun s : Finset ι => ∑ l ∈ s, pairing (W.j f) (b l) • φ l
  have hF (s : Finset ι) : (R^m) (∑ l ∈ s, b.repr y l • b l) = W.j (F s) := by
    unfold F
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hn := pow_ne_zero m (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (hl l)).ne')
    rw [map_smul,map_smul,Resolution.powerOnEigen hg (he l) (hl l), b.repr_apply_apply,
      (W.regular _ _).mp (hr l).2.2]
    change pairing y (b l) • _ = _
    rw [hp m l,hy,smul_smul,mul_comm _ (pairing _ _),mul_assoc,mul_inv_cancel₀ hn,mul_one]
  let v := fun s : Finset ι => y - ∑ l ∈ s, b.repr y l • b l
  have hv : Tendsto (fun s => C * ‖S (v s)‖) atTop (𝓝 0) := by
    have h := S.continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := y)).sub (b.hasSum_repr y))
    simpa [Function.comp_def, v] using h.norm.const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hv.eventually (gt_mem_nhds hε)] with s hε'
  have hreg : Regular μ.ν (f - F s).val (X.e.symm (S (v s))).val := by
    unfold v
    rw [hs, map_sub, hy, hF, W.regular, map_sub]
  have h := hb _ _ hreg z (mem_singleton _)
  rw [norm_iteratedFDeriv_zero] at h
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt h hε')
  simp only [localEntry, F, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_sub, map_sum, map_smul, smul_eq_mul]

theorem evalSeries (W : Resolution Q P) (hd : Diagonalizes A μ Q P b e)
    (hr : ∀ j, Represents A μ (φ j).val (Q.dist (b j)).val)
    {a : ℝ} (ha : Shift A a) (hl : ∀ i, 1 ≤ e i + a) (ht : Dynamics b e T)
    {x : H} {t : ℝ} (h : 0 < t) {f : E.sections}
    (hf : Represents A μ f.val (Q.dist (T t x)).val)
    (p : M) (i : Fin E.rank) :
    HasSum (fun l => (Real.exp (-t * e l) : ℂ) * E.coord p p ((φ l).val p) i * pairing x (b l))
      (E.coord p p (f.val p) i) := by
  have hz : Sobolev.chart p p ∈ Sobolev.domain E p univ :=
    ⟨p,⟨⟨mem_extChartAt_source p,E.covers p⟩,trivial⟩,rfl⟩
  have hh := smoothExpansion b e W hd hr ha hl f p i hz
  simp only [localEntry, Sobolev.chart, (W.regular _ _).mp hf.2.2, (ht.1 t h.le).2] at hh
  rw [extChartAt_to_inv p] at hh
  convert! hh using 1
  funext l
  ring

theorem action [Countable ι] (W : Resolution Q P) (hd : Diagonalizes A μ Q P b e)
    (hr : ∀ j, Represents A μ (φ j).val (Q.dist (b j)).val)
    {a : ℝ} (ha : Shift A a) (hs : Estimates e φ a) (ht : Dynamics b e T) :
    IsKernel A μ Q T (seriesKernel e A hs) := by
  refine ⟨(kernelLimit e A hs).1,?_⟩
  intro t h x u hu
  obtain ⟨f,hf⟩ := smoothImage b e W hd ht ha hs h x
  refine ⟨f.val,?_,hf⟩
  intro p F
  let K := seriesKernel e A hs
  have hF (v : E.fiber p) : F v = ∑ i, F (basisField E p i p) * E.coord p p v i := by
    have he := congrArg F ((Module.Basis.ofEquivFun (E.coord p p)).sum_repr v)
    simpa only [Module.Basis.coe_ofEquivFun,Module.Basis.ofEquivFun_repr_apply,
      map_sum,map_smul,smul_eq_mul,basisField,mul_comm] using! he.symm
  have hi (i) := actionIntegrals b e hu hr hs h p i
  have hh (i : Fin E.rank) (_ : i ∈ Finset.univ) :
      Integrable (fun y => F (basisField E p i p) * E.coord p p (K t p y (u y)) i) μ.ν.μ :=
    (hi i).1.const_mul _
  rw [funext (fun y => hF (K t p y (u y))),hF (f.val p)]
  refine ⟨integrable_finsetSum _ hh, ?_⟩
  rw [integral_finsetSum _ hh]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_const_mul, (evalSeries b e W hd hr ha hs.1 ht h hf p i).unique (hi i).2]

section Solutions
variable {a : ℝ}

def solutionEntry (x : H) (φ : ι → E.sections) (p : M) (i : Fin E.rank)
    (l : ι) (z : ℝ × Sobolev.X M) :=
  (Real.exp (-z.1 * e l) : ℂ) * (localEntry (φ l) p i z.2 * pairing x (b l))

omit [CompleteSpace H] in
theorem solutionGrowth (hc : Closed M) (hs : Estimates e φ a)
    (x : H) (p : M) (i : Fin E.rank) {s r : ℝ} (ht : 0 < s)
    {B : Set (Sobolev.X M)} (hb : IsCompact B) (hd : B ⊆ Sobolev.domain E p univ) :
    Growth (fun l => e l + a) (fun l => Real.exp (-s * e l))
      (Ioi 0 ×ˢ Sobolev.domain E p univ) (Icc s r ×ˢ B) (solutionEntry b e x φ p i) := by
  let V := Ioi (0 : ℝ) ×ˢ Sobolev.domain E p univ
  let C := Icc s r ×ˢ B
  have hst : Icc s r ⊆ Ioi 0 := fun _ h => ht.trans_le h.1
  have ho : IsOpen V := isOpen_Ioi.prod (domainOpen hc E p)
  have hC : C ⊆ V := prod_mono hst hd
  have h1 := (heatGrowth e hs.1 ht).precomp isOpen_Ioi (ContinuousLinearMap.fst ℝ ℝ (Sobolev.X M))
    (V := V) (C := C) (fun _ h => h.1) (fun _ h => h.1) hst
  have h2 := (spatialGrowth e hc hs p i hb hd).precomp (domainOpen hc E p)
    (ContinuousLinearMap.snd ℝ ℝ (Sobolev.X M)) (V := V) (C := C) (fun _ h => h.2)
      (fun _ h => h.2) hd
  have h3 : Growth (fun l => e l + a) 1 V C (fun l _ => pairing x (b l)) := by
    refine ⟨fun l => contDiffOn_const, fun k => ⟨‖x‖,0,norm_nonneg _,fun l z _ => ?_⟩⟩
    cases k with
    | zero =>
      simpa [pairing,b.orthonormal.norm_eq_one] using norm_inner_le_norm (𝕜 := ℂ) (b l) x
    | succ k => simp [iteratedFDeriv_succ_const]
  exact h1.mul (h2.mul h3 hs.1 (fun _ => zero_le_one) ho hC) hs.1
    (fun _ => (Real.exp_pos _).le) ho hC


theorem timeSeries {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set (ℝ × X)} (ho : IsOpen U) {F : ι → ℝ × X → ℂ}
    (hf : ∀ l, ContDiffOn ℝ ∞ (F l) U) (hm : ∀ z ∈ U, ∃ B ∈ 𝓝 z, Majorized F B)
    {G : ℝ × X → ℂ} (he : EqOn G (fun z => ∑' l, F l z) U)
    {t : ℝ} {z : X} (hz : (t,z) ∈ U) {d : ι → ℂ} {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun r => F l (r,z)) (d l) t) (hs : HasSum d c) :
    HasDerivAt (fun r => G (r,z)) c t := by
  have hh := localSeries ho hf hm
  have hG := (hh.1.congr he).contDiffAt (ho.mem_nhds hz)
  have hg := (hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
  obtain ⟨B,hB,h⟩ := hm (t,z) hz
  obtain ⟨v,hv,hv'⟩ := h 1
  have hsum : Summable fun i => iteratedFDeriv ℝ 1 (F i) (t,z) :=
    .of_norm_bounded hv fun i => hv' i _ (mem_of_mem_nhds hB)
  have heq : G =ᶠ[𝓝 (t,z)] fun y => ∑' i, F i y := by
    filter_upwards [ho.mem_nhds hz] with y hy using he hy
  have hsum' := hsum.hasSum
  rw [← hh.2 1 _ hz, ← (heq.iteratedFDeriv (𝕜 := ℝ) 1).eq_of_nhds] at hsum'
  have hder := hsum'.mapL (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × X) ℂ
    (fun _ => (1,0)))
  change HasSum (fun i => iteratedFDeriv ℝ 1 (F i) (t,z) (fun _ => (1,0)))
    (iteratedFDeriv ℝ 1 G (t,z) (fun _ => (1,0))) at hder
  simp only [iteratedFDeriv_one_apply] at hder
  have hval (i) : fderiv ℝ (F i) (t,z) (1,0) = d i :=
    (((hf i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
      |>.unique (hd i)
  simp_rw [hval] at hder
  rw [← hder.unique hs]
  exact hg

theorem solution (W : Resolution Q P) (hd : Diagonalizes A μ Q P b e)
    (hr : ∀ j, Represents A μ (φ j).val (Q.dist (b j)).val)
    (ha : Shift A a) (hs : Estimates e φ a) (ht : Dynamics b e T)
    {x : H} {u : ℝ → E.sections}
    (hu : ∀ t, 0 < t → Represents A μ (u t).val (Q.dist (T t x)).val) :
    JointSmooth u ∧ Solves A (fun t => (u t).val) := by
  let U := fun p => Ioi (0 : ℝ) ×ˢ Sobolev.domain E p univ
  let F := solutionEntry b e x φ
  let G := fun p i (z : ℝ × Sobolev.X M) => localEntry (u z.1) p i z.2
  have ho (p) : IsOpen (U p) := isOpen_Ioi.prod (domainOpen A.closed E p)
  have hf (p i l) : ContDiffOn ℝ ∞ (F p i l) (U p) :=
    (solutionGrowth b e A.closed hs x p i (r := 1) zero_lt_one isCompact_empty
      (empty_subset _)).smooth l
  have hm (p i) (z) (hz : z ∈ U p) : ∃ B ∈ 𝓝 z, Majorized (F p i) B := by
    obtain ⟨B,hb,hd',hB⟩ := local_compact_nhds ((domainOpen A.closed E p).mem_nhds hz.2)
    have h : 0 < z.1 := hz.1
    refine ⟨Icc (z.1/2) (z.1+1) ×ˢ B, prod_mem_nhds
      (Icc_mem_nhds (by linarith) (by linarith)) hb, ?_⟩
    exact (solutionGrowth b e A.closed hs x p i (half_pos h) hB hd').majorized e (half_pos h)
      hs.1 (hs.2.1 (M.dim+1) (by omega))
  have he (p i) : EqOn (G p i) (fun z => ∑' l, F p i l z) (U p) := by
    intro z hz
    have hh := smoothExpansion b e W hd hr ha hs.1 (u z.1) p i hz.2
    rw [(W.regular _ _).mp (hu _ hz.1).2.2] at hh
    refine hh.tsum_eq.symm.trans (tsum_congr fun l => ?_)
    rw [(ht.1 z.1 (le_of_lt hz.1)).2]
    unfold F solutionEntry
    ring
  refine ⟨fun p i => (localSeries (ho p) (hf p i) (hm p i)).1.congr (he p i),
    fun t h => ⟨(u t).property,fun p i => ?_⟩⟩
  have hz : Sobolev.chart p p ∈ Sobolev.domain E p univ :=
    ⟨p,⟨⟨mem_extChartAt_source p,E.covers p⟩,trivial⟩,rfl⟩
  have hh := (smoothExpansion b e W hd hr ha hs.1 (W.B.D (u t)) p i hz).neg
  have eq (l) : pairing (W.j (W.B.D (u t))) (b l) = (e l : ℂ) *
      ((Real.exp (-t * e l) : ℂ) * pairing x (b l)) := by
    rw [(hd.2.2 _ _).mp (W.smooth _), (W.regular _ _).mp (hu _ h).2.2, (ht.1 _ h.le).2]
  simp only [eq] at hh
  have hder := timeSeries (ho p) (hf p i) (hm p i) (he p i)
    (show (t,Sobolev.chart p p) ∈ U p from ⟨h,hz⟩) (by
      intro l
      unfold F solutionEntry
      convert! ((((hasDerivAt_id' t).neg.mul_const (e l)).exp.ofReal_comp).mul_const
        (localEntry (φ l) p i (Sobolev.chart p p) * pairing x (b l))) using 1
      simp only [Pi.neg_apply]
      push_cast
      ring) hh
  have center (v : E.sections) : localEntry v p i (Sobolev.chart p p) = E.coord p p (v.val p) i := by
    unfold localEntry
    dsimp only [Sobolev.chart]
    rw [extChartAt_to_inv p]
  simp only [G, center, W.B.value] at hder
  exact hder

theorem evolution (W : Resolution Q P) (hd : Diagonalizes A μ Q P b e)
    (hr : ∀ j, Represents A μ (φ j).val (Q.dist (b j)).val)
    (ha : Shift A a) (hs : Estimates e φ a) (ht : Dynamics b e T) :
    Evolution A μ Q T := by
  classical
  refine ⟨fun x => ?_, uniqueness b e W hd hr ht⟩
  have hu (t) (h : 0 < t) := smoothImage b e W hd ht ha hs h x
  let u : ℝ → E.sections := fun t => if h : 0 < t then (hu t h).choose else 0
  have hr' (t) (h : 0 < t) : Represents A μ (u t).val (Q.dist (T t x)).val := by
    simp only [u,dite_eq_left h]
    exact (hu t h).choose_spec
  obtain ⟨hj,hsol⟩ := solution b e W hd hr ha hs ht hr'
  exact ⟨u,hj,hsol,hr',smoothInitial b e W hd ht ha hs.1 hr'⟩
end Solutions

/-- GEO-12, C03.01. Spectral heat kernel for a metric connection and a smooth
self-adjoint potential, with the trace taken in the trace-class ideal. -/
theorem spectralHeatKernel : result := by
  intro M E A μ P H _ _ _ Q
  obtain ⟨⟨a,ha⟩,hb⟩ := exists_basis A
  obtain ⟨ι,hι,b,e,φ,hd,hr,hfin,h⟩ := hb μ P Q
  obtain ⟨W⟩ := exists_resolution Q P
  have hs := h a ha
  obtain ⟨T,ht⟩ := dynamics b e hs.1 (hs.2.1 (M.dim+1) (by omega))
  have hφ := fun j => (hr j).1
  have hk := kernelLimit e A hs
  exact ⟨ι,hι,b,e,φ,T,seriesKernel e A hs,hd,hr,hfin,ht,hk,
    action b e W hd hφ ha hs ht, evolution b e W hd hφ ha hs ht,
    fun t h => integratedTrace b e hφ ht hk h⟩

section Completion
open scoped ENNReal _root_.Manifold
open Sobolev

@[instance_reducible] private def fiberCore (A : Data E) (x : M) : InnerProductSpace.Core ℂ (E.fiber x) where
  inner u v := A.h.h x v u
  conj_inner_symm u v := (A.h.hermitian x u v).symm
  re_inner_nonneg u := metricNonneg A.h x u
  add_left u v w := by
    rw [A.h.hermitian,A.h.add,star_add,← A.h.hermitian,← A.h.hermitian]
  smul_left u v c := by
    change A.h.h x v (c • u) = _
    rw [A.h.hermitian,A.h.linear,star_mul,← A.h.hermitian,mul_comm]
    rfl
  definite u h := by
    by_contra hn
    have h' := A.h.positive x u hn
    change A.h.h x u u = 0 at h
    simp [h] at h'

omit [CompleteSpace H] in
private lemma fastApprox {F : Type} [AddCommGroup F] [Module ℂ F]
    (j : F →ₗ[ℂ] H) (hd : DenseRange j) (x : H) :
    ∃ f : ℕ → F, Tendsto (fun n => j (f n)) atTop (𝓝 x) ∧
      Summable (fun n => ‖j (f (n+1) - f n)‖) := by
  choose f hf using fun n : ℕ => hd.exists_dist_lt x
    (show 0 < (1/2 : ℝ)^n by positivity)
  refine ⟨f,tendsto_iff_dist_tendsto_zero.mpr ?_,?_⟩
  · exact squeeze_zero (fun n => dist_nonneg) (fun n => (dist_comm _ _).le.trans (hf n).le)
      summable_geometric_two.tendsto_atTop_zero
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      _ ((summable_geometric_two.comp_injective (Nat.succ_injective)).add summable_geometric_two)
    intro n
    rw [map_sub,← dist_eq_norm]
    exact (dist_triangle _ x _).trans (add_le_add
      ((dist_comm _ _).le.trans (hf (n+1)).le) (hf n).le)

private lemma scalarPair {f g : M → ℝ} (hf : MemLp f 2 μ.ν.μ) (hg : MemLp g 2 μ.ν.μ) :
    (∫ x, f x * g x ∂μ.ν.μ) = ⟪hg.toLp g,hf.toLp f⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  simp [hx,hy,RCLike.inner_apply]

private lemma cs (A : Data E) (u v : Field E) (x : M) :
    ‖A.h.h x (u x) (v x)‖ ≤ Sobolev.length A.h u x * Sobolev.length A.h v x := by
  let := (fiberCore A x).toNormedAddCommGroup
  let _ := fiberCore A x
  let _ := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (E.fiber x))
  rw [mul_comm]
  exact norm_inner_le_norm (𝕜 := ℂ) (v x) (u x)

private def Converges (A : Data E) (f : ℕ → E.sections) (u : Field E) (x : M) : Prop :=
  letI := (fiberCore A x).toNormedAddCommGroup
  Tendsto (fun n => (f n).val x) atTop (𝓝 (u x))

private lemma pointLimit (A : Data E) (f : ℕ → E.sections) (x : M) (r : ℝ)
    (hs : HasSum (fun n => Sobolev.length A.h (f (n+1) - f n).val x) r) :
    ∃ v : E.fiber x, (letI := (fiberCore A x).toNormedAddCommGroup
                     Tendsto (fun n => (f n).val x) atTop (𝓝 v)) ∧
      ∀ n, Sobolev.length A.h (f n).val x ≤ Sobolev.length A.h (f 0).val x + r := by
  let := (fiberCore A x).toNormedAddCommGroup
  let _ := fiberCore A x
  let _ := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (E.fiber x))
  let _ : FiniteDimensional ℂ (E.fiber x) := Module.Finite.of_injective
    (E.coord x x).toLinearMap (E.coord x x).injective
  let _ := FiniteDimensional.complete ℂ (E.fiber x)
  let g := fun n => (f n).val x
  change HasSum (fun n => ‖g (n+1) - g n‖) r at hs
  have h : Summable (fun n => g (n+1) - g n) := hs.summable.of_norm
  have ht := h.hasSum.tendsto_sum_nat.add_const (g 0)
  simp only [Finset.sum_range_sub,sub_add_cancel] at ht
  refine ⟨_,ht,fun n => ?_⟩
  change ‖g n‖ ≤ ‖g 0‖ + r
  have hb := (norm_sum_le (Finset.range n) (fun i => g (i+1) - g i)).trans
    ((hs.summable.sum_le_tsum (Finset.range n) (fun i _ => norm_nonneg _)).trans_eq hs.tsum_eq)
  rw [Finset.sum_range_sub] at hb
  exact (norm_le_norm_sub_add (g n) (g 0)).trans (by linarith)

private lemma smoothLp (A : Data E) (μ : Volume A.g) [IsFiniteMeasure μ.ν.μ]
    (f : E.sections) : MemLp (Sobolev.length A.h f.val) 2 μ.ν.μ := by
  let _ : CompactSpace M := A.closed.1
  have hc := continuousOn_univ.mp
    (A.h.smooth _ isOpen_univ _ _ f.property f.property).continuousOn
  exact (Complex.continuous_re.comp hc).sqrt.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable (j : E.sections →ₗ[ℂ] H)
private def IsGeometric (A : Data E) (μ : Volume A.g) (j : E.sections →ₗ[ℂ] H) :=
  ∀ f v, ⟪j v,j f⟫_ℂ = l2Pair μ.ν A.h univ f.val v.val

omit [CompleteSpace H] in
private lemma normLength [IsFiniteMeasure μ.ν.μ] (hj : IsGeometric A μ j) (f : E.sections)
    (hf : MemLp (Sobolev.length A.h f.val) 2 μ.ν.μ) :
    ‖hf.toLp _‖ = ‖j f‖ := by
  have h := hj f f
  rw [l2Pair,Measure.restrict_univ] at h
  have hi : Integrable (fun x => A.h.h x (f.val x) (f.val x)) μ.ν.μ := by
    let _ : CompactSpace M := A.closed.1
    exact (continuousOn_univ.mp
      (A.h.smooth _ isOpen_univ _ _ f.property f.property).continuousOn).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ),norm_eq_sqrt_re_inner (𝕜 := ℂ) (j f),
    h,← scalarPair hf hf]
  rw [← integral_re hi, RCLike.re_to_real]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp only; rw [← sq]; exact Real.sq_sqrt (metricNonneg A.h x _)

omit [CompleteSpace H] in
private lemma approx [IsFiniteMeasure μ.ν.μ] (hj : IsGeometric A μ j) (hd : DenseRange j) (y : H) :
    ∃ (f : ℕ → E.sections) (u : Field E) (B : M → ℝ),
    Tendsto (fun n => j (f n)) atTop (𝓝 y) ∧ MemLp B 2 μ.ν.μ ∧
    ∀ᵐ x ∂μ.ν.μ, Converges A f u x ∧ ∀ n, Sobolev.length A.h (f n).val x ≤ B x := by
  classical
  obtain ⟨f,ht,hs⟩ := fastApprox j hd y
  let d := fun n => f (n+1) - f n
  let g := fun n => (smoothLp A μ (d n)).toLp _
  have hg : Summable (fun n => ‖g n‖) := hs.congr fun n =>
    (normLength j hj _ (smoothLp A μ (d n))).symm
  let b := ∑' n, g n
  have ha : ∀ᵐ x ∂μ.ν.μ, HasSum (fun n => Sobolev.length A.h (d n).val x) (b x) := by
    filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hg),
      ae_all_iff.mpr (fun n => (smoothLp A μ (d n)).coeFn_toLp)] with x hx he
    exact hx.congr_fun (fun n => (he n).symm)
  let B := Sobolev.length A.h (f 0).val + (b : M → ℝ)
  let u : Field E := fun x => if h : HasSum (fun n => Sobolev.length A.h (d n).val x) (b x)
    then (pointLimit A f x _ h).choose else 0
  refine ⟨f,u,B,ht,(smoothLp A μ _).add (Lp.memLp b),?_⟩
  filter_upwards [ha] with x hx
  unfold Converges
  simp only [u,dite_eq_left hx]
  exact (pointLimit A f x _ hx).choose_spec

private def Approximation (A : Data E) (μ : Volume A.g) (j : E.sections →ₗ[ℂ] H)
    (y : H) (u : Field E) :=
  ∃ (f : ℕ → E.sections) (B : M → ℝ),
    Tendsto (fun n => j (f n)) atTop (𝓝 y) ∧ MemLp B 2 μ.ν.μ ∧
    ∀ᵐ x ∂μ.ν.μ, Converges A f u x ∧ ∀ n, Sobolev.length A.h (f n).val x ≤ B x

omit [CompleteSpace H] in
private lemma approxMeas {u : Field E} {y : H} (hu : Approximation A μ j y u) :
    MeasSection μ.ν univ u ∧ MemLp (Sobolev.length A.h u) 2 μ.ν.μ := by
  obtain ⟨f,B,_,hb,h⟩ := hu
  have hl : ∀ᵐ x ∂μ.ν.μ, Tendsto (fun n => Sobolev.length A.h (f n).val x)
      atTop (𝓝 (Sobolev.length A.h u x)) := by
    filter_upwards [h] with x hx
    let := (fiberCore A x).toNormedAddCommGroup
    exact (show Tendsto (fun n => (f n).val x) atTop (𝓝 (u x)) from hx.1).norm
  constructor
  · intro a i
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((f n).property a i).continuousOn.aestronglyMeasurable
        (isOpen_univ.inter (E.opened a)).measurableSet) ?_
    filter_upwards [ae_restrict_of_ae h] with x hx
    let := (fiberCore A x).toNormedAddCommGroup
    let _ := fiberCore A x
    let _ := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (E.fiber x))
    let _ : FiniteDimensional ℂ (E.fiber x) := Module.Finite.of_injective
      (E.coord x x).toLinearMap (E.coord x x).injective
    exact ((continuous_apply i).comp (E.coord a x).toLinearMap.continuous_of_finiteDimensional
      |>.tendsto (u x)).comp hx.1
  · apply hb.mono'
    · refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hl
      exact (Complex.continuous_re.comp (continuousOn_univ.mp
        (A.h.smooth _ isOpen_univ _ _ (f n).property (f n).property).continuousOn)).sqrt.aestronglyMeasurable
    filter_upwards [h,hl] with x hx ht
    rw [Real.norm_of_nonneg (show 0 ≤ Sobolev.length A.h u x from Real.sqrt_nonneg _)]
    exact le_of_tendsto ht (Eventually.of_forall hx.2)

omit [CompleteSpace H] in
private lemma approxPair (hj : IsGeometric A μ j) {u v : Field E} {y z : H}
    (hu : Approximation A μ j y u) (hv : Approximation A μ j z v) :
    ⟪z,y⟫_ℂ = l2Pair μ.ν A.h univ u v := by
  obtain ⟨f,B,ht,hb,h⟩ := hu
  obtain ⟨g,C,ht',hc,h'⟩ := hv
  have ht'' := ht'.inner (𝕜 := ℂ) ht
  simp only [show ∀ f g, ⟪j g,j f⟫_ℂ = _ from hj,l2Pair,Measure.restrict_univ] at ht''
  rw [l2Pair,Measure.restrict_univ]
  apply tendsto_nhds_unique ht''
  refine tendsto_integral_of_dominated_convergence (B*C) (fun n => ?_)
    (hb.integrable_mul hc) (fun n => ?_) ?_
  · exact (continuousOn_univ.mp
      (A.h.smooth _ isOpen_univ _ _ (f n).property (g n).property).continuousOn).aestronglyMeasurable
  · filter_upwards [h,h'] with x hx hx'
    exact (cs A _ _ x).trans (mul_le_mul (hx.2 n) (hx'.2 n)
      (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hx.2 n)))
  · filter_upwards [h,h'] with x hx hx'
    let := (fiberCore A x).toNormedAddCommGroup
    let _ := fiberCore A x
    let _ := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (E.fiber x))
    exact (show Tendsto (fun n => (g n).val x) atTop (𝓝 (v x)) from hx'.1).inner (𝕜 := ℂ)
      (show Tendsto (fun n => (f n).val x) atTop (𝓝 (u x)) from hx.1)

private lemma fieldIntegrable {u : Field E} (hm : MeasSection μ.ν univ u)
    (hu : MemLp (Sobolev.length A.h u) 2 μ.ν.μ) (v : E.sections) :
    Integrable (fun x => A.h.h x (u x) (v.val x)) μ.ν.μ := by
  let _ := finiteDensity A.closed μ.ν
  exact (hu.integrable_mul (smoothLp A μ v)).mono' (pairMeasurable hm v)
    (ae_of_all _ (cs A u v.val))

private lemma rieszField (hj : IsGeometric A μ j) (hd : DenseRange j) {u : Field E}
    (hm : MeasSection μ.ν univ u) (hu : MemLp (Sobolev.length A.h u) 2 μ.ν.μ) :
    ∃ y : H, ∀ v : E.sections, ⟪j v,y⟫_ℂ = l2Pair μ.ν A.h univ u v.val := by
  let _ := finiteDensity A.closed μ.ν
  have hi (v : E.sections) : Integrable (fun x => A.h.h x (v.val x) (u x)) μ.ν.μ := by
    simp_rw [A.h.hermitian _ (u _)]
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (fieldIntegrable hm hu v)
  let F : E.sections →ₗ[ℂ] ℂ := {
    toFun v := ∫ x, A.h.h x (v.val x) (u x) ∂μ.ν.μ
    map_add' v w := by
      simp only [Submodule.coe_add,Pi.add_apply,A.h.add,integral_add (hi v) (hi w)]
    map_smul' c v := by
      simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,A.h.linear,integral_const_mul,
        RingHom.id_apply,smul_eq_mul] }
  have hb : ∃ C, ∀ v, ‖F v‖ ≤ C * ‖j v‖ := by
    refine ⟨‖hu.toLp _‖,fun v => ?_⟩
    have hv := smoothLp A μ v
    refine (norm_integral_le_of_norm_le (hv.integrable_mul hu)
      (ae_of_all _ (cs A v.val u))).trans ?_
    rw [show (Sobolev.length A.h v.val * Sobolev.length A.h u) =
      fun x => Sobolev.length A.h v.val x * Sobolev.length A.h u x from rfl,
      scalarPair hv hu,← normLength j hj v hv]
    exact real_inner_le_norm _ _
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (F.extendOfNorm j),fun v => ?_⟩
  rw [← inner_conj_symm,InnerProductSpace.toDual_symm_apply,F.extendOfNorm_eq hd hb,
    l2Pair,Measure.restrict_univ]
  change conj (∫ x, A.h.h x (v.val x) (u x) ∂μ.ν.μ) = _
  rw [← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun x => (A.h.hermitian x _ _).symm)

private lemma testInt {u : Field E} {w : Distn E μ.d} (hu : Represents A μ u w)
    (f : DualField E) (hf : Test E univ f) :
    Integrable (fun x => f x (u x)) μ.ν.μ := by
  obtain ⟨v,hv⟩ := dualSection A.h f hf
  simp_rw [← hv]
  exact fieldIntegrable hu.1 (by simpa using hu.2.1) v

private lemma scalarProductSmooth {U : Set M} {f g : M → ℂ}
    (hf : ScalarOn M U f) (hg : ScalarOn M U g) :
    ScalarOn M U (fun x => f x * g x) :=
  (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) from
    contDiff_fst.mul contDiff_snd).contMDiff.comp_contMDiffOn
      (ContMDiffOn.prodMk_space hf hg)

private lemma testAE {u v : Field E} {w : Distn E μ.d}
    (hu : Represents A μ u w) (hv : Represents A μ v w)
    (f : DualField E) (hf : Test E univ f) :
    ∀ᵐ x ∂μ.ν.μ, f x (u x) = f x (v x) := by
  let _ : CompactSpace M := A.closed.1
  apply ae_eq_of_integral_contMDiff_smul_eq M.model (testInt hu f hf).locallyIntegrable
    (testInt hv f hf).locallyIntegrable
  intro g hg _
  let F : DualField E := fun x => (g x : ℂ) • f x
  have hF : Test E univ F := by
    apply global_test A.closed
    intro b z
    exact scalarProductSmooth (Complex.ofRealCLM.contDiff.contMDiff.comp hg).contMDiffOn (hf.2.2 b z)
  have h := (hu.2.2 F hF).symm.trans (hv.2.2 F hF)
  simpa only [regularAction,Measure.restrict_univ,F,LinearMap.smul_apply,Complex.coe_smul] using h

private lemma repAE (P : Partition E univ) {u v : Field E} {w : Distn E μ.d}
    (hu : Represents A μ u w) (hv : Represents A μ v w) :
    ∀ᵐ x ∂μ.ν.μ, u x = v x := by
  let F : Fin P.count → Fin E.rank → DualField E := fun k i x =>
    (P.cut k x : ℂ) • ((LinearMap.proj i).comp (E.coord (P.center k) x).toLinearMap)
  have hF (k i) : Test E univ (F k i) := by
    apply global_test A.closed
    intro b z
    apply contMDiffOn_of_locally_contMDiffOn
    intro x _
    by_cases hx : x ∈ tsupport (P.cut k)
    · refine ⟨E.patch (P.center k), E.opened _, (P.subordinate k hx).2, ?_⟩
      exact scalarProductSmooth (Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn
        ((P.smooth k).mono (subset_univ _)))
        ((E.transition _ b z i).mono fun _ hy => ⟨hy.2,hy.1⟩)
    · refine ⟨_,(isClosed_tsupport _).isOpen_compl,hx,
        (contMDiffOn_const (c := (0 : ℂ))).congr ?_⟩
      intro y hy
      simp [F,image_eq_zero_of_notMem_tsupport hy.2]
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr
    (fun i => testAE hu hv (F k i) (hF k i)))] with x hx
  obtain ⟨k,hk⟩ : ∃ k, P.cut k x ≠ 0 := by
    by_contra! h
    simpa [h] using P.unity x trivial
  apply (E.coord (P.center k) x).injective
  funext i
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hk) (hx k i)

/-- Every order-zero coordinate has an L² representative. Conversely, the
integral against an L² field extends from smooth vectors by the Riesz theorem. -/
theorem existsPresentation : presentationExists := by
  intro M E A μ
  let _ := finiteDensity A.closed μ.ν
  obtain ⟨P⟩ := partition_exists A.closed E
  obtain ⟨Y⟩ := model_exists (d := μ.d) A.closed P 0
  obtain ⟨e,j,hj,hpair⟩ := Realization.coordinates A.closed μ.ν A.h Y
  have hd : DenseRange j := by
    have h := e.surjective.denseRange.comp hj.2.1 e.continuous
    change DenseRange (fun f => e (e.symm (j f))) at h
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  let D : Y.V → Distn E μ.d := fun x => (Y.e.symm (e.symm x)).val
  have he (f : DualField E) (hf : Test E univ f) (v : E.sections)
      (hv : ∀ x w, A.h.h x w (v.val x) = f x w) (y : Y.V) :
      (D y).act f = ⟪j v,y⟫_ℂ := by
    apply hd.induction_on (p := fun y => (D y).act f = ⟪j v,y⟫_ℂ) y
      (isClosed_eq ((continuousTest A.closed Y f hf).comp e.symm.continuous)
        (continuous_const.inner continuous_id))
    intro u
    have hreg : Regular μ.ν u.val (D (j u)) := (hj.2.2 u _).mpr rfl
    rw [hreg f hf,hpair]
    simp only [l2Pair,regularAction,hv]
  have hr (y : Y.V) : ∃ u, Approximation A μ j y u ∧ Represents A μ u (D y) := by
    obtain ⟨f,u,B,ht,hb,h⟩ := approx j (A := A) (μ := μ) hpair hd y
    have ha : Approximation A μ j y u := ⟨f,B,ht,hb,h⟩
    obtain ⟨hm,hu⟩ := approxMeas j ha
    refine ⟨u,ha,hm,by simpa using hu,fun g hg => ?_⟩
    obtain ⟨v,hv⟩ := dualSection A.h g hg
    have hc : Approximation A μ j (j v) v.val :=
      ⟨fun _ => v,_,tendsto_const_nhds,smoothLp A μ v,ae_of_all _ fun x =>
        ⟨by let := (fiberCore A x).toNormedAddCommGroup; exact tendsto_const_nhds,fun _ => le_rfl⟩⟩
    rw [he g hg v hv,approxPair j hpair ha hc]
    simp only [l2Pair,regularAction,hv]
  let T : Y.V → ↥(Sobolev.L2 μ.ν A.h univ) := fun y =>
    ⟨D y,isOpen_univ,(hr y).choose,(hr y).choose_spec.2⟩
  have hi : Function.Injective T := by
    intro x y h
    exact e.symm.injective (Y.e.symm.injective (Subtype.ext (show D x = D y from congrArg (fun t : ↥(Sobolev.L2 μ.ν A.h univ) => t.val) h)))
  have hs : Function.Surjective T := by
    intro w
    obtain ⟨u,hu⟩ := w.property.2
    obtain ⟨y,hy⟩ := rieszField j (A := A) (μ := μ) hpair hd hu.1
      (by simpa using hu.2.1)
    refine ⟨y,Subtype.ext (action_ext fun f => ?_)⟩
    change (D y).act f = w.val.act f
    by_cases hf : Test E univ f
    · obtain ⟨v,hv⟩ := dualSection A.h f hf
      rw [he f hf v hv,hy,hu.2.2 f hf]
      simp only [l2Pair,regularAction,hv]
    rw [(D y).outside f hf,w.val.outside f hf]
  refine ⟨Y.V, inferInstance, inferInstance, inferInstance,
    ⟨⟨Equiv.ofBijective T ⟨hi,hs⟩,?_⟩⟩⟩
  intro y z u v hu hv
  obtain ⟨a,ha,ha'⟩ := hr y
  obtain ⟨b,hb,hb'⟩ := hr z
  rw [pairing,approxPair j hpair ha hb,l2Pair,l2Pair,Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [repAE P ha' hu,repAE P hb' hv] with x hx hx'
  simp only [hx,hx']

end Completion
end IndexGeometry.GEO12.Heat.C03_01
