import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSeparate
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff ENat FourierTransform RealInnerProductSpace

namespace LocalUniformity.Eisenstein.Separation

open SeparationSpec

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

private theorem cutoff (A : Window V) :
    ∃ χ : V → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ A.outer ∧ ∀ x ∈ A.core, χ x = 1 := by
  obtain ⟨r, hr, hsub⟩ := A.compact_core.exists_cthickening_subset_open
    A.open_outer A.core_subset
  obtain ⟨f, hf, _, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (Metric.isOpen_thickening (δ := r) (E := A.core))
    A.compact_core.isClosed (Metric.self_subset_thickening hr A.core)
  have hfs : tsupport f ⊆ Metric.cthickening r A.core := by
    rw [tsupport, hs]
    exact Metric.isClosed_cthickening.closure_subset_iff.2 (Metric.thickening_subset_cthickening _ _)
  let χ : V → ℂ := fun x => (f x : ℂ)
  have hχ : tsupport χ ⊆ tsupport f :=
    closure_mono fun x hx => by simpa [χ, Function.mem_support] using hx
  refine ⟨χ, Complex.ofRealCLM.contDiff.comp hf, ?_, hχ.trans (hfs.trans hsub), ?_⟩
  · exact (A.compact_core.cthickening).of_isClosed_subset isClosed_closure (hχ.trans hfs)
  · intro x hx
    simp [χ, (h1 x).1 hx]

private theorem derivBound (j : ℕ) {χ : V → ℂ} (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n ≤ j, ∀ x, ‖iteratedFDeriv ℝ n χ x‖ ≤ M := by
  obtain ⟨M, _, hm⟩ := hs.exists_bound_iteratedFDeriv hc j
  exact ⟨max 1 M, le_max_left _ _, fun n hn x => (hm n hn x).trans (le_max_right _ _)⟩

private theorem cutoffMul {O : Set V} (hO : IsOpen O) {χ f : V → ℂ}
    (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ O) {n : ℕ} {U M : ℝ}
    (hf : HasCjBound n O f U) (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hχ : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ M) :
    ContDiff ℝ n (fun x => χ x * f x) ∧
    ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun x => χ x * f x) x‖ ≤ 2^n * M * U := by
  have hoff (x : V) (hx : x ∉ O) : (fun y => χ y * f y) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_closure : IsClosed (tsupport χ)).isOpen_compl.mem_nhds (show x ∉ tsupport χ from fun ha => hx (hs ha))]
      with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  constructor
  · apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx : x ∈ O
    · exact (hc.of_le (by simp)).contDiffAt.mul (hf x hx).1
    · exact (contDiff_zero_fun.contDiffAt : ContDiffAt ℝ n (fun _ : V => (0 : ℂ)) x).congr_of_eventuallyEq (hoff x hx)
  · intro i hi x
    by_cases hx : x ∈ O
    · have hχO : ContDiffOn ℝ n χ O := (hc.of_le (by simp)).contDiffOn
      have hfO : ContDiffOn ℝ n f O := fun y hy => (hf y hy).1.contDiffWithinAt
      have h := norm_iteratedFDerivWithin_mul_le hχO hfO hO.uniqueDiffOn hx (by exact_mod_cast hi)
      simp only [iteratedFDerivWithin_of_isOpen _ hO hx] at h
      refine h.trans ?_
      calc
        _ ≤ ∑ k ∈ Finset.range (i+1), (i.choose k : ℝ) * M * U := by
          gcongr with k hk
          · exact hχ k (by have := Finset.mem_range.1 hk; omega) x
          · exact (hf x hx).2 (i-k) (by omega)
        _ = 2^i * M * U := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          norm_num
        _ ≤ _ := by gcongr; norm_num
    · rw [(hoff x hx).iteratedFDeriv (𝕜 := ℝ) i |>.eq_of_nhds, iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero]
      positivity

private def radius (v : V) : ℝ := max 1 ‖v‖

private theorem radius_pos (v : V) : 0 < radius v :=
  zero_lt_one.trans_le (le_max_left _ _)

private theorem radius_integrable [MeasurableSpace V] [BorelSpace V] {n : ℕ}
    (hn : Module.finrank ℝ V < n) :
    Integrable (fun v : V => (radius v ^ n)⁻¹) := by
  have hi := integrable_one_add_norm (E := V) (μ := volume)
    (show (Module.finrank ℝ V : ℝ) < (n : ℝ) by exact_mod_cast hn)
  refine (hi.const_mul ((2 : ℝ)^n)).mono' ?_ ?_
  · exact (show Continuous (fun v : V => (radius v ^ n)⁻¹) from
      ((continuous_const.max continuous_norm).pow n).inv₀
        (fun v => (pow_pos (radius_pos v) n).ne')).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (radius_pos v).le _)), Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← div_eq_mul_inv]
    refine (le_div_iff₀ (by positivity)).2 ?_
    rw [← div_eq_inv_mul, ← div_pow]
    apply pow_le_pow_left₀ (div_nonneg (by positivity) (radius_pos v).le)
    exact (div_le_iff₀ (radius_pos v)).2 (by
      have h1 : 1 ≤ radius v := le_max_left _ _
      have h2 : ‖v‖ ≤ radius v := le_max_right _ _
      linarith)

private theorem integral_deriv_bound [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} {S : Set V} (hS : IsCompact S) (hs : tsupport f ⊆ S)
    {s : ℕ} (hf : ContDiff ℝ s f) {B : ℝ}
    (hb : ∀ k ≤ s, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B)
    (k : ℕ) (hk : k ≤ s) :
    Integrable (iteratedFDeriv ℝ k f) ∧
    (∫ x, ‖iteratedFDeriv ℝ k f x‖) ≤ (volume.real S) * B := by
  have ht := (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) k).trans hs
  have hc := hf.continuous_iteratedFDeriv (by exact_mod_cast hk : (k : ℕ∞ω) ≤ s)
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (hS.of_isClosed_subset isClosed_closure ht)
  refine ⟨hi, ?_⟩
  rw [← show (∫ x : V, S.indicator (fun _ => B) x) = (volume.real S) * B by
    simpa [smul_eq_mul] using (integral_indicator_const (μ := (volume : Measure V)) B hS.measurableSet)]
  refine integral_mono hi.norm ((integrableOn_const (C := B) (hS.measure_lt_top (μ := (volume : Measure V))).ne).integrable_indicator hS.measurableSet) ?_
  intro x
  by_cases hx : x ∈ S
  · simpa [hx] using hb k hk x
  · simp [hx, image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (iteratedFDeriv ℝ k f) from fun ha => hx (ht ha))]

private def phase (v x : V) : ℂ := (Real.fourierChar (inner ℝ v x) : ℂ)

@[simp] private theorem norm_phase (v x : V) : ‖phase v x‖ = 1 :=
  Circle.norm_coe _

private theorem continuous_phase_left (x : V) : Continuous (fun v : V => phase v x) := by
  simp only [phase, Real.fourierChar_apply]
  fun_prop

private theorem smoothCharacter :
    ContDiff ℝ ∞ (fun t : ℝ => (Real.fourierChar t : ℂ)) := by
  simp only [Real.fourierChar_apply]
  apply Complex.contDiff_exp.comp
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).mul contDiff_const

private theorem phase_bound (j : ℕ) (v : V) :
    HasCjBound j univ (phase v) ((2 * Real.pi)^j * radius v ^ j) := by
  let p : ℝ → ℂ := fun t => (Real.fourierChar t : ℂ)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hp : ContDiff ℝ ∞ p := smoothCharacter
  have hder (k : ℕ) : iteratedDeriv k p = fun t => c^k * p t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [((Real.hasDerivAt_fourierChar t).const_mul (c^k)).deriv]
      dsimp [c]
      rw [pow_succ]
      ring
  intro x _
  let l : V →L[ℝ] ℝ := innerSL ℝ v
  change ContDiffAt ℝ j (p ∘ l) x ∧ _
  refine ⟨((hp.comp l.contDiff).of_le (by simp)).contDiffAt, ?_⟩
  intro k hk
  change ‖iteratedFDeriv ℝ k (p ∘ l) x‖ ≤ _
  rw [l.iteratedFDeriv_comp_right hp x (by simp : (k : ℕ∞ω) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hc : ‖c‖ = 2 * Real.pi := by
    simp [c, abs_of_pos Real.pi_pos]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, hder, norm_mul, norm_pow, hc, p, Circle.norm_coe, mul_one]
  have hl : ‖l‖ ≤ radius v := by
    rw [show l = innerSL ℝ v from rfl, innerSL_apply_norm]
    exact le_max_right _ _
  have hv : 1 ≤ radius v := le_max_left _ _
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) hl _).trans (pow_le_pow_right₀ hv hk)

private theorem frequencyTests (A : Window V) (j : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : V, ∃ f : V → ℂ,
      ContDiff ℝ ∞ f ∧ tsupport f ⊆ A.outer ∧ HasCjBound j univ f 1 ∧
      ∀ x ∈ A.core, phase v x = (M * radius v ^ j : ℝ) * f x := by
  obtain ⟨χ, hc, hs, hsub, h1⟩ := cutoff A
  obtain ⟨D, hD, hd⟩ := derivBound j hc hs
  let M : ℝ := 2^j * D * (2 * Real.pi)^j
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, fun v => ?_⟩
  let Q := M * radius v ^ j
  have hQ : 0 < Q := mul_pos hM (pow_pos (radius_pos v) _)
  let g := fun x => χ x * phase v x
  obtain ⟨hgc, hgb⟩ := cutoffMul isOpen_univ hc (subset_univ _) (phase_bound j v)
    (by have := (radius_pos v).le; positivity) (by positivity : 0 ≤ D) hd
  let f : V → ℂ := fun x => ((Q⁻¹ : ℝ) : ℂ) • g x
  have hfc : ContDiff ℝ j f := hgc.const_smul _
  have hfSmooth : ContDiff ℝ ∞ f := (hc.mul (smoothCharacter.comp (innerSL ℝ v).contDiff)).const_smul _
  refine ⟨f, hfSmooth, (closure_mono (show Function.support f ⊆ Function.support χ from ?_)).trans hsub,
    ?_, ?_⟩
  · intro x hx
    contrapose! hx
    simp only [Function.notMem_support] at hx ⊢
    simp [f, g, hx]
  · intro x _
    refine ⟨hfc.contDiffAt, fun k hk => ?_⟩
    change ‖iteratedFDeriv ℝ k (((Q⁻¹ : ℝ) : ℂ) • g) x‖ ≤ 1
    have hgk : ContDiffAt ℝ k g x := (hgc.of_le (by exact_mod_cast hk)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply hgk,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hQ.le)]
    apply (mul_le_mul_of_nonneg_left (hgb k hk x) (inv_nonneg.mpr hQ.le)).trans
    rw [show (2:ℝ)^j * D * ((2 * Real.pi)^j * radius v ^ j) = Q by simp [Q, M, mul_assoc],
      inv_mul_cancel₀ hQ.ne']
  · intro x hx
    have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    change phase v x = (Q : ℂ) * f x
    simp [f, g, h1 x hx, ← mul_assoc, hQc]

private theorem kernelRepresentation [MeasurableSpace V] [BorelSpace V]
    (A : Window V) (s : ℕ) (hdim : Module.finrank ℝ V < s) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (K : V → ℂ) (U : ℝ), 0 ≤ U → HasCjBound s A.outer K U →
      ∃ F : V → ℂ, Continuous F ∧ Integrable F ∧
        (∀ v, ‖F v‖ ≤ D * U * (radius v ^ s)⁻¹) ∧
        ∀ x ∈ A.core, K x = ∫ v, F v * phase v x := by
  obtain ⟨χ, hc, hs, hsub, h1⟩ := cutoff A
  obtain ⟨M, hM, hm⟩ := derivBound s hc hs
  let H : ℝ := volume.real (tsupport χ) + 1
  let D : ℝ := (2^s * (s+1)) * H * (2^s * M)
  have hH : 0 < H := by dsimp [H]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, fun K U hU hK => ?_⟩
  let G := fun x => χ x * K x
  obtain ⟨hg, hgb⟩ := cutoffMul A.open_outer hc hsub hK hU (by positivity : 0 ≤ M) hm
  have ht : tsupport G ⊆ tsupport χ := closure_mono (by
    intro x hx
    contrapose! hx
    simp only [Function.notMem_support] at hx ⊢
    simp [G, hx])
  have hgi (k : ℕ) (hk : k ≤ s) :=
    integral_deriv_bound hs ht hg hgb k hk
  have hG : Integrable G := hg.continuous.integrable_of_hasCompactSupport (hs.mul_right (f' := K))
  let F := 𝓕 G
  have hF : Continuous F := by
    apply (Real.contDiff_fourier (N := 0) ?_).continuous
    intro k hk
    have hzero : k = 0 := by simpa using hk
    subst k
    simpa using hG.norm
  have hbase : (∫ x, ‖G x‖) ≤ D * U := by
    have hh := (hgi 0 (Nat.zero_le s)).2
    simp only [norm_iteratedFDeriv_zero] at hh
    refine hh.trans ?_
    have h₁ : (1 : ℝ) ≤ 2 ^ s * (s+1) := by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    dsimp [D, H]
    calc
      _ ≤ ((2^s * (s+1)) * (volume.real (tsupport χ) + 1)) * (2^s * M * U) := by
        gcongr
        exact (le_add_of_nonneg_right zero_le_one).trans
          (le_mul_of_one_le_left (by positivity) h₁)
      _ = _ := by ring
  have hdec (v : V) : ‖v‖ ^ s * ‖F v‖ ≤ D * U := by
    have hh := Real.pow_mul_norm_iteratedFDeriv_fourier_le (N := (s : ℕ∞)) (K := 0)
      (show ContDiff ℝ (s : ℕ∞) G from hg)
      (fun k n hk hn => by
        have hh : k = 0 := by simpa using hk
        subst k
        simpa using (hgi n (by exact_mod_cast hn)).1.norm)
      (k := 0) (by simp) (n := s) (by simp) v
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, mul_zero, zero_add, pow_zero, one_mul, Finset.range_one,
      Finset.singleton_product, Finset.sum_map, Function.Embedding.sectR_apply] at hh
    refine hh.trans ?_
    calc
      _ ≤ 2^s * ∑ _ ∈ Finset.range (s+1), H * (2^s * M * U) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro k hk
        exact ((hgi k (by have := Finset.mem_range.1 hk; omega)).2).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      _ = D * U := by simp [D]; ring
  have hFbound (v : V) : ‖F v‖ ≤ D * U * (radius v ^ s)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (radius_pos v) _)]
    by_cases hv : ‖v‖ ≤ 1
    · simpa [radius, max_eq_left hv] using (Real.norm_fourier_le_integral_norm G v).trans hbase
    · simpa [radius, max_eq_right (le_of_not_ge hv), mul_comm] using hdec v
  have hFi : Integrable F := ((radius_integrable hdim).const_mul (D * U)).mono'
    hF.aestronglyMeasurable (Eventually.of_forall hFbound)
  refine ⟨F, hF, hFi, hFbound, fun x hx => ?_⟩
  have h := hG.fourierInv_fourier_eq hFi (hg.continuous.continuousAt (x := x))
  rw [Real.fourierInv_eq] at h
  simpa [G, h1 x hx, Circle.smul_def, smul_eq_mul, phase, mul_comm] using h.symm


private theorem rowNorm_nonneg {ι : Type} (rows : Finset ι) (a : ι → ℂ) :
    0 ≤ rowNorm rows a := Real.sqrt_nonneg _

private theorem rowNorm_mono {ι : Type} (rows : Finset ι) {a b : ι → ℂ}
    (h : ∀ i ∈ rows, ‖a i‖ ≤ ‖b i‖) : rowNorm rows a ≤ rowNorm rows b := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i hi) _

private theorem rowNorm_scale {ι : Type} (rows : Finset ι) (a : ι → ℂ)
    (t : ℝ) (ht : 0 ≤ t) : rowNorm rows (fun h => (t : ℂ) * a h) = t * rowNorm rows a := by
  unfold rowNorm
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

private theorem rowNorm_sq {ι : Type} (rows : Finset ι) (f : ι → ℂ) :
    rowNorm rows f ^ 2 = ∑ h ∈ rows, ‖f h‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem row_cs {ι : Type} (rows : Finset ι) (a b : ι → ℂ) :
    (∑ h ∈ rows, ‖a h‖ * ‖b h‖) ≤ rowNorm rows a * rowNorm rows b :=
  Real.sum_mul_le_sqrt_mul_sqrt rows _ _

private theorem rowNorm_integral_le {X ι : Type} [MeasurableSpace X]
    {μ : Measure X} (rows : Finset ι) (f : ι → X → ℂ) (bound : X → ℝ)
    (hf : ∀ h ∈ rows, Integrable (f h) μ)
    (hb : Integrable bound μ) (hb₀ : ∀ x, 0 ≤ bound x)
    (hle : ∀ x, rowNorm rows (fun h => f h x) ≤ bound x) :
    rowNorm rows (fun h => ∫ x, f h x ∂μ) ≤ ∫ x, bound x ∂μ := by
  let T := fun h => ∫ x, f h x ∂μ
  rcases (rowNorm_nonneg rows T).eq_or_lt with hzero | hpos
  · change rowNorm rows T ≤ _
    rw [← hzero]
    exact integral_nonneg hb₀
  apply (mul_le_mul_iff_right₀ hpos).1
  change rowNorm rows T * rowNorm rows T ≤ _
  rw [← pow_two, rowNorm_sq]
  calc
    _ ≤ ∑ h ∈ rows, (∫ x, ‖f h x‖ ∂μ) * ‖T h‖ := by
      apply Finset.sum_le_sum
      intro h _
      simpa [pow_two] using mul_le_mul_of_nonneg_right
        (norm_integral_le_integral_norm (μ := μ) (f h)) (norm_nonneg (T h))
    _ = ∫ x, ∑ h ∈ rows, ‖f h x‖ * ‖T h‖ ∂μ := by
      rw [integral_finsetSum _ (fun h hh => (hf h hh).norm.mul_const _)]
      simp_rw [integral_mul_const]
    _ ≤ ∫ x, bound x * rowNorm rows T ∂μ := by
      refine integral_mono (integrable_finsetSum _ fun h hh => (hf h hh).norm.mul_const _)
        (hb.mul_const _) fun x => ?_
      exact (row_cs rows (fun h => f h x) T).trans
        (mul_le_mul_of_nonneg_right (hle x) (rowNorm_nonneg rows _))
    _ = _ := by rw [integral_mul_const, mul_comm]

private theorem phaseRows {ι β : Type} (A : Window V) (j : ℕ)
    (rows : Finset ι) (cols : Finset β) (a : ι → β → ℂ) (x : β → V)
    {M L : ℝ} (hM : 0 < M) (hx : ∀ i ∈ cols, x i ∈ A.core)
    (hL : SmoothRows A j rows cols a x L)
    (hT : ∀ v : V, ∃ f : V → ℂ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ A.outer ∧ HasCjBound j univ f 1 ∧
      ∀ x ∈ A.core, phase v x = (M * radius v ^ j : ℝ) * f x) (v : V) :
    rowNorm rows (columnSum cols a x (phase v)) ≤ M * radius v ^ j * L := by
  obtain ⟨f, hfc, hfs, hfb, hf⟩ := hT v
  have hh : columnSum cols a x (phase v) =
      fun h => ((M * radius v ^ j : ℝ) : ℂ) * columnSum cols a x f h := by
    funext h
    rw [columnSum, columnSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hf _ (hx i hi)]; ring
  rw [hh, rowNorm_scale _ _ _ (mul_nonneg hM.le (pow_nonneg (radius_pos v).le _))]
  exact mul_le_mul_of_nonneg_left (hL.2 f hfc hfs hfb)
    (mul_nonneg hM.le (pow_nonneg (radius_pos v).le _))

private theorem combine_powers (v : V) {d s : ℕ} (h : d ≤ s) :
    (radius v ^ s)⁻¹ * radius v ^ d = (radius v ^ (s-d))⁻¹ := by
  conv_lhs => rw [← Nat.sub_add_cancel h, pow_add]
  rw [mul_inv_rev, mul_comm ((radius v ^ d)⁻¹), mul_assoc,
    inv_mul_cancel₀ (pow_pos (radius_pos v) _).ne', mul_one]

private theorem sumPhase_continuous {ι β : Type} (cols : Finset β) (a : ι → β → ℂ)
    (x : β → V) (h : ι) : Continuous (fun v : V => columnSum cols a x (phase v) h) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_phase_left (x i))

private theorem sumPhase_bound {ι β : Type} (cols : Finset β) (a : ι → β → ℂ)
    (x : β → V) (h : ι) (v : V) :
    ‖columnSum cols a x (phase v) h‖ ≤ ∑ i ∈ cols, ‖a h i‖ := by
  apply (norm_sum_le _ _).trans
  simp

private theorem columnIntegral [MeasurableSpace V] [BorelSpace V]
    {β : Type} (cols : Finset β) (a : β → ℂ) (x : β → V) {F K : V → ℂ}
    (hF : Integrable F) (hK : ∀ i ∈ cols, K (x i) = ∫ v, F v * phase v (x i)) :
    (∑ i ∈ cols, a i * K (x i)) = ∫ v, F v * ∑ i ∈ cols, a i * phase v (x i) := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ =>
    hF.mul_bdd (c := ‖a i‖) ((continuous_phase_left (x i)).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun v => by simp))]
  exact Finset.sum_congr rfl fun i hi => by
    rw [hK i hi, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)

/-- The single-column estimate, using the Euclidean triangle inequality in the rows. -/
theorem linear : linearStatement := by
  intro V _ _ _ A j s hs
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have hdi : Module.finrank ℝ V < s - j := by omega
  let w : V → ℝ := fun v => (radius v ^ (s-j))⁻¹
  have hw₀ (v : V) : 0 ≤ w v := inv_nonneg.mpr (pow_nonneg (radius_pos v).le _)
  have hw : Integrable w := radius_integrable hdi
  let J := ∫ v, w v
  have hJ : 0 ≤ J := integral_nonneg hw₀
  obtain ⟨D, hD, hKern⟩ := kernelRepresentation A s (by omega)
  obtain ⟨M, hM, htest⟩ := frequencyTests A j
  refine ⟨D * M * (J + 1), by positivity, ?_⟩
  intro ι β rows cols a x K U L hU hx hK hL
  have hex (h : ι) : ∃ F : V → ℂ, Integrable F ∧
      (∀ v, ‖F v‖ ≤ D * U * (radius v ^ s)⁻¹) ∧
      (h ∈ rows → ∀ y ∈ A.core, K h y = ∫ v, F v * phase v y) := by
    by_cases hh : h ∈ rows
    · obtain ⟨F, _, hi, hb, he⟩ := hKern (K h) U hU (hK h hh)
      exact ⟨F, hi, hb, fun _ => he⟩
    · exact ⟨0, integrable_zero _ _ _, fun v => by
        simp only [Pi.zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg hD.le hU) (inv_nonneg.2 (pow_nonneg (radius_pos v).le _)),
        fun h => (hh h).elim⟩
  choose F hFi hFb hFe using hex
  let G := fun h (v : V) => F h v * columnSum cols a x (phase v) h
  have hG (h : ι) : Integrable (G h) := (hFi h).mul_bdd
    (sumPhase_continuous cols a x h).aestronglyMeasurable
    (Eventually.of_forall (sumPhase_bound cols a x h))
  have heq (h : ι) (hh : h ∈ rows) :
      (∑ i ∈ cols, a h i * K h (x i)) = ∫ v, G h v :=
    columnIntegral cols (a h) x (hFi h) fun i hi => hFe h hh _ (hx i hi)
  have hp (v : V) : rowNorm rows (fun h => G h v) ≤ (D * U * M * L) * w v := by
    let t := D * U * (radius v ^ s)⁻¹
    have ht : 0 ≤ t := mul_nonneg (mul_nonneg hD.le hU) (inv_nonneg.2 (pow_nonneg (radius_pos v).le _))
    calc
      _ ≤ rowNorm rows (fun h => (t : ℂ) * columnSum cols a x (phase v) h) := by
        apply rowNorm_mono
        intro h _
        simp only [G, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
        exact mul_le_mul_of_nonneg_right (hFb h v) (norm_nonneg _)
      _ = t * rowNorm rows (columnSum cols a x (phase v)) := rowNorm_scale _ _ _ ht
      _ ≤ t * (M * radius v ^ j * L) :=
        mul_le_mul_of_nonneg_left (phaseRows A j rows cols a x hM hx hL htest v) ht
      _ = _ := by
        dsimp [t, w]
        rw [← combine_powers v (show j ≤ s by omega)]
        ring
  have hL₀ := hL.1
  have hnorm := rowNorm_integral_le rows G (fun v => (D * U * M * L) * w v)
    (fun h _ => hG h) (hw.const_mul _) (fun v => mul_nonneg (by positivity) (hw₀ v)) hp
  refine (rowNorm_mono rows (fun h hh => le_of_eq (congrArg norm (heq h hh)))).trans (hnorm.trans ?_)
  rw [integral_const_mul]
  change (D * U * M * L) * J ≤ _
  calc
    _ ≤ (D * U * M * L) * (J+1) := by gcongr; linarith
    _ = _ := by ring

private def jointWindow (A : Window V) (B : Window W) : Window (Joint V W) where
  core := WithLp.ofLp ⁻¹' (A.core ×ˢ B.core)
  outer := jointOuter A B
  compact_core := by
    let e := WithLp.homeomorphProd 2 V W
    change IsCompact (e ⁻¹' (A.core ×ˢ B.core))
    rw [← e.image_symm]
    exact (A.compact_core.prod B.compact_core).image e.symm.continuous
  open_outer := (A.open_outer.prod B.open_outer).preimage (WithLp.homeomorphProd 2 V W).continuous
  core_subset := fun _ h => ⟨A.core_subset h.1, B.core_subset h.2⟩

private theorem phase_join (v : Joint V W) (x : V) (y : W) :
    phase v (join x y) = phase v.fst x * phase v.snd y := by
  simp only [phase, WithLp.prod_inner_apply, SeparationSpec.join,
    AddChar.map_add_eq_mul, Circle.coe_mul]
  rfl

/-- The two-column estimate with row-wise absolute values. -/
theorem bilinear : bilinearStatement := by
  intro V W _ _ _ _ _ _ A B j s hs
  let Z := Joint V W
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  have hdim : Module.finrank ℝ Z = Module.finrank ℝ V + Module.finrank ℝ W := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ V W).toLinearEquiv.finrank_eq, Module.finrank_prod]
  have hdi : Module.finrank ℝ Z < s - 2*j := by omega
  let w : Z → ℝ := fun v => (radius v ^ (s-2*j))⁻¹
  have hw₀ (v : Z) : 0 ≤ w v := inv_nonneg.mpr (pow_nonneg (radius_pos v).le _)
  have hw : Integrable w := radius_integrable hdi
  let J := ∫ v, w v
  have hJ : 0 ≤ J := integral_nonneg hw₀
  obtain ⟨M, hM, htest⟩ := frequencyTests A j
  obtain ⟨N, hN, htest'⟩ := frequencyTests B j
  let A' := jointWindow A B
  obtain ⟨D, hD, hKern⟩ := kernelRepresentation A' s (show Module.finrank ℝ Z < s by omega)
  refine ⟨D * M * N * (J+1), by positivity, ?_⟩
  intro ι β γ rows cols₁ cols₂ a b x y K U L R hU hx hy hK hL hR
  have hex (h : ι) : ∃ F : Z → ℂ, Integrable F ∧
      (∀ v, ‖F v‖ ≤ D * U * (radius v ^ s)⁻¹) ∧
      (h ∈ rows → ∀ p ∈ A'.core, K h p = ∫ v, F v * phase v p) := by
    by_cases hh : h ∈ rows
    · obtain ⟨F, _, hi, hb, he⟩ := hKern (K h) U hU (hK h hh)
      exact ⟨F, hi, hb, fun _ => he⟩
    · exact ⟨0, integrable_zero _ _ _, fun v => by
        simp only [Pi.zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg hD.le hU) (inv_nonneg.2 (pow_nonneg (radius_pos v).le _)),
        fun h => (hh h).elim⟩
  choose F hFi hFb hFe using hex
  let p := fun (v : Z) => columnSum cols₁ a x (phase v.fst)
  let q := fun (v : Z) => columnSum cols₂ b y (phase v.snd)
  let G := fun h (v : Z) => F h v * (p v h * q v h)
  have hp (h : ι) : Continuous (fun (v : Z) => p v h) :=
    (sumPhase_continuous cols₁ a x h).comp (WithLp.fstL 2 ℝ V W).continuous
  have hq (h : ι) : Continuous (fun (v : Z) => q v h) :=
    (sumPhase_continuous cols₂ b y h).comp (WithLp.sndL 2 ℝ V W).continuous
  have hG (h : ι) : Integrable (G h) := (hFi h).mul_bdd
    ((hp h).mul (hq h)).aestronglyMeasurable
    (c := (∑ i ∈ cols₁, ‖a h i‖) * (∑ k ∈ cols₂, ‖b h k‖))
    (Eventually.of_forall fun v => by
      rw [norm_mul]
      exact mul_le_mul (sumPhase_bound cols₁ a x h v.fst) (sumPhase_bound cols₂ b y h v.snd)
        (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have heq (h : ι) (hh : h ∈ rows) :
      (∑ i ∈ cols₁, ∑ k ∈ cols₂, a h i * b h k * K h (join (x i) (y k))) = ∫ v, G h v := by
    rw [← Finset.sum_product']
    rw [columnIntegral (cols₁ ×ˢ cols₂) (fun ik => a h ik.1 * b h ik.2)
      (fun ik => join (x ik.1) (y ik.2)) (hFi h) (fun ik hik =>
        hFe h hh _ ⟨hx _ (Finset.mem_product.1 hik).1, hy _ (Finset.mem_product.1 hik).2⟩)]
    apply integral_congr_ae
    filter_upwards with v
    congr 1
    simp only [Finset.sum_product, phase_join, p, q, columnSum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hL₀ := hL.1
  have hR₀ := hR.1
  have hpoint (v : Z) :
      (∑ h ∈ rows, ‖G h v‖) ≤ (D * U * M * L * N * R) * w v := by
    let t := D * U * (radius v ^ s)⁻¹
    have ht : 0 ≤ t := mul_nonneg (mul_nonneg hD.le hU) (inv_nonneg.2 (pow_nonneg (radius_pos v).le _))
    have hrf : radius v.fst ≤ radius v := max_le_max_left _ (WithLp.norm_fst_le V v)
    have hrs : radius v.snd ≤ radius v := max_le_max_left _ (WithLp.norm_snd_le V v)
    have hLp := phaseRows A j rows cols₁ a x hM hx hL htest v.fst
    have hRq := phaseRows B j rows cols₂ b y hN hy hR htest' v.snd
    have hp' : rowNorm rows (p v) ≤ M * radius v ^ j * L := hLp.trans (by
      gcongr; exact (radius_pos v.fst).le)
    have hq' : rowNorm rows (q v) ≤ N * radius v ^ j * R := hRq.trans (by
      gcongr; exact (radius_pos v.snd).le)
    calc
      _ ≤ ∑ h ∈ rows, t * (‖p v h‖ * ‖q v h‖) := by
        apply Finset.sum_le_sum
        intro h _
        simp only [G, norm_mul]
        exact mul_le_mul_of_nonneg_right (hFb h v) (by positivity)
      _ = t * ∑ h ∈ rows, ‖p v h‖ * ‖q v h‖ := by rw [Finset.mul_sum]
      _ ≤ t * (rowNorm rows (p v) * rowNorm rows (q v)) :=
        mul_le_mul_of_nonneg_left (row_cs _ _ _) ht
      _ ≤ t * ((M * radius v ^ j * L) * (N * radius v ^ j * R)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hp' hq' (rowNorm_nonneg _ _) (by have := (radius_pos v).le; positivity)) ht
      _ = _ := by
        dsimp [t, w]
        rw [← combine_powers v (show 2*j ≤ s by omega), pow_mul, pow_two]
        ring
  calc
    _ = ∑ h ∈ rows, ‖∫ v, G h v‖ := Finset.sum_congr rfl fun h hh => congrArg norm (heq h hh)
    _ ≤ ∑ h ∈ rows, ∫ v, ‖G h v‖ :=
      Finset.sum_le_sum fun h _ => norm_integral_le_integral_norm (G h)
    _ = ∫ v, ∑ h ∈ rows, ‖G h v‖ :=
      (integral_finsetSum _ (fun h _ => (hG h).norm)).symm
    _ ≤ ∫ v, (D * U * M * L * N * R) * w v :=
      integral_mono (integrable_finsetSum _ fun h _ => (hG h).norm) (hw.const_mul _) hpoint
    _ ≤ _ := by
      rw [integral_const_mul]
      change (D * U * M * L * N * R) * J ≤ _
      calc
        _ ≤ (D * U * M * L * N * R) * (J+1) := by gcongr; linarith
        _ = _ := by ring


private theorem divisorTests {ι β δ : Type} (A : Window V)
    (rows : Finset ι) (cols : Finset β) (divs : β → Finset δ)
    (a : ι → β → ℂ) (z : β → ℂ) (w : β → δ → ℂ) (x : β → δ → V)
    {L : ℝ} (hL : MatrixRows rows cols a L) :
    SmoothRows A 0 rows (cols.sigma divs) (fun h i => a h i.1 * z i.1 * w i.1 i.2)
      (fun i => x i.1 i.2) (L * rowNorm cols (fun i => z i * (divisorSum divs w i : ℂ))) := by
  refine ⟨mul_nonneg hL.1 (rowNorm_nonneg _ _), ?_⟩
  intro test _ _ ht
  have hb (v : V) : ‖test v‖ ≤ 1 := by
    simpa only [norm_iteratedFDeriv_zero] using (ht v (mem_univ v)).2 0 le_rfl
  let c := fun i => z i * ∑ d ∈ divs i, w i d * test (x i d)
  have heq (h : ι) :
      columnSum (cols.sigma divs) (fun h i => a h i.1 * z i.1 * w i.1 i.2)
        (fun i => x i.1 i.2) test h = ∑ i ∈ cols, a h i * c i := by
    simp only [columnSum, Finset.sum_sigma, c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => by ring
  rw [congrArg (rowNorm rows) (funext heq)]
  refine (hL.2 c).trans (mul_le_mul_of_nonneg_left (rowNorm_mono cols ?_) hL.1)
  intro i _
  have hsum : ‖∑ d ∈ divs i, w i d * test (x i d)‖ ≤ divisorSum divs w i := by
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun d _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have hn : 0 ≤ divisorSum divs w i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  simpa only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn] using
    mul_le_mul_of_nonneg_left hsum (norm_nonneg (z i))

/-- Unit-bounded divisor weights cost at most the number of selected divisors. -/
theorem divisorSum_le_card {β δ : Type} (divs : β → Finset δ) (w : β → δ → ℂ)
    (i : β) (hw : ∀ d ∈ divs i, ‖w i d‖ ≤ 1) :
    divisorSum divs w i ≤ (divs i).card := by
  calc
    _ ≤ ∑ _ ∈ divs i, (1 : ℝ) := Finset.sum_le_sum hw
    _ = _ := by simp

/-- At order zero, divisor summation is absorbed in each column coefficient. -/
theorem divisor : divisorStatement := by
  intro V W _ _ _ _ _ _ A B s hs
  obtain ⟨C, hC, hbil⟩ := bilinear V W A B 0 s (by simpa using hs)
  refine ⟨C, hC, ?_⟩
  intro ι β γ δ ε rows cols₁ cols₂ divs₁ divs₂ a b z z' w w' x y K U L R
    hU hx hy hK hL hR
  have hh := hbil rows (cols₁.sigma divs₁) (cols₂.sigma divs₂)
    (fun h i => a h i.1 * z i.1 * w i.1 i.2) (fun h k => b h k.1 * z' k.1 * w' k.1 k.2)
    (fun i => x i.1 i.2) (fun k => y k.1 k.2) K U _ _ hU
    (fun i hi => hx i.1 (Finset.mem_sigma.1 hi).1 i.2 (Finset.mem_sigma.1 hi).2)
    (fun k hk => hy k.1 (Finset.mem_sigma.1 hk).1 k.2 (Finset.mem_sigma.1 hk).2) hK
    (divisorTests A rows cols₁ divs₁ a z w x hL) (divisorTests B rows cols₂ divs₂ b z' w' y hR)
  convert hh using 1
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  simp only [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

end LocalUniformity.Eisenstein.Separation
