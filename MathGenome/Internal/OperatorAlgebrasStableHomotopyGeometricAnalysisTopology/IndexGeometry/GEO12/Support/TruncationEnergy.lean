import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import MathGenome.Internal.FourierSobolev.P102.U2.ApproximateIdentities
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TruncationEnergy
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace
namespace IndexGeometry.GEO12.TruncationEnergy
open WeakCylinders
variable {n : ℕ} {U : Set (Point n)} {w φ : Scalar n} {g : Field n}

theorem localL2 (h : LocalEnergy U w g) {K : Set (Point n)} (hs : K ⊆ U)
    (hc : IsCompact K) : MemLp w 2 (measureOn K) ∧ MemLp g 2 (measureOn K) := by
  have ht := h.2.2.1 K hs hc
  rw [energyNorm, ENNReal.rpow_lt_top_iff_of_pos (by norm_num), ENNReal.add_lt_top,
    ENNReal.pow_lt_top_iff, ENNReal.pow_lt_top_iff] at ht
  exact ⟨ht.1.resolve_right (by decide), ht.2.resolve_right (by decide)⟩

private def shift (b d : ℝ) : Scalar n := fun z => b - d * z.1

private theorem shift_cont (b d : ℝ) : Continuous (shift (n := n) b d) :=
  continuous_const.sub (continuous_const.mul continuous_fst)

private theorem test_deriv (h : Test U φ) (v : Point n) :
    Continuous (fun z => fderiv ℝ φ z v) ∧
    Function.support (fun z => fderiv ℝ φ z v) ⊆ tsupport φ := by
  refine ⟨(h.1.continuous_fderiv (by simp)).clm_apply continuous_const, ?_⟩
  intro z hz
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  show fderiv ℝ φ z ≠ 0
  intro he
  exact hz (by simp [he])

private theorem shift_ibp (h : Test U φ) (b d : ℝ) (v : Point n) :
    (∫ z, shift b d z * fderiv ℝ φ z v ∂measureOn U) =
      d * v.1 * ∫ z, φ z ∂measureOn U := by
  have hd (z : Point n) : HasFDerivAt (shift b d)
      (0 - d • ContinuousLinearMap.fst ℝ ℝ (Space n)) z :=
    (hasFDerivAt_const b z).sub ((hasFDerivAt_fst).const_mul d)
  have he : (fun z => fderiv ℝ (shift b d) z v * φ z) =
      fun z => -(d * v.1) * φ z := by
    ext z
    simp [(hd z).fderiv]
  have hi := test_deriv h v
  have hc : HasCompactSupport (fun z => fderiv ℝ φ z v) :=
    HasCompactSupport.of_support_subset_isCompact h.2.1 hi.2
  unfold measureOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => shift b d z * fderiv ℝ φ z v) (fun z hz =>
    mul_eq_zero_of_right _ (not_ne_iff.mp (fun hn => hz (h.2.2 (hi.2 hn))))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := φ) (fun z hz =>
      not_ne_iff.mp (fun hn => hz (h.2.2 (subset_tsupport φ hn))))]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable, he, integral_const_mul]
  · ring
  · rw [he]
    exact (h.1.continuous.integrable_of_hasCompactSupport h.2.1).const_mul _
  · exact ((shift_cont b d).mul hi.1).integrable_of_hasCompactSupport hc.mul_left
  · exact ((shift_cont b d).mul h.1.continuous).integrable_of_hasCompactSupport h.2.1.mul_left
  · exact fun z _ => (hd z).differentiableAt
  · exact fun z _ => h.1.differentiable (by simp) z

private theorem shift_integrable (h : Test U φ) (b d : ℝ) (v : Point n) :
    Integrable (fun z => shift b d z * fderiv ℝ φ z v) (measureOn U) := by
  have hi := test_deriv h v
  have hc : HasCompactSupport (fun z => fderiv ℝ φ z v) :=
    HasCompactSupport.of_support_subset_isCompact h.2.1 hi.2
  unfold measureOn
  exact ((shift_cont b d).mul hi.1).integrable_of_hasCompactSupport hc.mul_left

private theorem test_integrable (h : LocalEnergy U w g) (hp : Test U φ) (v : Point n) :
    Integrable (fun z => w z * fderiv ℝ φ z v) (measureOn U) := by
  have hi := test_deriv hp v
  have hc : HasCompactSupport (fun z => fderiv ℝ φ z v) :=
    HasCompactSupport.of_support_subset_isCompact hp.2.1 hi.2
  have hm := (localL2 h hp.2.2 hp.2.1).1
  unfold measureOn at hm
  have hx := hm.integrable_mul (hi.1.memLp_of_hasCompactSupport (p := 2) hc)
  apply Integrable.integrableOn
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp hx
  intro z hz
  apply hi.2
  exact right_ne_zero_of_mul hz

theorem affine_local (h : LocalEnergy U w g) (a b d : ℝ) :
    LocalEnergy U (affineTime a b d w) (a • g) := by
  have he : affineTime a b d w = (fun z => a * w z) + shift b d := by
    ext z
    simp [affineTime, shift, add_sub_assoc]
  rw [he]
  refine ⟨(h.1.const_mul a).add (shift_cont b d).aestronglyMeasurable,
    h.2.1.const_smul a, ?_, ?_⟩
  · intro K hs hc
    obtain ⟨hw, hg⟩ := localL2 h hs hc
    have ht : MemLp (shift (n := n) b d) 2 (measureOn K) :=
      (memLp_two_iff_integrable_sq (shift_cont b d).aestronglyMeasurable).mpr
        (((shift_cont b d).pow 2).continuousOn.integrableOn_compact hc)
    unfold energyNorm
    rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num), ENNReal.add_lt_top,
      ENNReal.pow_lt_top_iff, ENNReal.pow_lt_top_iff]
    exact ⟨Or.inl ((hw.const_mul a).add ht), Or.inl (hg.const_smul a)⟩
  · intro ψ hp v
    simp only [Pi.smul_apply, real_inner_smul_left, Pi.add_apply, add_mul, mul_assoc]
    rw [integral_add ((test_integrable h hp (0,v)).const_mul a)
        (shift_integrable hp b d (0,v)), integral_const_mul, integral_const_mul,
        shift_ibp hp, h.2.2.2 ψ hp v]
    simp

private theorem integral_add_nonpos {α : Type} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : ∫ x, u x ∂μ = 0) (hv : Integrable v μ)
    (hle : ∫ x, v x ∂μ ≤ 0) : ∫ x, u x + v x ∂μ ≤ 0 := by
  by_cases hi : Integrable (fun x => u x + v x) μ
  · have hiu : Integrable u μ := by
      change Integrable (u + v) μ at hi
      simpa using hi.sub hv
    rwa [integral_add hiu hv, hu, zero_add]
  · rw [integral_undef hi]

theorem affine_subsolution {l L D F : ℝ} {A : Diffusion n} {B : Field n}
    {f : Scalar n} (h : WeakSolution U l L D F A B f w)
    (a b d : ℝ) (hd : |a| * F ≤ d) :
    Subsolution U l L D A B (affineTime a b d w) := by
  obtain ⟨hc, hf, _, g, hg, hsol⟩ := h
  refine ⟨hc, a • g, affine_local hg a b d, ?_⟩
  intro ψ hp hn
  let u := fun z => -w z * fderiv ℝ ψ z (1, 0) + fderiv ℝ ψ z (0, A z (g z)) -
    (⟪B z, g z⟫_ℝ + f z) * ψ z
  have hu : ∫ z, a * u z ∂measureOn U = 0 := by
    rw [integral_const_mul, show (∫ z, u z ∂measureOn U) = 0 from hsol ψ hp, mul_zero]
  have hi : Integrable ψ (measureOn U) := by
    unfold measureOn
    exact hp.1.continuous.integrable_of_hasCompactSupport hp.2.1
  have hi' : Integrable (fun z => a * f z * ψ z) (measureOn U) := by
    apply hi.bdd_mul (c := |a| * F) (hf.2.1.const_mul a)
    filter_upwards [hf.2.2] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have ht := shift_integrable hp b d (1,0)
  unfold WeakCylinders.residual
  calc
    _ = ∫ z, a * u z + (a * f z * ψ z - shift b d z * fderiv ℝ ψ z (1,0)) ∂measureOn U := by
      apply integral_congr_ae
      filter_upwards with z
      have he : ((0, A z ((a • g) z)) : Point n) = a • ((0, A z (g z)) : Point n) := by
        simp [Prod.smul_mk]
      rw [he, map_smul, Pi.smul_apply, real_inner_smul_right]
      simp only [u, affineTime, shift, Pi.zero_apply, smul_eq_mul]
      ring
    _ ≤ 0 := by
      refine integral_add_nonpos hu (hi'.sub ht) ?_
      rw [integral_sub hi' ht, shift_ibp hp, mul_one, sub_nonpos, ← integral_const_mul]
      apply integral_mono_ae hi' (hi.const_mul d)
      filter_upwards [hf.2.2] with z hz
      apply mul_le_mul_of_nonneg_right _ (hn z)
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hz (abs_nonneg a)).trans hd)

theorem affine : Specs.IndexGeometry.GEO12.TruncationEnergy.affine := by
  intro n R c l L D F A B f w _ h
  exact affine_subsolution h

/-- Here p = χ ∇y, q = y ∇χ and r = χ y. Completing the diffusion
square controls the full product gradient directly. -/
theorem cutoff_absorption {l L D : ℝ} (hl : 0 < l)
    (A : Space n →L[ℝ] Space n) (B : Space n) (hB : ‖B‖ ≤ D)
    (hs : ∀ v u, ⟪A v, u⟫_ℝ = ⟪v, A u⟫_ℝ)
    (ha : ∀ v, l * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ ∧ ⟪A v, v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (p q : Space n) (r : ℝ) :
    l / 2 * ‖p + q‖ ^ 2 ≤
      ⟪A p, p⟫_ℝ + 2 * ⟪A p, q⟫_ℝ - ⟪B, p⟫_ℝ * r +
        (L + l / 2) * ‖q‖ ^ 2 + D ^ 2 * r ^ 2 / l := by
  have hD := (norm_nonneg B).trans hB
  have hc : ⟪A q, p⟫_ℝ = ⟪A p, q⟫_ℝ := (hs q p).trans (real_inner_comm _ _)
  have hsum := (ha (p + q)).1
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hc] at hsum
  have htri : ‖p‖ ≤ ‖p + q‖ + ‖q‖ := by
    simpa using norm_sub_le (p + q) q
  have hb : ⟪B, p⟫_ℝ * r ≤ D * (‖p + q‖ + ‖q‖) * |r| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm B p).trans
      (mul_le_mul hB htri (norm_nonneg _) hD)) (abs_nonneg _)
  have hy (s : ℝ) : D * s * |r| ≤ l / 2 * s ^ 2 + D ^ 2 * r ^ 2 / l / 2 := by
    apply le_of_mul_le_mul_left _ hl
    field_simp
    nlinarith [sq_nonneg (l * s - D * |r|), congrArg (fun t => D ^ 2 * t) (sq_abs r)]
  linarith [hy ‖p + q‖, hy ‖q‖, (ha q).2]

theorem truncate_nonneg (v : Scalar n) (k : ℝ) (z : Point n) :
    0 ≤ truncate k v z := le_max_right _ _

theorem truncate_nested (v : Scalar n) (k j : ℝ) (hj : 0 ≤ j) :
    truncate j (truncate k v) = truncate (k + j) v := by
  ext z
  unfold truncate
  simp only [max_def] ; split_ifs <;> linarith

def spatialGrad (χ : Scalar n) : Field n :=
  fun z => (InnerProductSpace.toDual ℝ (Space n)).symm (dx χ z)

lemma spatialGrad_cont {χ : Scalar n} (hc : ContDiff ℝ ∞ χ) :
    Continuous (spatialGrad χ) := by
  apply (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp
  exact (hc.continuous_fderiv (by simp)).clm_comp continuous_const

private lemma compact_top {E : Type} [NormedAddCommGroup E] {u : Point n → E}
    (h : Continuous u) {K : Set (Point n)} (hk : IsCompact K) :
    MemLp u ∞ (measureOn K) := by
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn h.continuousOn
  exact memLp_top_of_bound h.aestronglyMeasurable C
    ((ae_restrict_mem hk.measurableSet).mono hC)

private lemma compact_pair {u ψ : Scalar n} (hc : Continuous ψ)
    (hk : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U)
    (hu : ∀ K ⊆ U, IsCompact K → MemLp u 2 (measureOn K)) :
    Integrable (fun z => u z * ψ z) (measureOn U) := by
  have hm := hu _ hs hk
  unfold measureOn at hm
  have hx := hm.integrable_mul (hc.memLp_of_hasCompactSupport (p := 2) hk)
  apply Integrable.integrableOn
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).mp hx
  exact fun z hz => subset_tsupport ψ (right_ne_zero_of_mul hz)

theorem cutoff_local {χ : Scalar n} (hc : ContDiff ℝ ∞ χ) (hw : LocalEnergy U w g) :
    LocalEnergy U (χ * w) (χ • g + w • spatialGrad χ) := by
  have hd := spatialGrad_cont hc
  refine ⟨hc.continuous.aestronglyMeasurable.mul hw.1,
    (hc.continuous.aestronglyMeasurable.smul hw.2.1).add
      (hw.1.smul hd.aestronglyMeasurable), ?_, ?_⟩
  · intro K hs hk
    obtain ⟨hm, hg⟩ := localL2 hw hs hk
    have hχ := compact_top hc.continuous hk
    have hg' : MemLp (χ • g) 2 (measureOn K) := hχ.smul hg
    unfold energyNorm
    rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num), ENNReal.add_lt_top,
      ENNReal.pow_lt_top_iff, ENNReal.pow_lt_top_iff]
    exact ⟨Or.inl (hχ.mul hm), Or.inl (hg'.add (hm.smul (compact_top hd hk)))⟩
  intro ψ hp v
  have ht : Test U (χ * ψ) :=
    ⟨hc.mul hp.1, hp.2.1.mul_left, tsupport_mul_subset_right.trans hp.2.2⟩
  have hi := compact_pair (u := fun z => ⟪g z, v⟫_ℝ) ht.1.continuous ht.2.1 ht.2.2
    (fun K hs hk => by
      have hg := (localL2 hw hs hk).2
      apply (hg.norm.mul_const ‖v‖).mono' (hg.aestronglyMeasurable.inner aestronglyMeasurable_const)
      exact Eventually.of_forall (fun z => norm_inner_le_norm _ _))
  let δ := fun z => fderiv ℝ χ z (0,v)
  have hcδ : Continuous δ := (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hj := compact_pair (u := w) (ψ := δ * ψ) (hcδ.mul hp.1.continuous)
    hp.2.1.mul_left (tsupport_mul_subset_right.trans hp.2.2)
    (fun K hs hk => (localL2 hw hs hk).1)
  have hk := test_integrable hw ht (0,v)
  calc
    _ = ∫ z, ⟪g z, v⟫_ℝ * (χ * ψ) z + w z * (δ * ψ) z ∂measureOn U := by
      apply integral_congr_ae
      filter_upwards with z
      change ⟪χ z • g z + w z • spatialGrad χ z, v⟫_ℝ * ψ z = _
      simp only [Pi.mul_apply, inner_add_left,
        real_inner_smul_left, spatialGrad, InnerProductSpace.toDual_symm_apply,
        dx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, δ]
      ring
    _ = -(∫ z, w z * fderiv ℝ (χ * ψ) z (0,v) - w z * (δ * ψ) z ∂measureOn U) := by
      rw [integral_add hi hj, hw.2.2.2 _ ht v, integral_sub hk hj]
      ring
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      rw [fderiv_mul (hc.differentiable (by simp) z) (hp.1.differentiable (by simp) z)]
      simp only [Pi.mul_apply, add_apply, smul_apply,
        smul_eq_mul, δ]
      ring

open scoped NNReal Topology

/-- The cutoff need not die off near the terminal time. -/
lemma exhaust_top {R : ℝ} {c : Point n} {F : Point n → ℝ≥0∞} {M : ℝ≥0∞}
    (hR : 0 < R)
    (h : ∀ᵐ t ∂volume.restrict (Ioo (c.1 - R^2) c.1),
      (∫⁻ z, F z ∂measureOn (Q R c ∩ {z | z.1 < t})) ≤ M) :
    (∫⁻ z, F z ∂measureOn (Q R c)) ≤ M := by
  obtain ⟨u, hu, hb, ht⟩ := exists_seq_strictMono_tendsto c.1
  let S := fun i => Q R c ∩ {z | z.1 < u i}
  have hm : Monotone S :=
    fun _ _ hij _ hz => ⟨hz.1, lt_of_lt_of_le hz.2 (hu.monotone hij)⟩
  have he : Q R c = ⋃ i, S i := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun _ => inter_subset_left)
    obtain ⟨i, hi⟩ := (ht.eventually (lt_mem_nhds hz.1.2)).exists
    exact mem_iUnion.mpr ⟨i, hz, hi⟩
  unfold measureOn
  rw [he, setLIntegral_iUnion_of_directed F hm.directed_le]
  apply iSup_le
  intro i
  have hp : max (u i) (c.1 - R^2) < c.1 := max_lt (hb i) (sub_lt_self _ (by positivity))
  have hm' : volume (Ioo (max (u i) (c.1 - R^2)) c.1) ≠ 0 :=
    (isOpen_Ioo.measure_pos _ (Set.nonempty_Ioo.mpr hp)).ne'
  have hs : Ioo (max (u i) (c.1 - R^2)) c.1 ⊆ Ioo (c.1 - R^2) c.1 :=
    Ioo_subset_Ioo (le_max_right _ _) le_rfl
  obtain ⟨t, htm, ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm'
    (h.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)))
  have hst : S i ⊆ Q R c ∩ {z | z.1 < t} := fun _ hz =>
    ⟨hz.1, lt_trans hz.2 (lt_of_le_of_lt (le_max_left _ _) htm.1)⟩
  exact le_trans (lintegral_mono_set hst) ht'

theorem endpoint_bound {R : ℝ} {c : Point n} {M : ℝ≥0∞}
    (hR : 0 < R) (hw : LocalEnergy (Q R c) w g)
    (h : ∀ᵐ t ∂volume.restrict (Ioo (c.1 - R^2) c.1),
      (∫⁻ x in Metric.ball c.2 R, ENNReal.ofReal ((w (t,x))^2)) +
      (∫⁻ z, ‖g z‖ₑ ^ 2 ∂measureOn (Q R c ∩ {z | z.1 < t})) ≤ M) :
    sliceSup R c w + eLpNorm g 2 (measureOn (Q R c)) ^ 2 ≤ M + M := by
  apply add_le_add
  · exact essSup_le_of_ae_le M (h.mono fun _ ht => le_trans le_self_add ht)
  · have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hw.2.1
    norm_num at he
    rw [he]
    exact exhaust_top hR (h.mono fun _ ht => le_trans le_add_self ht)

/-- A localized estimate at interior times suffices for the global bound. -/
theorem energy_of_interior
    (h : ∀ (n : ℕ) (l L : ℝ), 0 < l → l ≤ L → ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ} {c : Point n} {D : ℝ} {A : Diffusion n} {B : Field n}
        {y : Scalar n} {G : Field n}, 0 < R → Coefficients (Q R c) l L D A B →
        LocalEnergy (Q R c) y G →
        (∀ φ, Test (Q R c) φ → (∀ z, 0 ≤ φ z) →
          WeakCylinders.residual (Q R c) A B 0 y G φ ≤ 0) →
        (∀ᵐ z ∂measureOn (Q R c), 0 ≤ y z) →
        ∀ χ, Cutoff R c χ →
        ∀ᵐ t ∂volume.restrict (Ioo (c.1 - R^2) c.1),
          (∫⁻ x in Metric.ball c.2 R, ENNReal.ofReal (((χ * y) (t,x))^2)) +
          (∫⁻ z, ‖(χ • G + y • spatialGrad χ) z‖ₑ ^ 2
            ∂measureOn (Q R c ∩ {z | z.1 < t})) ≤
          ENNReal.ofReal C * cutoffCost (Q R c) D χ y) :
    Specs.IndexGeometry.GEO12.TruncationEnergy.energy := by
  intro n l L hl hL
  obtain ⟨C, hc, he⟩ := h n l L hl hL
  refine ⟨C + C, by positivity, ?_⟩
  intro R c D A B y hR hy hn χ hχ
  obtain ⟨hcoeff, G, hG, hsub⟩ := hy
  have hi := cutoff_local hχ.1 hG
  refine ⟨_, hi, ?_⟩
  rw [ENNReal.ofReal_add hc.le hc.le, add_mul]
  exact endpoint_bound hR hi (he hR hcoeff hG hsub hn χ hχ)


/-- Smooth slopes with the strict superlevel convention at zero. -/
def slope (j : ℕ) (x : ℝ) := Real.smoothTransition (((j : ℝ) + 1) * x)

def primitive (j : ℕ) (x : ℝ) := ∫ s in (0 : ℝ)..x, slope j s

lemma slope_smooth (j : ℕ) : ContDiff ℝ ∞ (slope j) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

lemma slope_range (j : ℕ) (x : ℝ) : slope j x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma slope_mono (j : ℕ) : Monotone (slope j) :=
  fun _ _ h => Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left h (by positivity))

lemma slope_norm (j : ℕ) (x : ℝ) : ‖slope j x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (slope_range j x).1]
  exact (slope_range j x).2

lemma primitive_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (primitive j) (slope j x) x := by
  have hc := (slope_smooth j).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma primitive_cont (j : ℕ) : Continuous (primitive j) :=
  continuous_iff_continuousAt.mpr fun x => (primitive_deriv j x).continuousAt

lemma primitive_norm (j : ℕ) (x : ℝ) : ‖primitive j x‖ ≤ ‖x‖ := by
  simpa [primitive] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := x) (fun s _ => slope_norm j s)

lemma slope_limit (x : ℝ) :
    Tendsto (fun j => slope j x) atTop (𝓝 (if 0 < x then (1 : ℝ) else 0)) := by
  split_ifs with h
  · apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1 / x))] with j hj
    exact (Real.smoothTransition.one_of_one_le
      ((div_le_iff₀ h).mp (le_trans hj (le_add_of_nonneg_right zero_le_one)))).symm
  · apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun j => (Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (j : ℝ) + 1) (le_of_not_gt h))).symm

lemma primitive_limit (x : ℝ) :
    Tendsto (fun j => primitive j x) atTop (𝓝 (max x 0)) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    have ht := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Ioc 0 x)) (F := slope) (f := fun _ => (1 : ℝ))
      (fun _ => 1) (fun j => (slope_smooth j).continuous.aestronglyMeasurable)
      (integrable_const _) (fun j => Eventually.of_forall (slope_norm j))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
        simpa [hs.1] using slope_limit s)
    simpa [primitive, intervalIntegral.integral_of_le hx, Real.volume_real_Ioc,
      max_eq_left hx] using ht
  · rw [max_eq_right hx]
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun j => ?_
    unfold primitive
    have hz : EqOn (slope j) (fun _ => (0 : ℝ)) (uIcc 0 x) := by
      rw [uIcc_of_ge hx]
      exact fun s hs => Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.2)
    dsimp only
    rw [intervalIntegral.integral_congr hz]
    simp

variable {l L D : ℝ} {A : Diffusion n} {B : Field n}

lemma diffusion_bound (hc : Coefficients U l L D A B) :
    ∀ᵐ z ∂measureOn U, ‖A z‖ ≤ L := by
  filter_upwards [hc.2.2.2.2.2] with z hz
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hz.2.1]
  apply ciSup_le
  intro x
  have hL := hc.1.le.trans hc.2.1
  have h0 : 0 ≤ ⟪A z x, x⟫_ℝ :=
    le_trans (mul_nonneg hc.1.le (sq_nonneg _)) (hz.2.2 x).1
  simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real, abs_div, abs_of_nonneg h0, abs_sq]
  by_cases hx : x = 0
  · simpa [hx] using hL
  exact (div_le_iff₀ (by positivity)).mpr (hz.2.2 x).2

lemma flux_localL2 (hc : Coefficients U l L D A B) (hw : LocalEnergy U w g)
    {K : Set (Point n)} (hs : K ⊆ U) (hk : IsCompact K) :
    MemLp (fun z => A z (g z)) 2 (measureOn K) ∧
    MemLp (fun z => ⟪B z, g z⟫_ℝ) 2 (measureOn K) := by
  have hm : measureOn K ≤ measureOn U := Measure.restrict_mono hs le_rfl
  have hg := (localL2 hw hs hk).2
  have ha : AEStronglyMeasurable (fun z => A z (g z)) (measureOn U) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
      hc.2.2.2.1 hw.2.1
  constructor
  · apply (hg.norm.const_mul L).mono' (ha.mono_measure hm)
    filter_upwards [(diffusion_bound hc).filter_mono (ae_mono hm)] with z hz
    exact ((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  · apply (hg.norm.const_mul D).mono' ((hc.2.2.2.2.1.inner hw.2.1).mono_measure hm)
    filter_upwards [hc.2.2.2.2.2.filter_mono (ae_mono hm)] with z hz
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz.1 (norm_nonneg _))

def spatialTerm (A : Diffusion n) (B g : Field n) (φ : Scalar n) : Scalar n :=
  fun z => fderiv ℝ φ z (0, A z (g z)) - ⟪B z, g z⟫_ℝ * φ z

lemma spatial_integrable (hc : Coefficients U l L D A B) (hw : LocalEnergy U w g)
    (hp : Test U φ) : Integrable (spatialTerm A B g φ) (measureOn U) := by
  have hf := hp.1.continuous_fderiv (by simp)
  have hk : HasCompactSupport (fun z => ‖fderiv ℝ φ z‖) :=
    HasCompactSupport.of_support_subset_isCompact hp.2.1 (fun z hz =>
      tsupport_fderiv_subset ℝ (subset_tsupport _ (norm_ne_zero_iff.mp hz)))
  have hs : tsupport (fun z => ‖fderiv ℝ φ z‖) ⊆ U := by
    apply Subset.trans _ ((tsupport_fderiv_subset ℝ (f := φ)).trans hp.2.2)
    exact closure_mono (fun z hz => norm_ne_zero_iff.mp hz)
  have hi := compact_pair (u := fun z => ‖A z (g z)‖) hf.norm hk hs
    (fun K hK hk => (flux_localL2 hc hw hK hk).1.norm)
  have ha : AEStronglyMeasurable (fun z => A z (g z)) (measureOn U) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
      hc.2.2.2.1 hw.2.1
  have hv : AEStronglyMeasurable (fun z => ((0, A z (g z)) : Point n)) (measureOn U) :=
    aestronglyMeasurable_const.prodMk ha
  refine Integrable.sub ?_ (compact_pair hp.1.continuous hp.2.1 hp.2.2
    (fun K hK hk => (flux_localL2 hc hw hK hk).2))
  apply hi.mono' ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
    hf.aestronglyMeasurable hv)
  filter_upwards with z
  simpa [Prod.norm_def, mul_comm] using (fderiv ℝ φ z).le_opNorm ((0, A z (g z)) : Point n)

def above (k : ℝ) (x : ℝ) : ℝ := if k < x then 1 else 0

lemma above_meas (k : ℝ) (hw : LocalEnergy U w g) :
    AEStronglyMeasurable (fun z => above k (w z)) (measureOn U) := by
  have hm : Measurable (above k) :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  exact (hm.comp_aemeasurable hw.1.aemeasurable).aestronglyMeasurable

lemma slope_pair_limit (k : ℝ) (hw : LocalEnergy U w g) {J : Scalar n}
    (hi : Integrable J (measureOn U)) :
    Tendsto (fun j => ∫ z, slope j (w z - k) * J z ∂measureOn U) atTop
      (𝓝 (∫ z, above k (w z) * J z ∂measureOn U)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖J z‖)
  · exact fun j => (((slope_smooth j).continuous.comp_aestronglyMeasurable
      (hw.1.sub aestronglyMeasurable_const))).mul hi.aestronglyMeasurable
  · exact hi.norm
  · intro j
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (slope_norm _ _)
  · filter_upwards with z
    simpa [above, sub_pos] using (slope_limit (w z - k)).mul_const (J z)

lemma shifted_local (hw : LocalEnergy U w g) (k : ℝ) :
    LocalEnergy U (fun z => w z - k) g := by
  have he : affineTime 1 (-k) 0 w = fun z => w z - k := by ext; simp [affineTime, sub_eq_add_neg]
  simpa only [he, one_smul] using affine_local hw 1 (-k) 0

lemma primitive_pair_limit (k : ℝ) (hw : LocalEnergy U w g) (hp : Test U φ)
    (v : Point n) :
    Tendsto (fun j => ∫ z, primitive j (w z - k) * fderiv ℝ φ z v ∂measureOn U) atTop
      (𝓝 (∫ z, truncate k w z * fderiv ℝ φ z v ∂measureOn U)) := by
  have hs := shifted_local hw k
  apply tendsto_integral_of_dominated_convergence (fun z => ‖(w z - k) * fderiv ℝ φ z v‖)
  · exact fun j => ((primitive_cont j).comp_aestronglyMeasurable hs.1).mul
      (test_deriv hp v).1.aestronglyMeasurable
  · exact (test_integrable hs hp v).norm
  · intro j
    filter_upwards with z
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (primitive_norm _ _) (norm_nonneg _)
  · exact Eventually.of_forall fun z => (primitive_limit (w z - k)).mul_const _

lemma truncate_local (k : ℝ) (hw : LocalEnergy U w g)
    (hchain : ∀ j φ, Test U φ → ∀ v : Space n,
      (∫ z, slope j (w z - k) * (⟪g z, v⟫_ℝ * φ z) ∂measureOn U) =
      -(∫ z, primitive j (w z - k) * fderiv ℝ φ z (0,v) ∂measureOn U)) :
    LocalEnergy U (truncate k w) (fun z => above k (w z) • g z) := by
  have hs := shifted_local hw k
  have hv : AEStronglyMeasurable (truncate k w) (measureOn U) :=
    hs.1.sup aestronglyMeasurable_const
  have hg := (above_meas k hw).smul hw.2.1
  refine ⟨hv, hg, ?_, ?_⟩
  · intro K hK hk
    have hm : measureOn K ≤ measureOn U := Measure.restrict_mono hK le_rfl
    obtain ⟨hu, hG⟩ := localL2 hs hK hk
    unfold energyNorm
    rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num), ENNReal.add_lt_top,
      ENNReal.pow_lt_top_iff, ENNReal.pow_lt_top_iff]
    refine ⟨Or.inl (hu.mono (hv.mono_measure hm) ?_),
      Or.inl (hG.mono (hg.mono_measure hm) ?_)⟩
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (truncate_nonneg _ _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · filter_upwards with z
      unfold above
      split <;> simp
  intro ψ hp v
  have hi := compact_pair (u := fun z => ⟪g z, v⟫_ℝ) hp.1.continuous hp.2.1 hp.2.2
    (fun K hK hk => by
      have hG := (localL2 hw hK hk).2
      apply (hG.norm.mul_const ‖v‖).mono'
        (hG.aestronglyMeasurable.inner aestronglyMeasurable_const)
      exact Eventually.of_forall fun z => norm_inner_le_norm _ _)
  simp only [real_inner_smul_left, mul_assoc]
  exact tendsto_nhds_unique (slope_pair_limit k hw hi)
    ((primitive_pair_limit k hw hp (0,v)).neg.congr'
      (Eventually.of_forall fun j => (hchain j ψ hp v).symm))

lemma truncate_residual (k : ℝ) (hc : Coefficients U l L D A B)
    (hw : LocalEnergy U w g) (hp : Test U φ)
    (hchain : ∀ j, (∫ z, slope j (w z - k) * spatialTerm A B g φ z ∂measureOn U) ≤
      (∫ z, primitive j (w z - k) * fderiv ℝ φ z (1,0) ∂measureOn U)) :
    WeakCylinders.residual U A B 0 (truncate k w) (fun z => above k (w z) • g z) φ ≤ 0 := by
  have hi := spatial_integrable hc hw hp
  have hle := le_of_tendsto_of_tendsto (slope_pair_limit k hw hi)
    (primitive_pair_limit k hw hp (1,0)) (Eventually.of_forall hchain)
  have ha := hi.bdd_mul (c := 1) (above_meas k hw)
    (Eventually.of_forall fun z => by unfold above; split <;> simp)
  have hb : Integrable (fun z => truncate k w z * fderiv ℝ φ z (1,0)) (measureOn U) := by
    apply (test_integrable (shifted_local hw k) hp (1,0)).mono
    · exact ((shifted_local hw k).1.sup aestronglyMeasurable_const).mul
        (test_deriv hp (1,0)).1.aestronglyMeasurable
    filter_upwards with z
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (truncate_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _)
  unfold WeakCylinders.residual
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ((integral_sub ha hb).le.trans (sub_nonpos.mpr hle))
  filter_upwards with z
  have he : ((0, A z (above k (w z) • g z)) : Point n) =
      above k (w z) • ((0, A z (g z)) : Point n) := by simp [Prod.smul_mk]
  rw [he, map_smul, real_inner_smul_right]
  simp only [spatialTerm, Pi.zero_apply, smul_eq_mul]
  ring

theorem positivePart_of_smooth_tests
    (h : ∀ {n : ℕ} {U : Set (Point n)} {l L D : ℝ} {A : Diffusion n} {B : Field n}
      {w : Scalar n} {g : Field n}, IsOpen U → Coefficients U l L D A B → LocalEnergy U w g →
      (∀ φ, Test U φ → (∀ z, 0 ≤ φ z) → WeakCylinders.residual U A B 0 w g φ ≤ 0) →
      ∀ (k : ℝ) (j : ℕ) (φ : Scalar n), Test U φ →
        (∀ v : Space n,
          (∫ z, slope j (w z - k) * (⟪g z, v⟫_ℝ * φ z) ∂measureOn U) =
          -(∫ z, primitive j (w z - k) * fderiv ℝ φ z (0,v) ∂measureOn U)) ∧
        ((∀ z, 0 ≤ φ z) →
          (∫ z, slope j (w z - k) * spatialTerm A B g φ z ∂measureOn U) ≤
          (∫ z, primitive j (w z - k) * fderiv ℝ φ z (1,0) ∂measureOn U))) :
    Specs.IndexGeometry.GEO12.TruncationEnergy.positivePart := by
  intro n R c l L D A B w _ hw k
  obtain ⟨hc, g, hg, hsub⟩ := hw
  have ho : IsOpen (Q R c) := isOpen_Ioo.prod Metric.isOpen_ball
  have ht := h ho hc hg hsub k
  exact ⟨hc, _, truncate_local k hg (fun j ψ hp => (ht j ψ hp).1),
    fun ψ hp hn => truncate_residual k hc hg hp (fun j => (ht j ψ hp).2 hn)⟩


/-- Positive compact space-time averages. The branch for nonpositive ε
is irrelevant to the limit from above. -/
def bump (n : ℕ) (ε : ℝ) : ContDiffBump (0 : Point n) :=
  if h : 0 < ε then ⟨ε / 2, ε, by positivity, by linarith⟩ else
    ⟨1, 2, by norm_num, by norm_num⟩

def kernel (n : ℕ) (ε : ℝ) : Scalar n := (bump n ε).normed volume

lemma kernel_smooth (n : ℕ) (ε : ℝ) : ContDiff ℝ ∞ (kernel n ε) :=
  (bump n ε).contDiff_normed

lemma kernel_compact (n : ℕ) (ε : ℝ) : HasCompactSupport (kernel n ε) :=
  (bump n ε).hasCompactSupport_normed

lemma kernel_support {ε : ℝ} (hε : 0 < ε) :
    Function.support (kernel n ε) = Metric.ball 0 ε := by
  rw [kernel, ContDiffBump.support_normed_eq]
  simp [bump, hε]

lemma kernel_conditions (n : ℕ) :
    P102.U2.ApproximateIdentitiesExpected.Conditions volume (kernel n) := by
  refine ⟨fun ε _ => (kernel_smooth n ε).continuous.integrable_of_hasCompactSupport
    (kernel_compact n ε), fun ε _ => (bump n ε).integral_normed, ⟨1, zero_le_one, ?_⟩, ?_⟩
  · intro ε _
    simp only [kernel, Real.norm_eq_abs, abs_of_nonneg ((bump n ε).nonneg_normed _),
      ContDiffBump.integral_normed, le_refl]
  · intro δ hδ
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with ε hε he
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    apply norm_eq_zero.mpr
    by_contra hn
    have h : x ∈ Function.support (kernel n ε) := hn
    rw [kernel_support hε, Metric.mem_ball] at h
    exact lt_asymm (lt_trans h he) hx

def average (ε : ℝ) (u : Scalar n) : Scalar n :=
  convolution u (kernel n ε) (ContinuousLinearMap.mul ℝ ℝ) volume

lemma average_apply (ε : ℝ) (u : Scalar n) (x : Point n) :
    average ε u x = ∫ y, kernel n ε (x - y) * u y := by
  simp only [average, convolution, ContinuousLinearMap.mul_apply', mul_comm]

lemma average_smooth {u : Scalar n} (hu : MemLp u 2 volume) (ε : ℝ) :
    ContDiff ℝ ∞ (average ε u) :=
  (kernel_compact n ε).contDiff_convolution_right _ (hu.locallyIntegrable (by norm_num))
    (kernel_smooth n ε)

local instance pointHaar : (volume : Measure (Point n)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma average_limit {u : Scalar n} (hu : MemLp u 2 volume) :
    Tendsto (fun ε => eLpNorm (fun x => average ε u x - u x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  simp only [average_apply]
  exact (P102.U2.ApproximateIdentities.lp_recovery (volume : Measure (Point n)) (kernel n) (kernel_conditions n)
    2 (by norm_num) (by norm_num) u hu).2


lemma average_fderiv {u : Scalar n} (hu : MemLp u 2 volume) (ε : ℝ) (x v : Point n) :
    fderiv ℝ (average ε u) x v = ∫ y, u y * fderiv ℝ (kernel n ε) (x - y) v := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hi := hu.locallyIntegrable (by norm_num)
  have hd : ContDiff ℝ 1 (kernel n ε) := (kernel_smooth n ε).of_le (by simp)
  have h := (kernel_compact n ε).hasFDerivAt_convolution_right L hi hd x
  have hint := ((kernel_compact n ε).fderiv ℝ).convolutionExists_right
    (ContinuousLinearMap.precompR (Point n) L) hi (hd.continuous_fderiv (by simp)) x
  unfold average
  rw [h.fderiv]
  exact ContinuousLinearMap.integral_apply hint v

def reflected (ε : ℝ) (x : Point n) : Scalar n := fun y => kernel n ε (x - y)

lemma reflected_deriv (ε : ℝ) (x y v : Point n) :
    fderiv ℝ (reflected ε x) y v = -fderiv ℝ (kernel n ε) (x - y) v := by
  have h := ((kernel_smooth n ε).differentiable (by simp) (x - y)).hasFDerivAt
  have he := h.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change fderiv ℝ (kernel n ε ∘ (HSub.hSub x)) y v = _
  rw [he.fderiv]
  simp

lemma reflected_support {ε : ℝ} (hε : 0 < ε) (x : Point n) :
    tsupport (reflected ε x) ⊆ Metric.closedBall x ε := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have h : x - y ∈ Function.support (kernel n ε) := hy
  rw [kernel_support hε, Metric.mem_ball, dist_zero_right] at h
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm_sub]
  exact h.le

lemma reflected_test {ε : ℝ} (hε : 0 < ε) {x : Point n}
    (hx : Metric.closedBall x ε ⊆ U) : Test U (reflected ε x) :=
  ⟨(kernel_smooth n ε).comp (contDiff_const.sub contDiff_id),
   (isCompact_closedBall x ε).of_isClosed_subset (isClosed_tsupport _) (reflected_support hε x),
   (reflected_support hε x).trans hx⟩

lemma pair_restrict {K : Set (Point n)} (hs : K ⊆ U) (_hk : IsCompact K)
    {F : Scalar n} (hF : Function.support F ⊆ K) :
    (∫ z, F z ∂measureOn U) = ∫ z, F z ∂measureOn K := by
  unfold measureOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := U) (fun z hz => not_ne_iff.mp fun h => hz (hs (hF h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := K) (fun z hz => not_ne_iff.mp fun h => hz (hF h))]

lemma average_restrict {K : Set (Point n)} (hk : IsCompact K)
    (ε : ℝ) (u : Scalar n) (x : Point n) :
    average ε (K.indicator u) x = ∫ y, u y * reflected ε x y ∂measureOn K := by
  rw [average_apply]
  change _ = ∫ y in K, u y * reflected ε x y
  rw [← integral_indicator hk.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ K <;> simp [hy, reflected, mul_comm]

lemma average_fderiv_restrict {K : Set (Point n)} (hk : IsCompact K)
    {u : Scalar n} (hu : MemLp u 2 (measureOn K)) (ε : ℝ) (x v : Point n) :
    fderiv ℝ (average ε (K.indicator u)) x v =
      -(∫ y, u y * fderiv ℝ (reflected ε x) y v ∂measureOn K) := by
  have hm : MemLp (K.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr hu
  rw [average_fderiv hm]
  change _ = -(∫ y in K, u y * fderiv ℝ (reflected ε x) y v)
  rw [← integral_indicator hk.measurableSet, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ K <;> simp [hy, reflected_deriv]

lemma average_spatial {K : Set (Point n)} (hs : K ⊆ U) (hk : IsCompact K)
    (hw : LocalEnergy U w g) {ε : ℝ} (he : 0 < ε) {x : Point n}
    (hx : Metric.closedBall x ε ⊆ K) (v : Space n) :
    fderiv ℝ (average ε (K.indicator w)) x (0,v) =
      average ε (K.indicator fun z => ⟪g z, v⟫_ℝ) x := by
  have hp := reflected_test he hx
  have hp' := reflected_test he (hx.trans hs)
  have h := hw.2.2.2 _ hp' v
  rw [pair_restrict hs hk (F := fun z => ⟪g z, v⟫_ℝ * reflected ε x z)
    (fun _ hz => hp.2.2 (subset_tsupport _ (right_ne_zero_of_mul hz))),
    pair_restrict hs hk (F := fun z => w z * fderiv ℝ (reflected ε x) z (0,v))
    (fun _ hz => hp.2.2 ((test_deriv hp (0,v)).2 (right_ne_zero_of_mul hz)))] at h
  rw [average_fderiv_restrict hk (localL2 hw hs hk).1, average_restrict hk]
  exact h.symm


def axis (i : Fin n) : Space n := EuclideanSpace.basisFun (Fin n) ℝ i

def flux (A : Diffusion n) (g : Field n) (i : Fin n) : Scalar n :=
  fun z => ⟪A z (g z), axis i⟫_ℝ

lemma component_L2 {G : Field n} (h : MemLp G 2 (measureOn U)) (v : Space n) :
    MemLp (fun z => ⟪G z, v⟫_ℝ) 2 (measureOn U) := by
  apply (h.norm.mul_const ‖v‖).mono' (h.aestronglyMeasurable.inner aestronglyMeasurable_const)
  exact Eventually.of_forall fun z => norm_inner_le_norm _ _

lemma spatial_sum (T : Point n →L[ℝ] ℝ) (v : Space n) :
    T (0,v) = ∑ i, ⟪v, axis i⟫_ℝ * T (0,axis i) := by
  let L := T.comp (ContinuousLinearMap.inr ℝ ℝ (Space n))
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply] at h
  exact h.symm.trans (Finset.sum_congr rfl fun i _ => by
    rw [real_inner_comm]; rfl)

lemma test_L2 (hp : Test U φ) (v : Point n) :
    MemLp (fun z => fderiv ℝ φ z v) 2 (measureOn U) := by
  have hi := test_deriv hp v
  unfold measureOn
  exact hi.1.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hp.2.1 hi.2)

/-- Coordinate form of the inequality on a compact set containing the test support. -/
theorem coordinate_residual {K : Set (Point n)} (hs : K ⊆ U) (hk : IsCompact K)
    (hc : Coefficients U l L D A B) (hw : LocalEnergy U w g)
    (hp : Test K φ) (hr : WeakCylinders.residual U A B 0 w g φ ≤ 0) :
    -(∫ z, w z * fderiv ℝ φ z (1,0) ∂measureOn K) ≤
      (∑ i, -(∫ z, flux A g i z * fderiv ℝ φ z (0,axis i) ∂measureOn K)) +
      ∫ z, ⟪B z, g z⟫_ℝ * φ z ∂measureOn K := by
  have hw' := (localL2 hw hs hk).1
  obtain ⟨hP, hH⟩ := flux_localL2 hc hw hs hk
  have hφ : MemLp φ 2 (measureOn K) := by
    unfold measureOn
    exact hp.1.continuous.memLp_of_hasCompactSupport hp.2.1
  have ht : Integrable (fun z => w z * fderiv ℝ φ z (1,0)) (measureOn K) :=
    hw'.integrable_mul (test_L2 hp _)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun z => flux A g i z * fderiv ℝ φ z (0,axis i)) (measureOn K) :=
    (component_L2 hP (axis i)).integrable_mul (test_L2 hp _)
  have hd : Integrable (fun z => ⟪B z, g z⟫_ℝ * φ z) (measureOn K) :=
    hH.integrable_mul hφ
  unfold WeakCylinders.residual at hr
  rw [pair_restrict hs hk] at hr
  · have he (z : Point n) := spatial_sum (fderiv ℝ φ z) (A z (g z))
    simp only [Pi.zero_apply, add_zero, neg_mul, he] at hr
    change (∫ z, -(w z * fderiv ℝ φ z (1,0)) +
      (∑ i, flux A g i z * fderiv ℝ φ z (0,axis i)) -
        ⟪B z, g z⟫_ℝ * φ z ∂measureOn K) ≤ 0 at hr
    have hsum := integrable_finsetSum _ hi
    rw [integral_sub _ hd, integral_add _ hsum, integral_neg, integral_finsetSum _ hi] at hr
    · rw [Finset.sum_neg_distrib]
      linarith
    · exact ht.neg
    · exact ht.neg.add hsum
  · intro z hz
    by_contra h
    have h0 : φ z = 0 := not_ne_iff.mp (fun h' => h (hp.2.2 (subset_tsupport _ h')))
    have h1 : fderiv ℝ φ z = 0 := not_ne_iff.mp
      (fun h' => h (hp.2.2 (tsupport_fderiv_subset ℝ (subset_tsupport _ h'))))
    exact hz (by simp [h0, h1])

/-- The flux is averaged after multiplication by the original coefficients. -/
theorem average_subsolution {K : Set (Point n)} (hs : K ⊆ U) (hk : IsCompact K)
    (hc : Coefficients U l L D A B) (hw : LocalEnergy U w g)
    (hsub : ∀ ψ, Test U ψ → (∀ z, 0 ≤ ψ z) → WeakCylinders.residual U A B 0 w g ψ ≤ 0)
    {ε : ℝ} (he : 0 < ε) {x : Point n} (hx : Metric.closedBall x ε ⊆ K) :
    fderiv ℝ (average ε (K.indicator w)) x (1,0) ≤
      (∑ i, fderiv ℝ (average ε (K.indicator (flux A g i))) x (0,axis i)) +
        average ε (K.indicator fun z => ⟪B z, g z⟫_ℝ) x := by
  have hp := reflected_test he hx
  have hr := hsub _ (reflected_test he (hx.trans hs))
    (fun z => (bump n ε).nonneg_normed _)
  have hm (i : Fin n) : MemLp (flux A g i) 2 (measureOn K) :=
    component_L2 (flux_localL2 hc hw hs hk).1 (axis i)
  rw [average_fderiv_restrict hk (localL2 hw hs hk).1, average_restrict hk]
  simp_rw [average_fderiv_restrict hk (hm _)]
  exact coordinate_residual hs hk hc hw hp hr

/-- A summable error sequence gives one L² envelope and pointwise convergence. -/
theorem dominated_L2 {μ : Measure (Point n)} {u : Scalar n} {a : ℕ → Scalar n}
    (hu : MemLp u 2 μ)
    (h : ∀ i, eLpNorm (fun z => a i z - u z) 2 μ ≤ (2⁻¹ : ℝ≥0∞)^i) :
    ∃ M : Scalar n, MemLp M 2 μ ∧ ∀ᵐ z ∂μ,
      Tendsto (fun i => a i z) atTop (𝓝 (u z)) ∧ ∀ i, ‖a i z‖ ≤ M z := by
  let d (i : ℕ) := fun z => a i z - u z
  have hs : (∑' i, eLpNorm (d i) 2 μ) ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum h)
      (by rw [ENNReal.tsum_geometric_two]; norm_num)
  have hd (i : ℕ) : MemLp (d i) 2 μ := lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => eLpNorm (d j) 2 μ) i) hs.lt_top
  let b (i : ℕ) : Lp ℝ 2 μ := (hd i).norm.toLp _
  have hb : (∑' i, ‖b i‖ₑ) ≠ ⊤ := by
    convert hs using 2
    apply funext
    intro i
    rw [Lp.enorm_def, eLpNorm_congr_ae (hd i).norm.coeFn_toLp]
    exact eLpNorm_norm _ (hd i).aestronglyMeasurable
  let B := ∑' i, b i
  have he : ∀ᵐ z ∂μ, ∀ i, b i z = ‖d i z‖ :=
    ae_all_iff.mpr fun i => (hd i).norm.coeFn_toLp
  refine ⟨fun z => B z + ‖u z‖, (Lp.memLp B).add hu.norm, ?_⟩
  filter_upwards [he, Lp.coeFn_tsum hb, summable_norm_of_tsum_eLpNorm_ne_top
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hs] with z hz ht hsum
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hsum.tendsto_atTop_zero, fun i => ?_⟩
  have he' : B z = ∑' i, ‖d i z‖ := ht.trans (tsum_congr hz)
  rw [he']
  exact (norm_le_norm_sub_add (a i z) (u z)).trans
    (add_le_add_left (hsum.le_tsum i fun j _ => norm_nonneg _) _)

/-- One sequence of positive radii for all scalar coordinates, including
the fluxes. Domination makes products of any two coordinates admissible. -/
theorem common_averages {ι : Type} [Finite ι] {K : Set (Point n)} (hk : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) (u : ι → Scalar n) (hu : ∀ i, MemLp (u i) 2 (measureOn K)) :
    ∃ ε : ℕ → ℝ, (∀ j, ε j ∈ Ioo 0 δ) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i, ∃ M : Scalar n, MemLp M 2 (measureOn K) ∧ ∀ᵐ z ∂measureOn K,
        Tendsto (fun j => average (ε j) (K.indicator (u i)) z) atTop (𝓝 (u i z)) ∧
        ∀ j, ‖average (ε j) (K.indicator (u i)) z‖ ≤ M z := by
  let v (i : ι) := K.indicator (u i)
  have hv (i : ι) : MemLp (v i) 2 volume :=
    (memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr (hu i)
  have hall (j : ℕ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ ∧ r < 1 / ((j : ℝ) + 1) ∧
      ∀ i, eLpNorm (fun x => average r (v i) x - v i x) 2 volume ≤ (2⁻¹ : ℝ≥0∞)^j := by
    refine (Eventually.and (Eventually.and self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ))) (Eventually.and
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))) ?_))
    exact eventually_all.mpr fun i =>
      ((average_limit (hv i)).eventually (gt_mem_nhds (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) j))).mono fun _ h => h.le
  choose ε hε using fun j => (hall j).exists
  refine ⟨ε, fun j => (hε j).1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun j => (hε j).1.1.le)
    (fun j => (hε j).2.1.le), ?_⟩
  intro i
  obtain ⟨M,hM,hm⟩ := dominated_L2 (hv i) (a := fun j => average (ε j) (v i))
    (fun j => (hε j).2.2 i)
  refine ⟨M, hM.restrict K, ?_⟩
  change ∀ᵐ z ∂volume.restrict K, _
  filter_upwards [hm.filter_mono (ae_mono Measure.restrict_le_self), ae_restrict_mem hk.measurableSet]
    with z hz hK
  exact ⟨by simpa only [v, indicator_of_mem hK] using hz.1, hz.2⟩

/-- Integration by parts in a single direction. Only the test is compactly supported. -/
lemma directional_ibp {u q : Scalar n} (hu : Differentiable ℝ u)
    (hq : Continuous q) (hp : Test U φ) (v : Point n)
    (hd : ∀ z, fderiv ℝ u z v = q z) :
    (∫ z, q z * φ z ∂measureOn U) = -(∫ z, u z * fderiv ℝ φ z v ∂measureOn U) := by
  have hi := test_deriv hp v
  have hc : HasCompactSupport (fun z => fderiv ℝ φ z v) :=
    HasCompactSupport.of_support_subset_isCompact hp.2.1 hi.2
  unfold measureOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => u z * fderiv ℝ φ z v)
      (fun z hz => mul_eq_zero_of_right _ (not_ne_iff.mp fun hn => hz (hp.2.2 (hi.2 hn)))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => q z * φ z)
      (fun z hz => mul_eq_zero_of_right _
        (not_ne_iff.mp fun hn => hz (hp.2.2 (subset_tsupport _ hn))))]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable, neg_neg]
  · simp only [hd]
  · simp_rw [hd]
    exact (hq.mul hp.1.continuous).integrable_of_hasCompactSupport hp.2.1.mul_left
  · exact (hu.continuous.mul hi.1).integrable_of_hasCompactSupport hc.mul_left
  · exact (hu.continuous.mul hp.1.continuous).integrable_of_hasCompactSupport hp.2.1.mul_left
  · exact fun z _ => hu z
  · exact fun z _ => hp.1.differentiable (by simp) z

lemma primitive_ibp {u : Scalar n} (hu : ContDiff ℝ ∞ u) (hp : Test U φ)
    (k : ℝ) (j : ℕ) (v : Point n) :
    (∫ z, slope j (u z - k) * (fderiv ℝ u z v * φ z) ∂measureOn U) =
      -(∫ z, primitive j (u z - k) * fderiv ℝ φ z v ∂measureOn U) := by
  have hd (z : Point n) := (primitive_deriv j (u z - k)).comp_hasFDerivAt z
    (((hu.differentiable (by simp)) z).hasFDerivAt.sub (hasFDerivAt_const k z))
  simp_rw [← mul_assoc]
  refine directional_ibp (fun z => (hd z).differentiableAt) ?_ hp v ?_
  · exact ((slope_smooth j).continuous.comp (hu.continuous.sub continuous_const)).mul
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  · intro z
    exact (congrArg (fun T : Point n →L[ℝ] ℝ => T v) (hd z).fderiv).trans (by simp)

/-- Local convergence with a square-integrable majorant. -/
structure Dominated (K : Set (Point n)) (a : ℕ → Scalar n) (u : Scalar n) : Prop where
  measurable : ∀ j, AEStronglyMeasurable (a j) (measureOn K)
  envelope : ∃ M : Scalar n, MemLp M 2 (measureOn K) ∧ ∀ᵐ z ∂measureOn K,
    Tendsto (fun i => a i z) atTop (𝓝 (u z)) ∧ ∀ i, ‖a i z‖ ≤ M z

variable {K : Set (Point n)} {a b : ℕ → Scalar n} {u v : Scalar n}

lemma Dominated.pair (ha : Dominated K a u) (hb : Dominated K b v) :
    Tendsto (fun i => ∫ z, a i z * b i z ∂measureOn K) atTop
      (𝓝 (∫ z, u z * v z ∂measureOn K)) := by
  obtain ⟨M, hm, hM⟩ := ha.envelope
  obtain ⟨N, hn, hN⟩ := hb.envelope
  refine tendsto_integral_of_dominated_convergence (M * N)
    (fun i => (ha.measurable i).mul (hb.measurable i)) (hm.integrable_mul hn) ?_ ?_
  · intro i
    filter_upwards [hM,hN] with z hz hz'
    rw [norm_mul]
    exact mul_le_mul (hz.2 i) (hz'.2 i) (norm_nonneg _) ((norm_nonneg _).trans (hz.2 i))
  · filter_upwards [hM,hN] with z hz hz'
    exact hz.1.mul hz'.1

lemma Dominated.fixed (h : MemLp u 2 (measureOn K)) : Dominated K (fun _ => u) u :=
  ⟨fun _ => h.aestronglyMeasurable, _, h.norm,
    Eventually.of_forall fun _ => ⟨tendsto_const_nhds, fun _ => le_rfl⟩⟩

lemma Dominated.primitive (ha : Dominated K a u) (hk : IsCompact K) (k : ℝ) (j : ℕ) :
    Dominated K (fun i z => primitive j (a i z - k)) (fun z => primitive j (u z - k)) := by
  obtain ⟨M, hm, hM⟩ := ha.envelope
  have hconst : MemLp (fun _ : Point n => ‖k‖) 2 (measureOn K) := by
    unfold measureOn
    have : IsFiniteMeasure (((volume : Measure ℝ).prod (volume : Measure (Space n))).restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    exact memLp_const _
  refine ⟨fun i => (primitive_cont j).comp_aestronglyMeasurable
    ((ha.measurable i).sub aestronglyMeasurable_const), _, hm.add hconst, ?_⟩
  filter_upwards [hM] with z hz
  refine ⟨((primitive_cont j).tendsto _).comp (hz.1.sub_const k), fun i => ?_⟩
  exact (primitive_norm _ _).trans ((norm_sub_le _ _).trans (add_le_add_left (hz.2 i) _))

lemma Dominated.weight (ha : Dominated K a u) (hb : Dominated K b v)
    (s : ℝ → ℝ) (hs : Continuous s) (C : ℝ) (hc : ∀ t, ‖s t‖ ≤ C) :
    Dominated K (fun i z => s (a i z) * b i z) (fun z => s (u z) * v z) := by
  obtain ⟨_, _, hM⟩ := ha.envelope
  obtain ⟨N, hn, hN⟩ := hb.envelope
  refine ⟨fun i => (hs.comp_aestronglyMeasurable (ha.measurable i)).mul (hb.measurable i),
    _, hn.const_mul C, ?_⟩
  filter_upwards [hM,hN] with z hz hz'
  refine ⟨((hs.tendsto _).comp hz.1).mul hz'.1, fun i => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hc _) (hz'.2 i) (norm_nonneg _) ((norm_nonneg _).trans (hc 0))

lemma dominated_averages {ι : Type} [Finite ι] (hk : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) (f : ι → Scalar n) (hf : ∀ i, MemLp (f i) 2 (measureOn K)) :
    ∃ ε : ℕ → ℝ, (∀ j, ε j ∈ Ioo 0 δ) ∧
      ∀ i, Dominated K (fun j => average (ε j) (K.indicator (f i))) (f i) := by
  obtain ⟨ε, he, _, h⟩ := common_averages hk hδ f hf
  refine ⟨ε, he, fun i => ⟨fun j => ?_, h i⟩⟩
  have hm : MemLp (K.indicator (f i)) 2 volume :=
    (memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr (hf i)
  exact (average_smooth hm _).continuous.aestronglyMeasurable

lemma interior_compact (ho : IsOpen U) (hp : Test U φ) :
    ∃ K ⊆ U, IsCompact K ∧ Test K φ ∧ ∃ δ > 0, ∀ x ∈ tsupport φ,
      ∀ ε < δ, Metric.closedBall x ε ⊆ K := by
  obtain ⟨δ,hδ,hs⟩ := IsCompact.exists_cthickening_subset_open hp.2.1 ho hp.2.2
  refine ⟨_,hs,IsCompact.cthickening hp.2.1,⟨hp.1,hp.2.1,?_⟩,δ,hδ,?_⟩
  · exact fun x hx => Metric.closedBall_subset_cthickening hx δ (Metric.mem_closedBall_self hδ.le)
  · exact fun x hx _ he => (Metric.closedBall_subset_closedBall he.le).trans
      (Metric.closedBall_subset_cthickening hx δ)

lemma average_smooth_on_compact (hk : IsCompact K) (hu : MemLp u 2 (measureOn K)) (ε : ℝ) :
    ContDiff ℝ ∞ (average ε (K.indicator u)) :=
  average_smooth ((memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr hu) ε

theorem spatial_chain (ho : IsOpen U) (hw : LocalEnergy U w g) (k : ℝ) (j : ℕ)
    (hp : Test U φ) (v : Space n) :
    (∫ z, slope j (w z - k) * (⟪g z, v⟫_ℝ * φ z) ∂measureOn U) =
      -(∫ z, primitive j (w z - k) * fderiv ℝ φ z (0,v) ∂measureOn U) := by
  obtain ⟨K,hs,hk,ht,δ,hδ,hball⟩ := interior_compact ho hp
  obtain ⟨hw',hg⟩ := localL2 hw hs hk
  let f : Bool → Scalar n := fun b => if b then w else fun z => ⟪g z, v⟫_ℝ
  have hf (b : Bool) : MemLp (f b) 2 (measureOn K) := by
    cases b
    · exact component_L2 hg v
    · exact hw'
  obtain ⟨ε,he,hd⟩ := dominated_averages hk hδ f hf
  let W := fun i => average (ε i) (K.indicator w)
  let G := fun i => average (ε i) (K.indicator fun z => ⟪g z, v⟫_ℝ)
  have hW : Dominated K W w := hd true
  have hG : Dominated K G (fun z => ⟪g z, v⟫_ℝ) := hd false
  have hφ : MemLp φ 2 (measureOn K) := by
    unfold measureOn
    exact hp.1.continuous.memLp_of_hasCompactSupport hp.2.1
  have hl := (hW.weight hG (fun x => slope j (x-k))
    ((slope_smooth j).continuous.comp (continuous_id.sub continuous_const)) 1
    (fun _ => slope_norm _ _)).pair (Dominated.fixed hφ)
  have hr := ((hW.primitive hk k j).pair (Dominated.fixed (test_L2 ht (0,v)))).neg
  rw [pair_restrict hs hk (F := fun z => slope j (w z - k) * (⟪g z, v⟫_ℝ * φ z))
      (fun _ hz => ht.2.2 (subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hz)))),
    pair_restrict hs hk (F := fun z => primitive j (w z - k) * fderiv ℝ φ z (0,v))
      (fun _ hz => ht.2.2 ((test_deriv ht _).2 (right_ne_zero_of_mul hz)))]
  simp_rw [← mul_assoc]
  refine tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun i => ?_))
  rw [← primitive_ibp (average_smooth_on_compact hk hw' (ε i)) ht]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · rw [average_spatial hs hk hw (he i).1 (hball z hz _ (he i).2), mul_assoc]
  · have hz' : φ z = 0 := not_ne_iff.mp fun h => hz (subset_tsupport _ h)
    simp [hz']

theorem truncate_energy_space (ho : IsOpen U) (hw : LocalEnergy U w g) (k : ℝ) :
    LocalEnergy U (truncate k w) (fun z => above k (w z) • g z) :=
  truncate_local k hw fun j _ hp => spatial_chain ho hw k j hp

lemma compact_int (hk : IsCompact K) {f : Scalar n} (hf : Continuous f) :
    Integrable f (measureOn K) := hf.continuousOn.integrableOn_compact hk

lemma compact_L2 (hk : IsCompact K) {f : Scalar n} (hf : Continuous f) :
    MemLp f 2 (measureOn K) := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      (compact_int hk (hf.pow 2))

lemma Dominated.mul_fixed (ha : Dominated K a u) (hk : IsCompact K) (hv : Continuous v) :
    Dominated K (fun i z => a i z * v z) (fun z => u z * v z) := by
  obtain ⟨M,hm,hM⟩ := ha.envelope
  refine ⟨fun i => (ha.measurable i).mul hv.aestronglyMeasurable,
    _, show MemLp (M * fun z => ‖v z‖) 2 (measureOn K) from hm.mul (compact_top hv.norm hk), ?_⟩
  filter_upwards [hM] with z hz
  refine ⟨hz.1.mul_const _, fun i => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hz.2 i) (norm_nonneg _)

lemma smooth_test {W H : Scalar n} {P : Fin n → Scalar n} {S d : ℝ → ℝ}
    (hk : IsCompact K) (hp : Test K φ) (hn : ∀ x, 0 ≤ φ x)
    (hW : ContDiff ℝ ∞ W) (hP : ∀ i, ContDiff ℝ ∞ (P i)) (hH : Continuous H)
    (hS : ∀ t, HasDerivAt S (d t) t) (hd : ContDiff ℝ ∞ d)
    (hpos : ∀ x ∈ tsupport φ, 0 ≤ d (W x))
    (he : ∀ x ∈ tsupport φ, fderiv ℝ W x (1,0) ≤
      (∑ i, fderiv ℝ (P i) x (0,axis i)) + H x) :
    (∑ i, ((∫ z, P i z * (d (W z) * fderiv ℝ φ z (0,axis i)) ∂measureOn K) +
      (∫ z, P i z * (deriv d (W z) * fderiv ℝ W z (0,axis i) * φ z) ∂measureOn K))) ≤
    (∫ z, S (W z) * fderiv ℝ φ z (1,0) ∂measureOn K) +
      ∫ z, H z * (d (W z) * φ z) ∂measureOn K := by
  let ψ := (d ∘ W) * φ
  have ht : Test K ψ := ⟨(hd.comp hW).mul hp.1, hp.2.1.mul_left,
    tsupport_mul_subset_right.trans hp.2.2⟩
  have ht' : Continuous ψ := ht.1.continuous
  have hdW (z : Point n) := (hS (W z)).comp_hasFDerivAt z
    (hW.differentiable (by simp) z).hasFDerivAt
  have hi := directional_ibp (u := S ∘ W) (q := fun z => d (W z) * fderiv ℝ W z (1,0))
    (fun z => (hdW z).differentiableAt)
    ((hd.continuous.comp hW.continuous).mul
      ((hW.continuous_fderiv (by simp)).clm_apply continuous_const)) hp (1,0)
    (fun z => by rw [(hdW z).fderiv]; simp)
  let F (i : Fin n) := fun z => fderiv ℝ (P i) z (0,axis i) * ψ z
  have hF (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (F i) (measureOn K) :=
    compact_int hk ((((hP i).continuous_fderiv (by simp)).clm_apply continuous_const).mul ht')
  have hsum := integrable_finsetSum _ hF
  have hle : (∫ z, d (W z) * fderiv ℝ W z (1,0) * φ z ∂measureOn K) ≤
      ∫ z, (∑ i, F i z) + H z * ψ z ∂measureOn K := by
    apply integral_mono (compact_int hk (((hd.continuous.comp hW.continuous).mul
      ((hW.continuous_fderiv (by simp)).clm_apply continuous_const)).mul hp.1.continuous))
      (hsum.add (compact_int hk (hH.mul ht')))
    intro z
    by_cases hz : z ∈ tsupport φ
    change d (W z) * fderiv ℝ W z (1,0) * φ z ≤ (∑ i, F i z) + H z * ψ z
    · have hx := mul_le_mul_of_nonneg_right (he z hz) (mul_nonneg (hpos z hz) (hn z))
      rw [add_mul, Finset.sum_mul] at hx
      simpa only [F, ψ, Pi.mul_apply, Function.comp_apply, mul_assoc, mul_left_comm, mul_comm] using hx
    · have hz' : φ z = 0 := not_ne_iff.mp fun h => hz (subset_tsupport _ h)
      simp [F, ψ, hz']
  rw [hi, integral_add _ _, integral_finsetSum _ hF] at hle
  · have hparts (i : Fin n) :
        (∫ z, F i z ∂measureOn K) =
        -((∫ z, P i z * (d (W z) * fderiv ℝ φ z (0,axis i)) ∂measureOn K) +
          ∫ z, P i z * (deriv d (W z) * fderiv ℝ W z (0,axis i) * φ z) ∂measureOn K) := by
      unfold F
      rw [directional_ibp ((hP i).differentiable (by simp))
        (((hP i).continuous_fderiv (by simp)).clm_apply continuous_const) ht (0,axis i)
        (fun _ => rfl)]
      congr 1
      rw [← integral_add]
      apply integral_congr_ae
      filter_upwards with z
      have hdz := (hd.differentiable (by simp) (W z)).hasDerivAt.comp_hasFDerivAt z
        (hW.differentiable (by simp) z).hasFDerivAt
      unfold ψ
      rw [fderiv_mul (hdz.differentiableAt) (hp.1.differentiable (by simp) z), hdz.fderiv]
      simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
      ring
      exact compact_int hk ((hP i).continuous.mul ((hd.continuous.comp hW.continuous).mul (test_deriv hp (0,axis i)).1))
      exact compact_int hk ((hP i).continuous.mul (((hd.continuous_deriv (by simp) |>.comp hW.continuous).mul ((hW.continuous_fderiv (by simp)).clm_apply continuous_const)).mul hp.1.continuous))
    simp_rw [hparts, Finset.sum_neg_distrib] at hle
    change -(∫ z, S (W z) * fderiv ℝ φ z (1,0) ∂measureOn K) ≤
      _ + ∫ z, H z * (d (W z) * φ z) ∂measureOn K at hle
    linarith
  · exact hsum
  · exact compact_int hk (hH.mul ht')

/-- Nonlinear testing on a compact neighborhood, in coordinates. -/
theorem nonlinear_test {S d : ℝ → ℝ}
    (hs : K ⊆ U) (hk : IsCompact K) (hp : Test K φ) (hn : ∀ x, 0 ≤ φ x)
    {δ : ℝ} (hδ : 0 < δ) (hball : ∀ x ∈ tsupport φ, ∀ ε < δ, Metric.closedBall x ε ⊆ K)
    (hc : Coefficients U l L D A B) (hw : LocalEnergy U w g)
    (hsub : ∀ ψ, Test U ψ → (∀ z, 0 ≤ ψ z) → WeakCylinders.residual U A B 0 w g ψ ≤ 0)
    (hS : ∀ t, HasDerivAt S (d t) t) (hd : ContDiff ℝ ∞ d)
    (hpos : ∀ ε > 0, ∀ z, 0 ≤ d (average ε (K.indicator w) z))
    (hbound : ∃ C, ∀ t, ‖deriv d t‖ ≤ C)
    (hlim : ∀ W : ℕ → Scalar n, Dominated K W w →
      Dominated K (fun j z => d (W j z)) (fun z => d (w z)) ∧
      Tendsto (fun j => ∫ z, S (W j z) * fderiv ℝ φ z (1,0) ∂measureOn K) atTop
        (𝓝 (∫ z, S (w z) * fderiv ℝ φ z (1,0) ∂measureOn K))) :
    (∑ i, ((∫ z, flux A g i z * (d (w z) * fderiv ℝ φ z (0,axis i)) ∂measureOn K) +
      (∫ z, flux A g i z * (deriv d (w z) * ⟪g z, axis i⟫_ℝ * φ z) ∂measureOn K))) ≤
    (∫ z, S (w z) * fderiv ℝ φ z (1,0) ∂measureOn K) +
      ∫ z, ⟪B z, g z⟫_ℝ * (d (w z) * φ z) ∂measureOn K := by
  obtain ⟨hw',hg⟩ := localL2 hw hs hk
  obtain ⟨hp',hh⟩ := flux_localL2 hc hw hs hk
  let f : Bool ⊕ Fin n ⊕ Fin n → Scalar n
    | .inl true => w
    | .inl false => fun z => ⟪B z, g z⟫_ℝ
    | .inr (.inl i) => flux A g i
    | .inr (.inr i) => fun z => ⟪g z, axis i⟫_ℝ
  have hf (i) : MemLp (f i) 2 (measureOn K) := by
    rcases i with (_|_)|i|i
    · exact hh
    · exact hw'
    · exact component_L2 hp' _
    · exact component_L2 hg _
  obtain ⟨ε,he,ha⟩ := dominated_averages hk hδ f hf
  let avg := fun (i : Bool ⊕ Fin n ⊕ Fin n) j => average (ε j) (K.indicator (f i))
  let W := avg (.inl true)
  let H := avg (.inl false)
  let P := fun i => avg (.inr (.inl i))
  let G := fun i => avg (.inr (.inr i))
  have hW : Dominated K W w := ha (.inl true)
  have hH : Dominated K H (fun z => ⟪B z, g z⟫_ℝ) := ha (.inl false)
  have hP (i) : Dominated K (P i) (flux A g i) := ha (.inr (.inl i))
  have hG (i) : Dominated K (G i) (fun z => ⟪g z, axis i⟫_ℝ) := ha (.inr (.inr i))
  obtain ⟨C,hC⟩ := hbound
  obtain ⟨hdW,hS'⟩ := hlim W hW
  have hright := hS'.add (hH.pair (hdW.mul_fixed hk hp.1.continuous))
  have hleft := tendsto_finsetSum Finset.univ fun i _ =>
    ((hP i).pair (hdW.mul_fixed hk (test_deriv hp (0,axis i)).1)).add
      ((hP i).pair ((hW.weight (hG i) _ (hd.continuous_deriv (by simp)) C hC).mul_fixed
        hk hp.1.continuous))
  refine le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun j => ?_)
  have havg (i) : ContDiff ℝ ∞ (avg i j) := average_smooth_on_compact hk (hf i) _
  have hineq := smooth_test (W := W j) (H := H j) (P := fun i => P i j)
    hk hp hn (havg (.inl true)) (fun i => havg (.inr (.inl i))) (havg (.inl false)).continuous
    hS hd (fun z _ => hpos _ (he j).1 z)
    (fun x hx => average_subsolution hs hk hc hw hsub (he j).1 (hball x hx _ (he j).2))
  refine le_trans (Finset.sum_le_sum fun i _ => add_le_add le_rfl ?_) hineq
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · have heq : fderiv ℝ (W j) z (0,axis i) = G i j z :=
      average_spatial hs hk hw (he j).1 (hball z hz _ (he j).2) _
    rw [heq]
  · have hz' : φ z = 0 := not_ne_iff.mp fun h => hz (subset_tsupport _ h)
    simp [hz']

lemma combine_diffusion (hs : K ⊆ U) (hk : IsCompact K) (hp : Test K φ)
    (hc : Coefficients U l L D A B) (hw : LocalEnergy U w g)
    {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) (hm : MemLp (fun z => d (w z)) 2 (measureOn K))
    (hbound : ∃ C, ∀ t, ‖deriv d t‖ ≤ C) {T : ℝ}
    (h : (∑ i, ((∫ z, flux A g i z * (d (w z) * fderiv ℝ φ z (0,axis i)) ∂measureOn K) +
      (∫ z, flux A g i z * (deriv d (w z) * ⟪g z, axis i⟫_ℝ * φ z) ∂measureOn K))) ≤
      T + ∫ z, ⟪B z, g z⟫_ℝ * (d (w z) * φ z) ∂measureOn K) :
    Integrable (fun z => d (w z) * spatialTerm A B g φ z +
      deriv d (w z) * ⟪A z (g z), g z⟫_ℝ * φ z) (measureOn K) ∧
    (∫ z, d (w z) * spatialTerm A B g φ z +
      deriv d (w z) * ⟪A z (g z), g z⟫_ℝ * φ z ∂measureOn K) ≤ T := by
  obtain ⟨hP,hH⟩ := flux_localL2 hc hw hs hk
  obtain ⟨C,hC⟩ := hbound
  have hq : MemLp (fun z => deriv d (w z)) ∞ (measureOn K) :=
    memLp_top_of_bound ((hd.continuous_deriv (by simp)).comp_aestronglyMeasurable
      (localL2 hw hs hk).1.aestronglyMeasurable) C (Eventually.of_forall fun _ => hC _)
  let F (i : Fin n) := fun z => flux A g i z * (d (w z) * fderiv ℝ φ z (0,axis i))
  let G (i : Fin n) := fun z => flux A g i z * (deriv d (w z) * ⟪g z, axis i⟫_ℝ * φ z)
  let H := fun z => ⟪B z, g z⟫_ℝ * (d (w z) * φ z)
  have hi (i : Fin n) : MemLp (flux A g i) 2 (measureOn K) := component_L2 hP _
  have hF (i) : Integrable (F i) (measureOn K) :=
    (hi i).integrable_mul (hm.mul (compact_top (test_deriv hp (0,axis i)).1 hk) (r := 2))
  have hG (i) : Integrable (G i) (measureOn K) :=
    (hi i).integrable_mul ((hq.mul (component_L2 (localL2 hw hs hk).2 (axis i)) (r := 2)).mul
      (compact_top hp.1.continuous hk) (r := 2))
  have hH' : Integrable H (measureOn K) :=
    hH.integrable_mul (hm.mul (compact_top hp.1.continuous hk) (r := 2))
  have hi' (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun z => F i z + G i z) (measureOn K) := (hF i).add (hG i)
  have he (z : Point n) :
      d (w z) * spatialTerm A B g φ z + deriv d (w z) * ⟪A z (g z), g z⟫_ℝ * φ z =
      (∑ i, (F i z + G i z)) - H z := by
    have hinner : ⟪A z (g z), g z⟫_ℝ =
        ∑ i, flux A g i z * ⟪g z, axis i⟫_ℝ := by
      rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun t => flux A g i z * t) (real_inner_comm _ _)
    unfold spatialTerm
    rw [spatial_sum, hinner, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul]
    unfold H F G flux
    simp only [mul_assoc, mul_left_comm, mul_comm]
    ring
  simp_rw [he]
  refine ⟨(integrable_finsetSum _ hi').sub hH', ?_⟩
  rw [integral_sub _ hH', integral_finsetSum _ hi', sub_le_iff_le_add]
  · simp_rw [fun i => integral_add (hF i) (hG i)]
    exact h
  · exact integrable_finsetSum _ hi'

lemma slope_deriv_bound (k : ℝ) (j : ℕ) :
    ∃ C, ∀ t, ‖deriv (fun x => slope j (x-k)) t‖ ≤ C := by
  let d := fun x => slope j (x-k)
  have hd : ContDiff ℝ ∞ d := (slope_smooth j).comp (contDiff_id.sub contDiff_const)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := k) (b := k+1)).exists_bound_of_continuousOn
    (hd.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc k (k+1)
  · exact (hC t ht).trans (le_max_left _ _)
  have he : ∃ c, d =ᶠ[𝓝 t] fun _ => c := by
    rcases not_and_or.mp ht with hl|hr
    · refine ⟨0, ?_⟩
      filter_upwards [gt_mem_nhds (lt_of_not_ge hl)] with x hx
      exact Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx.le))
    · refine ⟨1, ?_⟩
      filter_upwards [lt_mem_nhds (lt_of_not_ge hr)] with x hx
      apply Real.smoothTransition.one_of_one_le
      exact one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  obtain ⟨c,hc⟩ := he
  change ‖deriv d t‖ ≤ _
  rw [hc.deriv_eq, deriv_const, norm_zero]
  exact le_max_right _ _

theorem positivePart : Specs.IndexGeometry.GEO12.TruncationEnergy.positivePart := by
  apply positivePart_of_smooth_tests
  intro n U l L D A B w g ho hc hw hsub k j φ hp
  refine ⟨spatial_chain ho hw k j hp, ?_⟩
  intro hn
  obtain ⟨K,hs,hk,ht,δ,hδ,hball⟩ := interior_compact ho hp
  let d := fun x => slope j (x-k)
  let S := fun x => primitive j (x-k)
  have hd : ContDiff ℝ ∞ d := (slope_smooth j).comp (contDiff_id.sub contDiff_const)
  have hS (t) : HasDerivAt S (d t) t := by
    simpa [S,d,Function.comp_def] using
      (primitive_deriv j (t-k)).comp t ((hasDerivAt_id' t).sub_const k)
  have hb := slope_deriv_bound k j
  have hm : MemLp (fun z => d (w z)) 2 (measureOn K) := by
    apply (compact_L2 hk (continuous_const (y := (1 : ℝ)))).mono'
      (hd.continuous.comp_aestronglyMeasurable (localL2 hw hs hk).1.aestronglyMeasurable)
    exact Eventually.of_forall fun _ => slope_norm _ _
  have h := nonlinear_test hs hk ht hn hδ hball hc hw hsub hS hd
    (fun _ _ _ => (slope_range _ _).1) hb (fun W hW => by
      refine ⟨?_, (hW.primitive hk k j).pair (Dominated.fixed (test_L2 ht (1,0)))⟩
      exact ⟨fun i => hd.continuous.comp_aestronglyMeasurable (hW.measurable i),
        _, compact_L2 hk (continuous_const (y := (1 : ℝ))),
        hW.envelope.choose_spec.2.mono fun z hz =>
          ⟨(hd.continuous.tendsto _).comp hz.1, fun _ => slope_norm _ _⟩⟩)
  obtain ⟨hint,hle⟩ := combine_diffusion hs hk ht hc hw hd hm hb h
  have hsp : Function.support (spatialTerm A B g φ) ⊆ K := by
    intro z hz
    by_contra h'
    have h0 : φ z = 0 := not_ne_iff.mp fun h => h' (ht.2.2 (subset_tsupport _ h))
    have h1 : fderiv ℝ φ z = 0 := not_ne_iff.mp fun h =>
      h' (ht.2.2 (tsupport_fderiv_subset ℝ (subset_tsupport _ h)))
    exact hz (by simp [spatialTerm,h0,h1])
  rw [pair_restrict hs hk (F := fun z => slope j (w z - k) * spatialTerm A B g φ z)
        (fun _ hz => hsp (right_ne_zero_of_mul hz)),
      pair_restrict hs hk (F := fun z => primitive j (w z - k) * fderiv ℝ φ z (1,0))
        (fun _ hz => ht.2.2 ((test_deriv ht _).2 (right_ne_zero_of_mul hz)))]
  have hμ : measureOn K ≤ measureOn U := Measure.restrict_mono hs le_rfl
  have hi := ((spatial_integrable hc hw hp).mono_measure hμ).bdd_mul (c := 1)
    hm.aestronglyMeasurable (Eventually.of_forall fun _ => slope_norm _ _)
  refine (integral_mono_ae hi hint ?_).trans hle
  have hmono : Monotone d := fun _ _ hu => slope_mono j (sub_le_sub_right hu k)
  filter_upwards [hc.2.2.2.2.2.filter_mono (ae_mono hμ)] with z hz
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hmono.deriv_nonneg
    ((mul_nonneg hc.1.le (sq_nonneg _)).trans (hz.2.2 _).1)) (hn z))

def energyIntegrand (A : Diffusion n) (B g : Field n) (w φ : Scalar n) : Scalar n :=
  fun z => w z * spatialTerm A B g φ z + ⟪A z (g z), g z⟫_ℝ * φ z -
    w z ^ 2 / 2 * fderiv ℝ φ z (1,0)

theorem quadratic_test (ho : IsOpen U) (hp : Test U φ) (hn : ∀ x, 0 ≤ φ x)
    (hc : Coefficients U l L D A B) (hw : LocalEnergy U w g)
    (hsub : ∀ ψ, Test U ψ → (∀ z, 0 ≤ ψ z) → WeakCylinders.residual U A B 0 w g ψ ≤ 0)
    (hy : ∀ᵐ z ∂measureOn U, 0 ≤ w z) :
    Integrable (energyIntegrand A B g w φ) (measureOn U) ∧
      (∫ z, energyIntegrand A B g w φ z ∂measureOn U) ≤ 0 := by
  obtain ⟨K,hs,hk,ht,δ,hδ,hball⟩ := interior_compact ho hp
  have hμ : measureOn K ≤ measureOn U := Measure.restrict_mono hs le_rfl
  have hw' := (localL2 hw hs hk).1
  have hpos (ε : ℝ) (_ : 0 < ε) (z : Point n) : 0 ≤ average ε (K.indicator w) z := by
    rw [average_restrict hk]
    apply integral_nonneg_of_ae
    filter_upwards [hy.filter_mono (ae_mono hμ)] with y hy'
    exact mul_nonneg hy' ((bump n ε).nonneg_normed _)
  have hS (t : ℝ) : HasDerivAt (fun x => x^2 / 2) (id t) t := by
    convert ((hasDerivAt_id' t).pow 2).div_const (2 : ℝ) using 1
    simp
  have hb : ∃ C, ∀ t, ‖deriv (id : ℝ → ℝ) t‖ ≤ C := ⟨1, by simp⟩
  have hφ := (test_deriv ht (1,0)).1
  have h := nonlinear_test hs hk ht hn hδ hball hc hw hsub hS contDiff_id hpos hb
    (fun W hW => by
      refine ⟨hW, ?_⟩
      have he := hW.pair (hW.mul_fixed hk (hφ.div_const 2))
      simpa only [sq, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using he)
  obtain ⟨hi,hle⟩ := combine_diffusion hs hk ht hc hw contDiff_id hw' hb h
  simp only [id_eq, deriv_id, one_mul] at hi hle
  have ht' : Integrable (fun z => w z ^ 2 / 2 * fderiv ℝ φ z (1,0)) (measureOn K) := by
    have hm : MemLp (fun z => w z * (fderiv ℝ φ z (1,0) / 2)) 2 (measureOn K) :=
      hw'.mul (compact_top (hφ.div_const 2) hk)
    convert hw'.integrable_mul hm using 1
    ext z
    simp only [Pi.mul_apply]
    ring
  have hsupport : Function.support (energyIntegrand A B g w φ) ⊆ K := by
    intro z hz
    by_contra h'
    have h0 : φ z = 0 := not_ne_iff.mp fun h => h' (ht.2.2 (subset_tsupport _ h))
    have h1 : fderiv ℝ φ z = 0 := not_ne_iff.mp fun h =>
      h' (ht.2.2 (tsupport_fderiv_subset ℝ (subset_tsupport _ h)))
    exact hz (by simp [energyIntegrand, spatialTerm,h0,h1])
  constructor
  · apply Integrable.integrableOn
    exact (integrableOn_iff_integrable_of_support_subset hsupport).mp (hi.sub ht')
  · rw [pair_restrict hs hk hsupport]
    unfold energyIntegrand
    rw [integral_sub hi ht']
    exact sub_nonpos.mpr hle

variable {R : ℝ} {c : Point n} {χ : Scalar n} {ψ ρ : ℝ → ℝ}

def cutoffTest (R : ℝ) (c : Point n) (χ : Scalar n) (ψ : ℝ → ℝ) : Scalar n :=
  (Q R c).indicator (fun z => χ z ^ 2 * ψ z.1)

lemma cutoff_test (hχ : Cutoff R c χ) (hψ : ContDiff ℝ ∞ ψ)
    {b : ℝ} (hb : b < c.1) (hz : ∀ t, b < t → ψ t = 0) :
    Test (Q R c) (cutoffTest R c χ ψ) := by
  obtain ⟨hc,_,t,ht,K,hs,hk,hχ⟩ := hχ
  have hsub : tsupport (cutoffTest R c χ ψ) ⊆ Icc t b ×ˢ K := by
    apply closure_minimal _ (isClosed_Icc.prod hk.isClosed)
    intro z h
    have hq : z ∈ Q R c := by
      by_contra hq
      exact h (indicator_of_notMem hq _)
    have hne : χ z ^ 2 * ψ z.1 ≠ 0 := by
      simpa [cutoffTest, hq, Function.mem_support] using h
    have hχz : χ z ≠ 0 := by intro h0; simp [h0] at hne
    obtain ⟨h1,h2⟩ := hχ ⟨subset_tsupport _ hχz,hq⟩
    exact ⟨⟨h1,le_of_not_gt fun hh => right_ne_zero_of_mul hne (hz _ hh)⟩,h2⟩
  have hinside : tsupport (cutoffTest R c χ ψ) ⊆ Q R c := fun z hz =>
    ⟨⟨ht.trans_le (hsub hz).1.1, lt_of_le_of_lt (hsub hz).1.2 hb⟩,hs (hsub hz).2⟩
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_,
    (isCompact_Icc.prod hk).of_isClosed_subset (isClosed_tsupport _) hsub,hinside⟩
  by_cases hq : z ∈ Q R c
  · have ho : IsOpen (Q R c) := isOpen_Ioo.prod Metric.isOpen_ball
    exact ((hc.pow 2).mul (hψ.comp contDiff_fst)).contDiffAt.congr_of_eventuallyEq
      ((ho.eventually_mem hq).mono fun _ h => indicator_of_mem h _)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun h => hq (hinside h))

lemma cutoff_derivative (hχ : Cutoff R c χ) (hd : ∀ t, HasDerivAt ψ (-ρ t) t)
    {z : Point n} (hz : z ∈ Q R c) (v : Point n) :
    fderiv ℝ (cutoffTest R c χ ψ) z v =
      χ z ^ 2 * (-ρ z.1 * v.1) + ψ z.1 * (2 * χ z * fderiv ℝ χ z v) := by
  have ho : IsOpen (Q R c) := isOpen_Ioo.prod Metric.isOpen_ball
  have he : cutoffTest R c χ ψ =ᶠ[𝓝 z] fun x => χ x ^ 2 * ψ x.1 :=
    (ho.eventually_mem hz).mono fun _ h => indicator_of_mem h _
  have ht := (hd z.1).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hx := (hχ.1.differentiable (by simp) z).hasFDerivAt.pow 2
  rw [he.fderiv_eq]
  change fderiv ℝ ((fun x => χ x ^ 2) * (ψ ∘ Prod.fst)) z v = _
  rw [(hx.mul ht).fderiv]
  simp

def rate (D : ℝ) (χ w : Scalar n) : Scalar n :=
  fun z => w z ^ 2 * (|fderiv ℝ χ z (1,0)| + ‖dx χ z‖^2 + D^2 * χ z ^ 2)

def costFactor (l L : ℝ) := 1 + (L + l / 2) + l⁻¹

lemma cutoff_pointwise (hc : Coefficients (Q R c) l L D A B) (hχ : Cutoff R c χ)
    (hd : ∀ t, HasDerivAt ψ (-ρ t) t) (hr : ∀ t, ψ t ∈ Icc (0 : ℝ) 1)
    (g : Field n) (w : Scalar n) :
    ∀ᵐ z ∂measureOn (Q R c),
      ρ z.1 * (χ z * w z) ^ 2 / 2 +
      ψ z.1 * (l / 2 * ‖χ z • g z + w z • spatialGrad χ z‖ ^ 2) ≤
      energyIntegrand A B g w (cutoffTest R c χ ψ) z + costFactor l L * rate D χ w z := by
  have hq : MeasurableSet (Q R c) := (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  filter_upwards [hc.2.2.2.2.2, ae_restrict_mem hq] with z hz hmem
  have hl := hc.1
  have hL := hl.trans_le hc.2.1
  have h := cutoff_absorption hl (A z) (B z) hz.1 hz.2.1 hz.2.2
    (χ z • g z) (w z • spatialGrad χ z) (χ z * w z)
  have ha : ⟪A z (g z), spatialGrad χ z⟫_ℝ = fderiv ℝ χ z (0,A z (g z)) := by
    rw [real_inner_comm, spatialGrad, InnerProductSpace.toDual_symm_apply]
    rfl
  have hn : ‖spatialGrad χ z‖ = ‖dx χ z‖ := LinearIsometryEquiv.norm_map _ _
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, ha, norm_smul,
    hn, Real.norm_eq_abs, mul_pow, sq_abs] at h
  have hψ := hr z.1
  have hh := mul_le_mul_of_nonneg_left h hψ.1
  have hχ' := hχ.2.1 z hmem
  have htime : χ z * fderiv ℝ χ z (1,0) ≤ |fderiv ℝ χ z (1,0)| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hχ'.1).trans
      (mul_le_of_le_one_left (abs_nonneg _) hχ'.2)
  let a := |fderiv ℝ χ z (1,0)|
  let b := ‖dx χ z‖ ^ 2
  let e := D ^ 2 * χ z ^ 2
  have hcost : ψ z.1 * (χ z * fderiv ℝ χ z (1,0) + (L + l / 2) * b + l⁻¹ * e) ≤
      costFactor l L * (a + b + e) := by
    have ha' : 0 ≤ a := abs_nonneg _
    have hb : 0 ≤ b := sq_nonneg _
    have he : 0 ≤ e := by unfold e; positivity
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left htime ((L + l / 2) * b)) (l⁻¹ * e)) hψ.1)
    apply le_trans (mul_le_of_le_one_left (by positivity) hψ.2)
    change a + _ + _ ≤ _
    unfold costFactor
    rw [add_mul _ _ (a+b+e), add_mul 1 _ (a+b+e), one_mul]
    exact add_le_add (add_le_add (by linarith) (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity))) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hfin := mul_le_mul_of_nonneg_left hcost (sq_nonneg (w z))
  unfold a b e at hfin
  unfold energyIntegrand spatialTerm rate
  rw [cutoff_derivative hχ hd hmem, cutoff_derivative hχ hd hmem,
    show cutoffTest R c χ ψ z = χ z ^ 2 * ψ z.1 from indicator_of_mem hmem _]
  simp only [mul_zero, mul_one, div_eq_mul_inv] at hh hfin ⊢
  linarith only [hh,hfin]


lemma integrate_cost {E F J : Scalar n} {C : ℝ} (hC : 0 < C)
    (hi : Integrable E (measureOn U)) (he : (∫ z, E z ∂measureOn U) ≤ 0)
    (hm : AEStronglyMeasurable F (measureOn U)) (hn : ∀ z, 0 ≤ F z)
    (hj : ∀ z, 0 ≤ J z) (hle : ∀ᵐ z ∂measureOn U, J z ≤ E z + C * F z) :
    (∫⁻ z, ENNReal.ofReal (J z) ∂measureOn U) ≤
      ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (F z) ∂measureOn U := by
  by_cases hf : HasFiniteIntegral F (measureOn U)
  · have hF : Integrable F (measureOn U) := ⟨hm,hf⟩
    have ha : Integrable (fun z => E z + C * F z) (measureOn U) := hi.add (hF.const_mul _)
    have hpos : 0 ≤ᵐ[measureOn U] (fun z => E z + C * F z) :=
      hle.mono fun z hz => (hj z).trans hz
    refine (lintegral_mono_ae (hle.mono fun z hz => ENNReal.ofReal_le_ofReal hz)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ha hpos, integral_add hi (hF.const_mul C),
      integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall hn),
      ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (add_le_of_nonpos_left he)
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn), not_lt, top_le_iff] at hf
    rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top

theorem weighted_energy (hc : Coefficients (Q R c) l L D A B)
    (hw : LocalEnergy (Q R c) w g)
    (hsub : ∀ φ, Test (Q R c) φ → (∀ z, 0 ≤ φ z) →
      WeakCylinders.residual (Q R c) A B 0 w g φ ≤ 0)
    (hy : ∀ᵐ z ∂measureOn (Q R c), 0 ≤ w z) (hχ : Cutoff R c χ)
    (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ t, HasDerivAt ψ (-ρ t) t)
    (hr : ∀ t, ψ t ∈ Icc (0 : ℝ) 1) (hn : ∀ t, 0 ≤ ρ t)
    {b : ℝ} (hb : b < c.1) (hz : ∀ t, b < t → ψ t = 0) :
    (∫⁻ z, ENNReal.ofReal (ρ z.1 * (χ z * w z) ^ 2 / 2 +
      ψ z.1 * (l / 2 * ‖χ z • g z + w z • spatialGrad χ z‖ ^ 2)) ∂measureOn (Q R c)) ≤
    ENNReal.ofReal (costFactor l L) * cutoffCost (Q R c) D χ w := by
  have hl := hc.1
  have hL := hl.trans_le hc.2.1
  have hp := cutoff_test hχ hψ hb hz
  have hnonneg (z) : 0 ≤ cutoffTest R c χ ψ z := by
    unfold cutoffTest
    exact indicator_nonneg (fun x _ => mul_nonneg (sq_nonneg _) (hr x.1).1) _
  obtain ⟨hi,he⟩ := quadratic_test (isOpen_Ioo.prod Metric.isOpen_ball) hp hnonneg hc hw hsub hy
  refine integrate_cost (C := costFactor l L) (F := rate D χ w) (by unfold costFactor; positivity)
    hi he ?_ (fun z => by unfold rate; positivity) ?_ (cutoff_pointwise hc hχ hd hr g w)
  · have hf := hχ.1.continuous_fderiv (by simp)
    have hx : Continuous (dx χ) := hf.clm_comp continuous_const
    exact (((continuous_id (X := ℝ)).pow 2).comp_aestronglyMeasurable hw.1).mul ((((hf.clm_apply continuous_const).abs.add
      (hx.norm.pow 2)).add (continuous_const.mul (hχ.1.continuous.pow 2))).aestronglyMeasurable)
  · intro z
    have := hn z.1
    have := (hr z.1).1
    positivity

lemma time_cutoff {a b : ℝ} (hab : a < b) (hc : ContDiff ℝ ∞ ρ)
    (hn : ∀ t, 0 ≤ ρ t) (hm : (∫ t, ρ t) = 1)
    (hs : Function.support ρ ⊆ Ioo a b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, HasDerivAt ψ (-ρ t) t) ∧
      (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, b < t → ψ t = 0) ∧
      ∀ t, t ≤ a → ψ t = 1 := by
  let ψ := fun t => -(∫ r in b..t, ρ r)
  have hd (t) : HasDerivAt ψ (-ρ t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.continuous.intervalIntegrable b t)
      hc.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuous.continuousAt).neg
  have hz (t) (ht : b < t) : ψ t = 0 := by
    unfold ψ
    rw [intervalIntegral.integral_of_le ht.le, neg_eq_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      not_ne_iff.mp fun h => lt_asymm hx.1 (hs h).2
  have ho (t) (ht : t ≤ a) : ψ t = 1 := by
    unfold ψ
    rw [← intervalIntegral.integral_symm, intervalIntegral.integral_of_le (ht.trans hab.le),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hm
    · exact fun x hx => not_ne_iff.mp fun h => hx ⟨ht.trans_lt (hs h).1,(hs h).2.le⟩
  have ha : Antitone ψ := antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    fun x => by rw [(hd x).deriv]; exact neg_nonpos.mpr (hn _)
  refine ⟨ψ,contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩,hd,?_,hz,ho⟩
  · rw [show deriv ψ = -ρ from funext fun t => (hd t).deriv]
    exact hc.neg
  · intro t
    refine ⟨?_, ?_⟩
    · rw [← hz (max t (b+1)) (by have := le_max_right t (b+1); linarith)]
      exact ha (le_max_left _ _)
    · rw [← ho (min t a) (min_le_right _ _)]
      exact ha (min_le_left _ _)


def timeBump (j : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / ((j : ℝ) + 1) / 2, 1 / ((j : ℝ) + 1), by positivity,
    half_lt_self (by positivity)⟩

lemma time_bumps {a b t : ℝ} (ha : a < t) (hb : t < b) :
    ∀ᶠ j in atTop, Function.support (fun s => (timeBump j).normed volume (t-s)) ⊆ Ioo a b := by
  have ht : Tendsto (fun j => (timeBump j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    ht.eventually (gt_mem_nhds (sub_pos.mpr hb))] with j hj hj'
  intro s hs
  have h : t-s ∈ Function.support ((timeBump j).normed volume) := hs
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
    abs_lt] at h
  constructor <;> linarith

lemma exists_time_density {a b : ℝ} (hab : a < b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, 0 ≤ ρ t) ∧ (∫ t, ρ t) = 1 ∧
      Function.support ρ ⊆ Ioo a b := by
  obtain ⟨t,ha,hb⟩ := exists_between hab
  obtain ⟨j,hj⟩ := (time_bumps ha hb).exists
  refine ⟨_, (timeBump j).contDiff_normed.comp (contDiff_const.sub contDiff_id),
    fun _ => (timeBump j).nonneg_normed _, ?_, hj⟩
  exact (integral_sub_left_eq_self _ _ _).trans (timeBump j).integral_normed

/-- Recover an essential bound from smooth time averages, even when the
untruncated slice function might be infinite. -/
lemma ae_of_time_averages {a b : ℝ} {f : ℝ → ℝ≥0∞} {M : ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo a b)))
    (h : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ t, 0 ≤ ρ t) → (∫ t, ρ t) = 1 →
      ∀ d < b, a < d → Function.support ρ ⊆ Ioo a d →
      (∫⁻ t in Ioo a b, ENNReal.ofReal (ρ t) * f t) ≤ M) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), f t ≤ M := by
  by_cases hM : M = ⊤
  · simp [hM]
  let N := M + 1
  have hn : N ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hM,by simp⟩
  let F := (Ioo a b).indicator (fun t => (min (f t) N).toReal)
  have hm : AEStronglyMeasurable F volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      ((hf.min aemeasurable_const).ennreal_toReal.aestronglyMeasurable)
  have hF : MemLp F ∞ volume := by
    apply memLp_top_of_bound hm N.toReal
    filter_upwards with t
    unfold F
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hn (min_le_right _ _)
    · simp [ht]
  have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := timeBump) (l := atTop) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun i => by unfold timeBump; dsimp; linarith)
    (hF.locallyIntegrable le_top)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    hconv.filter_mono (ae_mono Measure.restrict_le_self)] with t ht ht'
  obtain ⟨d,htd,hdb⟩ := exists_between ht.2
  have hle : F t ≤ M.toReal := by
    apply le_of_tendsto ht'
    filter_upwards [time_bumps ht.1 htd] with j hj
    let r := fun s => (timeBump j).normed volume (t-s)
    have hr : ContDiff ℝ ∞ r :=
      (timeBump j).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hr0 (s) : 0 ≤ r s := (timeBump j).nonneg_normed _
    have hr1 : (∫ s, r s) = 1 :=
      (integral_sub_left_eq_self _ _ _).trans (timeBump j).integral_normed
    rw [convolution_eq_swap]
    change (∫ s, r s * F s) ≤ _
    rw [← ENNReal.ofReal_le_iff_le_toReal hM]
    have he : (∫ s, r s * F s) = ∫ s in Ioo a b, r s * F s := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      exact fun s hs => by simp [F,hs]
    rw [he]
    refine le_trans ?_ (h r hr hr0 hr1 d hdb (ht.1.trans htd) hj)
    refine le_trans (b := ‖∫ s in Ioo a b, r s * F s‖ₑ) ?_
      ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_))
    · rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      unfold F
      rw [indicator_of_mem hs, Real.enorm_eq_ofReal_abs, abs_of_nonneg
        (mul_nonneg (hr0 _) ENNReal.toReal_nonneg), ENNReal.ofReal_mul (hr0 _),
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top hn (min_le_right _ _))]
      exact mul_le_mul_right (min_le_left _ _) _
  unfold F at hle
  rw [indicator_of_mem ht, ← ENNReal.ofReal_le_iff_le_toReal hM,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hn (min_le_right _ _)), min_le_iff] at hle
  exact hle.resolve_right (not_le_of_gt (ENNReal.lt_add_right hM one_ne_zero))

lemma slice_bound {M : ℝ≥0∞} (hu : AEStronglyMeasurable u (measureOn (Q R c)))
    (h : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ t, 0 ≤ ρ t) → (∫ t, ρ t) = 1 →
      ∀ d < c.1, c.1 - R ^ 2 < d → Function.support ρ ⊆ Ioo (c.1 - R^2) d →
      (∫⁻ z, ENNReal.ofReal (ρ z.1 * u z ^ 2 / 2) ∂measureOn (Q R c)) ≤ M) :
    ∀ᵐ t ∂volume.restrict (Ioo (c.1 - R^2) c.1),
      (∫⁻ x in Metric.ball c.2 R, ENNReal.ofReal ((u (t,x))^2)) ≤
        ENNReal.ofReal 2 * M := by
  let μ := (volume : Measure ℝ).restrict (Ioo (c.1 - R^2) c.1)
  let ν := (volume : Measure (Space n)).restrict (Metric.ball c.2 R)
  have he : measureOn (Q R c) = μ.prod ν := (Measure.prod_restrict _ _).symm
  have hm : AEMeasurable (fun z => ENNReal.ofReal (u z ^ 2)) (μ.prod ν) := by
    rw [← he]
    exact (hu.aemeasurable.pow_const 2).ennreal_ofReal
  refine ae_of_time_averages hm.lintegral_prod_right' ?_
  intro r hr hn hi d hd had hs
  refine le_trans ?_ (mul_le_mul_right (h r hr hn hi d hd had hs) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, he]
  have hρ : AEMeasurable (fun z : Point n => ENNReal.ofReal (r z.1)) (μ.prod ν) :=
    (hr.continuous.comp continuous_fst).measurable.ennreal_ofReal.aemeasurable
  calc
    _ = ∫⁻ z, ENNReal.ofReal (r z.1) * ENNReal.ofReal (u z ^ 2) ∂μ.prod ν := by
      rw [lintegral_prod (fun z : Point n => ENNReal.ofReal (r z.1) * ENNReal.ofReal (u z ^ 2)) (hρ.mul hm)]
      apply lintegral_congr_ae
      filter_upwards with t
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_mul (hn _), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))

lemma past_gradient_bound {M : ℝ≥0∞} (hl : 0 < l)
    {t : ℝ} (_ht : t < c.1) (hn : ∀ s, 0 ≤ ρ s) (hp : ∀ s, s ≤ t → ψ s = 1)
    (h : (∫⁻ z, ENNReal.ofReal (ρ z.1 * u z ^ 2 / 2 +
      ψ z.1 * (l / 2 * ‖g z‖ ^ 2)) ∂measureOn (Q R c)) ≤ M) :
    (∫⁻ z, ‖g z‖ₑ ^ 2 ∂measureOn (Q R c ∩ {z | z.1 < t})) ≤
      ENNReal.ofReal (2 / l) * M := by
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold measureOn
  refine le_trans ?_ (lintegral_mono_set (inter_subset_left (s := Q R c)
    (t := {z | z.1 < t})))
  apply lintegral_mono_ae
  have hm : MeasurableSet (Q R c ∩ {z | z.1 < t}) :=
    ((isOpen_Ioo.prod Metric.isOpen_ball).inter (isOpen_lt continuous_fst continuous_const)).measurableSet
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [hp _ (le_of_lt hz.2), one_mul, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/l)]
  apply ENNReal.ofReal_le_ofReal
  have hs : 0 ≤ ρ z.1 * u z ^ 2 / 2 := by have := hn z.1; positivity
  calc
    _ = 2 / l * (l / 2 * ‖g z‖ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) (by positivity)

theorem energy : Specs.IndexGeometry.GEO12.TruncationEnergy.energy := by
  apply energy_of_interior
  intro n l L hl hL
  have hL' := hl.trans_le hL
  have hc' : 0 < costFactor l L := by unfold costFactor; positivity
  refine ⟨(2 + 2/l) * costFactor l L, by positivity, ?_⟩
  intro R c D A B w g _ hc hw hsub hy χ hχ
  let M := ENNReal.ofReal (costFactor l L) * cutoffCost (Q R c) D χ w
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo (c.1 - R^2) c.1),
      (∫⁻ x in Metric.ball c.2 R, ENNReal.ofReal (((χ * w) (t,x))^2)) ≤
        ENNReal.ofReal 2 * M := by
    apply slice_bound (cutoff_local hχ.1 hw).1
    intro r hr hn hi d hd had hs
    obtain ⟨ψ,hψ,hder,hrange,hzero,_⟩ := time_cutoff had hr hn hi hs
    refine le_trans (lintegral_mono ?_)
      (weighted_energy hc hw hsub hy hχ hψ hder hrange hn hd hzero)
    intro z
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
      (mul_nonneg (hrange _).1 (mul_nonneg (by positivity) (sq_nonneg _))))
  filter_upwards [hslice,ae_restrict_mem measurableSet_Ioo] with t ht hmem
  obtain ⟨b,htb,hb⟩ := exists_between hmem.2
  obtain ⟨r,hr,hn,hi,hs⟩ := exists_time_density htb
  obtain ⟨ψ,hψ,hder,hrange,hzero,hone⟩ := time_cutoff htb hr hn hi hs
  have hi' := weighted_energy hc hw hsub hy hχ hψ hder hrange hn hb hzero
  have hg := past_gradient_bound (u := χ * w) (g := χ • g + w • spatialGrad χ)
    (R := R) (c := c) hl hmem.2 hn hone hi'
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + 2/l),
    ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) (by positivity), mul_assoc, add_mul]
  exact add_le_add ht hg

end IndexGeometry.GEO12.TruncationEnergy
