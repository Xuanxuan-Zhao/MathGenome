import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FourierSobolev.P102.U4.MeyersSerrin
import MathGenome.Internal.FourierSobolev.P102.Sobolev.MorreyWhole
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakEmbedding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticHolder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeChartEquation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeTruncatedTesting
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeRegular
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Filter ENNReal
open scoped Topology
namespace IndexGeometry.GEO12.YamabeRegular
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {s r : ℝ≥0∞} [HolderTriple s r 1] {V : X → ℝ}

theorem potentialBound (hV : MemLp V s μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : X → ℝ, MemLp w r μ →
      eLpNorm (V • w) 1 μ ≤ ENNReal.ofReal K * eLpNorm w 1 μ + ENNReal.ofReal δ * eLpNorm w r μ := by
  obtain ⟨K, hK, ht⟩ := hV.eLpNorm_indicator_norm_ge_pos_le (ofReal_pos.mpr hδ)
  let S := {x | K ≤ ‖V x‖₊}
  let T := S.indicator V
  have hT : AEStronglyMeasurable T μ :=
    hV.aestronglyMeasurable.indicator₀ (nullMeasurableSet_le aemeasurable_const hV.aestronglyMeasurable.norm.aemeasurable)
  refine ⟨K, hK, fun w hw => ?_⟩
  have he : V • w = (V - T) • w + T • w := by rw [sub_smul, sub_add_cancel]
  rw [he]
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
  · rw [← Real.enorm_of_nonneg hK.le, ← eLpNorm_const_smul]
    apply eLpNorm_mono ((hV.aestronglyMeasurable.sub hT).smul hw.aestronglyMeasurable)
    intro x
    change ‖(V x - T x) * w x‖ ≤ ‖K * w x‖
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hx : x ∈ S
    · simp [T, Set.indicator_of_mem hx]
    · have lt : ‖V x‖ < K := lt_of_not_ge hx
      rw [show T x = 0 from Set.indicator_of_notMem hx _, sub_zero, Real.norm_of_nonneg hK.le]
      exact lt.le
  · exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := s) (q := r) zero_lt_one).trans
      (mul_le_mul_left ht _)

/-- Absorb the tail with a cutoff independent of the truncation level. -/
theorem absorb (hV : MemLp V s μ) {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ w : X → ℝ, MemLp w r μ → MemLp w 1 μ →
      eLpNorm w r μ ≤ ENNReal.ofReal C * eLpNorm (V • w) 1 μ →
      eLpNorm w r μ ≤ B * eLpNorm w 1 μ := by
  let δ := 1 / (2 * C)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,h⟩ := potentialBound (r := r) hV hd
  refine ⟨ENNReal.ofReal (2*C*K), ofReal_ne_top, fun w hw hw1 he => ?_⟩
  have h' := he.trans (mul_le_mul_right (h w hw) _)
  have ht := ENNReal.mul_ne_top (a := ENNReal.ofReal K) ofReal_ne_top hw1.ne
  have hu := ENNReal.mul_ne_top (a := ENNReal.ofReal δ) ofReal_ne_top hw.ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ht,hu⟩)) h'
  apply (ENNReal.toReal_le_toReal hw.ne (ENNReal.mul_ne_top ofReal_ne_top hw1.ne)).mp
  rw [toReal_mul, toReal_add ht hu, toReal_mul, toReal_mul, toReal_ofReal hC.le,
    toReal_ofReal hK.le, toReal_ofReal hd.le] at hr
  rw [toReal_mul, toReal_ofReal (by positivity)]
  have eq : 2*C*δ = 1 := mul_one_div_cancel (by positivity)
  linarith only [hr, congrArg (fun t => t * (eLpNorm w r μ).toReal) eq]

/-- Square of the truncated power used in the Sobolev estimate. -/
def truncSquare (u : X → ℝ) (q : ℝ) (k : ℕ) (x : X) : ℝ :=
  ‖u x‖ ^ (2 : ℝ) * min ‖u x‖ ((k : ℝ) + 1) ^ (q - 2)

omit [MeasurableSpace X] in
theorem trunc_le (u : X → ℝ) {q : ℝ} (hq : 2 ≤ q) (k : ℕ) (x : X) :
    ‖truncSquare u q k x‖ ≤ ‖‖u x‖ ^ q‖ := by
  unfold truncSquare
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖u x‖ ^ (2 : ℝ) * min ‖u x‖ ((k : ℝ) + 1) ^ (q - 2)),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖u x‖ ^ q)]
  calc
    _ ≤ ‖u x‖ ^ (2 : ℝ) * ‖u x‖ ^ (q - 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (min_le_left _ _)
        (sub_nonneg.mpr hq)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (sub_nonneg.mpr hq),
        add_sub_cancel]

omit [MeasurableSpace X] in
theorem trunc_limit (u : X → ℝ) {q : ℝ} (hq : 2 ≤ q) (x : X) :
    Tendsto (fun k => truncSquare u q k x) atTop (𝓝 (‖u x‖ ^ q)) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨m,hm⟩ := exists_nat_gt ‖u x‖
  filter_upwards [eventually_ge_atTop m] with k hk
  have hk' : (m : ℝ) ≤ k := by exact_mod_cast hk
  unfold truncSquare
  rw [min_eq_left (by linarith : ‖u x‖ ≤ (k : ℝ) + 1),
    ← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (sub_nonneg.mpr hq),
    add_sub_cancel]

def TruncEstimate (μ : Measure X) (V u : X → ℝ) (r : ℝ≥0∞) (q : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, MemLp (truncSquare u q k) r μ ∧
    eLpNorm (truncSquare u q k) r μ ≤
      ENNReal.ofReal C * eLpNorm (V • truncSquare u q k) 1 μ

theorem improve (hV : MemLp V s μ) {u : X → ℝ} {q : ℝ≥0∞}
    (hq : 2 ≤ q.toReal) (hu : MemLp u q μ) (he : TruncEstimate μ V u r q.toReal) :
    MemLp u (r * q) μ := by
  have h0 : q ≠ 0 := by intro h; norm_num [h] at hq
  have ht : q ≠ ∞ := by intro h; norm_num [h] at hq
  rw [← memLp_norm_rpow_iff hu.aestronglyMeasurable h0 ht,
    ENNReal.mul_div_cancel_right h0 ht]
  have hi := memLp_one_iff_integrable.mpr (hu.integrable_norm_rpow h0 ht)
  obtain ⟨C,hC,h⟩ := he
  obtain ⟨B,hB,hb⟩ := absorb (r := r) hV hC
  refine lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto ?_
    (fun k => (h k).1.aestronglyMeasurable) hi.aestronglyMeasurable
    (.of_forall (trunc_limit u hq))) (ENNReal.mul_lt_top hB.lt_top hi)
  refine .of_forall fun k => ?_
  have hle := eLpNorm_mono (μ := μ) (p := 1) (h k).1.aestronglyMeasurable (trunc_le u hq k)
  exact (hb _ (h k).1 (hle.trans_lt hi) (h k).2).trans (mul_le_mul_right hle _)

theorem allFinitePowers [IsFiniteMeasure μ] (hV : MemLp V s μ) (hr : 1 < r.toReal)
    {u : X → ℝ} (hu : MemLp u 2 μ)
    (he : ∀ q : ℝ, 2 ≤ q → TruncEstimate μ V u r q)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp u p μ := by
  have lower (k : ℕ) : 2 ≤ (r ^ k * 2).toReal := by
    rw [toReal_mul, toReal_pow, toReal_ofNat]
    linarith [one_le_pow₀ hr.le (n := k)]
  have steps (k : ℕ) : MemLp u (r ^ k * 2) μ := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact improve hV (lower k) ih (he _ (lower k))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt p.toReal hr
  apply (steps k).mono_exponent
  apply (ENNReal.toReal_le_toReal hp ?_).mp
  · rw [toReal_mul, toReal_pow, toReal_ofNat]
    linarith [toReal_nonneg (a := p)]
  · intro h
    have := lower k
    rw [h, toReal_top] at this
    norm_num at this

/-- Globalize the chartwise strong minimum principle. -/
theorem positive_of_local [TopologicalSpace X] [ConnectedSpace X] {u v : X → ℝ}
    (hne : ¬ u =ᵐ[μ] 0) (hv : u =ᵐ[μ] v)
    (hloc : ∀ x : X, (∀ᶠ y in 𝓝 x, 0 < v y) ∨ (∀ᶠ y in 𝓝 x, v y = 0)) :
    ∀ x, 0 < v x := by
  let S := {x | v x = 0}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rcases hloc x with h|h
    · exact (h.self_of_nhds.ne' hx).elim
    · exact h
  have hc : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rcases hloc x with h|h
    · exact h.mono fun y hy => hy.ne'
    · exact (hx h.self_of_nhds).elim
  rcases (isClopen_iff (s := S)).mp ⟨hc,ho⟩ with h|h
  · intro x
    rcases hloc x with hx|hx
    · exact hx.self_of_nhds
    · have hm : x ∈ S := hx.self_of_nhds
      simp [h] at hm
  · exact (hne (hv.trans (.of_forall fun x => show x ∈ S from h.symm ▸ Set.mem_univ x))).elim


theorem rhs_memLp {n : ℕ} (hn : 3 ≤ n) {R u : X → ℝ} (Y : ℝ)
    (hR : MemLp R ∞ μ) (hu : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp u p μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ u x) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun x => (Y * u x ^ exponent n - R x * u x) / coefficient n) p μ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 < exponent n := div_pos (by positivity) (by linarith)
  have h0 := (ofReal_pos.mpr h).ne'
  have ha := (hu _ (ENNReal.mul_ne_top hp (ofReal_ne_top (r := exponent n)))).norm_rpow_div
    (ENNReal.ofReal (exponent n))
  rw [ENNReal.mul_div_cancel_right h0 ofReal_ne_top, toReal_ofReal h.le] at ha
  have hb : MemLp (fun x => u x ^ exponent n) p μ := by
    apply ha.ae_eq
    filter_upwards [hpos] with x hx
    simp [Real.norm_of_nonneg hx]
  have hc : MemLp (fun x => R x * u x) p μ := hR.mul (hu p hp)
  exact ((hb.const_mul Y).sub hc).mul_const (coefficient n)⁻¹

/-- Compare the energy of the truncated power with the weak test pairing.
D is the squared gradient of u times min(u,L)^(q-2). The lower branch
has multipliers (q/2)^2 and q-1 respectively, the upper branch two ones. -/
theorem energyComparison {D u : X → ℝ} {q L : ℝ} (hq : 2 ≤ q)
    (hD : ∀ᵐ x ∂μ, 0 ≤ D x)
    (hgrad : Integrable (fun x => (if u x < L then (q/2)^2 else 1) * D x) μ)
    (htest : Integrable (fun x => (if u x < L then q-1 else 1) * D x) μ) :
    (∫ x, (if u x < L then (q/2)^2 else 1) * D x ∂μ) ≤
      (q/2)^2 * ∫ x, (if u x < L then q-1 else 1) * D x ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_ae hgrad (htest.const_mul _) ?_
  filter_upwards [hD] with x hx
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hx
  split
  · exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  · rw [mul_one]
    nlinarith [sq_nonneg (q-2)]

/-- Sobolev plus a test bound, expressed using the square W of the truncated power. -/
theorem weightedEstimate {W : X → ℝ} {A E B : ℝ}
    (hmV : AEStronglyMeasurable V μ) (hA : 0 < A) (hB : 1 ≤ B) (hw : Integrable W μ) (hv : Integrable (V • W) μ)
    (hsob : eLpNorm W r μ ≤ ENNReal.ofReal (A * ((∫ x, W x ∂μ) + E)))
    (htest : E ≤ B * ∫ x, V x * W x ∂μ) :
    eLpNorm W r μ ≤ ENNReal.ofReal (A * B) *
      eLpNorm ((fun x => 1 + ‖V x‖) • W) 1 μ := by
  have hb : 0 ≤ B := by linarith
  have he : (fun x => ‖((fun y => 1 + ‖V y‖) • W) x‖) =
      (fun x => ‖W x‖) + (fun x => ‖(V • W) x‖) := by
    funext x
    change ‖(1 + ‖V x‖) * W x‖ = ‖W x‖ + ‖V x * W x‖
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖V x‖), norm_mul,
      add_mul, one_mul]
  have hi : Integrable ((fun x => 1 + ‖V x‖) • W) μ := by
    have hm : AEStronglyMeasurable ((fun x => 1 + ‖V x‖) • W) μ := by
      exact (aestronglyMeasurable_const.add hmV.norm).smul hw.1
    exact (integrable_norm_iff hm).mp (he.symm ▸ hw.norm.add hv.norm)
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi, he,
    integral_add' hw.norm hv.norm, ← ENNReal.ofReal_mul (mul_nonneg hA.le hb), mul_assoc, mul_add]
  apply hsob.trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply add_le_add
  · exact (integral_mono hw hw.norm (fun x => le_abs_self _)).trans
      (le_mul_of_one_le_left (integral_nonneg fun _ => norm_nonneg _) hB)
  · exact htest.trans (mul_le_mul_of_nonneg_left
      (integral_mono hv hv.norm fun x => le_abs_self _) hb)

/-- Assemble the uniform estimate from the two branch formulas and the tested
identity. The cutoff is k+1, so there is no test at level zero. -/
theorem truncEstimate_of_test [IsFiniteMeasure μ] (hV : MemLp V s μ)
    (hr : 1 ≤ r) {u : X → ℝ} {q : ℝ} (hq : 2 ≤ q)
    {A : ℝ} (hA : 0 < A)
    (ht : ∀ k : ℕ, let W := truncSquare u q k
      MemLp W r μ ∧ ∃ D : X → ℝ, (∀ᵐ x ∂μ, 0 ≤ D x) ∧
        let G := fun x => (if u x < (k:ℝ)+1 then (q/2)^2 else 1) * D x
        let T := fun x => (if u x < (k:ℝ)+1 then q-1 else 1) * D x
        Integrable G μ ∧ Integrable T μ ∧
        eLpNorm W r μ ≤ ENNReal.ofReal (A * ((∫ x, W x ∂μ) + ∫ x, G x ∂μ)) ∧
        (∫ x, T x ∂μ) = ∫ x, V x * W x ∂μ) :
    TruncEstimate μ (fun x => 1 + ‖V x‖) u r q := by
  have hb : 1 ≤ (q/2)^2 := by nlinarith [sq_nonneg (q-2)]
  refine ⟨A * (q/2)^2, mul_pos hA (zero_lt_one.trans_le hb), fun k => ?_⟩
  obtain ⟨hw,D,hd,hg,ht',hs,he⟩ := ht k
  refine ⟨hw, weightedEstimate hV.aestronglyMeasurable hA hb
    (memLp_one_iff_integrable.mp (hw.mono_exponent hr))
    (memLp_one_iff_integrable.mp (hV.smul hw)) hs ?_⟩
  rw [← he]
  exact energyComparison hq hd hg ht'

end IndexGeometry.GEO12.YamabeRegular

namespace IndexGeometry.GEO12.YamabeRegular
open Set Metric P201Specs P201Specs.Elliptic
open P201Specs.Elliptic.PoissonSchauder P201Specs.Elliptic.SchauderRegularity
open EllipticHolder Support.EllipticHolder
open scoped ContDiff
variable {n : ℕ} {Ω : Domain n} {α : ℝ} {a : Principal n}
  {b : Space n → Space n} {R u : Space n → ℝ}

def chartSource (Y : ℝ) (R : Space n → ℝ) (b : Space n → Space n)
    (z : Jet n 1) : ℝ :=
  (R z.1 * z.2.1 0 - Y * (z.2.1 0) ^ exponent n) / coefficient n -
    ∑ i, b z.1 i * z.2.2 0 i

theorem exponent_gt_one (hn : 3 ≤ n) : 1 < exponent n := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold exponent
  exact (one_lt_div (by linarith : 0 < (n : ℝ) - 2)).mpr (by linarith)

private theorem source_regular {m : ℕ∞ω} (Y : ℝ) (z : Jet n 1)
    (hR : ContDiffAt ℝ m R z.1)
    (hb : ∀ i, ContDiffAt ℝ m (fun x => b x i) z.1)
    (hp : ContDiffAt ℝ m (fun t : ℝ => t ^ exponent n) (z.2.1 0)) :
    ContDiffAt ℝ m (chartSource Y R b) z := by
  have hz : ContDiffAt ℝ m (fun t : Jet n 1 => t.2.1 0) z := by fun_prop
  have hx : ContDiffAt ℝ m (fun t : Jet n 1 => t.1) z := by fun_prop
  refine ContDiffAt.sub (((hR.comp z hx).mul hz |>.sub
    (contDiffAt_const.mul (hp.comp z hz))).div_const _) ?_
  apply ContDiffAt.sum
  intro i _
  exact ((hb i).comp z hx).mul (by fun_prop)

private theorem local_elliptic (h : EllipticCoefficients Ω a b 0) :
    LocallyUniformlyEllipticOn a Ω := by
  obtain ⟨_, _, _, hs, e, he, hq⟩ := h
  intro x hx
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  exact ⟨r,hr,hsub,e,he,fun y hy => hs y (hsub hy),fun y hy => hq y (hsub hy)⟩

theorem chart_regular (hn : 3 ≤ n) (hα : 0 < α) (hα' : α < 1)
    (hΩ : IsPreconnected (Ω : Set (Space n))) (Y : ℝ)
    (hell : EllipticCoefficients Ω a b 0)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) Ω)
    (hR : ContDiffOn ℝ ∞ R Ω)
    (hu : C1Holder α u Ω) (hp : ∀ x ∈ Ω, 0 ≤ u x)
    (hw : WeakEquation Ω a u (chartSource Y R b ∘ jet (fun _ : Fin 1 => u))) :
    ContDiffOn ℝ ∞ u Ω ∧ ((∀ x ∈ Ω, 0 < u x) ∨ (∀ x ∈ Ω, u x = 0)) := by
  have hn1 : 1 ≤ n := by omega
  have hl := local_elliptic hell
  have he := exponent_gt_one hn
  have hF : IsHolderLoc α (chartSource Y R b ∘ jet (fun _ : Fin 1 => u)) Ω := by
    refine coupled_source_holder hα hα' (fun _ => hu) ?_
    intro x hx
    apply source_regular
    · exact (hR.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp)
    · intro i
      exact ((hb i).contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp)
    · simpa [jet] using! (Real.contDiffAt_rpow_const_of_le (x := u x) (n := 1)
        (p := exponent n) (by simpa using he.le))
  obtain ⟨hc, hclass⟩ := weakRegularity hn1 α hα hα' Ω a u _ hl ha hu hF hw
  let P := fun x => (R x - Y * u x ^ (exponent n - 1)) / coefficient n
  let c := fun x => -max (P x) 0
  have hP : ContinuousOn P Ω := (hR.continuousOn.sub (continuousOn_const.mul
    (hu.1.continuousOn.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr he.le))))).div_const _
  have hcoeff : EllipticCoefficients Ω a b c :=
    ⟨hell.1,hell.2.1,(hP.sup continuousOn_const).neg,hell.2.2.2⟩
  have hL : ∀ x ∈ Ω, nondivergenceOperator a b c u x ≤ 0 := by
    intro x hx
    have eq := hclass x hx
    simp [nondivergenceOperator, chartSource, jet] at eq
    have hpow : u x ^ exponent n = u x ^ (exponent n - 1) * u x := by
      simpa using Real.rpow_add_one' (y := exponent n - 1) (hp x hx) (by linarith)
    rw [hpow] at eq
    have hle := mul_le_mul_of_nonneg_right (le_max_left (P x) 0) (hp x hx)
    unfold nondivergenceOperator
    rw [eq]
    change _ + -max (P x) 0 * u x ≤ 0
    rw [neg_mul, sub_add_cancel]
    rw [← sub_eq_add_neg]
    refine sub_nonpos.mpr (le_trans (le_of_eq ?_) hle)
    unfold P
    ring
  have hdich := strongMinimum hn1 Ω hΩ a b c u hcoeff
    (fun x _ => neg_nonpos.mpr (le_max_right _ _)) hc.1 hL hp
  refine ⟨?_, hdich⟩
  rcases hdich with hpos|hz
  · refine bootstrap hn1 α hα hα' Ω a (fun _ : Fin 1 => u) (fun _ => chartSource Y R b)
      hl ha ?_ (fun _ => hu) (fun _ => hw) 0
    intro _ x hx
    exact source_regular _ _ (hR.contDiffAt (Ω.isOpen.mem_nhds hx))
      (fun i => (hb i).contDiffAt (Ω.isOpen.mem_nhds hx))
      (Real.contDiffAt_rpow_const_of_ne (hpos x hx).ne')
  · exact contDiffOn_const.congr hz
end IndexGeometry.GEO12.YamabeRegular

namespace IndexGeometry.GEO12.YamabeRegular
open Set Metric Sobolev WeakEmbedding
open scoped _root_.Manifold ContDiff
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {d : PositiveDensity M} (ν : DensityMeasure d)

theorem chart_target_nhds (hM : Closed M) (x : M) :
    (chart x).target ∈ 𝓝 (chart x x) := by
  apply mem_interior_iff_mem_nhds.mp
  apply ModelWithCorners.isInteriorPoint_iff.mp
  apply (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  change x ∉ M.model.boundary M
  simp [hM.2]

/-- Small coordinate balls have strictly positive finite mass. -/
theorem density_neighborhood (hM : Closed M) (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ 0 < ν.μ W ∧ ν.μ W < ⊤ := by
  let c := chart x
  let D := rho d x
  have hx : x ∈ c.source := mem_extChartAt_source x
  have ho : IsOpen c.source := isOpen_extChartAt_source x
  have ht : c.target ∈ 𝓝 (c x) := chart_target_nhds hM x
  have hi : ContinuousAt c.symm (c x) :=
    (continuousOn_extChartAt_symm x).continuousAt ht
  have hm : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv hx] using hi.tendsto
  have hd : ContinuousAt D x := (rho_smooth d x).continuousOn.continuousAt (ho.mem_nhds hx)
  have hp : 0 < D x := rho_positive d x x hx
  have hd' := hd.tendsto.comp hm
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht
    (inter_mem (hm hU) (hd' (Ioo_mem_nhds (half_lt_self hp)
      (show D x < D x + 1 by linarith)))))
  let B := ball (c x) r
  let W := c ⁻¹' B ∩ c.source
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hc : AEMeasurable c (ν.μ.restrict c.source) :=
    (continuousOn_extChartAt x).aemeasurable ho.measurableSet
  have he : ν.μ W = ∫⁻ y in B, ENNReal.ofReal (D (c.symm y)) := by
    unfold W
    rw [← Measure.restrict_apply' ho.measurableSet, ← Measure.map_apply_of_aemeasurable hc hB,
      ν.formula x, withDensity_apply _ hB, Measure.restrict_restrict_of_subset
        (show B ⊆ c.target from fun _ hy => (hsub hy).1)]
  refine ⟨W, inter_mem (((continuousOn_extChartAt x).continuousAt
    (ho.mem_nhds hx)) (ball_mem_nhds _ hr)) (ho.mem_nhds hx), ?_, ?_⟩
  · intro y hy
    have hy' : c.symm (c y) ∈ U := (hsub hy.1).2.1
    rwa [c.left_inv hy.2] at hy'
  rw [he]
  constructor
  · apply lt_of_lt_of_le _ (lintegral_mono_ae (f := fun _ => ENNReal.ofReal (D x / 2)) ?_)
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_pos (ofReal_pos.mpr (half_pos hp)).ne'
        (isOpen_ball.measure_ne_zero _ ⟨_, mem_ball_self hr⟩)
    · filter_upwards [ae_restrict_mem hB] with y hy
      exact ofReal_le_ofReal (hsub hy).2.2.1.le
  · apply lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (D x + 1)) ?_) _
    · filter_upwards [ae_restrict_mem hB] with y hy
      exact ofReal_le_ofReal (hsub hy).2.2.2.le
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ofReal_lt_top measure_ball_lt_top

theorem density_open_pos (hM : Closed M) : ν.μ.IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨x,hx⟩
  obtain ⟨W,_,hs,hp,_⟩ := density_neighborhood ν hM x (ho.mem_nhds hx)
  exact (hp.trans_le (measure_mono hs)).ne'

theorem density_finite (hM : Closed M) : IsFiniteMeasure ν.μ := by
  let : CompactSpace M := hM.1
  have : IsLocallyFiniteMeasure ν.μ := by
    constructor
    intro x
    obtain ⟨W,hw,_,_,hf⟩ := density_neighborhood ν hM x univ_mem
    exact ⟨W,hw,hf⟩
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem glue_regular (hM : Closed M) [ConnectedSpace M] {u : M → ℝ}
    (hne : ¬ u =ᵐ[ν.μ] 0)
    (h : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ w : M → ℝ, u =ᵐ[ν.μ.restrict U] w ∧ ScalarOn M U w ∧
        ((∀ y ∈ U, 0 < w y) ∨ (∀ y ∈ U, w y = 0))) :
    ∃ v : M → ℝ, u =ᵐ[ν.μ] v ∧ ScalarOn M univ v ∧ ∀ x, 0 < v x := by
  have : CompactSpace M := hM.1
  have : ν.μ.IsOpenPosMeasure := density_open_pos ν hM
  choose U ho hx w hw hsm hd using h
  let v := fun x => w x x
  have agree (x : M) : EqOn v (w x) (U x) := by
    intro y hy
    have ha : w y =ᵐ[ν.μ.restrict (U y ∩ U x)] w x :=
      Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (hw y).symm)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hw x))
    exact Measure.eqOn_open_of_ae_eq ha ((ho y).inter (ho x))
      ((hsm y).continuousOn.mono inter_subset_left)
      ((hsm x).continuousOn.mono inter_subset_right) ⟨hx y,hy⟩
  have hv : u =ᵐ[ν.μ] v := by
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
      (fun y _ => mem_iUnion.mpr ⟨y,hx y⟩)
    have he : (⋃ i ∈ s, U i) = univ := Set.eq_univ_of_univ_subset hs
    have hall : u =ᵐ[ν.μ.restrict (⋃ i ∈ s, U i)] v := by
      apply (ae_eq_restrict_biUnion_finset_iff U s u v).mpr
      intro i _
      apply (hw i).trans
      filter_upwards [ae_restrict_mem (ho i).measurableSet] with y hy
      exact (agree i hy).symm
    simpa only [he, Measure.restrict_univ] using hall
  refine ⟨v,hv,?_,positive_of_local hne hv ?_⟩
  · intro x _
    exact (((hsm x).contMDiffAt ((ho x).mem_nhds (hx x))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((ho x).mem_nhds (hx x)) fun _ hy => agree x hy)).contMDiffWithinAt
  · intro x
    rcases hd x with hp|hz
    · left
      filter_upwards [(ho x).mem_nhds (hx x)] with y hy
      rw [agree x hy]
      exact hp y hy
    · right
      filter_upwards [(ho x).mem_nhds (hx x)] with y hy
      exact (agree x hy).trans (hz y hy)

end IndexGeometry.GEO12.YamabeRegular

namespace IndexGeometry.GEO12.YamabeRegular
open Set Metric P201Specs P201Specs.Elliptic
open P201Specs.Elliptic.NewtonHessian P201Specs.Elliptic.LocalW2p
open P201.Elliptic.NewtonHessian EllipticHolder
open P102.U4 (sobolevUnderlying sobolevDerivative SobolevIndex)
open scoped ContDiff
variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Domain n}

private theorem lower_order (v : W ℝ Ω 2 p) :
    ∃ w : W ℝ Ω 1 p, sobolevUnderlying w = sobolevUnderlying v := by
  apply (Set.ext_iff.mp (P102.U4.sobolev_range Ω 1 p) (sobolevUnderlying v)).mpr
  intro β hβ
  let γ : SobolevIndex n 2 := ⟨β, by omega⟩
  exact ⟨_, P102.U4.sobolev_derivative_distribution Ω 2 p v γ⟩

private theorem lower_derivative (v : W ℝ Ω 2 p) (i : Fin n) :
    ∃ w : W ℝ Ω 1 p, distributionDerivative {i}
      (regularDistribution Ω (sobolevUnderlying v)) =
        regularDistribution Ω (sobolevUnderlying w) := by
  let a : SobolevIndex n 2 := ⟨{i}, by simp⟩
  have ha := P102.U4.sobolev_derivative_distribution Ω 2 p v a
  have h : P102.U4.HasSobolevDerivatives Ω 1 p (sobolevDerivative v a) := by
    intro β hβ
    let γ : SobolevIndex n 2 := ⟨β + a.val, by simp [a]; omega⟩
    refine ⟨sobolevDerivative v γ, ?_⟩
    rw [← ha]
    exact (P102.U4.derivative_add n ℝ Ω β a.val _).symm.trans
      (P102.U4.sobolev_derivative_distribution Ω 2 p v γ)
  obtain ⟨w,hw⟩ := (Set.ext_iff.mp (P102.U4.sobolev_range Ω 1 p) _).mpr h
  exact ⟨w, by rw [hw]; exact ha⟩

private theorem morrey_rep (hn : 1 ≤ n) (hp : (n : ℝ≥0∞) < p) (ht : p ≠ ⊤)
    (w : W ℝ (⊤ : Domain n) 1 p) :
    ∃ f : Space n → ℝ, Continuous f ∧
      (sobolevUnderlying w : Space n → ℝ) =ᵐ[volume] f ∧
      regularDistribution ⊤ (sobolevUnderlying w) = regularDistribution ⊤ f ∧
      IsHolderOn (1 - (n : ℝ) / p.toReal) f univ := by
  obtain ⟨C,hC,H⟩ := P102.Sobolev.MorreyWhole.finite ℝ n hn p hp ht
  obtain ⟨f,hf,he,hh,hb,_⟩ := H w
  refine ⟨f,hf,he,?_,_,C * P102.Sobolev.MorreyWhole.gradientNorm w,?_,?_,fun x _ => hb x,fun x _ y _ => ?_⟩
  · apply (P102.U4.regular_injectivity n ℝ ⊤ _ _
      (P102.U4.domainLp_locallyIntegrable ⊤ p _) (hf.locallyIntegrable.locallyIntegrableOn _)).mpr
    simpa using (show (sobolevUnderlying w : Space n → ℝ) =ᵐ[volume] f from he)
  · exact mul_nonneg hC (add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
  · exact mul_nonneg hC ENNReal.toReal_nonneg
  · rw [dist_eq_norm]
    exact hh x y

theorem morrey_whole (hn : 1 ≤ n) (hp : (n : ℝ≥0∞) < p) (ht : p ≠ ⊤)
    (w : W ℝ (⊤ : Domain n) 2 p) :
    ∃ f : Space n → ℝ, (sobolevUnderlying w : Space n → ℝ) =ᵐ[volume] f ∧
      ∀ U : Domain n, C1Holder (1 - (n : ℝ) / p.toReal) f U := by
  obtain ⟨v,hv⟩ := lower_order w
  obtain ⟨f,hf,he,hr,_⟩ := morrey_rep hn hp ht v
  rw [hv] at he hr
  choose z hz using lower_derivative w
  choose g hg _ hreg hh using fun i => morrey_rep hn hp ht (z i)
  have hweak (i : Fin n) : distributionDerivative {i} (regularDistribution ⊤ f) =
      regularDistribution ⊤ (g i) := by
    rw [← hr, hz i, hreg i]
  refine ⟨f,he,fun U => ⟨(continuous_weak_contDiff_one hf hg hweak).contDiffOn, ?_⟩⟩
  intro i
  have eq : firstPartial f i = g i :=
    (P201.Elliptic.VariableSchauder.multiPartial_singleton_eq_firstPartial f i).symm.trans
      (continuous_weak_multiPartial_one hf hg hweak i)
  rw [eq]
  intro x hx
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  obtain ⟨A,B,hA,hB,hb,hd⟩ := hh i
  exact ⟨r,hr,hsub,A,B,hA,hB,fun y _ => hb y trivial,
    fun y _ z _ => hd y trivial z trivial⟩

/-- Interior W²ᵖ gives a classical representative with Hölder first derivatives
on any relatively compact subdomain, regardless of boundary regularity. -/
theorem morrey_interior (hn : 1 ≤ n) (hp : (n : ℝ≥0∞) < p) (ht : p ≠ ⊤)
    {U : Domain n} (hU : RelativelyCompactIn U Ω)
    {u : Space n → ℝ} {w : W ℝ Ω 2 p} (hw : RepresentsOn u w) :
    ∃ f : Space n → ℝ, u =ᵐ[domainMeasure U] f ∧ C1Holder (1 - (n : ℝ) / p.toReal) f U := by
  obtain ⟨χ,_,D,hD,_,hχ⟩ := P102.U4.cutoff n Ω ⟨_, hU.1⟩ hU.2
  obtain ⟨v,z,hv,_,hz,_⟩ := P102.U4.exists_localized_wholeSpace ht χ w
  obtain ⟨f,hf,hholder⟩ := morrey_whole hn hp ht z
  rw [hz] at hf
  have he := (P102.U4.lpZeroExtension_ae Ω p (sobolevUnderlying v)).symm.trans hf
  have hs : (U : Set (Space n)) ⊆ Ω := subset_closure.trans hU.2
  refine ⟨f,?_,hholder U⟩
  change u =ᵐ[volume.restrict (U : Set (Space n))] f
  filter_upwards [ae_restrict_of_ae he, ae_restrict_of_ae_restrict_of_subset hs hv,
    ae_restrict_of_ae_restrict_of_subset hs hw.1, ae_restrict_mem U.isOpen.measurableSet]
    with x hx hxv hxw hxu
  rw [indicator_of_mem (hs hxu), hxv, hχ x (hD (subset_closure hxu)), one_mul, hxw] at hx
  exact hx


theorem interior_c1 (hn : 1 ≤ n) (q : ℝ) (hq : (n : ℝ) < q)
    {U V D : Domain n} (hD : RelativelyCompactIn D V) (hV : RelativelyCompactIn V U)
    (hU : RelativelyCompactIn U Ω) {ell B : ℝ} (he : 0 < ell) (hB : 0 ≤ B)
    (L : InteriorLp.System Ω 1) (ha : L.EllipticOn U ell) (hb : L.BoundedOn U B)
    (u f : Space n → ℝ) (hu : LocallyMemLp Ω (ENNReal.ofReal q) u)
    (hf : LocallyMemLp Ω (ENNReal.ofReal q) f)
    (hw : L.apply (fun _ => regularDistribution Ω u) 0 = regularDistribution Ω f) :
    ∃ v : Space n → ℝ, u =ᵐ[domainMeasure D] v ∧ C1Holder (1 - (n : ℝ) / q) v D := by
  have hq1 : 1 < q := lt_of_le_of_lt (by exact_mod_cast hn) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp : (n : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_lt_ofReal_iff hq0 |>.mpr hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq1.le⟩
  obtain ⟨C,_,h⟩ := InteriorLp.uniformInterior n 1 hn q hq1 Ω V U hV hU ell B he hB
  obtain ⟨w,hr,_⟩ := h L ha hb (fun _ => u) (fun _ => f) (fun _ => hu)
    (fun _ => hf) (fun i => by rw [Subsingleton.elim i 0]; exact hw)
  simpa only [ENNReal.toReal_ofReal hq0.le] using morrey_interior hn hp ofReal_ne_top hD (hr 0)

end IndexGeometry.GEO12.YamabeRegular
namespace IndexGeometry.GEO12.YamabeRegular
open Set P201Specs P201Specs.Elliptic EllipticHolder Support.EllipticHolder
open scoped ContDiff
variable {n : ℕ} {Ω : Domain n} {u f : Space n → ℝ}

open private second_pair drift_pair from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeChartEquation

theorem weak_of_distribution (L : InteriorLp.System Ω 1)
    (hu : ContDiffOn ℝ 1 u Ω) (hf : ContinuousOn f Ω)
    (hw : L.derivativePart (fun _ => regularDistribution Ω u) 0 = regularDistribution Ω f) :
    WeakEquation Ω (fun x => Matrix.of fun i j => (L.a i j).val x) u
      (fun x => -f x + ∑ i, (L.b 0 0 i).val x * firstPartial u i x) := by
  intro φ hφ hk hs
  let ψ : Test ℝ Ω := ⟨φ,hφ,hk,hs⟩
  have he := congrArg (fun T : Distribution ℝ Ω => T ψ) hw
  simp only [InteriorLp.System.derivativePart, Fin.sum_univ_one, add_apply,
    neg_apply, sum_apply, second_pair hu, drift_pair hu,
    P201.Weyl.regular_apply Ω f (hf.locallyIntegrableOn Ω.isOpen.measurableSet),
    Finset.sum_neg_distrib, neg_neg] at he
  have hd (i : Fin n) : Integrable (fun x => (L.b 0 0 i).val x * firstPartial u i x * φ x) :=
    integrable_test_product ((L.b 0 0 i).property.continuousOn.mul (partial_cont hu i))
      hφ.continuous hk hs
  simp only [add_mul, neg_mul, Finset.sum_mul, Matrix.of_apply]
  have hneg : Integrable (fun x => -(f x * φ x)) := (integrable_test_product hf hφ.continuous hk hs).neg
  rw [integral_add hneg
    (integrable_finsetSum Finset.univ fun i _ => hd i), integral_neg, integral_finsetSum Finset.univ fun i _ => hd i]
  change _ + _ = ∫ x, f x * φ x at he
  rw [← he]
  dsimp only [ψ]
  rw [neg_add, add_assoc]
  exact (congrArg (fun t => -_ + t) (neg_add_cancel _)).trans (add_zero _)


open P201Specs.Elliptic.LocalW2p
open YamabeChartEquation (laplaceSystem)

def force (Y : ℝ) (R u : Space n → ℝ) (x : Space n) :=
  (Y * u x ^ exponent n - R x * u x) / coefficient n

theorem laplace_apply (a : Principal n) (b : Space n → Space n)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun y => b y i) Ω) (T : Distribution ℝ Ω) :
    (laplaceSystem a b ha hb).apply (fun _ => T) 0 =
      (laplaceSystem a b ha hb).derivativePart (fun _ => T) 0 := by
  rw [InteriorLp.System.apply_decomposition, Fin.sum_univ_one]
  suffices distributionMultiply ((laplaceSystem a b ha hb).c 0 0) T = 0 by rw [this,add_zero]
  ext φ
  have hz : P102.U4.testMultiplier ((laplaceSystem a b ha hb).c 0 0) φ = 0 := by
    ext x
    rw [P102.U4.testMultiplier_apply]
    exact zero_mul _
  change T _ = 0
  exact (congrArg (fun t => T t) hz).trans (map_zero T)

theorem force_continuous (hn : 3 ≤ n) (Y : ℝ) {R : Space n → ℝ}
    (hR : ContinuousOn R Ω) (hu : ContinuousOn u Ω) :
    ContinuousOn (force Y R u) Ω :=
  ((continuousOn_const.mul (hu.rpow_const fun _ _ => Or.inr
    (zero_lt_one.trans (exponent_gt_one hn)).le)).sub (hR.mul hu)).div_const _

theorem laplace_weak (hn : 3 ≤ n) (Y : ℝ) {R : Space n → ℝ}
    (a : Principal n) (b : Space n → Space n)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun y => b y i) Ω)
    (hR : ContinuousOn R Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hw : (laplaceSystem a b ha hb).derivativePart (fun _ => regularDistribution Ω u) 0 =
      regularDistribution Ω (force Y R u)) :
    WeakEquation Ω a u (chartSource Y R b ∘ jet (fun _ : Fin 1 => u)) := by
  have h := weak_of_distribution _ hu (force_continuous hn Y hR hu.continuousOn) hw
  refine weak_restrict (W := Ω) (le_refl Ω) (fun _ _ => rfl) ?_ h
  intro x _
  simp only [Function.comp_apply, chartSource, jet, laplaceSystem, force, neg_mul,
    Finset.sum_neg_distrib]
  ring

theorem laplace_restrict {D : Domain n} (hD : D ≤ Ω) (hn : 3 ≤ n) (Y : ℝ)
    {R v : Space n → ℝ} (a : Principal n) (b : Space n → Space n)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun y => b y i) Ω)
    (hR : ContinuousOn R Ω)
    (hu : LocallyIntegrableOn u Ω volume) (hf : LocallyIntegrableOn (force Y R u) Ω volume)
    (hw : (laplaceSystem a b ha hb).derivativePart (fun _ => regularDistribution Ω u) 0 =
      regularDistribution Ω (force Y R u))
    (he : u =ᵐ[domainMeasure D] v) (hv : ContDiffOn ℝ 1 v D) :
    WeakEquation D a v (chartSource Y R b ∘ jet (fun _ : Fin 1 => v)) := by
  let L := laplaceSystem a b ha hb
  have eq : (L.onDomain hD).derivativePart (fun _ => regularDistribution D u) 0 =
      regularDistribution D (force Y R u) :=
    (L.restrictDerivativePart hD (fun _ => u) (fun _ => hu) 0).symm.trans
      ((congrArg (P102.U4.restrictDistribution hD) hw).trans
        (P201.Weyl.regular_restriction hD _ hf))
  have heu : regularDistribution D u = regularDistribution D v :=
    (P102.U4.regular_injectivity n ℝ D u v (hu.mono_set hD)
      (hv.continuousOn.locallyIntegrableOn D.isOpen.measurableSet)).mpr he
  have hef : regularDistribution D (force Y R u) = regularDistribution D (force Y R v) := by
    apply (P102.U4.regular_injectivity n ℝ D _ _ (hf.mono_set hD)
      ((force_continuous hn Y (hR.mono hD) hv.continuousOn).locallyIntegrableOn
        D.isOpen.measurableSet)).mpr
    filter_upwards [he] with x hx
    simp only [force,hx]
  rw [heu,hef] at eq
  exact laplace_weak hn Y a b (fun i j => (ha i j).mono hD) (fun i => (hb i).mono hD)
    (hR.mono hD) hv eq

theorem nonneg_representative {v : Space n → ℝ} (hv : ContinuousOn v Ω)
    (he : u =ᵐ[domainMeasure Ω] v) (hp : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ u x) :
    ∀ x ∈ Ω, 0 ≤ v x := by
  have ha : (fun x => max (v x) 0) =ᵐ[domainMeasure Ω] v := by
    filter_upwards [he,hp] with x hx hpx
    exact max_eq_left (hx ▸ hpx)
  have h := Measure.eqOn_open_of_ae_eq (μ := volume) (U := (Ω : Set (Space n)))
    ha Ω.isOpen (hv.sup continuousOn_const) hv
  exact fun x hx => (le_max_right (v x) 0).trans_eq (h hx)


private theorem jet_bound {U : Domain n} (hU : RelativelyCompactIn U Ω)
    {ι : Type} [Finite ι] (c : ι → SmoothCoefficient ℝ Ω) :
    ∃ A : ℝ, ∀ i, InteriorLp.JetBound U A (c i) := by
  have h (i : ι × Fin 3) : ∃ C : ℝ, ∀ y ∈ closure (U : Set (Space n)),
      ‖iteratedFDeriv ℝ i.2.val (c i.1).val y‖ ≤ C := by
    apply hU.1.exists_bound_of_continuousOn
    intro x hx
    exact (((c i.1).property.contDiffAt (Ω.isOpen.mem_nhds (hU.2 hx))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  choose C hC using h
  obtain ⟨A,hA⟩ := (Set.finite_range C).bddAbove
  refine ⟨A,fun i y hy m hm => ?_⟩
  exact (hC (i,⟨m,by omega⟩) y (subset_closure hy)).trans (hA (mem_range_self _))

private theorem system_bounds {U : Domain n} (hU : RelativelyCompactIn U Ω)
    (L : InteriorLp.System Ω 1) : ∃ B : ℝ, 0 ≤ B ∧ L.BoundedOn U B := by
  obtain ⟨A,hA⟩ := jet_bound hU (fun i : Fin n × Fin n => L.a i.1 i.2)
  obtain ⟨B,hB⟩ := jet_bound hU (fun i : Fin 1 × Fin 1 × Fin n => L.b i.1 i.2.1 i.2.2)
  obtain ⟨C,hC⟩ := jet_bound hU (fun i : Fin 1 × Fin 1 => L.c i.1 i.2)
  let K := max 0 (max A (max B C))
  have ha : A ≤ K := by unfold K; simp
  have hb : B ≤ K := by unfold K; simp
  have hc : C ≤ K := by unfold K; simp
  exact ⟨K,le_max_left _ _,fun i j x hx m hm => (hA (i,j) x hx m hm).trans ha,
    fun i j k x hx m hm => (hB (i,j,k) x hx m hm).trans hb,
    fun i j x hx m hm => (hC (i,j) x hx m hm).trans hc⟩

/-- The full local elliptic step, starting with a distributional solution.
No classical representative or first weak derivative is needed as input. -/
theorem distribution_regular (hn : 3 ≤ n) (Y : ℝ) {R : Space n → ℝ}
    (a : Principal n) (b : Space n → Space n)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun y => b y i) Ω)
    (hR : ContDiffOn ℝ ∞ R Ω) (hell : EllipticCoefficients Ω a b 0)
    {q : ℝ} (hq : (n : ℝ) < q)
    (hu : LocallyMemLp Ω (ENNReal.ofReal q) u)
    (hf : LocallyMemLp Ω (ENNReal.ofReal q) (force Y R u))
    (hw : (laplaceSystem a b ha hb).derivativePart (fun _ => regularDistribution Ω u) 0 =
      regularDistribution Ω (force Y R u))
    (hp : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ u x)
    {D : Domain n} (hd : RelativelyCompactIn D Ω) (hc : IsPreconnected (D : Set (Space n))) :
    ∃ v : Space n → ℝ, u =ᵐ[domainMeasure D] v ∧ ContDiffOn ℝ ∞ v D ∧
      ((∀ x ∈ D, 0 < v x) ∨ (∀ x ∈ D, v x = 0)) := by
  obtain ⟨V,hV,hDV⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open hd.1 hd.2
  obtain ⟨U,hU,hVU⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open hV.1 hV.2
  let L := laplaceSystem a b ha hb
  have hD : D ≤ Ω := fun _ hx => hd.2 (subset_closure hx)
  obtain ⟨B,hB,bound⟩ := system_bounds hU L
  obtain ⟨ca,cb,cc,sym,ell,he,hel⟩ := hell
  have hellU : L.EllipticOn U ell := by
    intro x hx ξ
    have h := hel x (hU.2 (subset_closure hx)) (WithLp.toLp 2 ξ)
    simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, L, laplaceSystem] using h
  have hn1 : 1 ≤ n := by omega
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hq1 : 1 < q := hn'.trans_lt hq
  have hq0 := zero_lt_one.trans hq1
  obtain ⟨v,hev,hv⟩ := interior_c1 hn1 q hq (D := D) (V := V) ⟨hd.1,hDV⟩
    ⟨hV.1,hVU⟩ hU he hB L hellU bound u _ hu hf ((laplace_apply a b ha hb _).trans hw)
  have hq' : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq1.le
  have heq := laplace_restrict hD hn Y a b ha hb hR.continuousOn
    (hu.locallyIntegrableOn hq') (hf.locallyIntegrableOn hq') hw hev hv.1
  have hpos := nonneg_representative hv.1.continuousOn hev
    (ae_restrict_of_ae_restrict_of_subset hD hp)
  have hellD : EllipticCoefficients D a b 0 :=
    ⟨ca.mono hD, cb.mono hD, cc.mono hD,fun x hx => sym x (hD hx),ell,he,
      fun x hx => hel x (hD hx)⟩
  exact ⟨v,hev,chart_regular hn (sub_pos.mpr ((div_lt_one hq0).mpr hq))
    (sub_lt_self _ (div_pos (zero_lt_one.trans_le hn') hq0)) hc Y hellD
    (fun i j => (ha i j).mono hD) (fun i => (hb i).mono hD)
    (hR.mono hD) hv hpos heq⟩

end IndexGeometry.GEO12.YamabeRegular

namespace IndexGeometry.GEO12.YamabeRegular
open Set Metric Sobolev WeakEmbedding P201Specs P201Specs.Elliptic.LocalW2p
open scoped _root_.Manifold ContDiff
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {d : PositiveDensity M} (ν : DensityMeasure d)

open YamabeChartEquation (laplaceSystem)
open YamabeSmoothSobolev (coord)
open YamabeMetricCalculus (ψ)

theorem chart_smooth (x : M) :
    ContMDiffOn M.model 𝓘(ℝ, Space M.dim) ∞ (coord x) (chart x).source := by
  have h : ContMDiffOn M.model 𝓘(ℝ, X M) ∞ (chart x) (chart x).source :=
    (contMDiffOn_extChartAt (I := M.model) (x := x) (n := ∞)).mono
      (by unfold chart; rw [extChartAt_source])
  exact (EuclideanSpace.equiv (Fin M.dim) ℝ).symm.contDiff.contMDiff.comp_contMDiffOn h

theorem chart_pull_ae (x : M) {D : Domain M.dim} {P : Space M.dim → Prop}
    (hp : ∀ᵐ y ∂domainMeasure D, P y) :
    ∀ᵐ z ∂ν.μ.restrict (chart x).source, coord x z ∈ D → P (coord x z) := by
  have hvol : ∀ᵐ y ∂volume, y ∈ D → P y :=
    (ae_restrict_iff' D.isOpen.measurableSet).mp hp
  have he : ∀ᵐ y : X M ∂volume, WithLp.toLp 2 y ∈ D → P (WithLp.toLp 2 y) :=
    (PiLp.volume_preserving_toLp (Fin M.dim)).quasiMeasurePreserving.ae hvol
  have hc : AEMeasurable (chart x) (ν.μ.restrict (chart x).source) :=
    (continuousOn_extChartAt x).aemeasurable (isOpen_extChartAt_source x).measurableSet
  apply ae_of_ae_map hc (p := fun y => WithLp.toLp 2 y ∈ D → P (WithLp.toLp 2 y))
  rw [ν.formula x]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae he)

private theorem density_chart_map (x : M) :
    let c := chart x
    let μ := (ν.μ.restrict c.source).map c
    AEMeasurable c.symm μ ∧ μ.map c.symm = ν.μ.restrict c.source := by
  intro c μ
  have hc : AEMeasurable c (ν.μ.restrict c.source) :=
    (continuousOn_extChartAt x).aemeasurable (isOpen_extChartAt_source x).measurableSet
  have ht : MeasurableSet c.target := by
    unfold c chart
    rw [extChartAt_target]
    exact ((chartAt _ x).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have hi : AEMeasurable c.symm μ := by
    unfold μ
    rw [ν.formula x]
    exact ((continuousOn_extChartAt_symm x).aemeasurable ht).mono_ac
      (withDensity_absolutelyContinuous _ _)
  refine ⟨hi,?_⟩
  unfold μ
  rw [AEMeasurable.map_map_of_aemeasurable hi hc]
  apply Eq.trans _ (Measure.map_id (μ := ν.μ.restrict c.source))
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (isOpen_extChartAt_source (I := M.model) x).measurableSet]
    with z hz
  exact c.left_inv hz

private theorem density_comparison (x : M) {K : Set (X M)} (hk : IsCompact K)
    (hs : K ⊆ (chart x).target) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ volume.restrict K ≤
      C • (ν.μ.restrict (chart x).source).map (chart x) := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0, by simp⟩
  let c := chart x
  let D := fun y => rho d x (c.symm y)
  have hcont : ContinuousOn D K :=
    ((rho_smooth d x).continuousOn.comp (continuousOn_extChartAt_symm x) c.mapsTo_symm).mono hs
  obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn hne hcont
  have h0 : ENNReal.ofReal (D z) ≠ 0 :=
    (ofReal_pos.mpr (rho_positive d x _ (c.map_target (hs hz)))).ne'
  let r := fun y => ENNReal.ofReal (D y)
  have hl : r z • volume.restrict K ≤ (ν.μ.restrict c.source).map c := by
    rw [ν.formula x, ← withDensity_const]
    refine le_trans ?_ (Measure.restrict_le_self (s := K))
    rw [restrict_withDensity hk.measurableSet, Measure.restrict_restrict_of_subset hs]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
    exact ofReal_le_ofReal (hmin hy)
  refine ⟨(r z)⁻¹, ENNReal.inv_ne_top.mpr h0, ?_⟩
  intro S
  rw [Measure.smul_apply,smul_eq_mul]
  have ht := mul_le_mul_right (hl S) (r z)⁻¹
  rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel h0 ofReal_ne_top,one_mul] at ht
  exact ht

theorem coordinate_memLp (x : M) {Ω : Domain M.dim}
    (hs : ∀ y ∈ Ω, y.ofLp ∈ (chart x).target) {p : ℝ≥0∞} {u : M → ℝ}
    (hu : MemLp u p ν.μ) : LocallyMemLp Ω p (u ∘ ψ x) := by
  intro V hV
  let e := EuclideanSpace.equiv (Fin M.dim) ℝ
  let K := e '' closure (V : Set (Space M.dim))
  have hk : IsCompact K := hV.1.image e.continuous
  have hK : K ⊆ (chart x).target := by
    rintro _ ⟨y,hy,rfl⟩
    exact hs y (hV.2 hy)
  obtain ⟨C,hC,hle⟩ := density_comparison ν x hk hK
  obtain ⟨hi,he⟩ := density_chart_map ν x
  have hm := hu.restrict (chart x).source
  rw [← he] at hm
  have h := MemLp.of_measure_le_smul hC hle (hm.comp_of_map hi)
  have ht := h.comp_measurePreserving
    ((PiLp.volume_preserving_ofLp (Fin M.dim)).restrict_preimage hk.measurableSet)
  exact ht.mono_measure (Measure.restrict_mono
    (fun y hy => show y.ofLp ∈ K from ⟨y,subset_closure hy,rfl⟩) le_rfl)

theorem coordinate_nonneg (x : M) {Ω : Domain M.dim}
    (hs : ∀ y ∈ Ω, y.ofLp ∈ (chart x).target) {u : M → ℝ}
    (hu : ∀ᵐ z ∂ν.μ, 0 ≤ u z) : ∀ᵐ y ∂domainMeasure Ω, 0 ≤ u (ψ x y) := by
  let c := chart x
  obtain ⟨hi,he⟩ := density_chart_map ν x
  have hp : ∀ᵐ z ∂ν.μ.restrict c.source, 0 ≤ u z := ae_restrict_of_ae hu
  rw [← he] at hp
  have hv := ae_of_ae_map hi hp
  rw [ν.formula x] at hv
  have ht : MeasurableSet c.target := by
    unfold c chart
    rw [extChartAt_target]
    exact ((chartAt _ x).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have hd : AEMeasurable (fun y => ENNReal.ofReal (rho d x (c.symm y)))
      (volume.restrict c.target) := (ENNReal.continuous_ofReal.comp_continuousOn
        ((rho_smooth d x).continuousOn.comp (continuousOn_extChartAt_symm x)
          c.mapsTo_symm)).aemeasurable ht
  have hh : ∀ᵐ y ∂volume, y ∈ c.target → 0 ≤ u (c.symm y) := by
    apply (ae_restrict_iff' ht).mp
    filter_upwards [(ae_withDensity_iff' hd).mp hv, ae_restrict_mem ht] with y hy hyt
    exact hy (ofReal_pos.mpr (rho_positive d x _ (c.map_target hyt))).ne'
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
  filter_upwards [(PiLp.volume_preserving_ofLp (Fin M.dim)).quasiMeasurePreserving.ae hh]
    with y hy hΩ
  exact hy (hs y hΩ)

open P201Specs.Elliptic EllipticHolder

/-- Coordinate version of the equation before any regularity upgrade. -/
def DistributionalChart (R : M → ℝ) (Y : ℝ) (u : M → ℝ) (x : M) : Prop :=
  ∃ (Ω : Domain M.dim) (a : Principal M.dim) (b : Space M.dim → Space M.dim)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun y => b y i) Ω),
    coord x x ∈ Ω ∧ (∀ y ∈ Ω, y.ofLp ∈ (chart x).target) ∧
    EllipticCoefficients Ω a b 0 ∧ ContDiffOn ℝ ∞ (R ∘ ψ x) Ω ∧
    (laplaceSystem a b ha hb).derivativePart
      (fun _ => regularDistribution Ω (u ∘ ψ x)) 0 =
        regularDistribution Ω (force Y (R ∘ ψ x) (u ∘ ψ x))

theorem regular_of_distribution (hM : Closed M) [ConnectedSpace M] (hn : 3 ≤ M.dim)
    {Y : ℝ} {R u : M → ℝ} (hp : ∀ᵐ z ∂ν.μ, 0 ≤ u z) (hne : ¬ u =ᵐ[ν.μ] 0)
    {q : ℝ} (hq : (M.dim : ℝ) < q) (hu : MemLp u (ENNReal.ofReal q) ν.μ)
    (hf : MemLp (fun z => (Y * u z ^ exponent M.dim - R z * u z) / coefficient M.dim)
      (ENNReal.ofReal q) ν.μ)
    (hw : ∀ x, DistributionalChart R Y u x) :
    ∃ v : M → ℝ, u =ᵐ[ν.μ] v ∧ ScalarOn M univ v ∧ ∀ x, 0 < v x := by
  apply glue_regular ν hM hne
  intro x
  obtain ⟨Ω,a,b,ha,hb,hx,ht,hell,hR,he⟩ := hw x
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  let D : Domain M.dim := ⟨ball (coord x x) r, isOpen_ball⟩
  have hd : RelativelyCompactIn D Ω :=
    ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans hs⟩
  obtain ⟨v,hv,hsm,hp'⟩ := distribution_regular hn Y a b ha hb hR hell hq
    (coordinate_memLp ν x ht hu) (coordinate_memLp ν x ht hf) he
    (coordinate_nonneg ν x ht hp) hd (convex_ball _ _).isPreconnected
  let U := (chart x).source ∩ coord x ⁻¹' (D : Set (Space M.dim))
  have ho : IsOpen U := (chart_smooth x).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_source x) D.isOpen
  refine ⟨U,ho,⟨mem_extChartAt_source x,mem_ball_self hr⟩, v ∘ coord x,?_,
    hsm.contMDiffOn.comp ((chart_smooth x).mono inter_subset_left) (fun _ hy => hy.2),
    hp'.imp (fun h y hy => h _ hy.2) (fun h y hy => h _ hy.2)⟩
  have h := chart_pull_ae ν x (D := D) (P := fun y => u (ψ x y) = v y) hv
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (show U ⊆ (chart x).source from
    inter_subset_left) h, ae_restrict_mem ho.measurableSet] with z hz hzu
  have hleft : ψ x (coord x z) = z := (chart x).left_inv hzu.1
  exact (congrArg u hleft).symm.trans (hz hzu.2)

theorem scalar_of_distribution {Y : ℝ} {R u : M → ℝ}
    (hw : ∀ x, DistributionalChart R Y u x) : ScalarOn M univ R := by
  intro x _
  obtain ⟨Ω,_,_,_,_,hx,_,_,hR,_⟩ := hw x
  have hs : (chart x).source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  have hc := (chart_smooth x).contMDiffAt hs
  have h := (hR.contMDiffOn.contMDiffAt (Ω.isOpen.mem_nhds hx)).comp x hc
  apply ContMDiffAt.contMDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [hs] with z hz
  exact congrArg R ((chart x).left_inv hz).symm

/-- With all finite powers available, a single exponent above the dimension
suffices to start the local regularity argument. -/
theorem regular_of_estimates (hM : Closed M) [ConnectedSpace M] (hn : 3 ≤ M.dim)
    {Y : ℝ} {R u : M → ℝ}
    (hp : ∀ᵐ z ∂ν.μ, 0 ≤ u z) (hne : ¬ u =ᵐ[ν.μ] 0)
    (h : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp u p ν.μ)
    (hw : ∀ x, DistributionalChart R Y u x) :
    ∃ v : M → ℝ, u =ᵐ[ν.μ] v ∧ ScalarOn M univ v ∧ ∀ x, 0 < v x := by
  have : CompactSpace M := hM.1
  have hcont := (scalar_of_distribution hw).continuousOn
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont
  have hR : MemLp R ⊤ ν.μ :=
    memLp_top_of_bound (continuousOn_univ.mp hcont).aestronglyMeasurable C
      (.of_forall fun x => hC x trivial)
  have hq : (M.dim : ℝ) < M.dim + 1 := by linarith
  exact regular_of_distribution ν hM hn hp hne hq (h _ ofReal_ne_top)
    (rhs_memLp hn Y hR h hp _ ofReal_ne_top) hw

end IndexGeometry.GEO12.YamabeRegular

namespace IndexGeometry.GEO12.YamabeRegular
open Real
open scoped ContDiff
namespace Truncation

/-- Transition to the constant branch strictly below the truncation level.
This selects the upper derivative even at an atom of the value distribution. -/
def switch (L ε t : ℝ) := (t ^ 2 - L ^ 2) / ε + 2

def base (L ε t : ℝ) :=
  ε + t ^ 2 + (L ^ 2 - t ^ 2) * smoothTransition (switch L ε t)

def approx (L ε s t : ℝ) := t * base L ε t ^ s

variable {L ε s t : ℝ}

theorem base_bounds (hε : 0 < ε) (t L : ℝ) :
    ε + min (t ^ 2) (L ^ 2) ≤ base L ε t ∧ base L ε t ≤ ε + L ^ 2 := by
  unfold base
  by_cases h : t ^ 2 ≤ L ^ 2
  · rw [min_eq_left h]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (smoothTransition.nonneg _))
    · linarith [mul_le_of_le_one_right (sub_nonneg.mpr h)
        (smoothTransition.le_one (switch L ε t))]
  · have hs : 1 ≤ switch L ε t := by
      unfold switch
      linarith [div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hε.le]
    rw [smoothTransition.one_of_one_le hs,min_eq_right (le_of_not_ge h)]
    constructor <;> linarith

theorem base_pos (hε : 0 < ε) (t L : ℝ) : 0 < base L ε t :=
  lt_of_lt_of_le (by positivity) (base_bounds hε t L).1

theorem base_smooth (L ε : ℝ) : ContDiff ℝ ∞ (base L ε) := by
  unfold base switch
  exact (contDiff_const.add (contDiff_id.pow 2)).add
    ((contDiff_const.sub (contDiff_id.pow 2)).mul
      (smoothTransition.contDiff.comp (by fun_prop)))

theorem smooth (hε : 0 < ε) (L s : ℝ) : ContDiff ℝ ∞ (approx L ε s) :=
  contDiff_id.mul ((base_smooth L ε).rpow_const_of_ne fun x => (base_pos hε x L).ne')

def factor (a : ℝ) :=
  1 - smoothTransition a + (2 - a) * deriv smoothTransition a

theorem factor_low {a : ℝ} (ha : a < 0) : factor a = 1 := by
  have h : smoothTransition =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds ha] with x hx using smoothTransition.zero_of_nonpos hx.le
  simp [factor, h.deriv_eq, smoothTransition.zero_of_nonpos ha.le]

theorem factor_high {a : ℝ} (ha : 1 < a) : factor a = 0 := by
  have h : smoothTransition =ᶠ[𝓝 a] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ha] with x hx using smoothTransition.one_of_one_le hx.le
  simp [factor, h.deriv_eq, smoothTransition.one_of_one_le ha.le]

theorem factor_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ a, |factor a| ≤ C := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hf : Continuous factor :=
    (continuous_const.sub smoothTransition.continuous).add
      ((continuous_const.sub continuous_id).mul hc)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  refine ⟨max 1 C, le_max_left _ _, fun a => ?_⟩
  by_cases h : a < 0
  · simp [factor_low h]
  by_cases h' : 1 < a
  · rw [factor_high h', abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  exact (hC a ⟨le_of_not_gt h, le_of_not_gt h'⟩).trans (le_max_right _ _)

theorem base_deriv (hε : 0 < ε) (L t : ℝ) :
    HasDerivAt (base L ε) (2 * t * factor (switch L ε t)) t := by
  have ht : HasDerivAt (fun z : ℝ => z ^ 2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  have hs : HasDerivAt (switch L ε) (2*t/ε) t :=
    ((ht.sub_const _).div_const _).add_const _
  have ha := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (switch L ε t)).hasDerivAt
  have h := (ht.const_add ε).add ((ht.const_sub (L^2)).mul (ha.comp t hs))
  convert h using 1
  · rfl
  unfold factor
  simp only [Function.comp_apply, switch]
  field_simp
  ring

theorem approx_deriv (hε : 0 < ε) (L s t : ℝ) :
    deriv (approx L ε s) t =
      base L ε t ^ s * (1 + 2*s * (t^2 / base L ε t) * factor (switch L ε t)) := by
  have hb := (base_pos hε t L).ne'
  have h := (hasDerivAt_id' t).mul ((base_deriv hε L t).rpow_const (p := s) (.inl hb))
  unfold approx
  refine h.deriv.trans ?_
  rw [Real.rpow_sub_one hb]
  field_simp

theorem approx_bounds (L : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ t : ℝ,
      |approx L ε s t| ≤ C * |t| ∧ |deriv (approx L ε s) t| ≤ C := by
  obtain ⟨K,hK,hk⟩ := factor_bound
  let A := (1 + L^2)^s
  have ha : 0 ≤ A := by unfold A; positivity
  have hk0 : 0 ≤ K := zero_le_one.trans hK
  have hc : A ≤ A * (1 + 2*s*K) := le_mul_of_one_le_right ha (by
    exact le_add_of_nonneg_right (by positivity))
  refine ⟨_,ha.trans hc,fun ε hε he t => ?_⟩
  have hb := base_pos hε t L
  have hle : base L ε t ^ s ≤ A :=
    rpow_le_rpow hb.le ((base_bounds hε t L).2.trans (by linarith)) hs
  constructor
  · rw [approx,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hb s),mul_comm]
    exact mul_le_mul_of_nonneg_right (hle.trans hc) (abs_nonneg _)
  rw [approx_deriv hε,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hb s)]
  refine mul_le_mul hle ?_ (abs_nonneg _) ha
  apply (abs_add_le _ _).trans
  rw [abs_one]
  refine add_le_add le_rfl ?_
  by_cases h : t^2 ≤ L^2
  · have hratio : t^2 / base L ε t ≤ 1 := by
      have hl := (base_bounds hε t L).1
      rw [min_eq_left h] at hl
      exact (div_le_one hb).mpr (by linarith)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*s*(t^2/base L ε t))]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) hratio) (hk _)
      (abs_nonneg _) (by positivity)
  · have hh : 1 < switch L ε t := by
      unfold switch
      linarith [div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hε.le]
    rw [factor_high hh,mul_zero,abs_zero]
    positivity

/-- Values and derivatives on the nonnegative half line. -/
def value (L s t : ℝ) := t * min t L ^ (2*s)
def slope (L s t : ℝ) := (if t < L then 1+2*s else 1) * min t L ^ (2*s)

theorem approx_limit (hL : 0 < L) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {v e : ℕ → ℝ} (he : ∀ j, 0 < e j) (he0 : Tendsto e atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 t))
    (hr : Tendsto (fun j => (v j - t) / e j) atTop (𝓝 0)) :
    Tendsto (fun j => approx L (e j) s (v j)) atTop (𝓝 (value L s t)) ∧
    Tendsto (fun j => deriv (approx L (e j) s) (v j)) atTop (𝓝 (slope L s t)) := by
  have hbranch : ∀ᶠ j in atTop,
      (if t < L then switch L (e j) (v j) < 0 else 1 < switch L (e j) (v j)) := by
    split
    next h =>
      have ha := ((hv.pow 2).add (he0.const_mul 2)).eventually
        (gt_mem_nhds (show t^2 + 2*0 < L^2 by nlinarith))
      filter_upwards [ha] with j hj
      simp only [switch]
      have hh : (v j ^ 2 - L ^ 2) / e j < -2 :=
        (div_lt_iff₀ (he j)).mpr (by linarith)
      linarith
    next h =>
      have ha := (hr.mul (hv.add_const t)).eventually
        (lt_mem_nhds (show -1 < 0 * (t+t) by linarith))
      filter_upwards [ha] with j hj
      have hh : -1 < (v j ^ 2 - t ^ 2) / e j := by
        rw [sq_sub_sq, mul_comm (v j + t), mul_div_right_comm]
        exact hj
      have hh' : (v j ^ 2 - t ^ 2) / e j ≤ (v j ^ 2 - L ^ 2) / e j :=
        div_le_div_of_nonneg_right (by nlinarith [le_of_not_gt h]) (he j).le
      unfold switch
      linarith
  have hb : Tendsto (fun j => base L (e j) (v j)) atTop (𝓝 ((min t L)^2)) := by
    by_cases h : t < L
    · rw [min_eq_left h.le]
      have h' : Tendsto (fun j => e j + v j ^ 2) atTop (𝓝 (t^2)) := by
        simpa using he0.add (hv.pow 2)
      apply h'.congr'
      filter_upwards [hbranch] with j hj
      rw [ite_eq_left h] at hj
      simp [base,smoothTransition.zero_of_nonpos hj.le]
    · rw [min_eq_right (le_of_not_gt h)]
      have h' : Tendsto (fun j => e j + L ^ 2) atTop (𝓝 (L^2)) := by
        simpa using he0.add_const (L^2)
      apply h'.congr'
      filter_upwards [hbranch] with j hj
      rw [ite_eq_right h] at hj
      rw [base,smoothTransition.one_of_one_le hj.le]
      ring
  have hpow : Tendsto (fun j => base L (e j) (v j) ^ s) atTop (𝓝 (min t L ^ (2*s))) := by
    rw [Real.rpow_mul (le_min ht hL.le), Real.rpow_two]
    exact hb.rpow_const (.inr hs)
  refine ⟨hv.mul hpow, ?_⟩
  simp_rw [approx_deriv (he _)]
  by_cases h : t < L
  · have ha : Tendsto (fun j => factor (switch L (e j) (v j))) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hbranch] with j hj
      rw [ite_eq_left h] at hj
      exact (factor_low hj).symm
    rcases ht.eq_or_lt with ht|ht
    · subst t
      rcases hs.eq_or_lt with hs|hs
      · subst s
        simp [slope]
      · have hz : Tendsto (fun j => v j ^ 2 / base L (e j) (v j)) atTop (𝓝 0) := by
          apply squeeze_zero' (.of_forall fun j => div_nonneg (sq_nonneg _) (base_pos (he j) _ _).le)
            _ (show Tendsto (fun j => (v j - 0) / e j * v j) atTop (𝓝 0) by simpa using hr.mul hv)
          filter_upwards with j
          rw [sub_zero,div_mul_eq_mul_div,← sq]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (he j)
          exact (le_add_of_nonneg_right (by positivity)).trans (base_bounds (he j) _ _).1
        simpa [slope,min_eq_left h.le,Real.zero_rpow (show 2*s ≠ 0 by positivity)] using
          hpow.mul (((hz.const_mul (2*s)).mul ha).const_add 1)
    · rw [min_eq_left h.le] at hb
      have hz := (hv.pow 2).div hb (by positivity)
      simpa [slope,h,div_self (show t ^ 2 ≠ 0 by positivity),mul_comm] using
        hpow.mul (((hz.const_mul (2*s)).mul ha).const_add 1)
  · apply (show Tendsto _ _ (𝓝 (slope L s t)) by simpa [slope,h] using hpow).congr'
    filter_upwards [hbranch] with j hj
    rw [ite_eq_right h] at hj
    simp [factor_high hj]
/-- The profile family supplies both the Sobolev powers and the smooth weak tests. -/
theorem profiles : YamabeTruncatedTesting.Profiles approx :=
  ⟨fun _ hε => smooth hε, fun L _ hs => approx_bounds L hs,
    fun _ _ _ hL hs ht _ _ he he0 hv hr => approx_limit hL hs ht he he0 hv hr⟩

end Truncation
end IndexGeometry.GEO12.YamabeRegular

namespace IndexGeometry.GEO12.YamabeRegular
open Sobolev YamabeSmoothSobolev YamabeTruncatedTesting
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {d : PositiveDensity M}

/-- Combine the tested powers with tail absorption. The signed potential is
in L^(n/2), dual to the exponent of the squared truncated powers. -/
theorem criticalIteration (hM : Closed M) [hc : ConnectedSpace M] (hn : 3 ≤ M.dim)
    (g : RiemannianMetric M) (hd : d.value = Geometry.volumeDensity g)
    (ν : DensityMeasure d) [hf : IsFiniteMeasure ν.μ] {Y : ℝ} {u : M → ℝ}
    (hp : ∀ᵐ z ∂ν.μ, 0 ≤ u z) (hne : ¬ u =ᵐ[ν.μ] 0) (hu : WeakSolution g ν Y u) :
    ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp u p ν.μ := by
  have maj : Majorants (M := M) ν.μ :=
    fun _ _ hz hs => YamabeChartEquation.summable_majorant hz hs
  obtain ⟨hV,tests⟩ := testedPowers M hM hc hn g d hd ν hf Truncation.approx
    Truncation.profiles maj Y u hp hne hu
  have hn' : (3 : ℝ) ≤ M.dim := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < M.dim := by linarith
  have hd' : 0 < (M.dim : ℝ) - 2 := by linarith
  have conj : Real.HolderConjugate ((M.dim : ℝ) / 2) (critical M.dim / 2) := by
    unfold critical
    refine ⟨?_, by positivity, by positivity⟩
    field_simp
    ring
  have := conj.ennrealOfReal
  have hr : 1 < (ENNReal.ofReal (critical M.dim / 2)).toReal := by
    rw [toReal_ofReal conj.right_pos.le]
    exact conj.symm.lt
  obtain ⟨G,hG,_⟩ := hu
  refine allFinitePowers ((memLp_const (1 : ℝ)).add hV.norm) hr hG.1 ?_
  intro q hq
  obtain ⟨A,hA,ht⟩ := tests q hq
  exact truncEstimate_of_test hV (ENNReal.one_le_ofReal.mpr conj.symm.lt.le) hq hA ht

end IndexGeometry.GEO12.YamabeRegular

namespace IndexGeometry.GEO12.Support
open YamabeRegular

/-- A nonzero nonnegative weak Yamabe solution has a smooth, strictly positive
representative on a connected closed manifold of dimension at least three. -/
theorem yamabeRegular : regularityType := by
  intro M hM hc hn g d hd ν Y u hp hne hu
  have hf := density_finite ν hM
  have h := criticalIteration hM hn g hd ν hp hne hu
  have hw : ∀ x, DistributionalChart (Geometry.scalar g) Y u x :=
    YamabeChartEquation.chartEquation M hM hc hn g d hd ν hf Y u hp hne hu
  exact regular_of_estimates ν hM hn hp hne h hw

end IndexGeometry.GEO12.Support
