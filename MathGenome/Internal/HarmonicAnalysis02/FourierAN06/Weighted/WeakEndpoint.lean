import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.WeakEndpoint
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.WeakEndpointExtension
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.PrincipalValueEndpoint
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.HomogeneousPrincipalValues
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace FourierAN06.Weighted

open AN06.Weighted (IsAp)
open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals
open Specs.AN06.Weighted (weightMeasureValue)
open Specs.FourierAN06.Weighted (WeakEndpointOperator WeakEndpointAction WeakEndpointPrincipalValues)

open private convergence_of_approximation
  from MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.PrincipalValueEndpoint
open private weightMeasure_finiteOnCompacts radialTruncation_sub
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularMaximalTruncation
open private smoothTests testToLp testMemLp denseRange_testToLp
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularOperator

noncomputable section

/-- The joint weak bound controls the sum of the two approximation errors
in measure, by applying it at one third of the test threshold. -/
private theorem sum_errors_tendstoInMeasure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : ℕ → X → ℝ≥0∞} {s : ℕ → X → ℂ} {L : ℕ → ℝ≥0∞} {C : ℝ≥0}
    (hL : Tendsto L atTop (𝓝 0))
    (hweak : ∀ n (t : ℝ), 0 < t →
      μ {x | t < ‖s n x‖} + μ {x | ENNReal.ofReal t < m n x} ≤
        (C : ℝ≥0∞) / ENNReal.ofReal t * L n) :
    TendstoInMeasure μ (fun n x => (m n x).toReal + ‖s n x‖) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro t ht
  have hthird : 0 < t / 3 := by positivity
  have hC : (C : ℝ≥0∞) / ENNReal.ofReal (t / 3) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.coe_ne_top (ENNReal.ofReal_pos.mpr hthird).ne'
  have hlim : Tendsto (fun n => (C : ℝ≥0∞) / ENNReal.ofReal (t / 3) * L n)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hL (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => ?_
  calc
    μ {x | t ≤ ‖(m n x).toReal + ‖s n x‖ - (0 : X → ℝ) x‖} ≤
        μ ({x | t / 3 < ‖s n x‖} ∪ {x | ENNReal.ofReal (t / 3) < m n x}) := by
      apply measure_mono
      intro x hx
      simp only [mem_union, mem_ofPred_eq, Pi.zero_apply, sub_zero,
        Real.norm_of_nonneg (add_nonneg ENNReal.toReal_nonneg (norm_nonneg _))] at hx ⊢
      by_cases hs : t / 3 < ‖s n x‖
      · exact Or.inl hs
      · have hm : t / 3 < (m n x).toReal := by linarith
        exact Or.inr ((ENNReal.ofReal_lt_ofReal_iff (hthird.trans hm)).mpr hm |>.trans_le
          ENNReal.ofReal_toReal_le)
    _ ≤ μ {x | t / 3 < ‖s n x‖} + μ {x | ENNReal.ofReal (t / 3) < m n x} :=
      measure_union_le _ _
    _ ≤ _ := hweak n _ hthird

private theorem ae_finite_of_weak_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → ℝ≥0∞} {C : ℝ≥0} {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hweak : ∀ (t : ℝ), 0 < t → μ {x | ENNReal.ofReal t < m x} ≤
      (C : ℝ≥0∞) / ENNReal.ofReal t * L) :
    ∀ᵐ x ∂μ, m x < ⊤ := by
  rw [ae_iff]
  have hdiv : Tendsto (fun t : ℝ => (C : ℝ≥0∞) / ENNReal.ofReal t) atTop (𝓝 0) := by
    simpa only [ENNReal.div_top] using
      ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop (Or.inr ENNReal.coe_ne_top)
  have hlim : Tendsto (fun t : ℝ => (C : ℝ≥0∞) / ENNReal.ofReal t * L) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hdiv (Or.inr hL)
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine (measure_mono ?_).trans (hweak t ht)
  intro x hx
  exact ENNReal.ofReal_lt_top.trans_le (not_lt.mp hx)

private theorem weakEndpoint_principalValues {d : ℕ} (hd : 0 < d)
    {T : Operator d} {K : Kernel d} {w : Point d → ℝ} (hw : IsAp 1 w)
    {S : WeakEndpointOperator w} {C : ℝ≥0} (hS : WeakEndpointAction T K w S C)
    (k : Point d → ℂ) (hk : HomogeneousKernel k) (hT : SmoothL2Action T k)
    (hKk : ∀ x y, x ≠ y → K x y = convolutionKernel k x y) :
    WeakEndpointPrincipalValues K w S := by
  let μ := weightMeasureValue w
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw.2.1
  have hae : ae μ = ae (volume : Measure (Point d)) := hw.2.1.ae_weightMeasure_eq
  have hp : (1 : ℝ) < 2 := by norm_num
  let : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨R, hR, hRlim⟩ := AN06.Weighted.homogeneousWeightedPrincipalValues
    hd k T hk hT 2 w hp (hw.mono hp.le)
  intro f hf
  obtain ⟨u, hu, huLim⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_testToLp ENNReal.one_ne_top μ (hf.toLp f))
  choose φ hφ using hu
  let g : ℕ → Point d → ℂ := fun n => (φ n : smoothTests d).1
  have hg (n : ℕ) : MemLp (g n) 1 μ := testMemLp 1 μ (φ n)
  have hg₂ (n : ℕ) : MemLp (g n) (ENNReal.ofReal 2) μ := testMemLp _ μ (φ n)
  have hgLim : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hf.toLp f)) :=
    huLim.congr (fun n => (hφ n).symm)
  let v : Point d → ℂ := S (hf.toLp f)
  let a : ℕ → Point d → ℂ := fun n => S ((hg n).toLp (g n))
  have hAgree (n : ℕ) : a n =ᵐ[μ] (R ((hg₂ n).toLp (g n)) : Point d → ℂ) :=
    hS.2.1 2 hp R hR (g n) (hg n) (hg₂ n)
  have hcutoff (n : ℕ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      radialTruncation (convolutionKernel k) (g n) ε = radialTruncation K (g n) ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact funext (fun x => (AN06.SingularIntegrals.radialTruncation_congr hKk (g n) ε hε x).symm)
  have hpointwise (n : ℕ) : ∀ᵐ x ∂μ,
      Tendsto (fun ε => radialTruncation K (g n) ε x) (𝓝[>] 0) (𝓝 (a n x)) := by
    have hpoint := (hRlim (g n) (hg₂ n)).2.2
    rw [← hae] at hpoint
    filter_upwards [hpoint, hAgree n] with x hx hxAgree
    rw [hxAgree]
    exact hx.congr' ((hcutoff n).mono fun _ h => congrFun h x)
  have hmeasure (n : ℕ) :
      TendstoInMeasure μ (radialTruncation K (g n)) (𝓝[>] 0) (a n) := by
    have hnorm := (hRlim (g n) (hg₂ n)).2.1
    exact (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : ENNReal.ofReal 2 ≠ 0)
      hnorm).congr' ((hcutoff n).mono fun _ h => EventuallyEq.of_eq h) (hAgree n).symm

  let uerr (n : ℕ) : Point d → ℂ := f - g n
  have huerr (n : ℕ) : MemLp (uerr n) 1 μ := hf.sub (hg n)
  have hnormLim : Tendsto (fun n => eLpNorm (uerr n) 1 μ) atTop (𝓝 0) := by
    simpa only [uerr, eLpNorm_sub_comm f] using
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg f hf).mp hgLim
  let m (n : ℕ) := maximalTruncation K (uerr n)
  let s (n : ℕ) : Point d → ℂ := S ((huerr n).toLp (uerr n))
  have hweak (n : ℕ) (t : ℝ) (ht : 0 < t) :
      μ {x | t < ‖s n x‖} + μ {x | ENNReal.ofReal t < m n x} ≤
        (C : ℝ≥0∞) / ENNReal.ofReal t * eLpNorm (uerr n) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm (huerr n).aestronglyMeasurable]
    exact (hS.2.2 (uerr n) (huerr n)).2.2.2.2 t ht
  have hb := sum_errors_tendstoInMeasure hnormLim hweak
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ∀ ε > 0,
      dist (radialTruncation K f ε x) (v x) ≤
        (m n x).toReal + ‖s n x‖ + dist (radialTruncation K (g n) ε x) (a n x) := by
    have hmfin : ∀ᵐ x ∂μ, m n x < ⊤ :=
      ae_finite_of_weak_bound (huerr n).eLpNorm_ne_top fun t ht =>
        (le_add_self (a := μ {x | ENNReal.ofReal t < m n x})).trans (hweak n t ht)
    have hs : s n =ᵐ[μ] v - a n := by
      change ⇑(S ((hf.sub (hg n)).toLp (f - g n))) =ᵐ[μ] _
      rw [MemLp.toLp_sub, map_sub]
      exact AEEqFun.coeFn_sub _ _
    filter_upwards [hmfin, hs] with x hx hxS ε hε
    have htr : dist (radialTruncation K f ε x) (radialTruncation K (g n) ε x) ≤
        (m n x).toReal := by
      rw [dist_eq_norm,
        ← radialTruncation_sub ((hS.2.2 f hf).1 x ε hε) ((hS.2.2 (g n) (hg n)).1 x ε hε)]
      have hmax : ‖radialTruncation K (uerr n) ε x‖ₑ ≤ m n x :=
        le_iSup₂_of_le ε hε le_rfl
      simpa only [toReal_enorm] using ENNReal.toReal_mono hx.ne hmax
    have hdist : dist (a n x) (v x) = ‖s n x‖ := by
      rw [hxS, Pi.sub_apply, dist_comm, dist_eq_norm]
    calc
      dist (radialTruncation K f ε x) (v x) ≤
          dist (radialTruncation K f ε x) (radialTruncation K (g n) ε x) +
            dist (radialTruncation K (g n) ε x) (v x) := dist_triangle _ _ _
      _ ≤ (m n x).toReal + (dist (radialTruncation K (g n) ε x) (a n x) + ‖s n x‖) :=
        add_le_add htr ((dist_triangle _ _ _).trans_eq (by rw [hdist]))
      _ = _ := by ac_rfl
  obtain ⟨hAE, hμ⟩ := convergence_of_approximation μ (radialTruncation K f) v
    (fun n => radialTruncation K (g n)) a _ hb hpointwise hmeasure hbound
  exact ⟨by rwa [← hae], hμ⟩

/-- The full weighted weak endpoint, with convergence to the same weak
action when the kernel represents a smooth homogeneous convolution. -/
theorem weakEndpoint : Specs.FourierAN06.Weighted.WeakEndpoint := by
  intro d hd T K α A hK w hw
  obtain ⟨S, C, hS⟩ := weakEndpointExtension hd T K α A hK w hw
  have hAction : WeakEndpointAction T K w S C := hS
  exact ⟨S, C, hAction, fun k hk hT hKk =>
    weakEndpoint_principalValues hd hw hAction k hk hT hKk⟩

/-- The weighted principal-value endpoint under the companion convolution
hypotheses, which supply the standard two-variable representation. -/
theorem homogeneousWeakEndpoint : Specs.FourierAN06.Weighted.HomogeneousWeakEndpoint := by
  intro d hd k T hk hT w hw
  obtain ⟨A, hK⟩ := (AN06.SingularIntegrals.homogeneous_kernel_representation hd k T hk hT).2.1
  obtain ⟨S, C, hS, hlim⟩ := weakEndpoint hd T (convolutionKernel k) 1 A hK w hw
  exact ⟨S, C, hS, hlim k hk hT (fun _ _ _ => rfl)⟩

end

end FourierAN06.Weighted
