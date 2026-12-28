import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HardyPower
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyRadial
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN04.HardyRadial
open HardySpec
open private ray from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HardyPower
open private normIntegral mpSq from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.RadialParseval
open private inside mpBound integrable from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BlaschkeDivision
open ExpandedFA.PartIV.HardyDisk (boundary boundary_norm)

local notation "T" => HardySpec.Circle
local notation "R" => 𝓝[<] (1 : ℝ)

-- Truncation at the limiting density gives the missing lower bound on the integrals.
private lemma squeezeIntegral {u : ℝ → T → ℝ} {v : T → ℝ}
    (hv : Integrable v dm) (hn : ∀ t, 0 ≤ v t)
    (ht : ∀ᵐ t ∂dm, Tendsto (fun r => u r t) R (𝓝 (v t)))
    (hu : ∀ᶠ r in R, Integrable (u r) dm ∧ (∀ t, 0 ≤ u r t) ∧
      (∫ t, u r t ∂dm) ≤ ∫ t, v t ∂dm) :
    Tendsto (fun r => ∫ t, u r t ∂dm) R (𝓝 (∫ t, v t ∂dm)) := by
  have h : Tendsto (fun r => ∫ t, min (u r t) (v t) ∂dm) R (𝓝 (∫ t, v t ∂dm)) := by
    apply tendsto_integral_filter_of_dominated_convergence v _ _ hv
    · filter_upwards [ht] with t h
      simpa using h.min (tendsto_const_nhds (x := v t))
    · filter_upwards [hu] with r h
      exact (h.1.inf hv).aestronglyMeasurable
    · filter_upwards [hu] with r h
      filter_upwards with t
      rw [Real.norm_of_nonneg (le_min (h.2.1 t) (hn t))]
      exact min_le_right _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hu] with r hr
    exact integral_mono (hr.1.inf hv) hr.1 inf_le_left
  · exact hu.mono fun _ h => h.2.2

private lemma diffBound (x y : ℂ) {p : ℝ} (hp : 0 < p) :
    ‖x - y‖ ^ p ≤ (2 : ℝ) ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by
  have h : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (le_max_left ..) (le_max_right ..))
  refine (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖x‖ ‖y‖ with e | e
  · rw [max_eq_right e]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left e]; exact le_add_of_nonneg_right (by positivity)

private lemma squareBound {H : Disk → ℂ} (hh : H ∈ Hp 2) :
    Integrable (fun t => ‖HardySpec.star H t‖ ^ 2) dm ∧
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, powerMean 2 H r ≤ ∫ t, ‖HardySpec.star H t‖ ^ 2 ∂dm := by
  obtain ⟨E, he, _, hrange, hm, _⟩ := RadialParseval.model
  obtain ⟨b,rfl⟩ := (show H ∈ Set.range E by rwa [hrange])
  have ha := H2Limits.boundary_limits (E b) b (he b)
  have eq : (fun t => ‖HardySpec.star (E b) t‖ ^ 2) =ᵐ[dm] fun t => ‖boundary b t‖ ^ 2 := by
    filter_upwards [ha] with t h
    rw [h.1]
  constructor
  · exact ((Lp.memLp (boundary b)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).congr eq.symm
  intro r hr
  rw [integral_congr_ae eq, normIntegral, boundary_norm, ← hm, ← (mpSq _ _).2]
  exact pow_le_pow_left₀ (mpSq _ _).1 (mpBound hh hr) 2

private lemma differenceLimit {p : ℝ} (hp : 0 < p) {f : Disk → ℂ} (hf : holomorphic f)
    {g : T → ℂ} (hg : MemLp g (ENNReal.ofReal p) dm)
    (hi : Integrable (fun t => ‖g t‖ ^ p) dm)
    (ht : ∀ᵐ t ∂dm, Tendsto (fun r => radial f r t) R (𝓝 (g t)))
    (hb : ∀ r ∈ Set.Ioo (0 : ℝ) 1, powerMean p f r ≤ ∫ t, ‖g t‖ ^ p ∂dm)
    (hm : Tendsto (powerMean p f) R (𝓝 (∫ t, ‖g t‖ ^ p ∂dm))) :
    radialLpConvergence p f g := by
  let C := (2 : ℝ) ^ p
  let u := fun r t => ‖radial f r t‖ ^ p
  let v := fun t => ‖g t‖ ^ p
  let d := fun r t => ‖radial f r t - g t‖ ^ p
  -- Subtract the error from its majorant. The remainder is nonnegative and
  -- has the same pointwise limit as the majorant, so their integrals converge together.
  let w := fun r t => C * (u r t + v t) - d r t
  let V := fun t => C * (v t + v t)
  have ev : ∀ᶠ r in R, r ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have idiff (r) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : Integrable (d r) dm := by
    have hc : Continuous (radial f r) :=
      (DifferentiableOn.continuousOn hf).comp_continuous
        (continuous_const.mul (show Continuous η from (fourier 1).continuous)) (inside hr)
    have hmeas := hc.aestronglyMeasurable (μ := dm) |>.sub hg.aestronglyMeasurable
    refine ((integrable hf hp hr |>.add hi).const_mul C).mono' ?_ ?_
    · exact (hmeas.norm.aemeasurable.pow_const p).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_of_nonneg (show 0 ≤ d r t by unfold d; positivity)]
      exact diffBound _ _ hp
  have iv : Integrable V dm := (hi.add hi).const_mul C
  have eqV : (∫ t, V t ∂dm) = C * ((∫ t, v t ∂dm) + ∫ t, v t ∂dm) := by
    unfold V
    rw [integral_const_mul, integral_add hi hi]
  have eqW (r) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      (∫ t, w r t ∂dm) = C * (powerMean p f r + ∫ t, v t ∂dm) - ∫ t, d r t ∂dm := by
    have iu : Integrable (u r) dm := integrable hf hp hr
    unfold w
    have isum : Integrable (fun t => C * (u r t + v t)) dm := (iu.add hi).const_mul C
    rw [integral_sub isum (idiff r hr), integral_const_mul,
      integral_add iu hi]
    rfl
  have hw : Tendsto (fun r => ∫ t, w r t ∂dm) R (𝓝 (∫ t, V t ∂dm)) := by
    apply squeezeIntegral iv
    · intro t
      unfold V C v
      positivity
    · filter_upwards [ht] with t h
      have hu := h.norm.rpow_const (Or.inr hp.le)
      have hd := (h.sub_const (g t)).norm.rpow_const (Or.inr hp.le)
      simpa only [sub_self, norm_zero, Real.zero_rpow hp.ne', sub_zero, v, V, w, u, d]
        using ((hu.add_const (v t)).const_mul C).sub hd
    · filter_upwards [ev] with r hr
      refine ⟨(((integrable hf hp hr).add hi).const_mul C).sub (idiff r hr),
        fun t => sub_nonneg.mpr (diffBound _ _ hp), ?_⟩
      rw [eqW r hr, eqV]
      exact (sub_le_self _ (integral_nonneg fun t => by unfold d; positivity)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (hb r hr) _) (by unfold C; positivity))
  rw [eqV] at hw
  refine ⟨hp,hg,ev.mono idiff,?_⟩
  have h := ((hm.add_const (∫ t, v t ∂dm)).const_mul C).sub hw
  change Tendsto _ R (𝓝 (C * ((∫ t, v t ∂dm) + ∫ t, v t ∂dm) -
    C * ((∫ t, v t ∂dm) + ∫ t, v t ∂dm))) at h
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [ev] with r hr
  rw [eqW r hr, sub_sub_cancel]

theorem radialLimits : HardyRadialSpec.radialLimits := by
  intro p f hf hn
  have hp : 0 < p := hf.1
  obtain ⟨_,H,_,_,_,hh,_,he,hmeas,ha,_⟩ := HardyPower.powerLimits hf hn
  obtain ⟨_,_,_,_,_,hb,_⟩ := D01_05.blaschkeDivision hf hn
  obtain ⟨hs,hbnd⟩ := squareBound hh
  let g := HardySpec.star f
  let v := fun t => ‖g t‖ ^ p
  have eq : v =ᵐ[dm] fun t => ‖HardySpec.star H t‖ ^ 2 :=
    ha.mono fun _ h => h.2.2.1
  have hi : Integrable v dm := hs.congr eq.symm
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hg : MemLp g (ENNReal.ofReal p) dm := by
    apply (integrable_norm_rpow_iff hmeas.aestronglyMeasurable h0 ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hp.le]
    exact hi
  have ht : ∀ᵐ t ∂dm, Tendsto (fun r => radial f r t) R (𝓝 (g t)) := by
    filter_upwards [ha] with t h
    exact (h.1 2 (by norm_num)).comp (ray (by norm_num : (1 : ℝ) < 2) t)
  have hu (r) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : powerMean p f r ≤ ∫ t, v t ∂dm := by
    rw [integral_congr_ae eq]
    refine le_trans ?_ (hbnd r hr)
    apply integral_mono (integrable hf.2.1 hp hr) (integrable hh.2.1 hh.1 hr)
    intro t
    dsimp only [radial]
    rw [he _ (inside hr t), Real.rpow_two]
    exact mul_le_of_le_one_left (sq_nonneg _) ((Real.rpow_le_rpow (norm_nonneg _)
      (hb _ (inside hr t)) hp.le).trans_eq (Real.one_rpow p))
  have hm : Tendsto (powerMean p f) R (𝓝 (∫ t, v t ∂dm)) := by
    refine squeezeIntegral (u := fun r t => ‖radial f r t‖ ^ p) hi
      (fun t => Real.rpow_nonneg (norm_nonneg _) _) ?_ ?_
    · exact ht.mono fun _ h => h.norm.rpow_const (Or.inr hp.le)
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      exact ⟨integrable hf.2.1 hp hr, fun _ => by positivity, hu r hr⟩
  refine ⟨differenceLimit hp hf.2.1 hg hi ht hu hm, ?_⟩
  unfold boundaryNorm
  rw [hg.eLpNorm_eq_integral_rpow_norm h0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← one_div]
  apply congrArg ENNReal.ofReal
  have hpos : 0 ≤ 1 / p := by positivity
  apply le_antisymm
  · apply le_of_tendsto (hm.rpow_const (Or.inr hpos))
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact mpBound hf hr
  · have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
    apply ciSup_le
    intro r
    exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (hu r r.property) hpos

end FourVolumeAnalysis.AN04.HardyRadial
