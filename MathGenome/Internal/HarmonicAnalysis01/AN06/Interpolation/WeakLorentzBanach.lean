import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.LorentzEmbeddings
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.WeakLorentzBanach
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.WeakLpBanach

/-! The weak Lorentz Banach norm on sigma-finite measure spaces. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AN06.Interpolation

open ExpandedFA.PartIV

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

noncomputable def weakLorentzNorm : WeakLorentzBanachSpec.NormType :=
  @WeakLorentzBanachSpec.normValue

private theorem test_le_weakLorentzNorm (μ : Measure X) (p : ℝ) (f : X → E)
    {A : Set X} (hA : MeasurableSet A) (hApos : 0 < μ A) (hAfin : μ A < ∞) :
    (μ A) ^ (1 / p - 1) * (∫⁻ x in A, ‖f x‖ₑ ∂μ) ≤ weakLorentzNorm μ p f :=
  le_iSup_of_le A (le_iSup_of_le hA (le_iSup_of_le hApos (le_iSup_of_le hAfin le_rfl)))

private theorem test_le_weakLpN_restrict (μ : Measure X) (p : ℝ) (f : X → E)
    {A : Set X} (hApos : 0 < μ A) :
    (μ A) ^ (1 / p - 1) * (∫⁻ x in A, ‖f x‖ₑ ∂μ) ≤ weakLpN (μ.restrict A) p f := by
  simpa only [Measure.restrict_apply_univ, Measure.restrict_univ] using
    weakLpN_test (μ.restrict A) p f MeasurableSet.univ
      (by rwa [Measure.restrict_apply_univ])

private theorem weakLpN_restrict_le (μ : Measure X) (p : ℝ) (f : X → E)
    {A : Set X} (hA : MeasurableSet A) (hAfin : μ A < ∞) :
    weakLpN (μ.restrict A) p f ≤ weakLorentzNorm μ p f := by
  refine iSup_le fun B => iSup_le fun hB => iSup_le fun hb => ?_
  rw [Measure.restrict_apply hB] at hb
  rw [Measure.restrict_apply hB, Measure.restrict_restrict hB]
  exact test_le_weakLorentzNorm μ p f (hB.inter hA) hb
    ((measure_mono inter_subset_right).trans_lt hAfin)

private theorem weakSize_mono_measure {μ ν : Measure X} (hμν : μ ≤ ν)
    (p : ℝ) (hp : 0 < p) (f : X → E) : weakSize μ p f ≤ weakSize ν p f := by
  change weakLpQ μ p f ≤ weakLpQ ν p f
  refine iSup_le fun t => iSup_le fun ht => le_iSup_of_le t (le_iSup_of_le ht ?_)
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hμν _) (by positivity))

private theorem weakSize_le_weakLorentzNorm (μ : Measure X) [SigmaFinite μ]
    (p : ℝ) (hp : 0 < p) (f : X → E) (hf : Measurable (fun x => ‖f x‖)) :
    weakSize μ p f ≤ weakLorentzNorm μ p f := by
  change weakLpQ μ p f ≤ _
  refine iSup_le fun t => iSup_le fun ht => ?_
  change ENNReal.ofReal t * (μ {x | t < ‖f x‖}) ^ (1 / p) ≤ _
  let A : Set X := {x | t < ‖f x‖}
  let d : ℕ → ℝ≥0∞ := fun n => μ.restrict (spanningSets μ n) A
  have hexp : 0 ≤ 1 / p := by positivity
  have hpow : Monotone (fun s : ℝ≥0∞ => s ^ (1 / p)) :=
    fun _ _ hab => ENNReal.rpow_le_rpow hab hexp
  change ENNReal.ofReal t * (μ A) ^ (1 / p) ≤ _
  rw [← Measure.iSup_restrict_spanningSets (μ := μ) A]
  change ENNReal.ofReal t * (⨆ n, d n) ^ (1 / p) ≤ _
  have hmono : (⨆ n, d n) ^ (1 / p) = ⨆ n, d n ^ (1 / p) :=
    Monotone.map_iSup_of_continuousAt
      ((ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt) hpow
      (ENNReal.zero_rpow_of_pos (by positivity))
  rw [hmono, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  have hterm : ENNReal.ofReal t * d n ^ (1 / p) ≤ weakLpQ (μ.restrict (spanningSets μ n)) p f :=
    le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  let _ : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
    isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top μ n).ne
  exact hterm.trans ((weakLpQ_le_weakLpN_of_measurable _ p hp f hf).trans
    (weakLpN_restrict_le μ p f (measurableSet_spanningSets μ n)
      (measure_spanningSets_lt_top μ n)))

private theorem weakLorentzNorm_le_conj_mul (μ : Measure X) (p : ℝ) (hp : 1 < p)
    (f : X → E) (hf : Measurable (fun x => ‖f x‖)) :
    weakLorentzNorm μ p f ≤ ENNReal.ofReal (p / (p - 1)) * weakSize μ p f := by
  refine iSup_le fun A => iSup_le fun hA => iSup_le fun hApos => iSup_le fun hAfin => ?_
  let _ : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hAfin.ne
  calc
    _ ≤ weakLpN (μ.restrict A) p f := test_le_weakLpN_restrict μ p f hApos
    _ ≤ ENNReal.ofReal (p / (p - 1)) * weakLpQ (μ.restrict A) p f :=
      weakLpN_le_conj_mul_weakLpQ_of_measurable _ p hp f hf
    _ ≤ _ := mul_le_mul' le_rfl
      (weakSize_mono_measure Measure.restrict_le_self p (zero_lt_one.trans hp) f)

private theorem weakLorentzNorm_congr_enorm {F : Type*} [NormedAddCommGroup F]
    {μ : Measure X} (p : ℝ) {f : X → E} {g : X → F}
    (h : (fun x => ‖f x‖ₑ) =ᵐ[μ] (fun x => ‖g x‖ₑ)) :
    weakLorentzNorm μ p f = weakLorentzNorm μ p g := by
  unfold weakLorentzNorm WeakLorentzBanachSpec.normValue
  simp_rw [lintegral_congr_ae (ae_restrict_of_ae h)]

private theorem weakLorentzNorm_congr_ae {μ : Measure X} (p : ℝ) {f g : X → E}
    (h : f =ᵐ[μ] g) : weakLorentzNorm μ p f = weakLorentzNorm μ p g :=
  weakLorentzNorm_congr_enorm p (h.fun_comp enorm)

theorem weakLorentzNorm_comparison : WeakLorentzBanachSpec.Comparison := by
  intro X E _ _ μ _ p hp f hf
  change lorentzSize μ p ∞ f ≤ weakLorentzNorm μ p f ∧
    weakLorentzNorm μ p f ≤ ENNReal.ofReal (p / (p - 1)) * lorentzSize μ p ∞ f
  rw [lorentzSize_top_eq_weakSize hf hp.le]
  let g : X → ℝ := hf.mk (fun x => ‖f x‖)
  have hg : Measurable (fun x => ‖g x‖) := hf.measurable_mk.norm
  have hfg : (fun x => ‖f x‖) =ᵐ[μ] (fun x => ‖g x‖) := by
    filter_upwards [hf.ae_eq_mk] with x hx
    change ‖f x‖ = ‖hf.mk (fun x => ‖f x‖) x‖
    rw [← hx, Real.norm_of_nonneg (norm_nonneg _)]
  have hd : distribution μ f = distribution μ g := by
    funext t
    apply measure_congr
    filter_upwards [hfg] with x hx using by simp only [hx]
  have hq : weakSize μ p f = weakSize μ p g := by
    change (⨆ t : ℝ, ⨆ (_ : 0 < t), ENNReal.ofReal t * distribution μ f t ^ (1 / p)) =
      ⨆ t : ℝ, ⨆ (_ : 0 < t), ENNReal.ofReal t * distribution μ g t ^ (1 / p)
    rw [hd]
  have hN : weakLorentzNorm μ p f = weakLorentzNorm μ p g := by
    apply weakLorentzNorm_congr_enorm
    filter_upwards [hfg] with x hx using by rw [← ofReal_norm, ← ofReal_norm, hx]
  rw [hq, hN]
  exact ⟨weakSize_le_weakLorentzNorm μ p (zero_lt_one.trans hp) g hg,
    weakLorentzNorm_le_conj_mul μ p hp g hg⟩

theorem weakLorentzNorm_zero_measure : WeakLorentzBanachSpec.ZeroMeasure := by
  intro X E _ _ p f
  simp [WeakLorentzBanachSpec.normValue]

private theorem weakLorentzNorm_zero (μ : Measure X) (p : ℝ) :
    weakLorentzNorm μ p (0 : X → E) = 0 := by
  simp [weakLorentzNorm, WeakLorentzBanachSpec.normValue]

private theorem weakLorentzNorm_neg (μ : Measure X) (p : ℝ) (f : X → E) :
    weakLorentzNorm μ p (-f) = weakLorentzNorm μ p f := by
  simp [weakLorentzNorm, WeakLorentzBanachSpec.normValue]

private theorem weakLorentzNorm_add_le (μ : Measure X) (p : ℝ) (f g : X → E)
    (hf : AEStronglyMeasurable f μ) :
    weakLorentzNorm μ p (f + g) ≤ weakLorentzNorm μ p f + weakLorentzNorm μ p g := by
  refine iSup_le fun A => iSup_le fun hA => iSup_le fun hpos => iSup_le fun hfin => ?_
  calc
    _ ≤ (μ A) ^ (1 / p - 1) *
        ((∫⁻ x in A, ‖f x‖ₑ ∂μ) + ∫⁻ x in A, ‖g x‖ₑ ∂μ) := by
      refine mul_le_mul' le_rfl ?_
      rw [← lintegral_add_left' hf.enorm.restrict (fun x => ‖g x‖ₑ)]
      exact lintegral_mono fun x => enorm_add_le (f x) (g x)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (test_le_weakLorentzNorm μ p f hA hpos hfin)
        (test_le_weakLorentzNorm μ p g hA hpos hfin)

private theorem ae_of_ae_spanningSets (μ : Measure X) [SigmaFinite μ] {P : X → Prop}
    (h : ∀ n, ∀ᵐ x ∂μ.restrict (spanningSets μ n), P x) : ∀ᵐ x ∂μ, P x := by
  have h' := (ae_restrict_iUnion_iff (spanningSets μ) P).2 h
  rwa [iUnion_spanningSets, Measure.restrict_univ] at h'

private theorem weakLorentzNorm_eq_zero_iff (μ : Measure X) [SigmaFinite μ] (p : ℝ)
    (f : X → E) (hf : AEStronglyMeasurable f μ) :
    weakLorentzNorm μ p f = 0 ↔ f =ᵐ[μ] 0 := by
  constructor
  · intro h
    apply ae_of_ae_spanningSets μ
    intro n
    let _ : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top μ n).ne
    apply (weakLpN_eq_zero_iff (μ.restrict (spanningSets μ n)) p f hf.restrict).1
    apply le_antisymm _ bot_le
    exact (weakLpN_restrict_le μ p f (measurableSet_spanningSets μ n)
      (measure_spanningSets_lt_top μ n)).trans_eq h
  · intro h
    rw [weakLorentzNorm_congr_ae p h, weakLorentzNorm_zero]

private theorem weakLorentzNorm_fatou (μ : Measure X) (p : ℝ)
    (fs : ℕ → X → E) (f : X → E) (hfs : ∀ n, AEStronglyMeasurable (fs n) μ)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => fs n x) atTop (𝓝 (f x))) :
    weakLorentzNorm μ p f ≤ liminf (fun n => weakLorentzNorm μ p (fs n)) atTop := by
  refine iSup_le fun A => iSup_le fun hA => iSup_le fun hApos => iSup_le fun hAfin => ?_
  let _ : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hAfin.ne
  calc
    _ ≤ weakLpN (μ.restrict A) p f := test_le_weakLpN_restrict μ p f hApos
    _ ≤ liminf (fun n => weakLpN (μ.restrict A) p (fs n)) atTop :=
      weakLpN_fatou _ p fs f (fun n => (hfs n).restrict) (ae_restrict_of_ae hconv)
    _ ≤ _ := liminf_le_liminf
      (Eventually.of_forall fun n => weakLpN_restrict_le μ p (fs n) hA hAfin)

/-- A single subsequence with geometrically small tail differences works on
every finite piece of the exhaustion. -/
private theorem exists_ae_tendsto_subseq [CompleteSpace E] (μ : Measure X) [SigmaFinite μ]
    (p : ℝ) (hp : 1 < p) (fs : ℕ → X → E) (hfs : ∀ n, AEStronglyMeasurable (fs n) μ)
    (hC : Tendsto (fun nm : ℕ × ℕ => weakLorentzNorm μ p (fs nm.1 - fs nm.2))
      atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f : X → E, AEStronglyMeasurable f μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => fs (σ n) x) atTop (𝓝 (f x)) := by
  let b : ℕ → ℝ≥0∞ := fun n => (2⁻¹ : ℝ≥0∞) ^ n
  have hbpos (n : ℕ) : 0 < b n := by
    dsimp [b]
    simp [pos_iff_ne_zero]
  have htail (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ i j : ℕ, n ≤ i → n ≤ j →
      weakLorentzNorm μ p (fs i - fs j) < b k := by
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp
      ((tendsto_order.1 hC).2 (b k) (hbpos k))
    exact ⟨N, fun n hn i j hi hj => hN i j (hn.trans hi) (hn.trans hj)⟩
  obtain ⟨σ, hσ, hσbound⟩ := extraction_forall_of_eventually' htail
  have hae : ∀ᵐ x ∂μ, ∃ l : E, Tendsto (fun n => fs (σ n) x) atTop (𝓝 l) := by
    apply ae_of_ae_spanningSets μ
    intro k
    let ν := μ.restrict (spanningSets μ k)
    let _ : IsFiniteMeasure ν :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top μ k).ne
    let c : ℝ≥0∞ := (ν univ) ^ (1 - 1 / p)
    have hexp : 0 ≤ 1 - 1 / p := sub_nonneg.mpr
      ((div_le_one (zero_lt_one.trans hp)).mpr hp.le)
    have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top ν univ)
    have hsum : (∑' n, (c + 1) * b n) ≠ ∞ := by
      simp only [b, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hc, ENNReal.one_ne_top⟩)
        ENNReal.ofNat_ne_top
    refine Lp.ae_tendsto_of_cauchy_eLpNorm (μ := ν)
      (f := fun n => fs (σ n)) (fun n => (hfs (σ n)).restrict) le_rfl hsum ?_
    intro N i j hi hj
    have hd := hσbound N (σ i) (σ j) (hσ.monotone hi) (hσ.monotone hj)
    have hν := weakLpN_restrict_le μ p (fs (σ i) - fs (σ j))
      (measurableSet_spanningSets μ k) (measure_spanningSets_lt_top μ k)
    rw [eLpNorm_one_eq_lintegral_enorm (((hfs (σ i)).sub (hfs (σ j))).restrict)]
    calc
      _ ≤ c * weakLpN ν p (fs (σ i) - fs (σ j)) := lintegral_enorm_le_weakLpN ν p _
      _ ≤ (c + 1) * weakLorentzNorm μ p (fs (σ i) - fs (σ j)) :=
        mul_le_mul' le_self_add hν
      _ < (c + 1) * b N := by
        exact ENNReal.mul_lt_mul_right (by positivity : c + 1 ≠ 0)
          (ENNReal.add_ne_top.mpr ⟨hc, ENNReal.one_ne_top⟩) hd
  obtain ⟨f, hf, hlim⟩ :=
    exists_stronglyMeasurable_limit_of_tendsto_ae (fun n => hfs (σ n)) hae
  exact ⟨σ, hσ, f, hf.aestronglyMeasurable, hlim⟩

private theorem weakLorentzNorm_cauchy_limit [CompleteSpace E] (μ : Measure X)
    [SigmaFinite μ] (p : ℝ) (hp : 1 < p) (fs : ℕ → X → E)
    (hfs : ∀ n, AEStronglyMeasurable (fs n) μ) (hfin : ∀ n, weakLorentzNorm μ p (fs n) < ∞)
    (hC : Tendsto (fun nm : ℕ × ℕ => weakLorentzNorm μ p (fs nm.1 - fs nm.2))
      atTop (𝓝 0)) :
    ∃ f : X → E, AEStronglyMeasurable f μ ∧ weakLorentzNorm μ p f < ∞ ∧
      Tendsto (fun n => weakLorentzNorm μ p (fs n - f)) atTop (𝓝 0) := by
  obtain ⟨σ, hσ, f, hf, hae⟩ := exists_ae_tendsto_subseq μ p hp fs hfs hC
  have hN : Tendsto (fun n => weakLorentzNorm μ p (fs n - f)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp
      ((tendsto_order.1 hC).2 ε hε)
    refine ⟨N, fun n hn => ?_⟩
    calc
      _ ≤ liminf (fun j => weakLorentzNorm μ p (fs n - fs (σ j))) atTop := by
        apply weakLorentzNorm_fatou μ p _ _ (fun j => (hfs n).sub (hfs (σ j)))
        filter_upwards [hae] with x hx
        exact tendsto_const_nhds.sub hx
      _ ≤ ε := by
        apply liminf_le_of_frequently_le'
        apply Eventually.frequently
        filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
        exact (hN n (σ j) hn hj).le
  obtain ⟨N, hNbound⟩ := (ENNReal.tendsto_atTop_zero.mp hN) 1 zero_lt_one
  have hf_fin : weakLorentzNorm μ p f < ∞ := by
    have he : f = -(fs N - f) + fs N := by abel
    rw [he]
    apply (weakLorentzNorm_add_le μ p _ _ ((hfs N).sub hf).neg).trans_lt
    rw [weakLorentzNorm_neg]
    exact ENNReal.add_lt_top.mpr
      ⟨(hNbound N le_rfl).trans_lt ENNReal.one_lt_top, hfin N⟩
  exact ⟨f, hf, hf_fin, hN⟩

section Scalar

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem weakLorentzNorm_smul (μ : Measure X) (p : ℝ) (c : 𝕜) (f : X → 𝕜) :
    weakLorentzNorm μ p (c • f) = ‖c‖ₑ * weakLorentzNorm μ p f := by
  simp only [weakLorentzNorm, WeakLorentzBanachSpec.normValue, Pi.smul_apply, enorm_smul,
    lintegral_const_mul' _ _ (enorm_ne_top (x := c)), ENNReal.mul_iSup]
  congr 1
  funext A
  congr 1
  funext hA
  congr 1
  funext hpos
  congr 1
  funext hfin
  ac_rfl

private noncomputable def weakLorentzSubmodule (μ : Measure X) (p : ℝ) :
    Submodule 𝕜 (X →ₘ[μ] 𝕜) where
  carrier := {f | weakLorentzNorm μ p f < ∞}
  zero_mem' := by
    change weakLorentzNorm μ p ((0 : X →ₘ[μ] 𝕜) : X → 𝕜) < ∞
    rw [weakLorentzNorm_congr_ae p AEEqFun.coeFn_zero, weakLorentzNorm_zero]
    exact ENNReal.zero_lt_top
  add_mem' := by
    intro f g hf hg
    change weakLorentzNorm μ p ((f + g : X →ₘ[μ] 𝕜) : X → 𝕜) < ∞
    rw [weakLorentzNorm_congr_ae p (AEEqFun.coeFn_add f g)]
    exact (weakLorentzNorm_add_le μ p f g f.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  smul_mem' := by
    intro c f hf
    change weakLorentzNorm μ p ((c • f : X →ₘ[μ] 𝕜) : X → 𝕜) < ∞
    rw [weakLorentzNorm_congr_ae p (AEEqFun.coeFn_smul c f), weakLorentzNorm_smul]
    exact ENNReal.mul_lt_top enorm_lt_top hf

private noncomputable instance (μ : Measure X) (p : ℝ) :
    Norm (weakLorentzSubmodule (𝕜 := 𝕜) μ p) :=
  ⟨fun f => (weakLorentzNorm μ p (f : X →ₘ[μ] 𝕜)).toReal⟩

private theorem weakLorentzNormCore (μ : Measure X) [SigmaFinite μ] (p : ℝ) :
    NormedSpace.Core 𝕜 (weakLorentzSubmodule (𝕜 := 𝕜) μ p) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c f := by
    change (weakLorentzNorm μ p (⇑(c • f.val : X →ₘ[μ] 𝕜))).toReal = _
    rw [weakLorentzNorm_congr_ae p (AEEqFun.coeFn_smul c f.val), weakLorentzNorm_smul,
      ENNReal.toReal_mul, toReal_enorm]
    rfl
  norm_triangle f g := by
    change (weakLorentzNorm μ p (⇑(f.val + g.val : X →ₘ[μ] 𝕜))).toReal ≤ _
    rw [weakLorentzNorm_congr_ae p (AEEqFun.coeFn_add f.val g.val)]
    calc
      _ ≤ (weakLorentzNorm μ p f.val + weakLorentzNorm μ p g.val).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.property.ne, g.property.ne⟩)
          (weakLorentzNorm_add_le μ p f.val g.val f.val.aestronglyMeasurable)
      _ = _ := ENNReal.toReal_add f.property.ne g.property.ne
  norm_eq_zero_iff f := by
    change (weakLorentzNorm μ p (f : X →ₘ[μ] 𝕜)).toReal = 0 ↔ f = 0
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left f.property.ne,
      weakLorentzNorm_eq_zero_iff μ p _ f.val.aestronglyMeasurable]
    constructor
    · intro h
      apply Subtype.ext
      exact AEEqFun.ext (h.trans AEEqFun.coeFn_zero.symm)
    · rintro rfl
      exact AEEqFun.coeFn_zero

private noncomputable instance (μ : Measure X) [SigmaFinite μ] (p : ℝ) :
    NormedAddCommGroup (weakLorentzSubmodule (𝕜 := 𝕜) μ p) :=
  .ofCore (weakLorentzNormCore μ p)

private noncomputable instance (μ : Measure X) [SigmaFinite μ] (p : ℝ) :
    NormedSpace 𝕜 (weakLorentzSubmodule (𝕜 := 𝕜) μ p) :=
  .ofCore (weakLorentzNormCore μ p)

private theorem weakLorentzNorm_sub (μ : Measure X) (p : ℝ)
    (f g : weakLorentzSubmodule (𝕜 := 𝕜) μ p) :
    weakLorentzNorm μ p (⇑((f - g).val)) = weakLorentzNorm μ p (⇑f.val - ⇑g.val) := by
  change weakLorentzNorm μ p (⇑(f.val - g.val)) = _
  exact weakLorentzNorm_congr_ae p (AEEqFun.coeFn_sub _ _)

private theorem weakLorentz_dist (μ : Measure X) [SigmaFinite μ] (p : ℝ)
    (f g : weakLorentzSubmodule (𝕜 := 𝕜) μ p) :
    dist f g = (weakLorentzNorm μ p (⇑f.val - ⇑g.val)).toReal := by
  rw [dist_eq_norm]
  exact congrArg ENNReal.toReal (weakLorentzNorm_sub μ p f g)

private theorem weakLorentz_completeSpace (μ : Measure X) [SigmaFinite μ] (p : ℝ)
    (hp : 1 < p) : CompleteSpace (weakLorentzSubmodule (𝕜 := 𝕜) μ p) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hR := cauchySeq_iff_tendsto_dist_atTop_0.mp hu
  simp only [weakLorentz_dist] at hR
  have hC : Tendsto (fun nm : ℕ × ℕ => weakLorentzNorm μ p (⇑(u nm.1).val - ⇑(u nm.2).val))
      atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_iff (fun nm => ?_) ENNReal.zero_ne_top).mp
    · exact hR
    · rw [← weakLorentzNorm_sub]
      exact (u nm.1 - u nm.2).property.ne
  obtain ⟨f, hf, hfin, hN⟩ := weakLorentzNorm_cauchy_limit μ p hp
    (fun n => (u n).val) (fun n => (u n).val.aestronglyMeasurable)
    (fun n => (u n).property) hC
  let a : X →ₘ[μ] 𝕜 := AEEqFun.mk f hf
  have ha : a ∈ weakLorentzSubmodule (𝕜 := 𝕜) μ p := by
    change weakLorentzNorm μ p (⇑a) < ∞
    rwa [weakLorentzNorm_congr_ae p (AEEqFun.coeFn_mk f hf)]
  let w : weakLorentzSubmodule (𝕜 := 𝕜) μ p := ⟨a, ha⟩
  refine ⟨w, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hNR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hN
  simp only [ENNReal.toReal_zero] at hNR
  refine hNR.congr' (Eventually.of_forall fun n => ?_)
  change (weakLorentzNorm μ p (⇑(u n).val - f)).toReal = dist (u n) w
  rw [weakLorentz_dist]
  apply congrArg ENNReal.toReal
  exact (weakLorentzNorm_congr_ae p (EventuallyEq.rfl.sub (AEEqFun.coeFn_mk f hf))).symm

end Scalar

theorem weakLorentz_banach : WeakLorentzBanachSpec.Banach := by
  intro X 𝕜 _ _ μ _ p hp
  refine ⟨weakLorentzSubmodule μ p, ?_, inferInstance, rfl,
    ⟨inferInstance, rfl⟩, (fun _ => rfl), weakLorentz_completeSpace μ p hp⟩
  intro f
  change weakLorentzNorm μ p (⇑f) < ∞ ↔ lorentzSize μ p ∞ (⇑f) < ∞
  have h := weakLorentzNorm_comparison μ p hp f f.aestronglyMeasurable.norm.aemeasurable
  exact ⟨fun hf => h.1.trans_lt hf,
    fun hf => h.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)⟩

end AN06.Interpolation
