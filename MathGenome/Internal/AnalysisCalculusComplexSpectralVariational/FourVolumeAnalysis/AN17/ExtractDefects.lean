import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ExtractDefects
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.AffineBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MeasureExtraction
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D03_06
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.WeakMinors
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
namespace FourVolumeAnalysis.AN17
open DefectMeasures.Spec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Extraction

variable {d : ℕ} {X : Type} [MeasurableSpace X] {m : Measure X}
  {Y : Type} [NormedAddCommGroup Y] {p : ℝ}

def dens (m : Measure X) (p : ℝ) (a : X → Y) :=
  m.withDensity fun x => ENNReal.ofReal (‖a x‖ ^ p)

lemma test {a : X → Y} (ha : AEStronglyMeasurable a m) (f : X → ℝ) :
    ∫ x, f x ∂dens m p a = ∫ x, f x * ‖a x‖ ^ p ∂m := by
  unfold dens
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ha.norm.aemeasurable.pow_const p).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm])

lemma intPow {a : X → Y} (hp : 0 < p) (ha : MemLp a (.ofReal p) m) :
    Integrable (fun x => ‖a x‖ ^ p) m := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    ha.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top

lemma mass {a : X → Y} (hp : 0 < p) (ha : MemLp a (.ofReal p) m) :
    dens m p a univ = eLpNorm a (.ofReal p) m ^ p := by
  rw [dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top ha.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]

lemma finite {a : X → Y} (hp : 0 < p) (ha : MemLp a (.ofReal p) m) :
    IsFiniteMeasure (dens m p a) :=
  ⟨by rw [mass hp ha]; exact ENNReal.rpow_lt_top_of_nonneg hp.le ha.ne⟩

lemma extend {ι : Type} [Fintype ι] (Ω : Opens (Domain d))
    (a : Lp (EuclideanSpace ℝ ι) Exponent.two.ennreal (domainMeasure Ω)) (hp : 0 < p) :
    dens (domainMeasure ⊤) p (fieldZeroExtension Ω Exponent.two a) =
    dens (domainMeasure Ω) p a := by
  unfold dens domainMeasure
  conv => lhs; arg 1; rw [Opens.coe_top, Measure.restrict_univ]
  rw [← withDensity_indicator Ω.isOpen.measurableSet]
  apply withDensity_congr_ae
  filter_upwards [fieldZeroExtension_ae Ω Exponent.two a] with x hx
  rw [hx]
  by_cases h : x ∈ (Ω : Set (Domain d))
  · simp only [indicator_of_mem h]
  · simp [indicator_of_notMem h, Real.zero_rpow hp.ne']

lemma support (Ω : Opens (Domain d)) (a : Domain d → Y) :
    dens (domainMeasure Ω) p a (closure (Ω : Set (Domain d)))ᶜ = 0 := by
  apply withDensity_absolutelyContinuous
  rw [domainMeasure, Measure.restrict_apply isClosed_closure.measurableSet.compl,
    Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono_right subset_closure), measure_empty]

lemma star {K : Set (Domain d)} (hK : IsCompact K)
    {u : ℕ → FiniteMeasure (Domain d)} {μ : FiniteMeasure (Domain d)}
    (hu : ∀ j, (u j : Measure (Domain d)) Kᶜ = 0)
    (hl : CompactMeasureLimit K u μ) :
    WeakStar (d := d) (fun j => u j) μ := by
  intro f hf _
  have h := hl.2.1 ⟨fun x => f x, hf.comp continuous_subtype_val⟩
  have he (ρ : FiniteMeasure (Domain d)) (hr : (ρ : Measure (Domain d)) Kᶜ = 0) :
      (∫ x : K, f x ∂(ρ.comap (Subtype.val : K → Domain d) : Measure K)) =
      ∫ x, f x ∂(ρ : Measure (Domain d)) := by
    rw [FiniteMeasure.toMeasure_comap, integral_subtype_comap hK.measurableSet,
      Measure.restrict_eq_self_of_ae_mem hr]
  change Tendsto (fun j => ∫ x : K, f x ∂((u j).comap (Subtype.val : K → Domain d) : Measure K))
    atTop (𝓝 (∫ x : K, f x ∂(μ.comap (Subtype.val : K → Domain d) : Measure K))) at h
  rw [he μ ((μ.null_iff_toMeasure_null _).mp hl.1)] at h
  exact h.congr fun j => he _ (hu j)

lemma normOne (a : Vector 1) : ‖a‖ = |a 0| := by
  simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]

lemma split {m : Measure (Domain d)} {a c : ℕ → Domain d → Y} {b : Domain d → Y}
    {μ : Measure (Domain d)} [IsFiniteMeasure μ] (hp : 0 < p)
    (ha : ∀ n, MemLp (a n) (.ofReal p) m) (hb : MemLp b (.ofReal p) m)
    (hc : ∀ n, MemLp (c n) (.ofReal p) m)
    (hl : WeakStar (fun n => dens m p (c n)) μ)
    (he : ∀ f : Domain d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ x, f x * (‖a n x‖ ^ p - ‖c n x‖ ^ p - ‖b x‖ ^ p) ∂m)
        atTop (𝓝 0)) :
    WeakStar (fun n => dens m p (a n)) (dens m p b + μ) := by
  intro f hf hfc
  have := finite hp hb
  rw [integral_add_measure (hf.integrable_of_hasCompactSupport hfc)
    (hf.integrable_of_hasCompactSupport hfc)]
  have ht := (he f hf hfc).add ((hl f hf hfc).add
    (tendsto_const_nhds (x := ∫ x, f x ∂dens m p b)))
  rw [zero_add, add_comm] at ht
  obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hfc
  have hi {w : Domain d → Y} (hw : MemLp w (.ofReal p) m) :=
    (intPow hp hw).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hC)
  apply ht.congr
  intro n
  simp only [test (ha n).aestronglyMeasurable, test (hc n).aestronglyMeasurable,
    test hb.aestronglyMeasurable, mul_sub]
  rw [integral_sub ((hi (ha n)).sub' (hi (hc n))) (hi hb), integral_sub (hi (ha n)) (hi (hc n))]
  ring

lemma powerError {a c : ℕ → X → Vector 1} {b : X → Vector 1}
    (hp : 1 < p) (ha : ∀ n, MemLp (a n) (.ofReal p) m)
    (hB : ∃ B : ℝ, ∀ n, eLpNorm (a n) (.ofReal p) m ≤ .ofReal B)
    (hc : ∀ n, c n =ᵐ[m] a n - b)
    (ht : ∀ᵐ x ∂m, Tendsto (fun n => c n x) atTop (𝓝 0))
    (f : X → ℝ) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ x, f x * (‖a n x‖ ^ p - ‖c n x‖ ^ p - ‖b x‖ ^ p) ∂m)
      atTop (𝓝 0) := by
  let P : Vector 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have he (n : ℕ) : eLpNorm (P ∘ a n) (.ofReal p) m = eLpNorm (a n) (.ofReal p) m :=
    eLpNorm_congr_norm_ae (P.continuous.comp_aestronglyMeasurable (ha n).aestronglyMeasurable)
      (ha n).aestronglyMeasurable (ae_of_all _ fun x => (normOne _).symm)
  have ht' : ∀ᵐ x ∂m, Tendsto (fun n => P (a n x)) atTop (𝓝 (P (b x))) := by
    filter_upwards [ht, ae_all_iff.mpr hc] with x hx h
    apply (P.continuous.tendsto _).comp
    have t := hx.add (tendsto_const_nhds (x := b x))
    rw [zero_add] at t
    exact t.congr fun n => by simp [h n]
  obtain ⟨B,hB⟩ := hB
  obtain ⟨hi,hl⟩ := brezisLieb m p hp (fun n => P ∘ a n) (P ∘ b) ht'
    (fun n => by rw [memLp_iff, he]; exact ha n)
    ⟨B,fun n => by rw [he]; exact hB n⟩
  have h := hl.const_mul C
  rw [mul_zero] at h
  apply squeeze_zero_norm (fun n => ?_) h
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hi n).const_mul C)
  filter_upwards [hc n] with x hx
  simp only [hx, Pi.sub_apply, normOne, norm_mul, Real.norm_eq_abs, Function.comp_apply,
    PiLp.sub_apply]
  exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)

lemma gradError {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r = 2)
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (a c : ℕ → Lp G r m) (b : Lp G r m)
    (hc : ∀ n, c n = a n - b)
    (ht : ∀ L : Lp G r m →L[ℝ] ℝ, Tendsto (fun n => L (c n)) atTop (𝓝 0))
    (f : X → ℝ) (hf : AEStronglyMeasurable f m) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ x, f x * (‖a n x‖ ^ (2:ℝ) - ‖c n x‖ ^ (2:ℝ) - ‖b x‖ ^ (2:ℝ)) ∂m)
      atTop (𝓝 0) := by
  subst r
  have hm : MemLp (fun x => f x • b x) 2 m :=
    (Lp.memLp b).of_le_mul (c := C) (hf.smul (Lp.aestronglyMeasurable b))
      (ae_of_all _ fun x => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  let w := hm.toLp _
  have h := (ht (innerSL ℝ w)).const_mul 2
  rw [mul_zero] at h
  apply h.congr
  intro n
  change 2 * ⟪w, c n⟫_ℝ = _
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp, Lp.coeFn_sub (a n) b] with x hx hy
  have eq : a n x = b x + c n x := by rw [hc, hy, Pi.sub_apply]; abel
  rw [show w x = f x • b x from hx, real_inner_smul_left, eq]
  simp only [Real.rpow_two, norm_add_sq_real]
  ring

lemma select {K : Set (Domain d)} (hK : IsCompact K)
    (a b : ℕ → Measure (Domain d))
    (ha : ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ j, a j univ ≤ A)
    (hb : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ j, b j univ ≤ B)
    (sa : ∀ j, a j Kᶜ = 0) (sb : ∀ j, b j Kᶜ = 0) :
    ∃ (σ : ℕ → ℕ) (μ ν : Measure (Domain d)), StrictMono σ ∧
      IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ μ Kᶜ = 0 ∧ ν Kᶜ = 0 ∧
      WeakStar (a ∘ σ) μ ∧ WeakStar (b ∘ σ) ν := by
  obtain ⟨A,hA,h⟩ := ha
  obtain ⟨B,hB,k⟩ := hb
  let u : ℕ → FiniteMeasure (Domain d) := fun j =>
    ⟨a j, ⟨(h j).trans_lt (lt_top_iff_ne_top.mpr hA)⟩⟩
  let v : ℕ → FiniteMeasure (Domain d) := fun j =>
    ⟨b j, ⟨(k j).trans_lt (lt_top_iff_ne_top.mpr hB)⟩⟩
  have hu (j : ℕ) : (u j).mass ≤ max A.toNNReal B.toNNReal ∧ u j Kᶜ = 0 := by
    refine ⟨le_max_of_le_left ?_, ((u j).null_iff_toMeasure_null _).mpr (sa j)⟩
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.coe_toNNReal hA]
    exact h j
  have hv (j : ℕ) : (v j).mass ≤ max A.toNNReal B.toNNReal ∧ v j Kᶜ = 0 := by
    refine ⟨le_max_of_le_right ?_, ((v j).null_iff_toMeasure_null _).mpr (sb j)⟩
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.coe_toNNReal hB]
    exact k j
  obtain ⟨σ,μ,ν,hs,hm,hn⟩ := extractMeasures hK u v _ hu hv
  exact ⟨σ, μ, ν, hs, μ.property, ν.property, (μ.null_iff_toMeasure_null _).mp hm.1,
    (ν.null_iff_toMeasure_null _).mp hn.1, star (u := u ∘ σ) hK (fun j => sa (σ j)) hm,
    star (u := v ∘ σ) hK (fun j => sb (σ j)) hn⟩

abbrev W (d : ℕ) := H1 (⊤ : Opens (Domain d)) 1
abbrev V (d : ℕ) := value (⊤ : Opens (Domain d)) 1 Exponent.two
abbrev G (d : ℕ) := gradient (⊤ : Opens (Domain d)) 1 Exponent.two
abbrev M (d : ℕ) := domainMeasure (⊤ : Opens (Domain d))

lemma top_eq : M d = volume := by simp [M, domainMeasure]

lemma two : Exponent.two.ennreal = 2 := by norm_num [Exponent.ennreal, Exponent.two]

lemma qpos (hd : 3 ≤ d) : 1 < criticalExponent d := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  unfold criticalExponent
  rw [lt_div_iff₀ (by linarith : (0:ℝ) < d - 2)]
  linarith

lemma gm (w : W d) : MemLp (G d w) (.ofReal 2) (M d) := Lp.memLp _

lemma gd (w : W d) : gradientDensity ⊤ w = dens (M d) 2 (G d w) := by
  simp only [gradientDensity, dens, Real.rpow_two]

variable {S : ℝ}

lemma vm (h : Admissible d S) (w : W d) :
    MemLp (V d w) (.ofReal (criticalExponent d)) (M d) := by
  exact (top_eq (d := d) ▸ (h.2.2 w).1 : MemLp _ _ (M d))

lemma gradBound (w : ℕ → W d) (hw : Bornology.IsBounded (range w)) :
    ∃ R : ℝ, ∀ n, ‖G d (w n)‖ ≤ R := by
  obtain ⟨R,hR⟩ := ((G d).lipschitzWith.isBounded_image hw).exists_norm_le
  exact ⟨R,fun n => hR _ ⟨_,mem_range_self n,rfl⟩⟩

lemma valBound (h : Admissible d S) (w : ℕ → W d) (hw : Bornology.IsBounded (range w)) :
    ∃ R : ℝ, ∀ n, eLpNorm (V d (w n)) (.ofReal (criticalExponent d)) (M d) ≤ .ofReal R := by
  obtain ⟨R,hR⟩ := gradBound w hw
  refine ⟨Real.sqrt (R^2/S),fun n => ?_⟩
  have he := (h.2.2 (w n)).2
  have hs := h.2.1
  rw [← ENNReal.toReal_le_toReal (vm h _).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hs, mul_comm]
  have e (a : Domain d → Vector 1) : eLpNorm a (.ofReal (criticalExponent d)) (M d) =
      eLpNorm a (.ofReal (criticalExponent d)) volume := by rw [top_eq]
  rw [e]
  exact he.trans (pow_le_pow_left₀ (norm_nonneg _) (hR n) 2)

lemma massBound {a : ℕ → X → Y} (hp : 0 < p) (ha : ∀ n, MemLp (a n) (.ofReal p) m)
    (h : ∃ B : ℝ, ∀ n, eLpNorm (a n) (.ofReal p) m ≤ .ofReal B) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ j, dens m p (a j) univ ≤ A := by
  obtain ⟨B,hB⟩ := h
  exact ⟨ENNReal.ofReal B ^ p, (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne,
    fun j => by rw [mass hp (ha j)]; exact ENNReal.rpow_le_rpow (hB j) hp.le⟩

lemma gradMass (w : ℕ → W d) (hw : Bornology.IsBounded (range w)) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ j, gradientDensity ⊤ (w j) univ ≤ A := by
  simp_rw [gd]
  apply massBound (by norm_num) (fun n => gm (w n))
  obtain ⟨R,hR⟩ := gradBound w hw
  refine ⟨R,fun n => ?_⟩
  rw [← ENNReal.ofReal_toReal (gm (w n)).ne]
  exact ENNReal.ofReal_le_ofReal (by have t := hR n; rw [Lp.norm_def] at t; exact t)

lemma wholeSplit (h : Admissible d S) (a c : ℕ → W d) (b : W d)
    (ha : Bornology.IsBounded (range a)) (hc : ∀ n, c n = a n - b)
    (hw : ∀ L : W d →L[ℝ] ℝ, Tendsto (fun n => L (c n)) atTop (𝓝 0))
    (ht : ∀ᵐ x ∂M d, Tendsto (fun n => V d (c n) x) atTop (𝓝 0))
    {μ ν : Measure (Domain d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hg : WeakStar (fun n => gradientDensity ⊤ (c n)) μ)
    (hv : WeakStar (fun n => criticalDensity ⊤ (c n)) ν) :
    WeakStar (fun n => gradientDensity ⊤ (a n)) (gradientDensity ⊤ b + μ) ∧
    WeakStar (fun n => criticalDensity ⊤ (a n)) (criticalDensity ⊤ b + ν) := by
  have hq := qpos h.1
  constructor
  · simp_rw [gd] at hg ⊢
    refine split (by norm_num) (fun n => gm (a n)) (gm b) (fun n => gm (c n)) hg ?_
    intro f hf hfc
    obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hfc
    exact gradError two (fun n => G d (a n)) (fun n => G d (c n)) (G d b)
      (fun n => by rw [hc, map_sub]) (fun L => hw (L.comp (G d))) f hf.aestronglyMeasurable C hC
  · refine split (zero_lt_one.trans hq) (fun n => vm h (a n)) (vm h b)
      (fun n => vm h (c n)) hv ?_
    intro f hf hfc
    obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hfc
    exact powerError (b := V d b) (c := fun n => V d (c n)) hq (fun n => vm h (a n))
      (valBound h a ha) (fun n => by rw [hc, map_sub]; exact Lp.coeFn_sub _ _) ht f C hC

lemma strong {Ω : Opens (Domain d)} (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (Domain d)))
    (w : ℕ → H1Zero Ω 1)
    (hw : ∀ L : H1Zero Ω 1 →L[ℝ] ℝ, Tendsto (fun n => L (w n)) atTop (𝓝 0)) :
    Tendsto (fun n => value Ω 1 Exponent.two (w n).val) atTop (𝓝 0) := by
  let i := (zeroSubmodule Ω 1 Exponent.two).subtypeL
  have h : WeaklyConverges (fun n => (w n).val) 0 := fun L => by
    rw [map_zero]; exact hw (L.comp i)
  have hb := WeakMinors.weaklyConverges_bounded h
  have hk := compactness_affine hd Ω hΩ 1 Exponent.two 0 _ hb (by
    rintro _ ⟨n,rfl⟩
    show (w n).val - 0 ∈ zeroSubmodule Ω 1 Exponent.two
    rw [sub_zero]
    exact (w n).property)
  rw [← range_comp] at hk
  apply WeakMinors.strong_of_weak_of_compact _ hk
  intro L
  rw [map_zero]
  exact hw ((L.comp (value Ω 1 Exponent.two)).comp i)

lemma weakBound (a : ℕ → W d) (b : W d)
    (ha : ∀ L : W d →L[ℝ] ℝ, Tendsto (fun n => L (a n)) atTop (𝓝 (L b))) :
    Bornology.IsBounded (range a) :=
  WeakMinors.weaklyConverges_bounded (u := a) (v := b) ha

lemma aeSubseq (w : ℕ → W d)
    (ht : Tendsto (fun n => V d (w n)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂M d, Tendsto (fun n => V d (w (σ n)) x) atTop (𝓝 0) := by
  obtain ⟨σ,hs,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨σ,hs,?_⟩
  filter_upwards [ha, Lp.coeFn_zero (Vector 1) Exponent.two.ennreal (M d)] with x hx hz
  rw [hz] at hx
  exact hx

lemma takeLimits (h : Admissible d S) (w : ℕ → W d)
    (hw : Bornology.IsBounded (range w)) {K : Set (Domain d)} (hK : IsCompact K)
    (sg : ∀ n, gradientDensity ⊤ (w n) Kᶜ = 0)
    (sv : ∀ n, criticalDensity ⊤ (w n) Kᶜ = 0) :
    ∃ (σ : ℕ → ℕ) (μ ν : Measure (Domain d)), StrictMono σ ∧
      IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ μ Kᶜ = 0 ∧ ν Kᶜ = 0 ∧
      WeakStar (fun n => gradientDensity ⊤ (w (σ n))) μ ∧
      WeakStar (fun n => criticalDensity ⊤ (w (σ n))) ν :=
  select hK (fun n => gradientDensity ⊤ (w n)) (fun n => criticalDensity ⊤ (w n))
    (gradMass w hw) (massBound (zero_lt_one.trans (qpos h.1)) (fun n => vm h (w n))
      (valBound h w hw)) sg sv

lemma gd' (Ω : Opens (Domain d)) (w : H1 Ω 1) :
    gradientDensity Ω w = dens (domainMeasure Ω) 2 (gradient Ω 1 Exponent.two w) := by
  simp only [gradientDensity, dens, Real.rpow_two]

end Extraction
open Extraction

theorem extractDefects : ExtractDefectsSpec := by
  intro d S h Ω hΩ u z hu
  obtain ⟨E,hv,hg,_⟩ := zero_extension (m := 1) Ω Exponent.two
  have hd := h.1
  have eqg (w : H1Zero Ω 1) : gradientDensity ⊤ (E w) = gradientDensity Ω w.val := by
    rw [gd', hg, gd', extend Ω _ (by norm_num : (0:ℝ) < 2)]
  have eqv (w : H1Zero Ω 1) : criticalDensity ⊤ (E w) = criticalDensity Ω w.val := by
    change dens (M d) (criticalExponent d) (value ⊤ 1 Exponent.two (E w)) = _
    rw [hv]
    exact extend Ω _ (zero_lt_one.trans (qpos hd))
  let w := fun n => u n - z
  let v := fun n => E (w n)
  have hw (L : H1Zero Ω 1 →L[ℝ] ℝ) : Tendsto (fun n => L (w n)) atTop (𝓝 0) := by
    simpa only [w, map_sub, sub_self] using (hu L).sub (tendsto_const_nhds (x := L z))
  have hweak (L : W d →L[ℝ] ℝ) : Tendsto (fun n => L (v n)) atTop (𝓝 0) :=
    hw (L.comp E.toContinuousLinearMap)
  have ht : Tendsto (fun n => V d (v n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [V, v, hv, fieldZeroExtension_norm]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (strong (by omega) hΩ w hw)
  obtain ⟨τ,hτ,ha⟩ := aeSubseq v ht
  let K := closure (Ω : Set (Domain d))
  have hk : IsCompact K := hΩ.isCompact_closure
  have sg (n : ℕ) : gradientDensity ⊤ (v n) Kᶜ = 0 := by
    rw [show v n = E (w n) from rfl, eqg, gd']
    exact Extraction.support Ω _
  have sv (n : ℕ) : criticalDensity ⊤ (v n) Kᶜ = 0 := by
    rw [show v n = E (w n) from rfl, eqv]
    exact Extraction.support (p := criticalExponent d) Ω _
  have hb (ρ : ℕ → ℕ) (hr : StrictMono ρ) : Bornology.IsBounded (range (v ∘ ρ)) :=
    weakBound _ 0 (fun L => by rw [map_zero]; exact (hweak L).comp hr.tendsto_atTop)
  obtain ⟨κ,hμ,hν,hκ,hm,hn,sm,sn,lg,lv⟩ :=
    takeLimits h (v ∘ τ) (hb τ hτ) hk (fun i => sg (τ i)) (fun i => sv (τ i))
  let σ := τ ∘ κ
  have hs : StrictMono σ := hτ.comp hκ
  have hae : ∀ᵐ x ∂M d, Tendsto (fun j => V d (v (σ j)) x) atTop (𝓝 0) :=
    ha.mono fun x hx => hx.comp hκ.tendsto_atTop
  refine ⟨σ,hμ,hν,E,hs,hv,hg,?_,hb σ hs,ht.comp hs.tendsto_atTop,?_,lg,lv⟩
  · have hu' : Bornology.IsBounded (range (fun j => E (u (σ j)))) :=
      weakBound _ (E z) (fun L => (hu (L.comp E.toContinuousLinearMap)).comp hs.tendsto_atTop)
    obtain ⟨g,t⟩ := wholeSplit h (fun j => E (u (σ j))) (v ∘ σ) (E z) hu'
      (fun j => map_sub E _ _) (fun L => (hweak L).comp hs.tendsto_atTop) hae lg lv
    simp_rw [eqg] at g
    simp_rw [eqv] at t
    exact ⟨hd,hm,hn,sm,sn,g,t⟩
  · exact (show ∀ᵐ x ∂volume, Tendsto (fun j => V d (v (σ j)) x) atTop (𝓝 0) from by
      rw [← top_eq]
      exact hae)

end FourVolumeAnalysis.AN17
