import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactConvolution
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactRightRegular
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.ConvolutionData
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AN06.Groups.CompactConvolution

universe u

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

local notation "μ" => compactHaarMeasure G
local notation "conv" => ConvolutionData.convolution μ

private local instance : IsProbabilityMeasure (compactHaarMeasure G) :=
  Haar.compactHaar_probability G

/-- Use the product measurable space even when the topology has no countable base. -/
theorem continuousKernelMeasurable (h : C(G × G, ℂ)) : Measurable h := by
  let A : StarSubalgebra ℂ C(G × G, ℂ) :=
    { carrier := {k | Measurable k}
      mul_mem' := fun hf hg => hf.mul hg
      one_mem' := measurable_const
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := measurable_const
      algebraMap_mem' := fun _ => measurable_const
      star_mem' := fun hf => Complex.continuous_conj.measurable.comp hf }
  have sep : A.SeparatesPoints := by
    intro p q hpq
    have separate : ∀ a b : G, a ≠ b → ∃ k : C(G, ℂ), k a ≠ k b := by
      intro a b hab
      have hd : Disjoint ({a} : Set G) {b} := Set.disjoint_singleton.mpr hab
      obtain ⟨k, ha, hb, _⟩ :=
        exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hd
      refine ⟨⟨fun x => (k x : ℂ), Complex.continuous_ofReal.comp k.continuous⟩, ?_⟩
      simp [ha (by simp : a ∈ ({a} : Set G)), hb (by simp : b ∈ ({b} : Set G))]
    by_cases h₁ : p.1 = q.1
    · have h₂ : p.2 ≠ q.2 := fun h₂ => hpq (Prod.ext h₁ h₂)
      obtain ⟨k, hk⟩ := separate p.2 q.2 h₂
      let k' : C(G × G, ℂ) := k.comp ⟨Prod.snd, continuous_snd⟩
      exact ⟨k', ⟨k', k.continuous.measurable.comp measurable_snd, rfl⟩, hk⟩
    · obtain ⟨k, hk⟩ := separate p.1 q.1 h₁
      let k' : C(G × G, ℂ) := k.comp ⟨Prod.fst, continuous_fst⟩
      exact ⟨k', ⟨k', k.continuous.measurable.comp measurable_fst, rfl⟩, hk⟩
  have hm : h ∈ A.topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
    trivial
  have hm' : h ∈ closure (A : Set C(G × G, ℂ)) := hm
  obtain ⟨k, hk, ht⟩ := mem_closure_iff_seq_limit.mp hm'
  exact measurable_of_tendsto_metrizable (f := fun n x => k n x) hk
    (tendsto_pi_nhds.mpr fun x => (continuous_eval_const x).continuousAt.tendsto.comp ht)

/-- Replace an integrable function by an a.e. equal function whose evaluation
at the mixed variable is measurable on the product. -/
private theorem exists_measurable_translate_rep (g : G → ℂ) (hg : Integrable g μ) :
    ∃ g' : G → ℂ, g' =ᵐ[μ] g ∧ Measurable (fun p : G × G => g' (p.1⁻¹ * p.2)) := by
  let hLp := memLp_one_iff_integrable.mpr hg
  let gLp : CompactL1 G := hLp.toLp g
  have hd := compactContinuousToLp_denseRange G 1 ENNReal.one_ne_top
  obtain ⟨k, hk, ht⟩ := mem_closure_iff_seq_limit.mp (hd gLp)
  choose c hc using hk
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have heq : ∀ᵐ x ∂μ, ∀ n, k (s n) x = c (s n) x := ae_all_iff.mpr fun n => by
    rw [← hc (s n)]
    exact compactContinuousToLp_ae G 1 (c (s n))
  let g' : G → ℂ := fun x => limUnder atTop (fun n => c (s n) x)
  refine ⟨g', ?_, ?_⟩
  · filter_upwards [hs, heq, hLp.coeFn_toLp] with x hx hcx hgx
    have ht' : Tendsto (fun n => c (s n) x) atTop (𝓝 (g x)) := by
      simpa only [← hcx, ← hgx] using hx
    exact ht'.limUnder_eq
  · exact (StronglyMeasurable.limUnder (l := atTop) fun n =>
      (continuousKernelMeasurable G
        ⟨fun p => c (s n) (p.1⁻¹ * p.2),
          (c (s n)).continuous.comp (continuous_fst.inv.mul continuous_snd)⟩).stronglyMeasurable).measurable

private theorem measurePreserving_inv_mul_right (x : G) :
    MeasurePreserving (fun y => y⁻¹ * x) μ μ :=
  (Haar.compactHaar_measurePreserving_mul_right G x).comp (Haar.compactHaar_measurePreserving_inv G)

private theorem section_congr {f f' g g' : G → ℂ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') (x : G) :
    (fun y => f y * g (y⁻¹ * x)) =ᵐ[μ] fun y => f' y * g' (y⁻¹ * x) := by
  filter_upwards [hf, (measurePreserving_inv_mul_right G x).quasiMeasurePreserving.ae hg] with y hfy hgy
  exact congrArg₂ (· * ·) hfy hgy

theorem convolutionCongr (f f' g g' : G → ℂ)
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') (x : G) :
    conv f g x = conv f' g' x :=
  integral_congr_ae (section_congr G hf hg x)

private def kernel (f g : G → ℂ) (p : G × G) : ℂ :=
  f p.1 * g (p.1⁻¹ * p.2)

private theorem lintegral_kernel {f g : G → ℂ}
    (hg : Integrable g μ) (hm : Measurable (kernel G f g)) :
    (∫⁻ p, ‖kernel G f g p‖ₑ ∂(Measure.prod μ μ)) =
      (∫⁻ y, ‖f y‖ₑ ∂μ) * (∫⁻ z, ‖g z‖ₑ ∂μ) := by
  rw [lintegral_prod _ hm.enorm.aemeasurable]
  have hinner (y : G) :
      (∫⁻ x, ‖kernel G f g (y, x)‖ₑ ∂μ) = ‖f y‖ₑ * (∫⁻ z, ‖g z‖ₑ ∂μ) := by
    simp only [kernel, enorm_mul]
    rw [lintegral_const_mul'' _]
    · exact congrArg (‖f y‖ₑ * ·) ((Haar.compactHaar_measurePreserving_mul_left G y⁻¹).lintegral_comp_emb
        (Homeomorph.mulLeft y⁻¹).measurableEmbedding (fun z => ‖g z‖ₑ))
    · exact (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Haar.compactHaar_measurePreserving_mul_left G y⁻¹).quasiMeasurePreserving).enorm
  simp_rw [hinner]
  exact lintegral_mul_const' _ _ (hasFiniteIntegral_iff_enorm.mp hg.2).ne

private theorem exists_integrable_kernel (f g : G → ℂ) (hf : Integrable f μ) (hg : Integrable g μ) :
    ∃ f' g' : G → ℂ, f' =ᵐ[μ] f ∧ g' =ᵐ[μ] g ∧ Integrable (kernel G f' g') ((Measure.prod μ μ)) ∧
      (∫⁻ p, ‖kernel G f' g' p‖ₑ ∂(Measure.prod μ μ)) =
        (∫⁻ y, ‖f y‖ₑ ∂μ) * (∫⁻ z, ‖g z‖ₑ ∂μ) := by
  obtain ⟨g', hgg', hgm⟩ := exists_measurable_translate_rep G g hg
  let f' := hf.aestronglyMeasurable.mk f
  have hff' : f' =ᵐ[μ] f := hf.aestronglyMeasurable.ae_eq_mk.symm
  have hm : Measurable (kernel G f' g') :=
    (hf.aestronglyMeasurable.measurable_mk.comp measurable_fst).mul hgm
  have hmass := lintegral_kernel G (hg.congr hgg'.symm) hm
  rw [lintegral_congr_ae (hff'.mono fun x hx => congrArg enorm hx),
    lintegral_congr_ae (hgg'.mono fun x hx => congrArg enorm hx)] at hmass
  refine ⟨f', g', hff', hgg', ⟨hm.stronglyMeasurable.aestronglyMeasurable, ?_⟩, hmass⟩
  rw [hasFiniteIntegral_iff_enorm, hmass]
  exact ENNReal.mul_lt_top (hasFiniteIntegral_iff_enorm.mp hf.2)
    (hasFiniteIntegral_iff_enorm.mp hg.2)

theorem convolutionSections (f g : G → ℂ) (hf : Integrable f μ) (hg : Integrable g μ) :
    (∀ᵐ x ∂μ, Integrable (fun y => f y * g (y⁻¹ * x)) μ) ∧
      (∫⁻ x, ∫⁻ y, ‖f y * g (y⁻¹ * x)‖ₑ ∂μ ∂μ) =
        (∫⁻ y, ‖f y‖ₑ ∂μ) * (∫⁻ z, ‖g z‖ₑ ∂μ) := by
  obtain ⟨f', g', hff', hgg', hi, hm⟩ := exists_integrable_kernel G f g hf hg
  refine ⟨?_, ?_⟩
  · filter_upwards [hi.prod_left_ae] with x hx
    exact hx.congr (section_congr G hff' hgg' x)
  · rw [← hm, lintegral_prod_symm _ hi.aestronglyMeasurable.enorm]
    refine lintegral_congr fun x => lintegral_congr_ae ?_
    exact (section_congr G hff' hgg' x).mono fun y hy => (congrArg enorm hy).symm

theorem integrableConvolution (f g : G → ℂ) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (conv f g) μ ∧
      (∫ x, ‖conv f g x‖ ∂μ) ≤ (∫ y, ‖f y‖ ∂μ) * (∫ z, ‖g z‖ ∂μ) := by
  obtain ⟨f', g', hff', hgg', hi, _⟩ := exists_integrable_kernel G f g hf hg
  have hconv : Integrable (conv f g) μ :=
    hi.integral_prod_right.congr (Eventually.of_forall (convolutionCongr G f' f g' g hff' hgg'))
  refine ⟨hconv, ?_⟩
  have hfg := convolutionSections G f g hf hg
  have hbound : (∫⁻ x, ‖conv f g x‖ₑ ∂μ) ≤ ∫⁻ x, ∫⁻ y, ‖f y * g (y⁻¹ * x)‖ₑ ∂μ ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hfg.1] with x hx
    rw [← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_enorm hx]
    exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
  rw [hfg.2] at hbound
  rw [integral_norm_eq_lintegral_enorm hconv.aestronglyMeasurable,
    integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable,
    integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_lt_top (hasFiniteIntegral_iff_enorm.mp hf.2) (hasFiniteIntegral_iff_enorm.mp hg.2)).ne
    hbound

private theorem norm_L1_eq_integral (f : CompactL1 G) :
    ‖f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
    integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]

theorem convolutionL1 (f g : CompactL1 G) :
    ∃! h : CompactL1 G, (⇑h =ᵐ[μ] conv f g) ∧ ‖h‖ ≤ ‖f‖ * ‖g‖ := by
  obtain ⟨hi, hb⟩ := integrableConvolution G f g (memLp_one_iff_integrable.mp (Lp.memLp f))
    (memLp_one_iff_integrable.mp (Lp.memLp g))
  let hLp := memLp_one_iff_integrable.mpr hi
  let h : CompactL1 G := hLp.toLp (conv f g)
  have he : ⇑h =ᵐ[μ] conv f g := hLp.coeFn_toLp
  refine ⟨h, ⟨he, ?_⟩, fun k hk => Lp.ext (hk.1.trans he.symm)⟩
  simp_rw [norm_L1_eq_integral G]
  rw [integral_congr_ae (he.mono fun x hx => congrArg norm hx)]
  exact hb

theorem involutionIntegrable (f : G → ℂ) (hf : Integrable f μ) :
    Integrable (ConvolutionData.involution f) μ ∧
      (∫ x, ‖ConvolutionData.involution f x‖ ∂μ) = ∫ x, ‖f x‖ ∂μ := by
  have hp : MeasurePreserving (fun x : G => x⁻¹) μ μ :=
    Haar.compactHaar_measurePreserving_inv G
  have hfi := hp.integrable_comp_of_integrable hf
  refine ⟨?_, ?_⟩
  · exact hfi.congr' (Complex.continuous_conj.comp_aestronglyMeasurable hfi.aestronglyMeasurable)
      (Eventually.of_forall fun x => (Complex.norm_conj (f x⁻¹)).symm)
  · simpa only [ConvolutionData.involution, Specs.AN06.Groups.ConvolutionData.involutionValue,
      norm_star] using hp.integral_comp (Homeomorph.inv G).measurableEmbedding (fun x => ‖f x‖)

/-- Testing the convolution against a continuous function makes the substitution
(x=yz) available for all Haar-integrable inputs. -/
theorem integralConvolutionMul (f g : G → ℂ) (h : C(G, ℂ))
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, conv f g x * h x ∂μ) = ∫ y, ∫ z, f y * g z * h (y * z) ∂μ ∂μ := by
  obtain ⟨f', g', hff', hgg', hi, _⟩ := exists_integrable_kernel G f g hf hg
  have hw : Integrable (fun p : G × G => kernel G f' g' p * h p.2) (Measure.prod μ μ) :=
    hi.mul_bdd (h.continuous.measurable.comp measurable_snd).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun p => h.norm_coe_le_norm p.2)
  calc
    (∫ x, conv f g x * h x ∂μ) =
        ∫ x, ∫ y, (f' y * g' (y⁻¹ * x)) * h x ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← convolutionCongr G f' f g' g hff' hgg' x, integral_mul_const]
      rfl
    _ = ∫ y, ∫ x, (f' y * g' (y⁻¹ * x)) * h x ∂μ ∂μ :=
      (integral_integral_swap (f := fun y x => f' y * g' (y⁻¹ * x) * h x) hw).symm
    _ = ∫ y, ∫ z, f' y * g' z * h (y * z) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hp : MeasurePreserving (fun x => y * x) μ μ :=
        Haar.compactHaar_measurePreserving_mul_left G y
      have ht := hp.integral_comp
        (Homeomorph.mulLeft y).measurableEmbedding
        (fun x => f' y * g' (y⁻¹ * x) * h x)
      simpa only [inv_mul_cancel_left] using ht.symm
    _ = ∫ y, ∫ z, f y * g z * h (y * z) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hff'] with y hy
      apply integral_congr_ae
      filter_upwards [hgg'] with z hz
      rw [hy, hz]

private theorem integrable_mul_continuous {f : G → ℂ} (hf : Integrable f μ) (a : C(G, ℂ)) :
    Integrable (fun x => f x * a x) μ :=
  hf.mul_bdd a.continuous.measurable.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall a.norm_coe_le_norm)

theorem integralConvolutionFinite (n : ℕ) (f g : G → ℂ) (h : C(G, ℂ))
    (a b : Fin n → C(G, ℂ)) (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : ∀ y z, h (y * z) = ∑ i, a i y * b i z) :
    (∫ x, conv f g x * h x ∂μ) =
      ∑ i, (∫ y, f y * a i y ∂μ) * (∫ z, g z * b i z ∂μ) := by
  rw [integralConvolutionMul G f g h hf hg]
  have hinner (y : G) :
      (∫ z, f y * g z * h (y * z) ∂μ) =
      ∑ i, (f y * a i y) * ∫ z, g z * b i z ∂μ := by
    calc
      (∫ z, f y * g z * h (y * z) ∂μ) =
          ∫ z, ∑ i, (f y * a i y) * (g z * b i z) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [hh, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i, (f y * a i y) * ∫ z, g z * b i z ∂μ := by
        rw [integral_finsetSum _ (fun i _ =>
          (integrable_mul_continuous G hg (b i)).const_mul (f y * a i y))]
        simp_rw [integral_const_mul]
  simp_rw [hinner]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_mul_continuous G hf (a i)).mul_const (∫ z, g z * b i z ∂μ))]
  simp_rw [integral_mul_const]

end AN06.Groups.CompactConvolution
