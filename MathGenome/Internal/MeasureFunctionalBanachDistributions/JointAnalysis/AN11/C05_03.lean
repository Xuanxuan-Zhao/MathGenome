import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesovCharts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesovGagliardo
import MathGenome.Internal.FourierSobolev.P102.Fractional.LocalizationPullback
import MathGenome.Internal.FourierSobolev.P102.Fractional.LocalizationMultiplier
import MathGenome.Internal.FourierSobolev.P102.Fractional.LocalizationZero
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp)
open Specs.JointAnalysis.AN11.BandBounds Specs.JointAnalysis.AN11.BesovCharts
open Specs.JointAnalysis.AN11.C05_03
namespace JointAnalysis.AN11.C05_03
set_option backward.isDefEq.respectTransparency false
open private BesovCharts.ae_block BesovCharts.norm_sum_bound from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesovCharts
open private FourierAN06.Scales.regular_reconstruction FourierAN06.Scales.resolution_symbol_bound from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.BesovToHigherDifferences
variable {d : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

private def seq (R : InhomogeneousResolution d) (s : ℝ) (p : ℝ≥0∞)
    (T : Tempered.Distribution d) (j : ℕ) :=
  dyadicWeight s j * eLpNorm (inhomogeneousBlockFun R j T) p volume

private lemma weight_add (s : ℝ) (r j : ℕ) :
    dyadicWeight (s+r) j = dyadicWeight s j * ENNReal.ofReal (((2:ℝ)^j)^r) := by
  unfold dyadicWeight
  rw [Int.cast_natCast, mul_add, Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (j:ℝ) (r:ℝ), Real.rpow_natCast, Real.rpow_natCast,
    ENNReal.ofReal_mul (by positivity)]

private lemma upper (R : InhomogeneousResolution d) (s : ℝ) (hs : 0 < s)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (r : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : EuclideanLp d p,
      derivativeNorm R s r f ≤ C * normB R (s+r) f := by
  classical
  obtain ⟨n, hn⟩ := FourierAN06.Scales.resolution_symbol_bound R
  obtain ⟨C, hc, h⟩ := @BandBounds.bernstein d r ((2:ℝ)^n) (by positivity)
  let K := ENNReal.ofReal (∑' j : ℕ, (2:ℝ) ^ ((j:ℝ) * (-(s+r))))
  refine ⟨1 + (K + ∑ _a ∈ symbols d r, C), by
    exact ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.sum_lt_top.mpr fun _ _ => lt_top_iff_ne_top.mpr hc⟩⟩, fun f => ?_⟩
  rw [add_mul, one_mul]
  by_cases hf : normB R (s+r) f < ∞
  swap
  · rw [not_lt_top_iff.mp hf, top_add]; exact le_top
  obtain ⟨g, ga, _, ge, _, gf, gl⟩ :=
    FourierAN06.Scales.regular_reconstruction R (s := s+r) (p := p) (q := p)
      (by positivity) hp.out (Tempered.regularLp f) hf
  rw [AN06.Fourier.Tempered.regularLp_injective gf] at gl
  apply le_add_left
  rw [add_mul, Finset.sum_mul]
  refine add_le_add gl (Finset.sum_le_sum fun a ha => ?_)
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
  let T := Tempered.regularLp f
  change eLpNorm (seq R s p (partialD w T)) p Measure.count ≤
    C * eLpNorm (seq R (s+r) p T) p Measure.count
  rw [← eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable]
  apply eLpNorm_mono_enorm StronglyMeasurable.of_discrete.aestronglyMeasurable
  intro j
  let b := InhomogeneousResolution.symbol R j
  have hb : tsupport b.toFun ⊆ {ξ | ‖ξ‖ ≤ (2:ℝ)^n * 2^j} := by
    apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
    intro ξ hξ
    simpa [pow_add, mul_comm] using hn j ξ hξ
  obtain ⟨u, hu, hle⟩ := h j w p (g j) (by
    rw [ge]
    exact fun φ hφ => FourierAN06.Scales.block_frequencySupported b T φ (hφ.mono_right hb))
  rw [ge] at hu
  replace hu := hu.trans (BandBounds.partial_block w b T)
  rw [eLpNorm_congr_ae (BesovCharts.ae_block R j (partialD w T) u hu),
      eLpNorm_congr_ae (ga j)] at hle
  simp only [enorm_eq_self, seq, weight_add]
  exact (mul_le_mul_right hle (dyadicWeight s j)).trans_eq (by ac_rfl)

private lemma high (R : InhomogeneousResolution d) (s : ℝ)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (r : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (T : Tempered.Distribution d) (k : ℕ),
      seq R (s+r) p T (k+1) ≤
        C * ∑ w : Fin r → Fin d, seq R s p (partialD w T) (k+1) := by
  obtain ⟨C,hC,h⟩ := BandBounds.reverse R.annular r
  refine ⟨C, lt_top_iff_ne_top.mpr hC, fun T k => ?_⟩
  have hb := h (k+1) (Nat.succ_pos _) T p hp.out
  rw [Int.natCast_add, Int.natCast_one] at hb
  have hw : dyadicWeight (s+r) (↑(k+1 : ℕ)) *
      ENNReal.ofReal (((2:ℝ)^(k+1))⁻¹ ^ r) = dyadicWeight s (↑(k+1 : ℕ)) := by
    rw [weight_add, mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_pow,
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
  unfold seq
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right hb (dyadicWeight (s+r) (↑(k+1 : ℕ)))).trans_eq ?_
  rw [← mul_assoc, mul_left_comm _ C, hw, mul_assoc]
  rfl

private lemma lower (hd : 0 < d) (R : InhomogeneousResolution d) (s : ℝ)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hf : p < ∞) (r : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : EuclideanLp d p,
      normB R (s+r) f ≤ C * derivativeNorm R s r f := by
  classical
  obtain ⟨C,hC,h⟩ := high R s p r
  let K := eLpNorm (cutoffKernel R.low) 1 volume
  refine ⟨K + C * ∑ _w : Fin r → Fin d, (1:ℝ≥0∞),
    ENNReal.add_lt_top.mpr ⟨((cutoffKernel R.low).memLp 1).eLpNorm_lt_top,
      ENNReal.mul_lt_top hC (ENNReal.sum_lt_top.mpr fun _ _ => by simp)⟩, fun f => ?_⟩
  let T := Tempered.regularLp f
  let u := ({0} : Set ℕ).indicator (fun _ => K * ‖f‖ₑ)
  let v (w : Fin r → Fin d) := seq R s p (partialD w T)
  have major : seq R (s+r) p T ≤ u + (fun j => C * (∑ w, v w) j) := by
    intro j
    rw [Pi.add_apply]
    cases j with
    | zero =>
      apply le_add_right
      simp only [seq, dyadicWeight, Int.natCast_zero, Int.cast_zero, zero_mul,
        Real.rpow_zero, ENNReal.ofReal_one, one_mul, u, indicator_of_mem (mem_singleton 0)]
      change eLpNorm (blockFun R.low (Tempered.regularLp f)) p volume ≤ _
      rw [BandBounds.blockFun_lp, Lp.enorm_def]
      exact (AN06.Convolution.young hd 1 p p le_rfl hp.out hp.out (by simp) _ _
        ((cutoffKernel R.low).memLp 1) (Lp.memLp f)).2.2
    | succ k =>
      apply le_add_left
      rw [Finset.sum_apply]
      exact h T k
  refine (eLpNorm_mono_enorm (f := seq R (s+r) p T) (g := u + (fun j => C * (∑ w, v w) j)) (μ := Measure.count) (p := p)
    StronglyMeasurable.of_discrete.aestronglyMeasurable
    (fun j => by simpa only [enorm_eq_self] using
      (show seq R (s+r) p T j ≤ (u + (fun j => C * (∑ w, v w) j)) j from major j))).trans ?_
  refine (eLpNorm_add_le hp.out).trans ?_
  rw [add_mul, mul_assoc C, eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable]
  apply add_le_add
  · have hp0 := (zero_lt_one.trans_le hp.out).ne'
    unfold u
    rw [eLpNorm_indicator_const (measurableSet_singleton _) hp0 hf.ne,
      Measure.count_singleton, ENNReal.one_rpow, mul_one, enorm_eq_self]
    exact mul_le_mul_right le_self_add _
  · apply mul_le_mul_right
    rw [Finset.sum_mul]
    refine (eLpNorm_sum_le hp.out).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [one_mul]
    unfold derivativeNorm
    apply le_add_left
    exact Finset.single_le_sum (f := fun a =>
      inhomogeneousBesovNorm R s p p (Tempered.multiplier a T)) (fun _ _ => zero_le)
      (Finset.mem_image_of_mem (@Specs.JointAnalysis.AN11.BandBounds.monomial d r)
        (Finset.mem_univ w))

theorem derivatives : derivativesType := by
  intro d hd R s p hp hf hs r
  obtain ⟨A,hA,ha⟩ := lower hd R s p hf r
  obtain ⟨B,hB,hb⟩ := upper R s hs p r
  constructor
  · refine ⟨1+(A+B), by positivity, ENNReal.add_lt_top.mpr
      ⟨by simp, ENNReal.add_lt_top.mpr ⟨hA,hB⟩⟩, fun f =>
      ⟨(ha f).trans (mul_le_mul_left (le_self_add.trans le_add_self) _),
       (hb f).trans (mul_le_mul_left (le_add_self.trans le_add_self) _)⟩⟩
  intro T
  constructor
  · intro hT
    obtain ⟨g, _, _, _, _, hg, _⟩ :=
      FourierAN06.Scales.regular_reconstruction R (s := s+r) (p := p) (q := p)
        (by positivity) hp.out T hT
    refine ⟨_, hg, (hb _).trans_lt (ENNReal.mul_lt_top hB ?_)⟩
    unfold normB
    rw [hg]
    exact hT
  · rintro ⟨f,rfl,hf'⟩
    exact (ha f).trans_lt (ENNReal.mul_lt_top hA hf')

open P102.Fractional
private lemma restrict_norm {s : ℝ} (hf : p < ∞) (H : Set (Euclidean d))
    (f : EuclideanLp d p) (h : seminorm univ s p f < ∞) :
    ∃ u : Space ℂ H s p, ⇑(firstProjection u) =ᵐ[domainMeasure H] ⇑f ∧
      ‖u‖ₑ ≤ ‖f‖ₑ + seminorm univ s p f := by
  have hm := (Lp.memLp f).mono_measure (show domainMeasure H ≤ volume from Measure.restrict_le_self)
  have hs : seminorm H s p f ≤ seminorm univ s p f := by
    have hle : domainMeasure H ≤ domainMeasure univ := by
      simpa [domainMeasure] using (Measure.restrict_le_self (μ := volume) (s := H))
    apply ENNReal.rpow_le_rpow _ (by positivity)
    exact lintegral_mono' hle (fun _ => lintegral_mono' hle le_rfl)
  have hfin : seminorm H s p (hm.toLp f) < ∞ := by
    rw [seminorm_congr hm.coeFn_toLp]
    exact hs.trans_lt h
  obtain ⟨u,hu⟩ := (firstProjection_range_seminorm hf.ne _).mpr hfin
  refine ⟨u, by rw [hu]; exact hm.coeFn_toLp, ?_⟩
  rw [← ofReal_norm, space_norm hf.ne, hu, ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg,
    ofReal_norm, Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae hm.coeFn_toLp,
    ENNReal.ofReal_toReal hfin.ne, seminorm_congr hm.coeFn_toLp]
  exact add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self) hs

private lemma whole_norm {s : ℝ} (hf : p < ∞)
    (u : Space ℂ (univ : Set (Euclidean d)) s p) :
    ∃ g : EuclideanLp d p, ⇑g =ᵐ[volume] ⇑(firstProjection u) ∧
      ‖g‖ₑ + seminorm univ s p g = ‖u‖ₑ := by
  have he : domainMeasure (univ : Set (Euclidean d)) = volume := Measure.restrict_univ
  have hm := Lp.memLp (firstProjection u)
  generalize hg : (⇑(firstProjection u) : Euclidean d → ℂ) = g at hm
  rw [he] at hm
  have ha : ⇑(hm.toLp g) =ᵐ[volume] ⇑(firstProjection u) := by
    rw [hg]; exact hm.coeFn_toLp
  refine ⟨hm.toLp g,hm.coeFn_toLp,?_⟩
  have ha' : ⇑(hm.toLp g) =ᵐ[domainMeasure univ] ⇑(firstProjection u) := ae_restrict_of_ae ha
  have hfin : seminorm univ s p (firstProjection u) < ∞ :=
    (firstProjection_range_seminorm hf.ne _).mp ⟨u,rfl⟩
  rw [seminorm_congr ha', ← ofReal_norm u, space_norm hf.ne,
    ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm,
    ENNReal.ofReal_toReal hfin.ne, Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae ha]
  congr 1
  rw [hg, he]

private lemma change_norm (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hf : p < ∞) (a : Chart d) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ u : Space ℂ a.H s p,
      ∃ v : Space ℂ univ s p,
        ⇑(firstProjection v) =ᵐ[volume] a.localize (firstProjection u) ∧
        ‖v‖ₑ ≤ C * ‖u‖ₑ := by
  obtain ⟨A,ha⟩ := Pullback.bilipschitz_pullback.{0} d hd s hs hs1 p hf.ne a.K a.K'
  obtain ⟨_,_,P,hP⟩ := ha (𝕜 := ℂ) a.G a.H a.source a.target a.change a.forward a.backward
  obtain ⟨B,hb⟩ := LocalizationMultiplier.bounded_lipschitz_multiplier.{0} d hd s hs hs1 p hf.ne a.M a.L
  obtain ⟨_,Q,hQ⟩ := hb a.G a.source a.φ a.lip a.bound
  obtain ⟨D,hh⟩ := ZeroExtension.zero_extension_away.{0} d hd s hs hs1 p hf.ne
  let E := 2 + (D : ℝ) * a.δ ^ (-s * p.toReal)
  have hE : 0 ≤ E := by have := a.pos; unfold E; positivity
  refine ⟨ENNReal.ofReal (E * (B:ℝ) * (A:ℝ)), ENNReal.ofReal_lt_top, fun u => ?_⟩
  have he := (hh (𝕜 := ℂ) a.G univ a.source isOpen_univ (subset_univ _) a.δ a.pos).2
  obtain ⟨v,hv,bv⟩ := he (Q (P u)) (by
    filter_upwards [(hQ (P u)).1, ae_restrict_mem a.source.measurableSet] with x hx hxG
    intro hn y hy
    apply a.interior x hxG _ y hy.2
    intro hz
    exact hn (by rw [hx,hz,zero_mul]))
  refine ⟨v,?_,?_⟩
  · have h : ⇑(firstProjection v) =ᵐ[domainMeasure univ] a.localize (firstProjection u) := by
      refine hv.trans (ZeroExtension.indicator_congr a.source.measurableSet ?_)
      filter_upwards [(hQ (P u)).1, (hP u).1] with x hx hy
      exact hx.trans (congrArg (a.φ x * ·) hy)
    simpa [domainMeasure] using h
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    exact bv.trans (mul_le_mul_of_nonneg_left ((hQ (P u)).2.trans
      (mul_le_mul_of_nonneg_left (hP u).2 B.coe_nonneg)) hE)

theorem localized : localizedType := by
  intro d hd R s p hp hf hs hs1 a
  obtain ⟨⟨A,B,_,hA,_,hB,h⟩,_⟩ := BesovGagliardo.equivalence hd R s p hf hs hs1
  obtain ⟨C,hC,hc⟩ := change_norm hd hs hs1 hf a
  refine ⟨A * (C * B), ENNReal.mul_lt_top hA (ENNReal.mul_lt_top hC hB), fun f hfin => ?_⟩
  have hsem : seminorm univ s p f < ∞ :=
    (le_add_self.trans (h f).2).trans_lt (ENNReal.mul_lt_top hB hfin)
  obtain ⟨u,hu,bu⟩ := restrict_norm hf a.H f hsem
  obtain ⟨v,hv,bv⟩ := hc u
  obtain ⟨g,hg,bg⟩ := whole_norm hf v
  refine ⟨g,hg.trans (hv.trans ?_), (h g).1.trans ?_⟩
  · have hr := Pullback.raw_congr a.source a.target a.change a.backward hu
    have hi : a.localize (firstProjection u) =ᵐ[domainMeasure univ] a.localize f := by
      apply ZeroExtension.indicator_congr a.source.measurableSet
      filter_upwards [hr] with x hx
      exact congrArg (a.φ x * ·) hx
    simpa [domainMeasure] using hi
  · rw [bg, mul_assoc A, mul_assoc C]
    exact mul_le_mul_right (bv.trans (mul_le_mul_right (bu.trans (h f).2) C)) A

private lemma compare (hd : 0 < d) (R : InhomogeneousResolution d) (s : ℝ)
    (hf : p < ∞) (hs : 0 < s) (hs1 : s < 1)
    {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ι → Chart d) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (f : ι → EuclideanLp d p) (g : κ → EuclideanLp d p),
      RechartsLip a f g → (∑ k, normB R s (g k)) ≤ C * ∑ i, normB R s (f i) := by
  classical
  choose C fin bound using fun k i => localized hd R s p hf hs hs1 (a k i)
  refine ⟨1 + ∑ k, ∑ i, C k i, ENNReal.add_lt_top.mpr ⟨by simp,
    ENNReal.sum_lt_top.mpr fun k _ => ENNReal.sum_lt_top.mpr fun i _ => fin k i⟩,
    fun f g hg => ?_⟩
  rw [add_mul, one_mul]
  by_cases h : (∑ i, normB R s (f i)) < ∞
  swap
  · rw [not_lt_top_iff.mp h, top_add]; exact le_top
  have hi (i : ι) : normB R s (f i) ≤ ∑ i, normB R s (f i) :=
    Finset.single_le_sum (f := fun i => normB R s (f i)) (fun _ _ => zero_le) (Finset.mem_univ i)
  apply le_add_left
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  choose u hu bu using fun i => bound k i (f i) ((hi i).trans_lt h)
  have he : g k = ∑ i, u i := by
    apply Lp.ext
    refine (hg k).trans (EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum _ _).symm)
    filter_upwards [ae_all_iff.mpr hu] with x hx
    exact Finset.sum_congr rfl fun i _ => (hx i).symm
  rw [he, Finset.sum_mul]
  exact (BesovCharts.norm_sum_bound R s u).trans
    (Finset.sum_le_sum fun i _ => (bu i).trans (mul_le_mul_right (hi i) _))

theorem lipAtlas : lipAtlasType := by
  intro d hd R s p hp hf hs hs1 ι κ _ _ a b
  obtain ⟨A,hA,ha⟩ := compare hd R s hf hs hs1 a
  obtain ⟨B,hB,hb⟩ := compare hd R s hf hs hs1 b
  exact ⟨A+B, ENNReal.add_lt_top.mpr ⟨hA,hB⟩, fun f g h k =>
    ⟨(ha f g h).trans (mul_le_mul_left le_self_add _),
     (hb g f k).trans (mul_le_mul_left le_add_self _)⟩⟩

theorem bandDescriptions : bandDescriptionsType :=
  ⟨BesovGagliardo.equivalence, derivatives, Differences.diagonalDifferences,
    BesovCharts.bounded, BesovCharts.atlas, localized, lipAtlas⟩

open private C06_01.seqZero C06_01.highZero from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_01

theorem pointNorm (R : InhomogeneousResolution 0) (s : ℝ) (f : EuclideanLp 0 p) :
    normB R s f = ‖f‖ₑ := by
  let T := Tempered.regularLp f
  have hz (k : ℕ) : inhomogeneousBlockFun R (k+1) T = 0 := C06_01.highZero R.annular _ T
  have ha := BesovCharts.ae_block R 0 T f (C06_01.dimensionZero.2 R T).1.symm
  change eLpNorm (seq R s p T) p Measure.count = _
  rw [C06_01.seqZero _ (by intro k; simp [seq, hz]) hp.out]
  simp [seq, dyadicWeight, Lp.enorm_def, eLpNorm_congr_ae ha]

private lemma pointRegular (R : InhomogeneousResolution 0) {s : ℝ} (hs : 0 < s)
    (T : Tempered.Distribution 0) (h : T ∈ InhomogeneousBesov R s p p) :
    ∃ f : EuclideanLp 0 p, Tempered.regularLp f = T := by
  obtain ⟨g, _, _, _, _, hg, _⟩ :=
    FourierAN06.Scales.regular_reconstruction R (p := p) hs hp.out T h
  exact ⟨_, hg⟩

private lemma pointSemi (hf : p < ∞) (s : ℝ) (f : EuclideanLp 0 p) :
    seminorm univ s p f = 0 := by
  have he : energy univ s p f = 0 := by
    have h (x y : Domain 0) : (x = y) ↔ True := iff_true_intro (Subsingleton.elim x y)
    simp [energy, h]
  rw [seminorm, he, ENNReal.zero_rpow_of_pos (one_div_pos.mpr
    (ENNReal.toReal_pos (zero_lt_one.trans_le hp.out).ne' hf.ne))]

private lemma pointGagliardo : Point.equivalenceType := by
  intro R s p hp hf hs _
  constructor
  · refine ⟨1,1,by simp,by simp,by simp,by simp,fun f => ?_⟩
    have e := pointNorm R s f
    unfold normB at e
    simp [pointSemi hf, e]
  intro T
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := pointRegular R hs T h
    exact ⟨f,rfl,by simp [pointSemi hf],fun g hg => AN06.Fourier.Tempered.regularLp_injective hg⟩
  · rintro ⟨f,rfl,_⟩
    change normB R s f < ∞
    simp [pointNorm]

private lemma pointDerivatives : Point.derivativesType := by
  intro R s p hp hf hs r
  obtain ⟨B,hB,hb⟩ := upper R s hs p r
  have ha (f : EuclideanLp 0 p) : normB R (s+r) f ≤ derivativeNorm R s r f := by
    rw [pointNorm]
    exact le_self_add
  constructor
  · refine ⟨1+B, by positivity, ENNReal.add_lt_top.mpr ⟨by simp,hB⟩, fun f => ?_⟩
    rw [add_mul, one_mul]
    exact ⟨(ha f).trans le_self_add, (hb f).trans (mul_le_mul_left le_add_self _)⟩
  intro T
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := pointRegular R (by positivity : 0 < s + r) T h
    exact ⟨f,rfl,(hb f).trans_lt (ENNReal.mul_lt_top hB h)⟩
  · rintro ⟨f,rfl,h⟩
    exact (ha f).trans_lt h

open Specs.FourierAN06.Scales.HigherDifference (translate difference modulus weightedModulus continuousNorm)

private lemma pointContinuous (m : ℕ) (hm : m ≠ 0) (s : ℝ) (f : EuclideanLp 0 p) :
    continuousNorm m s p f = ‖f‖ₑ := by
  have ht (h : Euclidean 0) : translate (p := p) h = 1 := by
    apply LinearMap.ext
    intro g
    apply Lp.ext
    refine (FourierAN06.Scales.HigherDifference.translate_ae h g).trans ?_
    simp [Subsingleton.elim h 0]
  have hw : weightedModulus m s f = 0 := by
    funext t
    simp [weightedModulus, modulus, difference, ht, zero_pow hm]
  simp [continuousNorm, hw]

private lemma pointDifferences : Point.diagonalDifferencesType := by
  intro R s p hp hf m hs hm
  have h : m ≠ 0 := by rintro rfl; simp at hm; linarith
  constructor
  · refine ⟨1,1,by simp,by simp,by simp,by simp,fun f => ?_⟩
    have e := pointNorm R s f
    unfold normB at e
    simp [pointContinuous m h, e]
  intro T
  constructor
  · intro hT
    obtain ⟨f,rfl⟩ := pointRegular R hs T hT
    exact ⟨f,rfl,by simp [pointContinuous m h],fun g hg => AN06.Fourier.Tempered.regularLp_injective hg⟩
  · rintro ⟨f,rfl,_⟩
    change normB R s f < ∞
    simp [pointNorm]

omit hp in
private lemma smoothScalar (a : Transition 0) :
    ∃ c : ℂ, ∀ f : EuclideanLp 0 p, ⇑(c • f) =ᵐ[volume] a.localize f := by
  refine ⟨a.change.source.indicator a.cutoff 0, fun f => (Lp.coeFn_smul _ f).trans ?_⟩
  apply Eventually.of_forall
  intro x
  rw [Subsingleton.elim x 0]
  by_cases h : (0 : Euclidean 0) ∈ a.change.source
  · simp [Transition.localize, h, Subsingleton.elim (a.change 0) 0]
  · simp [Transition.localize, h]

omit hp in
private lemma lipScalar (a : Chart 0) :
    ∃ c : ℂ, ∀ f : EuclideanLp 0 p, ⇑(c • f) =ᵐ[volume] a.localize f := by
  refine ⟨a.G.indicator a.φ 0, fun f => (Lp.coeFn_smul _ f).trans ?_⟩
  apply Eventually.of_forall
  intro x
  rw [Subsingleton.elim x 0]
  by_cases h : (0 : Euclidean 0) ∈ a.G
  · have e : (a.change ⟨0,h⟩ : Euclidean 0) = 0 := Subsingleton.elim _ _
    simp [Chart.localize, Pullback.raw, h, e]
  · simp [Chart.localize, h]

private lemma pointBounded : Point.boundedType := by
  intro R s p hp _ _ a
  obtain ⟨c,hc⟩ := smoothScalar (p := p) a
  refine ⟨c • ContinuousLinearMap.id ℂ (EuclideanLp 0 p), hc, ‖c‖ₑ, by simp, fun f => ?_⟩
  change normB R s (c • f) ≤ _
  simp [pointNorm, enorm_smul]

private lemma pointLocalized : Point.localizedType := by
  intro R s p hp _ _ _ a
  obtain ⟨c,hc⟩ := lipScalar (p := p) a
  exact ⟨‖c‖ₑ, by simp, fun f _ => ⟨c • f,hc f,by simp [pointNorm, enorm_smul]⟩⟩

private lemma pointCompare (R : InhomogeneousResolution 0) (s : ℝ)
    {ι κ A : Type} [Fintype ι] [Fintype κ]
    (loc : A → (Euclidean 0 → ℂ) → Euclidean 0 → ℂ)
    (scalar : ∀ a, ∃ c : ℂ, ∀ f : EuclideanLp 0 p, ⇑(c • f) =ᵐ[volume] loc a f)
    (a : κ → ι → A) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (f : ι → EuclideanLp 0 p) (g : κ → EuclideanLp 0 p),
      (∀ k, ⇑(g k) =ᵐ[volume] fun x => ∑ i, loc (a k i) (f i) x) →
      (∑ k, normB R s (g k)) ≤ C * ∑ i, normB R s (f i) := by
  classical
  choose c hc using scalar
  refine ⟨∑ k, ∑ i, ‖c (a k i)‖ₑ, ENNReal.sum_lt_top.mpr fun k _ =>
    ENNReal.sum_lt_top.mpr fun i _ => by simp, fun f g hg => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  let u := fun i => c (a k i) • f i
  have he : g k = ∑ i, u i := by
    apply Lp.ext
    refine (hg k).trans (EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum _ _).symm)
    filter_upwards [ae_all_iff.mpr (fun i => hc (a k i) (f i))] with x hx
    exact Finset.sum_congr rfl fun i _ => (hx i).symm
  rw [he, Finset.sum_mul]
  refine (BesovCharts.norm_sum_bound R s u).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [show u i = c (a k i) • f i from rfl, pointNorm, enorm_smul, ← pointNorm R s (f i)]
  exact mul_le_mul_right (Finset.single_le_sum (f := fun i => normB R s (f i))
    (fun _ _ => zero_le) (Finset.mem_univ i)) _

private lemma pointAtlas : Point.atlasType := by
  intro R s p hp _ _ ι κ _ _ a b
  obtain ⟨A,hA,ha⟩ := pointCompare R s Transition.localize (smoothScalar (p := p)) a
  obtain ⟨B,hB,hb⟩ := pointCompare R s Transition.localize (smoothScalar (p := p)) b
  exact ⟨A+B, ENNReal.add_lt_top.mpr ⟨hA,hB⟩, fun f g h k =>
    ⟨(ha f g h).trans (mul_le_mul_left le_self_add _),
     (hb g f k).trans (mul_le_mul_left le_add_self _)⟩⟩

private lemma pointLipAtlas : Point.lipAtlasType := by
  intro R s p hp _ _ _ ι κ _ _ a b
  obtain ⟨A,hA,ha⟩ := pointCompare R s Chart.localize (lipScalar (p := p)) a
  obtain ⟨B,hB,hb⟩ := pointCompare R s Chart.localize (lipScalar (p := p)) b
  exact ⟨A+B, ENNReal.add_lt_top.mpr ⟨hA,hB⟩, fun f g h k =>
    ⟨(ha f g h).trans (mul_le_mul_left le_self_add _),
     (hb g f k).trans (mul_le_mul_left le_add_self _)⟩⟩

theorem pointDescriptions : pointDescriptionsType :=
  ⟨pointGagliardo, pointDerivatives, pointDifferences, pointBounded, pointAtlas,
    pointLocalized, pointLipAtlas⟩

end JointAnalysis.AN11.C05_03
