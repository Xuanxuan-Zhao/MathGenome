import Mathlib.Analysis.Normed.Module.DoubleDual
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CubeCompact
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CubePoincare
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevRestriction
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Weak
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Set
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17
open CubePoincare
open private massV from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CubePoincare
namespace CubeCompact
variable {n m : ℕ} {Ω : Opens (Domain n)} (p : Exponent)

private theorem bounded {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (w : ℕ → X) (h : ∀ f : X →L[ℝ] ℝ, Tendsto (fun j => f (w j)) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ j, ‖w j‖ ≤ C := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun j => NormedSpace.inclusionInDoubleDual ℝ X (w j))
    (fun f => by
      obtain ⟨b,hb⟩ := (h f).norm.bddAbove_range
      exact ⟨b, fun j => hb (mem_range_self j)⟩)
  exact ⟨C, fun j => (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map (w j) ▸
    (show ‖NormedSpace.inclusionInDoubleDualLi ℝ (E := X) (w j)‖ ≤ C from hC j)⟩

private theorem finiteCube (a : Domain n) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (cube a r)) :=
  ⟨by rw [massV]; finiteness⟩

private def corner (a : Domain n) (s : ℝ) {k : ℕ} (i : Fin n → Fin k) : Domain n :=
  WithLp.toLp 2 fun l => a l + (i l).val * s

private theorem partition (a : Domain n) (r : ℝ) (hr : 0 < r) (k : ℕ) (hk : 0 < k) :
    let s := r / k
    let Q := fun i : Fin n → Fin k => cube (corner a s i) s
    (∀ i, Q i ≤ cube a r) ∧ domainMeasure (cube a r) = Measure.sum (fun i => domainMeasure (Q i)) := by
  intro s Q
  have hs : 0 < s := by unfold s; positivity
  have he : (k : ℝ) * s = r := mul_div_cancel₀ _ (by positivity)
  have sub (i) : Q i ≤ cube a r := by
    intro x hx l
    have hl : a l + (i l).val * s < x l ∧ x l < a l + (i l).val * s + s := hx l
    have hi : ((i l).val : ℝ) + 1 ≤ k := by exact_mod_cast (i l).isLt
    constructor
    · exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hl.1
    · have := mul_le_mul_of_nonneg_right hi hs.le
      linarith
  refine ⟨sub, Eq.symm ?_⟩
  have dis : Pairwise (Function.onFun Disjoint (fun i => (Q i : Set (Domain n)))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    apply hij
    funext l
    have left (b c : Fin n → Fin k) (hb : x ∈ Q b) (hc : x ∈ Q c) :
        (b l).val ≤ (c l).val := by
      by_contra! h
      have h' : ((c l).val : ℝ) + 1 ≤ (b l).val := by exact_mod_cast h
      have hb' : a l + (b l).val * s < x l := (hb l).1
      have hc' : x l < a l + (c l).val * s + s := (hc l).2
      linarith [mul_le_mul_of_nonneg_right h' hs.le]
    exact Fin.ext (le_antisymm (left i j hi hj) (left j i hj hi))
  have le : Measure.sum (fun i => domainMeasure (Q i)) ≤ domainMeasure (cube a r) := by
    rw [← Measure.restrict_iUnion dis (fun i => (Q i).isOpen.measurableSet)]
    exact Measure.restrict_mono (iUnion_subset sub) le_rfl
  let := finiteCube a r
  let := isFiniteMeasure_of_le _ le
  apply Measure.eq_of_le_of_measure_univ_eq le
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, massV]
  change ∑ i : Fin n → Fin k, domainMeasure (cube (corner a s i) s) univ = _
  simp only [massV, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), he]

private lemma p0 : p.ennreal ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p.ennreal)).ne'
private lemma pt : p.ennreal ≠ ∞ := ENNReal.ofReal_ne_top

private def intL (V : Opens (Domain n)) [IsFiniteMeasure (domainMeasure V)] (m : ℕ) :
    ValueLp V m p →L[ℝ] VariationalNotes.Sobolev.Vector m := by
  let μ := domainMeasure V
  have hi (u : ValueLp V m p) : Integrable u μ := (Lp.memLp u).integrable Fact.out
  let L : ValueLp V m p →ₗ[ℝ] VariationalNotes.Sobolev.Vector m :=
    { toFun := fun u => ∫ x, u x ∂μ
      map_add' := fun u v => (integral_congr_ae (Lp.coeFn_add u v)).trans (integral_add (hi u) (hi v))
      map_smul' := fun c u => (integral_congr_ae (Lp.coeFn_smul c u)).trans (integral_smul c _) }
  refine L.mkContinuous (μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.ennreal.toReal)).toReal fun u => ?_
  have hu := Lp.aestronglyMeasurable u
  refine (norm_integral_le_integral_norm (μ := μ) u).trans ?_
  rw [integral_norm_eq_lintegral_enorm hu, ← eLpNorm_one_eq_lintegral_enorm hu,
    Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono _ (eLpNorm_le_eLpNorm_mul_rpow_measure_univ Fact.out hu)
  apply ENNReal.mul_ne_top (Lp.memLp u).eLpNorm_ne_top
  apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top _ _)
  simp only [ENNReal.toReal_one, div_one, Exponent.toReal, sub_nonneg]
  exact (div_le_iff₀ p.pos).mpr (by simpa using p.one_le)

private theorem mean_zero (V : Opens (Domain n)) [IsFiniteMeasure (domainMeasure V)]
    (w : ℕ → W1p Ω m p) (hw : ∀ f : W1p Ω m p →L[ℝ] ℝ, Tendsto (fun j => f (w j)) atTop (𝓝 0))
    (R : W1p Ω m p →L[ℝ] W1p V m p) :
    Tendsto (fun j => eLpNorm (fun _ => average (domainMeasure V) (value V m p (R (w j))))
      p.ennreal (domainMeasure V)) atTop (𝓝 0) := by
  let L := (intL p V m).comp ((value V m p).comp R)
  have h : Tendsto (fun j => L (w j)) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => WithLp.ofLp (L (w j))) atTop
        (𝓝 (WithLp.ofLp (0 : VariationalNotes.Sobolev.Vector m))) :=
      tendsto_pi_nhds.mpr (fun i => hw ((PiLp.proj 2 _ i).comp L))
    exact ((PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).symm.continuous.tendsto _).comp ht
  let μ := domainMeasure V
  have h' := (h.const_smul (μ.real univ)⁻¹).enorm
  have h'' := ENNReal.Tendsto.mul_const (b := μ univ ^ (1 / p.ennreal.toReal)) h'
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)))
  simp only [eLpNorm_const' _ (p0 p) (pt p), average_eq]
  simp only [smul_zero, enorm_zero, zero_mul] at h''
  exact h''

private lemma pow_norm {E : Type} [NormedAddCommGroup E] {μ : Measure (Domain n)}
    {f : Domain n → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p.ennreal μ ^ p.real = ∫⁻ x, ‖f x‖ₑ ^ p.real ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p0 p) (pt p) hf, p.toReal,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ p.pos.ne', ENNReal.rpow_one]

private lemma power_bound {x y z c : ℝ≥0∞} (h : x ≤ c * y + z) :
    x ^ p.real ≤ (2 * c) ^ p.real * y ^ p.real + (2 * z) ^ p.real := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, mul_assoc]
  rcases le_total (c * y) z with hl|hl
  · exact le_add_left ((ENNReal.rpow_le_rpow_iff p.pos).mpr
      (h.trans (by rw [two_mul]; exact add_le_add hl le_rfl)))
  · exact le_add_right ((ENNReal.rpow_le_rpow_iff p.pos).mpr
      (h.trans (by rw [two_mul]; exact add_le_add le_rfl hl)))

private theorem cell (w : ℕ → W1p Ω m p)
    (hw : ∀ f : W1p Ω m p →L[ℝ] ℝ, Tendsto (fun j => f (w j)) atTop (𝓝 0))
    (b : Domain n) (s : ℝ) (hs : 0 < s) (hb : cube b s ≤ Ω) :
    ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ j,
      (∫⁻ x, ‖value Ω m p (w j) x‖ₑ ^ p.real ∂domainMeasure (cube b s)) ≤
        (2 * ENNReal.ofReal (n * s)) ^ p.real *
          (∫⁻ x, ‖gradient Ω m p (w j) x‖ₑ ^ p.real ∂domainMeasure (cube b s)) + e j := by
  let V := cube b s
  let μ := domainMeasure V
  let := finiteCube b s
  obtain ⟨R,hv,hg,_⟩ := SobolevRestriction.exists_restriction (m := m) hb p
  let f := fun j => value V m p (R (w j))
  let A := fun j => average μ (f j)
  let z := fun j => eLpNorm (fun _ => A j) p.ennreal μ
  refine ⟨fun j => (2 * z j) ^ p.real, ?_, fun j => ?_⟩
  · have hz : Tendsto z atTop (𝓝 0) := mean_zero p V w hw R
    have ht := (ENNReal.Tendsto.const_mul (a := 2) hz (by simp)).ennrpow_const p.real
    simpa only [mul_zero, ENNReal.zero_rpow_of_pos p.pos] using ht
  · have hμ : μ ≤ domainMeasure Ω := Measure.restrict_mono hb le_rfl
    rw [← pow_norm p ((Lp.aestronglyMeasurable _).mono_measure hμ),
      ← pow_norm p ((Lp.aestronglyMeasurable _).mono_measure hμ),
      ← eLpNorm_congr_ae (hv (w j)), ← eLpNorm_congr_ae (hg (w j))]
    apply power_bound
    have hd : (⇑(f j)) = (fun x => f j x - A j) + (fun _ => A j) := by
      ext x; simp
    calc
      eLpNorm (f j) p.ennreal μ ≤ eLpNorm (fun x => f j x - A j) p.ennreal μ + z j := by
        conv_lhs => rw [hd]
        exact eLpNorm_add_le Fact.out
      _ ≤ _ := add_le_add (poincare b s hs p (R (w j))) le_rfl

private theorem grid (w : ℕ → W1p Ω m p)
    (hw : ∀ f : W1p Ω m p →L[ℝ] ℝ, Tendsto (fun j => f (w j)) atTop (𝓝 0))
    (a : Domain n) (r : ℝ) (hr : 0 < r) (ha : cube a r ≤ Ω)
    (k : ℕ) (hk : 0 < k) :
    ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ j,
      eLpNorm (value Ω m p (w j)) p.ennreal (domainMeasure (cube a r)) ^ p.real ≤
        (2 * ENNReal.ofReal (n * (r / k))) ^ p.real *
          ‖gradient Ω m p (w j)‖ₑ ^ p.real + e j := by
  obtain ⟨sub, eq⟩ := partition a r hr k hk
  choose e he hb using fun i : Fin n → Fin k =>
    cell p w hw (corner a (r / k) i) (r / k) (by positivity) ((sub i).trans ha)
  refine ⟨fun j => ∑ i, e i j, ?_, fun j => ?_⟩
  · simpa using tendsto_finsetSum Finset.univ (fun i _ => he i)
  · have hμ : domainMeasure (cube a r) ≤ domainMeasure Ω := Measure.restrict_mono ha le_rfl
    let g := gradient Ω m p (w j)
    have hg : eLpNorm g p.ennreal (domainMeasure (cube a r)) ≤ ‖g‖ₑ := by
      rw [Lp.enorm_def]
      exact eLpNorm_mono_measure _ hμ
    refine le_trans ?_ (add_le_add (mul_le_mul_right
      ((ENNReal.rpow_le_rpow_iff p.pos).mpr hg) _) le_rfl)
    rw [pow_norm p ((Lp.aestronglyMeasurable _).mono_measure hμ),
      pow_norm p ((Lp.aestronglyMeasurable _).mono_measure hμ), eq,
      lintegral_sum_measure, lintegral_sum_measure, tsum_fintype, tsum_fintype,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hb i j)

private theorem strong_zero (w : ℕ → W1p Ω m p)
    (hw : ∀ f : W1p Ω m p →L[ℝ] ℝ, Tendsto (fun j => f (w j)) atTop (𝓝 0))
    (a : Domain n) (r : ℝ) (hr : 0 < r) (ha : cube a r ≤ Ω) :
    Tendsto (fun j => eLpNorm (value Ω m p (w j)) p.ennreal (domainMeasure (cube a r)))
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := bounded (fun j => gradient Ω m p (w j))
    (fun f => hw (f.comp (gradient Ω m p)))
  let B := ENNReal.ofReal C ^ p.real
  have hB : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun k : ℕ => (2 * ENNReal.ofReal (n * (r / k))) ^ p.real * B)
      atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => r / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hu := ENNReal.tendsto_ofReal (ht.const_mul (n : ℝ))
    have hv := ENNReal.Tendsto.const_mul (a := 2) hu (Or.inr (by simp))
    simpa [ENNReal.zero_rpow_of_pos p.pos] using
      ENNReal.Tendsto.mul_const (hv.ennrpow_const p.real) (Or.inr hB)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hp : 0 < ε ^ p.real := ENNReal.rpow_pos_of_nonneg hε p.pos.le
  obtain ⟨k,hk,hlt⟩ := ((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds hp))).exists
  obtain ⟨e,he,h⟩ := grid p w hw a r hr ha k hk
  have ht := he.const_add ((2 * ENNReal.ofReal (n * (r / k))) ^ p.real * B)
  rw [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hlt)] with j hj
  apply (ENNReal.rpow_le_rpow_iff p.pos).mp
  have hb : ‖gradient Ω m p (w j)‖ₑ ^ p.real ≤ B := by
    apply (ENNReal.rpow_le_rpow_iff p.pos).mpr
    rw [Lp.enorm_def, ← ENNReal.ofReal_toReal (Lp.memLp (gradient Ω m p (w j))).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hC j)
  exact (h j).trans ((add_le_add (mul_le_mul_right hb _) le_rfl).trans hj.le)

end CubeCompact

theorem cubeCompact : Specs.cubeCompact := by
  intro n m Ω p u v hu a r hr ha
  let w := fun j => u j - v
  have hw (f : W1p Ω m p →L[ℝ] ℝ) : Tendsto (fun j => f (w j)) atTop (𝓝 0) := by
    simpa only [w, map_sub, sub_self] using ((weakTendsto_iff u v).mp hu f).sub_const (f v)
  apply (CubeCompact.strong_zero p w hw a r hr ha).congr'
  have hμ : domainMeasure (cube a r) ≤ domainMeasure Ω := Measure.restrict_mono ha le_rfl
  filter_upwards with j
  simp only [w, map_sub]
  exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).filter_mono (ae_mono hμ))

end FourVolumeAnalysis.AN17
