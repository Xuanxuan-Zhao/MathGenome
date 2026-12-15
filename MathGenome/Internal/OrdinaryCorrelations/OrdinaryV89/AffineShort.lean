import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineShort
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineBlockMixed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate

namespace OrdinaryV89.AffineShort

open LocalUniformity (CubeVertex finiteAverage)
open LocalUniformity.CubeSpec
open AffineFieldsSpec AffineModelSpec AffineRecords CodingModelSpec

open private invariant_le prefix_ac prefix_integral_shift shiftAt_add
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private norm_conjugateAt from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs

noncomputable section

variable {k : ℕ} {v : Factors k} (A : Model v) (t : Cutoff) (j : Fin k)

private abbrev X (i : ℤ) (y : PositiveRecord k) : ℂ :=
  centralReading j (shiftAt A i y).val

private abbrev Z (i : ℤ) (y : PositiveRecord k) : ℂ :=
  shiftedProjectedReading A j i y

private theorem projected_invariant :
    Measurable[dilationInvariant A] (projectedReading A j) :=
  (AffineReference.projectedReading_properties A j).1.mono
    (AffineReference.testField_le_dilationInvariant A) le_rfl

private theorem shifted_reading {F : PositiveRecord k → ℂ}
    (hF : Measurable[dilationInvariant A] F)
    (hb : ∀ᵐ y ∂reference A, ‖F y‖ ≤ 1) :
    (∀ i, AEMeasurable (fun y => F (shiftAt A i y)) (A.prefixModel.M t)) ∧
    ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖F (shiftAt A i y)‖ ≤ 1 := by
  refine ⟨fun i => ?_, ae_all_iff.mpr fun i => ?_⟩
  · exact (((show NullMeasurable F (reference A) from
      hF.mono (invariant_le A) le_rfl).aemeasurable).comp_quasiMeasurePreserving
      (AffineReference.shift_nonsingular A i).quasiMeasurePreserving).mono_ac (prefix_ac A t)
  · have hshift : ∀ᵐ y ∂reference A, ‖F (shiftAt A i y)‖ ≤ 1 :=
      (AffineReference.shift_nonsingular A i).quasiMeasurePreserving.ae
        (p := fun y => ‖F y‖ ≤ 1) hb
    exact (prefix_ac A t).ae_le hshift

private def otherVertices {s : ℕ} (f : IntegerSequence) (c : CubeTuple s) : ℂ :=
  ∏ ω ∈ Finset.univ.erase (∅ : CubeVertex s), conjugateAt ω (f (position c.1 c.2 ω))

private def cubeTerm {s : ℕ} (x f : IntegerSequence) (c : CubeTuple s) : ℂ :=
  x c.1 * otherVertices f c

private theorem corner_eq_term {s : ℕ} (f : IntegerSequence) (c : CubeTuple s) :
    cornerProduct (fun _ => f) c.1 c.2 = cubeTerm f f c := by
  classical
  unfold cornerProduct cubeTerm otherVertices
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (∅ : CubeVertex s))]
  rw [show position c.1 c.2 (∅ : CubeVertex s) = c.1 by simp [position]]
  simp only [conjugateAt, Finset.card_empty, Even.zero, ite_true]

private theorem aemeasurable_conjugateAt {s : ℕ} {μ : Measure (PositiveRecord k)}
    {f : PositiveRecord k → ℂ} (h : AEMeasurable f μ) (ω : CubeVertex s) :
    AEMeasurable (fun y => conjugateAt ω (f y)) μ := by
  unfold conjugateAt
  split
  · exact h
  · exact Complex.continuous_conj.measurable.comp_aemeasurable h

private theorem cubeTerm_measurable {s : ℕ} {μ : Measure (PositiveRecord k)}
    {x f : ℤ → PositiveRecord k → ℂ} (hx : ∀ i, AEMeasurable (x i) μ)
    (hf : ∀ i, AEMeasurable (f i) μ) (c : CubeTuple s) :
    AEMeasurable (fun y => cubeTerm (fun i => x i y) (fun i => f i y) c) μ :=
  (hx c.1).mul <| Finset.aemeasurable_fun_prod _ fun ω _ =>
    aemeasurable_conjugateAt (hf (position c.1 c.2 ω)) ω

private theorem cubeTerm_bound {s : ℕ} {x f : IntegerSequence}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hf : ∀ i, ‖f i‖ ≤ 1) (c : CubeTuple s) :
    ‖cubeTerm x f c‖ ≤ 1 := by
  rw [cubeTerm, norm_mul, otherVertices, Complex.norm_prod]
  have hprod : (∏ ω ∈ Finset.univ.erase (∅ : CubeVertex s),
      ‖conjugateAt ω (f (position c.1 c.2 ω))‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => by
      rw [norm_conjugateAt]
      exact hf _
  simpa using mul_le_mul (hx _) hprod (by positivity) (by norm_num)

private theorem cubeTerm_integrable {s : ℕ} {μ : Measure (PositiveRecord k)} [IsFiniteMeasure μ]
    {x f : ℤ → PositiveRecord k → ℂ} (hx : ∀ i, AEMeasurable (x i) μ)
    (hf : ∀ i, AEMeasurable (f i) μ)
    (hxb : ∀ᵐ y ∂μ, ∀ i, ‖x i y‖ ≤ 1) (hfb : ∀ᵐ y ∂μ, ∀ i, ‖f i y‖ ≤ 1)
    (c : CubeTuple s) :
    Integrable (fun y => cubeTerm (fun i => x i y) (fun i => f i y) c) μ := by
  refine Integrable.of_bound (cubeTerm_measurable hx hf c).aestronglyMeasurable 1 ?_
  filter_upwards [hxb, hfb] with y hy hz using cubeTerm_bound hy hz c

/-- After translation by the base, every factor indexed by a nonempty vertex is
a valid test reading, even when two such factors have the same shift. -/
private theorem replace_base {s n : ℕ} (c : CubeTuple s) (hc : c ∈ cubes s n)
    (hgood : c ∉ AffineCubeCounts.baseCollisions s n)
    (hx : Integrable (fun y => cubeTerm (fun i => X A j i y) (fun i => Z A j i y) c)
      (A.prefixModel.M t))
    (hz : Integrable (fun y => cubeTerm (fun i => Z A j i y) (fun i => Z A j i y) c)
      (A.prefixModel.M t)) :
    (∫ y, cubeTerm (fun i => X A j i y) (fun i => Z A j i y) c ∂A.prefixModel.M t) =
    ∫ y, cubeTerm (fun i => Z A j i y) (fun i => Z A j i y) c ∂A.prefixModel.M t := by
  classical
  let V := {ω : CubeVertex s // ω ≠ ∅}
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let F (y : PositiveRecord k) : ℂ :=
    ∏ ω : V, conjugateAt ω.val (projectedReading A j (shiftAt A (position 0 c.2 ω.val) y))
  have hF : IsTest A F := by
    refine ⟨_, fun r => position 0 c.2 (e r).val,
      fun r y => conjugateAt (e r).val (projectedReading A j y), fun _ => 1,
      fun r hr => ?_, ?_, measurable_const, ⟨1, fun _ => by simp⟩, ae_of_all _ fun y => ?_⟩
    · apply hgood
      refine Finset.mem_filter.mpr ⟨hc, (e r).val, (e r).property, ?_⟩
      simp [position, show (∑ i ∈ (e r).val, c.2 i) = 0 from by simpa [position] using hr]
    · intro r
      refine ⟨?_, 1, ?_⟩
      · by_cases he : Even (e r).val.card
        · simpa only [conjugateAt, ite_eq_left he] using projected_invariant A j
        · simp only [conjugateAt, ite_eq_right he]
          exact Complex.continuous_conj.measurable.comp (projected_invariant A j)
      · simpa only [norm_conjugateAt] using (AffineReference.projectedReading_properties A j).2.1
    · simpa only [one_mul] using (e.prod_comp
        (fun ω : V => conjugateAt ω.val
          (projectedReading A j (shiftAt A (position 0 c.2 ω.val) y)))).symm
  have hprod (y : PositiveRecord k) :
      otherVertices (fun i => Z A j i y) c = F (shiftAt A c.1 y) := by
    unfold otherVertices F
    rw [Finset.prod_subtype (p := fun ω : CubeVertex s => ω ≠ ∅) _ (fun ω => by simp)]
    apply Finset.prod_congr rfl
    intro ω _
    change conjugateAt ω.val (projectedReading A j (shiftAt A (position c.1 c.2 ω.val) y)) = _
    rw [shiftAt_add]
    simp [position, add_comm]
  apply sub_eq_zero.mp
  rw [← integral_sub hx hz]
  simp only [cubeTerm, hprod, ← sub_mul]
  exact (prefix_integral_shift A t c.1
    (fun y => (centralReading j y.val - projectedReading A j y) * F y)).trans
      (AffineReplace.replacement A t j F hF)

private def cubeMean (s n : ℕ) (x f : IntegerSequence) : ℂ :=
  (∑ c ∈ cubes s n, cubeTerm x f c) / ((cubes s n).card : ℂ)

private theorem intervalCube_eq (s n : ℕ) (f : IntegerSequence) :
    intervalCubeMean (j := s) (blockInterval n) (fun _ => f) = cubeMean s n f f := by
  simp only [intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card,
    corner_eq_term, cubeMean, cubes]

private theorem cubeMean_integrable {μ : Measure (PositiveRecord k)} {s n : ℕ}
    {x f : ℤ → PositiveRecord k → ℂ}
    (h : ∀ c : CubeTuple s, Integrable (fun y => cubeTerm (fun i => x i y) (fun i => f i y) c) μ) :
    Integrable (fun y => cubeMean s n (fun i => x i y) (fun i => f i y)) μ := by
  simpa only [cubeMean, div_eq_mul_inv, mul_comm] using
    (integrable_finsetSum (cubes s n) (fun c _ => h c)).const_mul
      (((cubes s n).card : ℂ)⁻¹)

private theorem integral_cubeMean {μ : Measure (PositiveRecord k)} {s n : ℕ}
    {x f : ℤ → PositiveRecord k → ℂ}
    (h : ∀ c : CubeTuple s, Integrable (fun y => cubeTerm (fun i => x i y) (fun i => f i y) c) μ) :
    (∫ y, cubeMean s n (fun i => x i y) (fun i => f i y) ∂μ) =
      (∑ c ∈ cubes s n, ∫ y, cubeTerm (fun i => x i y) (fun i => f i y) c ∂μ) /
        ((cubes s n).card : ℂ) := by
  unfold cubeMean
  rw [integral_div, integral_finsetSum _ fun c _ => h c]

private theorem cubeMean_re_integral {μ : Measure (PositiveRecord k)} {s n : ℕ}
    {x f : ℤ → PositiveRecord k → ℂ}
    (h : ∀ c : CubeTuple s, Integrable (fun y => cubeTerm (fun i => x i y) (fun i => f i y) c) μ) :
    (∫ y, (cubeMean s n (fun i => x i y) (fun i => f i y)).re ∂μ) =
      (∑ c ∈ cubes s n, (∫ y, cubeTerm (fun i => x i y) (fun i => f i y) c ∂μ).re) /
        ((cubes s n).card : ℝ) := by
  calc
    _ = (∫ y, cubeMean s n (fun i => x i y) (fun i => f i y) ∂μ).re :=
      Complex.reCLM.integral_comp_comm (cubeMean_integrable (n := n) h)
    _ = _ := by
      rw [integral_cubeMean h, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]

/-- A base collision costs at most two in the difference of the two cube integrals. -/
private theorem integral_base_error {s n : ℕ}
    (hxm : ∀ i, AEMeasurable (X A j i) (A.prefixModel.M t))
    (hzm : ∀ i, AEMeasurable (Z A j i) (A.prefixModel.M t))
    (hxb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖X A j i y‖ ≤ 1)
    (hzb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖Z A j i y‖ ≤ 1) :
    (∫ y, (cubeMean s n (fun i => Z A j i y) (fun i => Z A j i y)).re ∂A.prefixModel.M t) ≤
    (∫ y, (cubeMean s n (fun i => X A j i y) (fun i => Z A j i y)).re ∂A.prefixModel.M t) +
      2 * ((AffineCubeCounts.baseCollisions s n).card : ℝ) / ((cubes s n).card : ℝ) := by
  classical
  let _ := A.prefixModel.probability t
  rw [cubeMean_re_integral (cubeTerm_integrable hzm hzm hzb hzb),
    cubeMean_re_integral (cubeTerm_integrable hxm hzm hxb hzb), ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let S := AffineCubeCounts.baseCollisions s n
  have hsum : (∑ c ∈ cubes s n, if c ∈ S then (2 : ℝ) else 0) = 2 * (S.card : ℝ) := by
    rw [← Finset.sum_filter]
    -- Every base collision belongs to the original cube set.
    rw [show (cubes s n).filter (fun c => c ∈ S) = S by
      ext c
      exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩]
    simp [mul_comm]
  rw [← hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c hc
  by_cases h : c ∈ S
  · rw [ite_eq_left h]
    have hb {x : ℤ → PositiveRecord k → ℂ}
        (hx : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖x i y‖ ≤ 1) :
        ‖∫ y, cubeTerm (fun i => x i y) (fun i => Z A j i y) c ∂A.prefixModel.M t‖ ≤ 1 := by
      simpa using (norm_integral_le_of_norm_le_const (μ := A.prefixModel.M t) (C := 1)
        (by filter_upwards [hx, hzb] with y hy hz using cubeTerm_bound hy hz c))
    have hz := (Complex.abs_re_le_norm _).trans (hb hzb)
    have hx := (Complex.abs_re_le_norm _).trans (hb hxb)
    linarith [(abs_le.mp hz).2, (abs_le.mp hx).1]
  · rw [ite_eq_right h, add_zero, replace_base A t j c hc h
      (cubeTerm_integrable hxm hzm hxb hzb c) (cubeTerm_integrable hzm hzm hzb hzb c)]

private theorem shifted_gowers_integrable {s m : ℕ} (hs : 0 < s)
    (hxm : ∀ i, AEMeasurable (X A j i) (A.prefixModel.M t))
    (hxb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖X A j i y‖ ≤ 1) (b : ℤ) :
    Integrable (fun y => blockGowers s m (fun i => X A j (b + i) y)) (A.prefixModel.M t) := by
  let _ := A.prefixModel.probability t
  refine Integrable.of_bound ?_ 1 ?_
  · have h₁ := cubeMean_integrable (s := s) (n := m)
      (cubeTerm_integrable (fun i => hxm (b + i)) (fun i => hxm (b + i))
        (hxb.mono fun _ h i => h (b + i)) (hxb.mono fun _ h i => h (b + i)))
    simp only [blockGowers, intervalGowers, intervalCube_eq]
    exact ((Real.continuous_rpow_const (q := (2 ^ s : ℝ)⁻¹)).measurable.comp_aemeasurable
      (Complex.continuous_re.measurable.comp_aemeasurable h₁.aemeasurable)).aestronglyMeasurable
  · filter_upwards [hxb] with y hy
    have h := AffineCubeCs.intervalGowers_bounds (blockInterval m) (fun i => X A j (b + i) y)
      hs (fun i _ => hy (b + i))
    simpa [Real.norm_eq_abs, abs_of_nonneg h.1, blockGowers] using h.2

private theorem integral_shifted_gowers (s m : ℕ) (b : ℤ) :
    (∫ y, blockGowers s m (fun i => X A j (b + i) y) ∂A.prefixModel.M t) =
    ∫ y, blockGowers s m (fun i => X A j i y) ∂A.prefixModel.M t := by
  let f (y : PositiveRecord k) : ℝ := blockGowers s m (fun i => X A j i y)
  have he := prefix_integral_shift A t b (fun y => (f y : ℂ))
  simp only [integral_complex_ofReal] at he
  simpa [f, X, shiftAt_add, add_comm] using congrArg Complex.re he

private theorem integral_mixed_bound {s m n : ℕ} (hs : 0 < s) (hm : 0 < m) (hmn : m ≤ n)
    {C : ℝ} (hC : 0 < C)
    (hblock : ∀ (m n : ℕ) (x : IntegerSequence) (f : CubeVertex s → IntegerSequence),
      0 < m → m ≤ n →
      (∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ‖x i‖ ≤ 1) →
      (∀ ω : CubeVertex s, ω ≠ ∅ → ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ‖f ω i‖ ≤ 1) →
      ‖(∑ c ∈ cubes s n, x c.1 *
        ∏ ω ∈ Finset.univ.erase ∅, f ω (position c.1 c.2 ω)) /
        ((cubes s n).card : ℂ)‖ ≤
        C * ((m : ℝ) / (n : ℝ) * (∑ a ∈ Finset.range (n / m),
          blockGowers s m (fun i => x ((a : ℤ) * (m : ℤ) + i))) +
          ((n - m * (n / m) : ℕ) : ℝ) / (n : ℝ)))
    (hxm : ∀ i, AEMeasurable (X A j i) (A.prefixModel.M t))
    (hzm : ∀ i, AEMeasurable (Z A j i) (A.prefixModel.M t))
    (hxb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖X A j i y‖ ≤ 1)
    (hzb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖Z A j i y‖ ≤ 1) :
    (∫ y, (cubeMean s n (fun i => X A j i y) (fun i => Z A j i y)).re ∂A.prefixModel.M t) ≤
    C * ((∫ y, blockGowers s m (fun i => X A j i y) ∂A.prefixModel.M t) +
      (m : ℝ) / (n : ℝ)) := by
  classical
  let _ := A.prefixModel.probability t
  let μ := A.prefixModel.M t
  let G (a : ℕ) (y : PositiveRecord k) : ℝ :=
    blockGowers s m (fun i => X A j ((a : ℤ) * (m : ℤ) + i) y)
  let r := n - m * (n / m)
  have hG (a : ℕ) : Integrable (G a) μ :=
    shifted_gowers_integrable A t j hs hxm hxb _
  have hint : Integrable (fun y => ∑ a ∈ Finset.range (n / m), G a y) μ :=
    integrable_finsetSum _ fun a _ => hG a
  have hrem : r < m := by
    have he : r = n % m := by
      dsimp [r]
      have := Nat.mod_add_div n m
      omega
    rw [he]
    exact Nat.mod_lt _ hm
  have hcoef : (m : ℝ) / (n : ℝ) * ((n / m : ℕ) : ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hm.trans_le hmn), one_mul]
    exact_mod_cast Nat.mul_div_le n m
  have hnonneg : 0 ≤ ∫ y, blockGowers s m (fun i => X A j i y) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hxb] with y hy
    exact (AffineCubeCs.intervalGowers_bounds (blockInterval m) _ hs (fun i _ => hy i)).1
  calc
    _ ≤ ∫ y, C * ((m : ℝ) / (n : ℝ) * (∑ a ∈ Finset.range (n / m), G a y) +
        (r : ℝ) / (n : ℝ)) ∂μ := by
      apply integral_mono_ae
      · exact Complex.reCLM.integrable_comp
          (cubeMean_integrable (cubeTerm_integrable hxm hzm hxb hzb))
      · exact ((hint.const_mul _).add (integrable_const _)).const_mul _
      · filter_upwards [hxb, hzb] with y hy hz
        apply (Complex.re_le_norm _).trans
        exact hblock m n (fun i => X A j i y) (fun ω i => conjugateAt ω (Z A j i y))
          hm hmn (fun i _ _ => hy i) (fun ω _ i _ _ => by rw [norm_conjugateAt]; exact hz i)
    _ = C * ((m : ℝ) / (n : ℝ) *
        (((n / m : ℕ) : ℝ) * ∫ y, blockGowers s m (fun i => X A j i y) ∂μ) +
        (r : ℝ) / (n : ℝ)) := by
      rw [integral_const_mul, integral_add (hint.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, integral_finsetSum _ (fun a _ => hG a)]
      have he (a : ℕ) : (∫ y, G a y ∂μ) = ∫ y, blockGowers s m (fun i => X A j i y) ∂μ :=
        integral_shifted_gowers A t j s m _
      simp [he, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [← mul_assoc]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hcoef hnonneg)
        (div_le_div_of_nonneg_right (by exact_mod_cast hrem.le) (Nat.cast_nonneg n))

theorem short_windows : AffineShortSpec.shortWindowsStatement := by
  intro s hs
  obtain ⟨C, hC, hblock⟩ := AffineBlockMixed.norm_blockMixed_le s hs
  obtain ⟨D, hD, hcollision⟩ := AffineCubeCounts.integer_collision_bound s
  refine ⟨C + 2 * D, by positivity, ?_⟩
  intro k v A t m n hm hmn
  let j : Fin (k + 1) := 0
  have hs' : 0 < s := by omega
  let μ := A.prefixModel.M t
  obtain ⟨hxm, hxb⟩ := shifted_reading A t
    (AffineReference.centralReading_invariant A j).1
    ((AffineReference.centralReading_invariant A j).2.mono fun _ e => e.le)
  obtain ⟨hzm, hzb⟩ := shifted_reading A t (projected_invariant A j)
    (AffineReference.projectedReading_properties A j).2.1
  change (∫ y, blockGowers s n (fun i => Z A j i y) ^ (2 ^ s : ℕ) ∂μ) ≤
    (C + 2 * D) * ((∫ y, blockGowers s m (fun i => X A j i y) ∂μ) +
      (m : ℝ) / (n : ℝ))
  have hpower (y : PositiveRecord (k + 1)) :
      blockGowers s n (fun i => Z A j i y) ^ (2 ^ s : ℕ) =
        (cubeMean s n (fun i => Z A j i y) (fun i => Z A j i y)).re := by
    have h := (AffineCubeCs.intervalCube_power (blockInterval n) (fun i => Z A j i y) hs').2.2
    rw [intervalCube_eq] at h
    exact (congrArg Complex.re h).symm
  simp_rw [hpower]
  have hsub : AffineCubeCounts.baseCollisions s n ⊆ AffineCubeCounts.integerCollisions s n := by
    classical
    intro c hc
    obtain ⟨hc, ω, hne, he⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hc, fun hi => hne (hi (show
      position c.1 c.2 ω = position c.1 c.2 ∅ by simpa [position] using he))⟩
  have hratio :
      ((AffineCubeCounts.baseCollisions s n).card : ℝ) / ((cubes s n).card : ℝ) ≤
      D / (n : ℝ) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (Nat.cast_nonneg _)).trans (hcollision n (hm.trans_le hmn))
  have hnonneg : 0 ≤ ∫ y, blockGowers s m (fun i => X A j i y) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hxb] with y hy
    exact (AffineCubeCs.intervalGowers_bounds (blockInterval m) _ hs' (fun i _ => hy i)).1
  calc
    _ ≤ _ := integral_base_error A t j hxm hzm hxb hzb
    _ ≤ C * ((∫ y, blockGowers s m (fun i => X A j i y) ∂μ) +
          (m : ℝ) / (n : ℝ)) + 2 * (D / (n : ℝ)) := by
      rw [mul_div_assoc]
      exact add_le_add (integral_mixed_bound A t j hs' hm hmn hC hblock hxm hzm hxb hzb)
        (mul_le_mul_of_nonneg_left hratio (by norm_num))
    _ ≤ _ := by
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hd : D / (n : ℝ) ≤ D * ((m : ℝ) / (n : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
      nlinarith

end
end OrdinaryV89.AffineShort
