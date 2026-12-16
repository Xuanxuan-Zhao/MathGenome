import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredShort
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredProjection
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShort
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ShiftLimits.Mixing.CentredShort

open OrdinaryV89
open OrdinaryV89.AffineFieldsSpec (IsTest reference dilationInvariant shiftAt)
open OrdinaryV89.AffineRecords (PositiveRecord)
open OrdinaryV89.CodingModelSpec (Cutoff)
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position conjugateAt intervalGowers)
open VaryingRecordsSpec (Model)
open CentredProjectionSpec (removePhase)

open private prefix_integral_shift shiftAt_add shiftAt_zero
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private norm_conjugateAt
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
open private shifted_reading otherVertices cubeTerm cubeTerm_bound cubeTerm_integrable
  cubeMean cubeMean_integrable cubeMean_re_integral intervalCube_eq
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShort

noncomputable section

variable {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (t : Cutoff)

private abbrev Word (F : PositiveRecord k → ℂ) (i : ℤ) (y : PositiveRecord k) :=
  F (shiftAt A i y)

/-- Products at the nonempty vertices become tests after recentering at the base. -/
private theorem recentered_test {s n : ℕ} {Z : PositiveRecord k → ℂ}
    (hZ : Measurable[dilationInvariant A] Z) (hb : ∀ᵐ y ∂reference A, ‖Z y‖ ≤ 1)
    {c : CubeTuple s} (hc : c ∈ cubes s n) (hg : c ∉ AffineCubeCounts.baseCollisions s n) :
    ∃ F, IsTest A F ∧ ∀ y, otherVertices (fun i => Word A Z i y) c = F (shiftAt A c.1 y) := by
  classical
  let V := {ω : CubeVertex s // ω ≠ ∅}
  let e := (Fintype.equivFin V).symm
  let F (y : PositiveRecord k) : ℂ :=
    ∏ ω : V, conjugateAt ω.val (Word A Z (position 0 c.2 ω.val) y)
  refine ⟨F, ?_, ?_⟩
  · refine ⟨_, fun r => position 0 c.2 (e r).val,
      fun r y => conjugateAt (e r).val (Z y), fun _ => 1, ?_, ?_,
      measurable_const, ⟨1, by simp⟩, ae_of_all _ fun y => ?_⟩
    · intro r hr
      exact hg (Finset.mem_filter.mpr ⟨hc, (e r).val, (e r).property, by simpa [position] using hr⟩)
    · intro r
      refine ⟨?_, 1, by simpa only [norm_conjugateAt] using hb⟩
      by_cases he : Even (e r).val.card
      · simpa only [conjugateAt, ite_eq_left he] using hZ
      · simp only [conjugateAt, ite_eq_right he]
        change Measurable[dilationInvariant A] (fun y => conj (Z y))
        exact Complex.continuous_conj.measurable.comp hZ
    · simpa only [one_mul] using (e.prod_comp
        (fun ω : V => conjugateAt ω.val (Word A Z (position 0 c.2 ω.val) y))).symm
  · intro y
    unfold otherVertices F
    rw [Finset.prod_subtype (p := fun ω : CubeVertex s => ω ≠ ∅) _ (fun ω => by simp)]
    apply Finset.prod_congr rfl
    intro ω _
    simp [Word, shiftAt_add, position, add_comm]

private theorem replace_base {s n : ℕ} {X Z : PositiveRecord k → ℂ}
    (hZ : Measurable[dilationInvariant A] Z) (hb : ∀ᵐ y ∂reference A, ‖Z y‖ ≤ 1)
    (hres : ∀ F, IsTest A F → (∫ y, (X y - Z y) * F y ∂A.prefixModel.M t) = 0)
    {c : CubeTuple s} (hc : c ∈ cubes s n) (hg : c ∉ AffineCubeCounts.baseCollisions s n)
    (hx : Integrable (fun y => cubeTerm (fun i => Word A X i y) (fun i => Word A Z i y) c)
      (A.prefixModel.M t))
    (hz : Integrable (fun y => cubeTerm (fun i => Word A Z i y) (fun i => Word A Z i y) c)
      (A.prefixModel.M t)) :
    (∫ y, cubeTerm (fun i => Word A X i y) (fun i => Word A Z i y) c ∂A.prefixModel.M t) =
    (∫ y, cubeTerm (fun i => Word A Z i y) (fun i => Word A Z i y) c ∂A.prefixModel.M t) := by
  obtain ⟨F, hF, he⟩ := recentered_test A hZ hb hc hg
  apply sub_eq_zero.mp
  rw [← integral_sub hx hz]
  simp only [cubeTerm, he, ← sub_mul]
  exact (prefix_integral_shift A t c.1 (fun y => (X y - Z y) * F y)).trans (hres F hF)

private theorem cube_error {s n : ℕ} {X Z : PositiveRecord k → ℂ}
    (hZ : Measurable[dilationInvariant A] Z) (hb : ∀ᵐ y ∂reference A, ‖Z y‖ ≤ 1)
    (hres : ∀ F, IsTest A F → (∫ y, (X y - Z y) * F y ∂A.prefixModel.M t) = 0)
    (hxm : ∀ i, AEMeasurable (Word A X i) (A.prefixModel.M t))
    (hzm : ∀ i, AEMeasurable (Word A Z i) (A.prefixModel.M t))
    (hxb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖Word A X i y‖ ≤ 1)
    (hzb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖Word A Z i y‖ ≤ 1) :
    (∫ y, (cubeMean s n (fun i => Word A Z i y) (fun i => Word A Z i y)).re ∂A.prefixModel.M t) ≤
      (∫ y, (cubeMean s n (fun i => Word A X i y) (fun i => Word A Z i y)).re ∂A.prefixModel.M t) +
        2 * ((AffineCubeCounts.baseCollisions s n).card : ℝ) / ((cubes s n).card : ℝ) := by
  classical
  let _ := A.prefixModel.probability t
  let S := AffineCubeCounts.baseCollisions s n
  have hsum : (∑ c ∈ cubes s n, if c ∈ S then (2 : ℝ) else 0) = 2 * (S.card : ℝ) := by
    rw [← Finset.sum_filter, show (cubes s n).filter (· ∈ S) = S by
      ext c
      exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩]
    simp [mul_comm]
  rw [cubeMean_re_integral (cubeTerm_integrable hzm hzm hzb hzb),
    cubeMean_re_integral (cubeTerm_integrable hxm hzm hxb hzb), ← add_div, ← hsum,
    ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun c hc => ?_) (Nat.cast_nonneg _)
  by_cases hg : c ∈ S
  · rw [ite_eq_left hg]
    have hn {W : PositiveRecord k → ℂ}
        (hw : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖Word A W i y‖ ≤ 1) :
        ‖∫ y, cubeTerm (fun i => Word A W i y) (fun i => Word A Z i y) c
            ∂A.prefixModel.M t‖ ≤ 1 :=
      by
        simpa using (norm_integral_le_of_norm_le_const (μ := A.prefixModel.M t) (C := 1)
          (by filter_upwards [hw, hzb] with y hw hz using cubeTerm_bound hw hz c))
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans (hn hzb))).2,
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (hn hxb))).1]
  · rw [ite_eq_right hg, add_zero, replace_base A t hZ hb hres hc hg
      (cubeTerm_integrable hxm hzm hxb hzb c) (cubeTerm_integrable hzm hzm hzb hzb c)]

private theorem gowers_integrable {s m : ℕ} (hs : 0 < s) {X : PositiveRecord k → ℂ}
    (hxm : ∀ i, AEMeasurable (Word A X i) (A.prefixModel.M t))
    (hxb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖Word A X i y‖ ≤ 1) (b : ℤ) :
    Integrable (fun y => blockGowers s m (fun i => Word A X (b + i) y)) (A.prefixModel.M t) := by
  let _ := A.prefixModel.probability t
  refine Integrable.of_bound ?_ 1 ?_
  · have H := cubeMean_integrable (s := s) (n := m)
      (cubeTerm_integrable (fun i => hxm (b + i)) (fun i => hxm (b + i))
        (hxb.mono fun _ hb i => hb (b + i)) (hxb.mono fun _ hb i => hb (b + i)))
    simp only [blockGowers, intervalGowers, intervalCube_eq]
    exact ((Real.continuous_rpow_const (q := (2 ^ s : ℝ)⁻¹)).measurable.comp_aemeasurable
      (Complex.continuous_re.measurable.comp_aemeasurable H.aemeasurable)).aestronglyMeasurable
  · filter_upwards [hxb] with y hy
    have H := AffineCubeCs.intervalGowers_bounds (blockInterval m) (fun i => Word A X (b + i) y)
      hs (fun i _ => hy (b + i))
    simpa [Real.norm_eq_abs, abs_of_nonneg H.1, blockGowers] using H.2

private theorem gowers_shift (s m : ℕ) (X : PositiveRecord k → ℂ) (b : ℤ) :
    (∫ y, blockGowers s m (fun i => Word A X (b + i) y) ∂A.prefixModel.M t) =
      ∫ y, blockGowers s m (fun i => Word A X i y) ∂A.prefixModel.M t := by
  let f (y : PositiveRecord k) := blockGowers s m (fun i => Word A X i y)
  have he := prefix_integral_shift A t b (fun y => (f y : ℂ))
  simp only [integral_complex_ofReal] at he
  simpa [f, Word, shiftAt_add, add_comm] using congrArg Complex.re he

private theorem mixed_bound {s m n : ℕ} (hs : 0 < s) (hm : 0 < m) (hmn : m ≤ n)
    {C : ℝ} (hC : 0 < C) {X Z : PositiveRecord k → ℂ}
    (hblock : ∀ (x : IntegerSequence) (f : CubeVertex s → IntegerSequence),
      (∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ‖x i‖ ≤ 1) →
      (∀ ω : CubeVertex s, ω ≠ ∅ → ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ‖f ω i‖ ≤ 1) →
      ‖(∑ c ∈ cubes s n, x c.1 *
        ∏ ω ∈ Finset.univ.erase ∅, f ω (position c.1 c.2 ω)) /
        ((cubes s n).card : ℂ)‖ ≤
        C * ((m : ℝ) / (n : ℝ) * (∑ a ∈ Finset.range (n / m),
          blockGowers s m (fun i => x ((a : ℤ) * (m : ℤ) + i))) +
          ((n - m * (n / m) : ℕ) : ℝ) / (n : ℝ)))
    (hxm : ∀ i, AEMeasurable (Word A X i) (A.prefixModel.M t))
    (hzm : ∀ i, AEMeasurable (Word A Z i) (A.prefixModel.M t))
    (hxb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖Word A X i y‖ ≤ 1)
    (hzb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖Word A Z i y‖ ≤ 1) :
    (∫ y, (cubeMean s n (fun i => Word A X i y) (fun i => Word A Z i y)).re ∂A.prefixModel.M t) ≤
      C * ((∫ y, blockGowers s m (fun i => Word A X i y) ∂A.prefixModel.M t) +
        (m : ℝ) / (n : ℝ)) := by
  let _ := A.prefixModel.probability t
  let η := A.prefixModel.M t
  let G (a : ℕ) (y : PositiveRecord k) :=
    blockGowers s m (fun i => Word A X ((a : ℤ) * (m : ℤ) + i) y)
  let I := ∫ y, blockGowers s m (fun i => Word A X i y) ∂η
  let r := n - m * (n / m)
  have hG (a : ℕ) : Integrable (G a) η := gowers_integrable A t hs hxm hxb _
  have hsum : Integrable (fun y => ∑ a ∈ Finset.range (n / m), G a y) η :=
    integrable_finsetSum _ fun a _ => hG a
  have hI : 0 ≤ I := integral_nonneg fun _ => Real.rpow_nonneg
    (AffineCubeCs.intervalCube_power (blockInterval m) _ hs).2.1 _
  have hr : r ≤ m := by
    have hmod := Nat.mod_add_div n m
    have hlt := Nat.mod_lt n hm
    dsimp [r]
    omega
  have hcoef : (m : ℝ) / (n : ℝ) * (↑(n / m) : ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hm.trans_le hmn), one_mul]
    exact_mod_cast Nat.mul_div_le n m
  calc
    _ ≤ ∫ y, C * ((m : ℝ) / (n : ℝ) * (∑ a ∈ Finset.range (n / m), G a y) +
        (r : ℝ) / (n : ℝ)) ∂η := by
      apply integral_mono_ae
      · exact Complex.reCLM.integrable_comp
          (cubeMean_integrable (cubeTerm_integrable hxm hzm hxb hzb))
      · exact ((hsum.const_mul _).add (integrable_const _)).const_mul _
      · filter_upwards [hxb, hzb] with y hy hz
        apply (Complex.re_le_norm _).trans
        exact hblock (fun i => Word A X i y) (fun ω i => conjugateAt ω (Word A Z i y))
          (fun i _ _ => hy i) (fun ω _ i _ _ => by rw [norm_conjugateAt]; exact hz i)
    _ = C * ((m : ℝ) / (n : ℝ) * ((↑(n / m) : ℝ) * I) + (r : ℝ) / (n : ℝ)) := by
      rw [integral_const_mul, integral_add (hsum.const_mul _) (integrable_const _),
        integral_const_mul, integral_finsetSum _ (fun a _ => hG a), integral_const]
      have he (a : ℕ) : (∫ y, G a y ∂η) = I := gowers_shift A t s m X _
      simp [he, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [← mul_assoc]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hcoef hI)
        (div_le_div_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg n))

theorem short_windows : CentredShortSpec.shortWindowsStatement := by
  intro s hs
  obtain ⟨C, hC, hblock⟩ := AffineBlockMixed.norm_blockMixed_le s hs
  obtain ⟨D, hD, hcollision⟩ := AffineCubeCounts.integer_collision_bound s
  refine ⟨C + 2 * D, by positivity, ?_⟩
  intro k hk A μ hμ unphase t m n hm hmn
  let j : Fin k := ⟨0, by omega⟩
  let X (y : PositiveRecord k) := removePhase unphase j y (CentredSpec.originalReading μ j y)
  let Z (y : PositiveRecord k) := removePhase unphase j y (CentredSpec.projectedReading A μ j y)
  obtain ⟨hXm, hXb⟩ := CentredProjection.reading_properties A μ hμ false unphase
  obtain ⟨hZm, hZb⟩ := CentredProjection.reading_properties A μ hμ true unphase
  have hX : Measurable[dilationInvariant A] X := hXm j
  have hZ : Measurable[dilationInvariant A] Z := hZm j
  have hX₁ : ∀ᵐ y ∂reference A, ‖X y‖ ≤ 1 := by
    filter_upwards [hXb] with y hy
    have he : ‖X (shiftAt A 0 y)‖ ≤ 1 := (hy j 1 0).1
    simpa only [shiftAt_zero] using he
  have hZ₁ : ∀ᵐ y ∂reference A, ‖Z y‖ ≤ 1 := by
    filter_upwards [hZb] with y hy
    have he : ‖Z (shiftAt A 0 y)‖ ≤ 1 := (hy j 1 0).1
    simpa only [shiftAt_zero] using he
  obtain ⟨hxm, hxb⟩ := shifted_reading A t hX hX₁
  obtain ⟨hzm, hzb⟩ := shifted_reading A t hZ hZ₁
  have hres (F : PositiveRecord k → ℂ) (hF : IsTest A F) :
      (∫ y, (X y - Z y) * F y ∂A.prefixModel.M t) = 0 := by
    have he := (CentredProjection.residual A μ t j unphase F hF).1
    have hdiff (y : PositiveRecord k) :
        removePhase unphase j y
          (CentredSpec.originalReading μ j y - CentredSpec.projectedReading A μ j y) =
        X y - Z y := by
      cases unphase <;> simp [X, Z, removePhase, mul_sub]
    simpa only [OrdinaryV89.CodingModelSpec.PrefixData.expectation, hdiff] using he
  have hs' : 0 < s := by omega
  let η := A.prefixModel.M t
  let I := ∫ y, blockGowers s m (fun i => Word A X i y) ∂η
  change (∫ y, blockGowers s n (fun i => Word A Z i y) ^ (2 ^ s : ℕ) ∂η) ≤
    (C + 2 * D) * (I + (m : ℝ) / (n : ℝ))
  have hpower (y : PositiveRecord k) :
      blockGowers s n (fun i => Word A Z i y) ^ (2 ^ s : ℕ) =
        (cubeMean s n (fun i => Word A Z i y) (fun i => Word A Z i y)).re := by
    have h := (AffineCubeCs.intervalCube_power (blockInterval n) (fun i => Word A Z i y) hs').2.2
    rw [intervalCube_eq] at h
    exact (congrArg Complex.re h).symm
  simp_rw [hpower]
  have hsub : AffineCubeCounts.baseCollisions s n ⊆ AffineCubeCounts.integerCollisions s n := by
    classical
    intro c hc
    obtain ⟨hc, ω, hne, he⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hc, fun hi => hne (hi (he.trans (by simp [position])))⟩
  have hratio :
      ((AffineCubeCounts.baseCollisions s n).card : ℝ) / ((cubes s n).card : ℝ) ≤
        D / (n : ℝ) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (Nat.cast_nonneg _)).trans (hcollision n (hm.trans_le hmn))
  have hI : 0 ≤ I := by
    apply integral_nonneg_of_ae
    filter_upwards [hxb] with y hy
    exact (AffineCubeCs.intervalGowers_bounds (blockInterval m) _ hs' (fun i _ => hy i)).1
  calc
    _ ≤ _ := cube_error A t hZ hZ₁ hres hxm hzm hxb hzb
    _ ≤ C * (I + (m : ℝ) / (n : ℝ)) + 2 * (D / (n : ℝ)) := by
      rw [mul_div_assoc]
      exact add_le_add
        (mixed_bound A t hs' hm hmn hC (fun x f => hblock m n x f hm hmn) hxm hzm hxb hzb)
        (mul_le_mul_of_nonneg_left hratio (by norm_num))
    _ ≤ _ := by
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hd : D / (n : ℝ) ≤ D * ((m : ℝ) / (n : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
      nlinarith

end
end ShiftLimits.Mixing.CentredShort
