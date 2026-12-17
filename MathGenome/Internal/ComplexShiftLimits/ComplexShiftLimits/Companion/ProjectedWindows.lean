import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ProjectedWindows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayResponse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.BlockMixed
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeFacts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShort
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ComplexShiftLimits.Companion.ProjectedWindows

open OrdinaryV89
open OrdinaryV89.AffineRecords (Factors PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineFieldsSpec (shiftAt)
open OrdinaryV89.CodingModelSpec (Cutoff)
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position conjugateAt intervalGowers)
open ArrayProjection

open private invariant_le prefix_ac prefix_integral_shift prefix_shift shiftAt_add
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private norm_conjugateAt
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
open private cubeTerm otherVertices cubeMean cubeTerm_integrable cubeTerm_bound
  cubeMean_integrable cubeMean_re_integral intervalCube_eq
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShort

noncomputable section

variable {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (t : Cutoff) (j : Fin k)

private abbrev X := shiftedReading e A j
private abbrev Z := shiftedProjectedReading e A j

private theorem projected_measurable :
    Measurable[dilationInvariant A] (projectedReading e A j) :=
  (ArrayResponse.projectedReading_properties e A j).1.mono
    (ArrayResponse.testField_le_dilationInvariant A) le_rfl

private theorem shifted {F : PositiveRecord k → ℂ}
    (hF : Measurable[dilationInvariant A] F)
    (hb : ∀ᵐ y ∂reference A, ‖F y‖ ≤ 1) :
    (∀ i, AEMeasurable (fun y => F (shiftAt A i y)) (A.prefixModel.M t)) ∧
    ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖F (shiftAt A i y)‖ ≤ 1 := by
  have h₁ : AEMeasurable F (A.prefixModel.M t) :=
    (show NullMeasurable F (reference A) from
      hF.mono (invariant_le A) le_rfl).aemeasurable.mono_ac (prefix_ac A t)
  refine ⟨fun i => h₁.comp_quasiMeasurePreserving (prefix_shift A t i).quasiMeasurePreserving,
    ae_all_iff.mpr fun i => ?_⟩
  exact (prefix_shift A t i).quasiMeasurePreserving.ae
    (p := fun y => ‖F y‖ ≤ 1) ((prefix_ac A t).ae_le hb)

/-- Translating a cube with no base collision gives a test for the decoded central reading. -/
private theorem base_response {s n : ℕ} (c : CubeTuple s) (hc : c ∈ cubes s n)
    (hgood : c ∉ AffineCubeCounts.baseCollisions s n) :
    (∫ y, cubeTerm (fun i => X e A j i y) (fun i => Z e A j i y) c ∂A.prefixModel.M t) =
    ∫ y, cubeTerm (fun i => Z e A j i y) (fun i => Z e A j i y) c ∂A.prefixModel.M t := by
  classical
  let V := {ω : CubeVertex s // ω ≠ ∅}
  let index : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let step (ω : V) := position 0 c.2 ω.val
  let letter (ω : V) (y : PositiveRecord k) := conjugateAt ω.val (projectedReading e A j y)
  let F (y : PositiveRecord k) := ∏ ω : V, letter ω (shiftAt A (step ω) y)
  have hstep (ω : V) : step ω ≠ 0 := by
    intro h
    apply hgood
    exact Finset.mem_filter.mpr ⟨hc, ω.val, ω.property, by simpa [step, position] using h⟩
  have hF : IsTest A F := by
    refine ⟨_, step ∘ index, letter ∘ index, fun _ => 1, fun r => hstep (index r),
      fun r => ?_, measurable_const, ⟨1, by simp⟩, ae_of_all _ fun y => ?_⟩
    · refine ⟨?_, 1, ?_⟩
      · dsimp only [Function.comp_apply, letter, conjugateAt]
        split
        · exact projected_measurable e A j
        · exact Complex.continuous_conj.measurable.comp (projected_measurable e A j)
      · have hbound : ∀ᵐ y ∂reference A, ‖projectedReading e A j y‖ ≤ 1 :=
          (ArrayResponse.projectedReading_properties e A j).2.1
        simpa only [Function.comp_apply, letter, norm_conjugateAt] using hbound
    · simpa only [one_mul, Function.comp_apply, F] using (index.prod_comp (fun ω : V => letter ω (shiftAt A (step ω) y))).symm
  have hprod (y : PositiveRecord k) :
      otherVertices (fun i => Z e A j i y) c = F (shiftAt A c.1 y) := by
    unfold otherVertices F
    rw [Finset.prod_subtype (p := fun ω : CubeVertex s => ω ≠ ∅) _ (fun ω => by simp)]
    apply Finset.prod_congr rfl
    intro ω _
    change conjugateAt ω.val (projectedReading e A j (shiftAt A (position c.1 c.2 ω.val) y)) =
      conjugateAt ω.val (projectedReading e A j (shiftAt A (step ω) (shiftAt A c.1 y)))
    rw [shiftAt_add]
    simp [step, position, add_comm]
  let _ : IsProbabilityMeasure (A.prefixModel.M t) := A.prefixModel.probability t
  obtain ⟨hxm, hxb⟩ := shifted A t (F := centralReading e j) (ArrayResponse.centralReading_invariant e A j).1
    (ArrayResponse.centralReading_invariant e A j).2.1
  obtain ⟨hzm, hzb⟩ := shifted A t (projected_measurable e A j)
    (ArrayResponse.projectedReading_properties e A j).2.1
  have hx : Integrable (fun y => cubeTerm (fun i => X e A j i y) (fun i => Z e A j i y) c)
      (A.prefixModel.M t) := cubeTerm_integrable hxm hzm hxb hzb c
  have hz : Integrable (fun y => cubeTerm (fun i => Z e A j i y) (fun i => Z e A j i y) c)
      (A.prefixModel.M t) := cubeTerm_integrable hzm hzm hzb hzb c
  apply sub_eq_zero.mp
  rw [← integral_sub hx hz]
  simp only [cubeTerm, hprod, ← sub_mul]
  exact (prefix_integral_shift A t c.1
    (fun y => (centralReading e j y - projectedReading e A j y) * F y)).trans
    (ArrayResponse.replacement e A t j F hF)

private theorem collision_ratio (s : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n →
    ((AffineCubeCounts.baseCollisions s n).card : ℝ) / ((cubes s n).card : ℝ) ≤ D / (n : ℝ) := by
  obtain ⟨D, hD, hcount⟩ := AffineCubeCounts.integer_collision_bound s
  refine ⟨D, hD, fun n hn => ?_⟩
  refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans (hcount n hn)
  exact_mod_cast Finset.card_le_card (show AffineCubeCounts.baseCollisions s n ⊆
      AffineCubeCounts.integerCollisions s n from by
    classical
    intro c hc
    obtain ⟨hc, ω, hω, he⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hc, fun hinj => hω (hinj ?_)⟩
    exact he.trans (by simp [position]))

/-- The two cube integrals differ by at most two per base collision. -/
private theorem cube_error {s n : ℕ}
    (hxm : ∀ i, AEMeasurable (X e A j i) (A.prefixModel.M t)) (hzm : ∀ i, AEMeasurable (Z e A j i) (A.prefixModel.M t))
    (hxb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖X e A j i y‖ ≤ 1) (hzb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖Z e A j i y‖ ≤ 1) :
    (∫ y, (cubeMean s n (fun i => Z e A j i y) (fun i => Z e A j i y)).re ∂A.prefixModel.M t) ≤
    (∫ y, (cubeMean s n (fun i => X e A j i y) (fun i => Z e A j i y)).re ∂A.prefixModel.M t) +
      2 * (((AffineCubeCounts.baseCollisions s n).card : ℝ) / ((cubes s n).card : ℝ)) := by
  classical
  let _ : IsProbabilityMeasure (A.prefixModel.M t) := A.prefixModel.probability t
  let B := AffineCubeCounts.baseCollisions s n
  let contribution (f : ℤ → PositiveRecord k → ℂ) (c : CubeTuple s) :=
    (∫ y, cubeTerm (fun i => f i y) (fun i => Z e A j i y) c ∂A.prefixModel.M t).re
  have hb (f : ℤ → PositiveRecord k → ℂ) (hf : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖f i y‖ ≤ 1)
      (c : CubeTuple s) : |contribution f c| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    simpa using norm_integral_le_of_norm_le_const (μ := A.prefixModel.M t) (C := 1)
      (by filter_upwards [hf, hzb] with y hfy hzy using cubeTerm_bound hfy hzy c)
  have hsum : (∑ c ∈ cubes s n, (if c ∈ B then (2 : ℝ) else 0)) = 2 * (B.card : ℝ) := by
    rw [← Finset.sum_filter]
    have hfilter : (cubes s n).filter (· ∈ B) = B := by
      ext c
      exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfilter]
    simp [mul_comm]
  rw [cubeMean_re_integral (cubeTerm_integrable hzm hzm hzb hzb),
    cubeMean_re_integral (cubeTerm_integrable hxm hzm hxb hzb), ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c hc
  change contribution (Z e A j) c ≤ contribution (X e A j) c + (if c ∈ B then 2 else 0)
  split_ifs with h
  · linarith [(abs_le.mp (hb _ hzb c)).2, (abs_le.mp (hb _ hxb c)).1]
  · rw [add_zero]
    exact le_of_eq (congrArg Complex.re (base_response e A t j c hc h).symm)

private theorem shifted_block_integrable {s m : ℕ} (hs : 2 ≤ s) (b : ℤ)
    (hxm : ∀ i, AEMeasurable (X e A j i) (A.prefixModel.M t)) (hxb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖X e A j i y‖ ≤ 1) :
    Integrable (fun y => blockGowers s m (fun i => X e A j (b + i) y)) (A.prefixModel.M t) := by
  let _ : IsProbabilityMeasure (A.prefixModel.M t) := A.prefixModel.probability t
  refine Integrable.of_bound ?_ 1 ?_
  · have hb : ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖X e A j (b + i) y‖ ≤ 1 := hxb.mono fun _ h i => h (b + i)
    have hcube := cubeMean_integrable (s := s) (n := m)
      (cubeTerm_integrable (fun i => hxm (b + i)) (fun i => hxm (b + i)) hb hb)
    simp only [blockGowers, intervalGowers, intervalCube_eq]
    exact ((Real.continuous_rpow_const (q := (2 ^ s : ℝ)⁻¹)).measurable.comp_aemeasurable
      (Complex.continuous_re.measurable.comp_aemeasurable hcube.aemeasurable)).aestronglyMeasurable
  · filter_upwards [hxb] with y hy
    obtain ⟨hnonneg, hle⟩ := CubeFacts.intervalBounds (blockInterval m)
      (fun i => X e A j (b + i) y) hs (fun i _ => hy (b + i))
    exact (abs_of_nonneg hnonneg).trans_le hle

/-- Control a projected long word by the mean short-window norm of the decoded word. -/
theorem short_windows : ProjectedWindowsSpec.shortWindowsStatement := by
  classical
  intro s hs
  obtain ⟨C, hC, hblock⟩ := BlockMixed.norm_blockMixed_le s hs
  obtain ⟨D, hD, hcoll⟩ := collision_ratio s
  refine ⟨C + 2 * D, by positivity, ?_⟩
  intro k v e A t j m n hm hmn
  let _ : IsProbabilityMeasure (A.prefixModel.M t) := A.prefixModel.probability t
  obtain ⟨hxm, hxb⟩ := shifted A t (F := centralReading e j) (ArrayResponse.centralReading_invariant e A j).1
    (ArrayResponse.centralReading_invariant e A j).2.1
  obtain ⟨hzm, hzb⟩ := shifted A t (projected_measurable e A j)
    (ArrayResponse.projectedReading_properties e A j).2.1
  let G (a : ℕ) (y : PositiveRecord k) :=
    blockGowers s m (fun i => X e A j ((a : ℤ) * (m : ℤ) + i) y)
  let r := n - m * (n / m)
  have hG (a : ℕ) : Integrable (G a) (A.prefixModel.M t) :=
    shifted_block_integrable e A t j hs _ hxm hxb
  let g (y : PositiveRecord k) := blockGowers s m (fun i => X e A j i y)
  let E := ∫ y, g y ∂A.prefixModel.M t
  have hshift (a : ℕ) : ∫ y, G a y ∂A.prefixModel.M t = E := by
    have h := prefix_integral_shift A t ((a : ℤ) * (m : ℤ)) (fun y => (g y : ℂ))
    simp only [integral_complex_ofReal] at h
    simpa [E, G, g, X, shiftedReading, Function.comp_apply, shiftAt_add, add_comm] using
      congrArg Complex.re h
  have hnonneg : 0 ≤ E := by
    apply integral_nonneg_of_ae
    filter_upwards [hxb] with y hy
    exact (CubeFacts.intervalBounds (blockInterval m) _ hs (fun i _ => hy _)).1
  have hn : 0 < n := hm.trans hmn
  have hcoef : (m : ℝ) / (n : ℝ) * (↑(n / m) : ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hn), one_mul]
    exact_mod_cast Nat.mul_div_le n m
  have hrem : (r : ℝ) / (n : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
    have hr : r = n % m := by
      dsimp [r]
      have := Nat.mod_add_div n m
      omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr ▸ (Nat.mod_lt n hm).le)
      (Nat.cast_nonneg n)
  have hpower (y : PositiveRecord k) :
      blockGowers s n (fun i => Z e A j i y) ^ (2 ^ s : ℕ) =
        (cubeMean s n (fun i => Z e A j i y) (fun i => Z e A j i y)).re := by
    have h := (CubeFacts.intervalPower (blockInterval n) (fun i => Z e A j i y) hs).2.2
    rw [intervalCube_eq] at h
    exact (congrArg Complex.re h).symm
  change (∫ y, blockGowers s n (fun i => Z e A j i y) ^ (2 ^ s : ℕ) ∂A.prefixModel.M t) ≤
    (C + 2 * D) * (E + (m : ℝ) / (n : ℝ))
  simp_rw [hpower]
  let M (y : PositiveRecord k) := (cubeMean s n (fun i => X e A j i y) (fun i => Z e A j i y)).re
  have hmixed : (∫ y, M y ∂A.prefixModel.M t) ≤ C * (E + (m : ℝ) / (n : ℝ)) := by
    have hsum := integrable_finsetSum (Finset.range (n / m)) (fun a _ => hG a)
    calc
      _ ≤ ∫ y, C * ((m : ℝ) / (n : ℝ) * (∑ a ∈ Finset.range (n / m), G a y) +
          (r : ℝ) / (n : ℝ)) ∂A.prefixModel.M t := by
        apply integral_mono_ae
        · exact Complex.reCLM.integrable_comp
            (cubeMean_integrable (cubeTerm_integrable hxm hzm hxb hzb))
        · exact ((hsum.const_mul _).add (integrable_const _)).const_mul _
        · filter_upwards [hxb, hzb] with y hy hz
          refine (Complex.re_le_norm _).trans ?_
          exact hblock m n (fun i => X e A j i y) (fun ω i => conjugateAt ω (Z e A j i y))
            hm hmn (fun i _ _ => hy i) (fun ω _ i _ _ => by rw [norm_conjugateAt]; exact hz i)
      _ = C * ((m : ℝ) / (n : ℝ) * ((↑(n / m) : ℝ) * E) + (r : ℝ) / (n : ℝ)) := by
        rw [integral_const_mul, integral_add (hsum.const_mul _) (integrable_const _),
          integral_const_mul, integral_const, integral_finsetSum _ (fun a _ => hG a)]
        simp [hshift, nsmul_eq_mul]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (by simpa using mul_le_mul_of_nonneg_right hcoef hnonneg) hrem) hC.le
  have herr : D / (n : ℝ) ≤ D * ((m : ℝ) / (n : ℝ)) := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n)
  calc
    _ ≤ _ := cube_error e A t j hxm hzm hxb hzb
    _ ≤ C * (E + (m : ℝ) / (n : ℝ)) + 2 * (D * ((m : ℝ) / (n : ℝ))) :=
      add_le_add hmixed (mul_le_mul_of_nonneg_left ((hcoll n hn).trans herr) (by norm_num))
    _ ≤ _ := by nlinarith

end

end ComplexShiftLimits.Companion.ProjectedWindows
