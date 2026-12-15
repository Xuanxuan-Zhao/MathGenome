import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineInverseReadings
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate ENNReal

namespace OrdinaryV89.AffineInverseReadings

open AffineRecords AffineInverseReadingsSpec
open private scaleTime_denom_pos from MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecords

variable {k : ℕ}

private theorem continuous_reading (j : Fin k) (a : ℕ+) (b : ℤ) :
    Continuous (fun y : Record k => (y.2.2.2 j a b : ℂ)) :=
  continuous_subtype_val.comp ((continuous_apply b).comp
    ((continuous_apply a).comp ((continuous_apply j).comp continuous_snd.snd.snd)))

private theorem sample_norm (v : Factors k) (N : ℝ) (n : ℕ) (ζ : Phases k)
    (j : Fin k) (a : ℕ+) (b : ℤ) (h : 0 < (a : ℕ) * (n : ℤ) + b) :
    ‖(sample v N n ζ |>.2.2.2 j a b : ℂ)‖ = 1 := by
  change ‖(ζ j : ℂ) * conj (v.seq j a) *
    zeroExtend (v.seq j) ((a : ℕ) * (n : ℤ) + b)‖ = 1
  rw [zeroExtend_positive _ _ h, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_conj,
    v.unit j a a.property, v.unit j _ (by omega), one_mul, one_mul]

private theorem sample_scale_reading (v : Factors k) (N : ℝ) (n : ℕ) (ζ : Phases k)
    (j : Fin k) (a c : ℕ+) (b : ℤ) :
    (sample v N n ζ).2.2.2 j (a * c) ((c : ℕ) * b) =
      (sample v N n ζ).2.2.2 j a b := by
  apply Subtype.ext
  change (ζ j : ℂ) * conj (v.seq j ((a * c : ℕ+) : ℕ)) *
      zeroExtend (v.seq j) ((((a * c : ℕ+) : ℕ) : ℤ) * n + (c : ℕ) * b) =
    (ζ j : ℂ) * conj (v.seq j a) * zeroExtend (v.seq j) ((a : ℕ) * (n : ℤ) + b)
  let m : ℤ := (a : ℕ) * (n : ℤ) + b
  have hc : (0 : ℤ) < (c : ℕ) := by exact_mod_cast c.property
  have harg : ((((a * c : ℕ+) : ℕ) : ℤ) * n + (c : ℕ) * b : ℤ) = m * (c : ℕ) := by
    push_cast
    dsimp [m]
    ring
  rw [harg]
  by_cases hm : 0 < m
  · have hnat : (m * (c : ℕ) : ℤ).toNat = m.toNat * (c : ℕ) := Int.toNat_mul hm.le hc.le
    rw [zeroExtend_positive _ _ (mul_pos hm hc), zeroExtend_positive _ _ hm, hnat]
    change (ζ j : ℂ) * conj (v.seq j ((a : ℕ) * (c : ℕ))) *
      v.seq j (m.toNat * (c : ℕ)) = _
    erw [(v.completelyMultiplicative j).2 _ _ a.property c.property,
      (v.completelyMultiplicative j).2 _ _ (by omega) c.property]
    rw [map_mul]
    calc
      _ = ((ζ j : ℂ) * conj (v.seq j a) * v.seq j m.toNat) *
          (v.seq j c * conj (v.seq j c)) := by ac_rfl
      _ = _ := by rw [Complex.mul_conj', v.unit j c c.property]; simp
  · rw [zeroExtend_nonpositive _ _ (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hm) hc.le),
      zeroExtend_nonpositive _ _ (le_of_not_gt hm), mul_zero, mul_zero]

private theorem test_zero_ae (v : Factors k) (N : ℕ → ℝ) (t : ℝ)
    (M : ProbabilityMeasure (Record k)) (hweak : WeakPrefixLimit v N t M)
    {f : Record k → ℝ} (hf : Continuous f) (hnonneg : 0 ≤ f)
    (hzero : Tendsto (fun l => ∫ y, f y ∂finiteLaw v (N l) t) atTop (𝓝 0)) :
    f =ᵐ[(M : Measure (Record k))] 0 := by
  apply (integral_eq_zero_iff_of_nonneg hnonneg
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))).mp
  exact tendsto_nhds_unique (hweak f hf) hzero

/-- Each fixed reading can fail to have unit norm only on a bounded initial segment. -/
private theorem integral_norm_defect_le (v : Factors k) (N t : ℝ)
    (j : Fin k) (a : ℕ+) (b : ℤ) :
    (∫ y, 1 - ‖(y.2.2.2 j a b : ℂ)‖ ∂finiteLaw v N t) ≤
      ((b.natAbs + 1 : ℕ) : ℝ) / (Nat.floor (4 * t * N) : ℝ) := by
  let B := Finset.range (b.natAbs + 1)
  let P := prefixIndices (4 * t * N)
  let μ := (ProbabilityTheory.uniformOn (P : Set ℕ)).prod (phaseLaw k)
  let A : Set (ℕ × Phases k) := (B : Set ℕ) ×ˢ univ
  have hA : MeasurableSet A := B.measurableSet.prod MeasurableSet.univ
  let f : Record k → ℝ := fun y => 1 - ‖(y.2.2.2 j a b : ℂ)‖
  have hf : Continuous f := continuous_const.sub (continuous_reading j a b).norm
  change (∫ y, f y ∂Measure.map (fun p : ℕ × Phases k => sample v N p.1 p.2) μ) ≤ _
  rw [integral_map (measurable_sample v N).aemeasurable hf.measurable.aestronglyMeasurable]
  calc
    _ ≤ ∫ p, A.indicator (fun _ => (1 : ℝ)) p ∂μ := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun p => sub_nonneg.mpr ((sample v N p.1 p.2).2.2.2 j a b).property
      · exact (integrable_const _).indicator hA
      · apply Eventually.of_forall
        intro p
        by_cases hp : p ∈ A
        · rw [indicator_of_mem hp]
          exact sub_le_self _ (norm_nonneg _)
        · have hn : b.natAbs + 1 ≤ p.1 := by
            by_contra! hl
            exact hp ⟨Finset.mem_range.mpr hl, mem_univ _⟩
          have ham : (p.1 : ℤ) ≤ (a : ℕ) * (p.1 : ℤ) := by
            exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast a.property)
          have hpos : 0 < (a : ℕ) * (p.1 : ℤ) + b := by omega
          rw [indicator_of_notMem hp]
          dsimp [f]
          rw [sample_norm _ _ _ _ _ _ _ hpos, sub_self]
    _ = ((P ∩ B).card : ℝ) / (P.card : ℝ) := by
      change (∫ p, A.indicator (1 : ℕ × Phases k → ℝ) p ∂μ) = _
      rw [integral_indicator_one hA, measureReal_def]
      dsimp only [μ, A]
      rw [Measure.prod_prod, measure_univ, mul_one, ProbabilityTheory.uniformOn_apply_finset,
        ENNReal.toReal_div]
      simp
    _ ≤ _ := by
      have hi : (P ∩ B).card ≤ b.natAbs + 1 := by
        simpa [B] using Finset.card_le_card (Finset.inter_subset_right (s₁ := P) (s₂ := B))
      have hcard : P.card = Nat.floor (4 * t * N) := by
        simp [P, prefixIndices, LocalUniformity.initialSegment, Nat.card_Icc]
      rw [hcard]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)

theorem ae_readings : aeReadingsStatement := by
  intro k v N t M ht hN hweak
  rw [eventually_and]
  constructor
  · simp only [ae_all_iff]
    intro j a b
    let f : Record k → ℝ := fun y => 1 - ‖(y.2.2.2 j a b : ℂ)‖
    have hf : Continuous f := continuous_const.sub (continuous_reading j a b).norm
    have hnonneg : 0 ≤ f := fun y => sub_nonneg.mpr (y.2.2.2 j a b).property
    have hfloor : Tendsto (fun l => Nat.floor (4 * t * N l)) atTop atTop :=
      tendsto_nat_floor_atTop.comp (hN.const_mul_atTop (by positivity : 0 < 4 * t))
    have hup := (tendsto_const_div_atTop_nhds_zero_nat ((b.natAbs + 1 : ℕ) : ℝ)).comp hfloor
    have hzero : Tendsto (fun l => ∫ y, f y ∂finiteLaw v (N l) t) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun _ => integral_nonneg hnonneg) (fun l => integral_norm_defect_le v (N l) t j a b)
    exact (test_zero_ae v N t M hweak hf hnonneg hzero).mono
      (fun y hy => (sub_eq_zero.mp hy).symm)
  · simp only [ae_all_iff]
    intro j a c b
    let f : Record k → ℝ := fun y =>
      dist (y.2.2.2 j (a * c) ((c : ℕ) * b) : ℂ) (y.2.2.2 j a b : ℂ)
    have hf : Continuous f := (continuous_reading j (a * c) ((c : ℕ) * b)).dist
      (continuous_reading j a b)
    have hzero : Tendsto (fun l => ∫ y, f y ∂finiteLaw v (N l) t) atTop (𝓝 0) := by
      have heq (l : ℕ) : (∫ y, f y ∂finiteLaw v (N l) t) = 0 := by
        unfold finiteLaw
        rw [integral_map (measurable_sample v (N l)).aemeasurable hf.measurable.aestronglyMeasurable]
        simp [f, sample_scale_reading]
      simpa only [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact (test_zero_ae v N t M hweak hf (fun _ => dist_nonneg) hzero).mono
      (fun _ hy => Subtype.ext (dist_eq_zero.mp hy))

theorem ae_centralReading_dilation : aeCentralReadingDilationStatement := by
  intro k v N t M ht hN hweak
  filter_upwards [ae_readings v N t M ht hN hweak] with y hy j c
  have he := hy.2 j 1 c 0
  simpa [centralReading, shiftedReading, dilate] using congrArg Subtype.val he

private theorem continuous_scaleTime (r : ℝ) (hr : 0 < r) : Continuous (scaleTime r hr) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul continuous_subtype_val).div
    ((continuous_const.sub continuous_subtype_val).add (continuous_const.mul continuous_subtype_val))
    (fun x => (scaleTime_denom_pos r hr x).ne')

private theorem scaleTime_inv (r : ℝ) (hr : 0 < r) (x : unitInterval) :
    scaleTime r⁻¹ (inv_pos.mpr hr) (scaleTime r hr x) = x := by
  let d := 1 - (x : ℝ) + r * (x : ℝ)
  have hd : d ≠ 0 := (scaleTime_denom_pos r hr x).ne'
  have he : 1 - r * (x : ℝ) / d + r⁻¹ * (r * (x : ℝ) / d) = 1 / d := by
    field_simp [hd, hr.ne']
    dsimp [d]
    ring
  apply Subtype.ext
  change r⁻¹ * (r * (x : ℝ) / d) /
      (1 - r * (x : ℝ) / d + r⁻¹ * (r * (x : ℝ) / d)) = (x : ℝ)
  rw [he]
  field_simp [hd, hr.ne']

theorem dilate_mem_divisibility : dilateMemDivisibilityStatement := by
  intro k v c y
  let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
  change ProfiniteInt.residue c ((c : ℕ) * y.2.1) = 0
  rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem reverseDilation_regularity : reverseDilationRegularityStatement := by
  intro k v c
  let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
  let e := ApDivision.divisionHomeomorph (c : ℕ)
  let toResidue : divisibilityLocus (k := k) c → ApDivisionSpec.zeroClass (c : ℕ) :=
    fun y => ⟨y.val.2.1, y.property⟩
  have hres : Continuous toResidue := (continuous_subtype_val.snd.fst).subtype_mk _
  have hval (y : divisibilityLocus (k := k) c) :
      Function.invFun (fun z : ProfiniteInt => (c : ℕ) * z) y.val.2.1 =
        e.symm (toResidue y) := by
    have he : ApDivisionSpec.multiply c (e.symm (toResidue y)) = y.val.2.1 :=
      congrArg Subtype.val (e.apply_symm_apply (toResidue y))
    apply (ApDivision.image (c : ℕ)).2.1
    exact (Function.invFun_eq ⟨_, he⟩).trans he.symm
  have hcont : Continuous (fun y : divisibilityLocus (k := k) c => reverseDilation v c y.val) := by
    unfold reverseDilation
    apply Continuous.prodMk
    · exact (continuous_scaleTime _ _).comp continuous_subtype_val.fst
    apply Continuous.prodMk
    · simp only [hval]
      exact e.continuous_symm.comp hres
    apply Continuous.prodMk
    · exact continuous_pi fun j => continuous_const.mul
        ((continuous_apply j).comp continuous_subtype_val.snd.snd.fst)
    · exact continuous_pi fun j => continuous_pi fun a => continuous_pi fun b =>
        (continuous_apply ((c : ℕ) * b : ℤ)).comp
          ((continuous_apply a).comp ((continuous_apply j).comp continuous_subtype_val.snd.snd.snd))
  exact ⟨hcont, hcont.measurable⟩

theorem ae_reverseDilation : aeReverseDilationStatement := by
  intro k v N t M ht hN hweak
  filter_upwards [ae_readings v N t M ht hN hweak] with y hy c
  let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
  apply Prod.ext
  · exact scaleTime_inv (c : ℝ) (Nat.cast_pos.mpr c.property) y.1
  apply Prod.ext
  · exact Function.leftInverse_invFun (ApDivision.image (c : ℕ)).2.1 y.2.1
  apply Prod.ext
  · funext j
    change phase v j c * ((phase v j c)⁻¹ * y.2.2.1 j) = y.2.2.1 j
    simp [← mul_assoc]
  · funext j a b
    exact hy.2 j a c b

end OrdinaryV89.AffineInverseReadings
