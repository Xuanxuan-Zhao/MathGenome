import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealHolder
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_02
import Mathlib.Analysis.MeanInequalities

namespace FourVolumeAnalysis.AN09
open FourVolumeAnalysis.AN09.Specs (singularSeqValue MemSchattenValue schattenNormValue)
open ContinuousLinearMap

private theorem compareSums {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (sg : Summable g)
    (h : (∑' i, ENNReal.ofReal (f i)) ≤ ∑' i, ENNReal.ofReal (g i)) :
    Summable f ∧ ∑' i, f i ≤ ∑' i, g i := by
  have sf : Summable f := by
    have ht := ENNReal.summable_toReal (ne_top_of_le_ne_top sg.tsum_ofReal_ne_top h)
    simpa only [ENNReal.toReal_ofReal (hf _)] using ht
  rw [← ENNReal.ofReal_tsum_of_nonneg hf sf, ← ENNReal.ofReal_tsum_of_nonneg hg sg] at h
  exact ⟨sf, (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hg)).mp h⟩

theorem schattenHolder : Specs.schattenHolder := by
  intro H K L _ _ _ _ _ _ _ _ _ A B p q r hr he ha hb
  obtain ⟨hp, ca, sa⟩ := ha
  obtain ⟨hq, cb, sb⟩ := hb
  have ht : Real.HolderTriple p q r :=
    ⟨by simpa only [one_div] using he.symm, zero_lt_one.trans_le hp, zero_lt_one.trans_le hq⟩
  have na := (singularSeq_properties A ca).1
  have nb := (singularSeq_properties B cb).1
  have cc := ca.comp_clm B
  have nc := (singularSeq_properties (A.comp B) cc).1
  have sg := Real.summable_Lr_of_Lp_Lq_of_nonneg ht na nb sa sb
  have h := (productSingularValues A B ca cb).2 r ht.pos'
  obtain ⟨sc, le⟩ := compareSums (fun i => Real.rpow_nonneg (nc i) r)
    (fun i => Real.rpow_nonneg (mul_nonneg (na i) (nb i)) r) sg h
  refine ⟨⟨hr, cc, sc⟩, le_trans ?_ (Real.Lr_le_Lp_mul_Lq_tsum_of_nonneg ht na nb sa sb)⟩
  exact Real.rpow_le_rpow (tsum_nonneg fun i => Real.rpow_nonneg (nc i) r) le
    (one_div_nonneg.mpr ht.pos'.le)

private theorem scaledBound {H K X Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {A : H →L[ℂ] K} {D : X →L[ℂ] Y} {p c : ℝ} (hc : 0 ≤ c)
    (ha : MemSchattenValue p A) (hd : IsCompactOperator D)
    (h : ∀ i, singularSeqValue D i ≤ c * singularSeqValue A i) :
    MemSchattenValue p D ∧ schattenNormValue p D ≤ c * schattenNormValue p A := by
  obtain ⟨hp, ca, sa⟩ := ha
  have pos := zero_lt_one.trans_le hp
  have na := (singularSeq_properties A ca).1
  have nd := (singularSeq_properties D hd).1
  have bound (i : ℕ) : singularSeqValue D i ^ p ≤ c ^ p * singularSeqValue A i ^ p := by
    rw [← Real.mul_rpow hc (na i)]
    exact Real.rpow_le_rpow (nd i) (h i) pos.le
  have sg := sa.mul_left (c ^ p)
  have nn := fun i => Real.rpow_nonneg (nd i) p
  have sd := Summable.of_nonneg_of_le nn bound sg
  refine ⟨⟨hp, hd, sd⟩, ?_⟩
  have le := Real.rpow_le_rpow (tsum_nonneg nn) (sd.tsum_le_tsum bound sg)
    (one_div_nonneg.mpr pos.le)
  rw [tsum_mul_left, Real.mul_rpow (Real.rpow_nonneg hc p)
    (tsum_nonneg fun i => Real.rpow_nonneg (na i) p), one_div, Real.rpow_rpow_inv hc pos.ne'] at le
  unfold schattenNormValue
  simpa only [one_div] using le

theorem schattenHolderLeftInfty : Specs.schattenHolderLeftInfty := by
  intro H K L _ _ _ _ _ _ _ _ _ A B q _ hb
  have cb := hb.2.1
  refine scaledBound (D := A.comp B) (norm_nonneg A) hb (cb.clm_comp A) ?_
  intro i
  refine (singularSeq_ideal B A (ContinuousLinearMap.id ℂ H) cb i).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg A) norm_id_le)
    ((singularSeq_properties B cb).1 i)

theorem schattenHolderRightInfty : Specs.schattenHolderRightInfty := by
  intro H K L _ _ _ _ _ _ _ _ _ A B p ha _
  have ca := ha.2.1
  rw [mul_comm]
  refine scaledBound (D := A.comp B) (norm_nonneg B) ha (ca.comp_clm B) ?_
  intro i
  refine (singularSeq_ideal A (ContinuousLinearMap.id ℂ L) B ca i).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg B) norm_id_le)
    ((singularSeq_properties A ca).1 i)

theorem schattenHolderInfty : Specs.schattenHolderInfty := by
  intro H K L _ _ _ _ _ _ _ _ _ A B _ _
  exact ⟨Set.mem_univ _, A.opNorm_comp_le B⟩

end FourVolumeAnalysis.AN09
