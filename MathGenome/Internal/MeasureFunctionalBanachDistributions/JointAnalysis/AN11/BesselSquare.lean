import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BesselSquare
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Bessel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_01
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesselSquareNorm
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicNorms
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open P102.Specs.U3 (Euclidean WeakTempered)
open P102.U2.CZLpData (Exponent)
open AN06.Fourier.Tempered AN06.FunctionSpaces
open Specs.FourierAN06.Scales
open JointAnalysis.AN11.Bessel
open private scalarNorms lowValue volZero from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_01

namespace JointAnalysis.AN11.BesselSquare

theorem inverse {d : ℕ} (s : ℝ) (T : WeakTempered d) : J (-s) (J s T) = T := by
  change (besselPotential (-s) ∘L besselPotential s) T = T
  rw [besselPotential_comp, neg_add_cancel, besselPotential_zero]
  rfl

private theorem graph {d : ℕ} (s : ℝ) (T U : WeakTempered d) :
    U = J s T ↔ J (-s) U = T := by
  constructor
  · rintro rfl
    exact inverse s T
  · rintro rfl
    simpa using (inverse (-s) U).symm

private theorem scalar (a : InhomogeneousResolution 0) (s : ℝ) (p : Exponent)
    (T : WeakTempered 0) :
    ∃ g : Lp ℂ p.val (volume : Measure (Euclidean 0)), regularLp g = J s T ∧
      ‖g‖ₑ = inhomogeneousTriebelLizorkinNorm a s p.val 2 T := by
  have hj : J s T = T := by
    have he : besselSymbol (d := 0) s = besselSymbol 0 := by
      funext x
      rw [Subsingleton.elim x 0]
      simp [besselSymbol, Specs.AN06.FunctionSpaces.besselSymbol]
    change multiplier (besselSymbol s) T = T
    rw [he]
    exact DFunLike.congr_fun (besselPotential_zero 0) T
  rw [hj]
  have hs : inhomogeneousTriebelLizorkinNorm a s p.val 2 T = ‖lowValue a T‖ₑ :=
    (scalarNorms a s p.one_lt.le (by norm_num : (1 : ℝ≥0∞) ≤ 2) T).2
  rw [hs]
  let : IsFiniteMeasure (volume : Measure (Euclidean 0)) := ⟨by rw [volZero]; simp⟩
  let f : Euclidean 0 → ℂ := fun _ => lowValue a T
  have hf : MemLp f p.val volume := memLp_const _
  refine ⟨hf.toLp f, ?_, ?_⟩
  · apply (regularLp_eq_iff _ _).mpr
    intro φ
    have h := (C06_01.dimensionZero.2 a T).1
    change block a.low T = T at h
    rw [← C06_01.regularFunctionBlockFun _ T (C06_01.blockFunTemperate _ T)] at h
    conv_rhs => rw [← h]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, Subsingleton.elim x 0]
    rfl
  · rw [Lp.enorm_toLp, eLpNorm_const _ (zero_lt_one.trans p.one_lt).ne'
        (by intro h; have := volZero; simp [h] at this), volZero, ENNReal.one_rpow, mul_one]

theorem isomorphism : Specs.JointAnalysis.AN11.BesselSquare.isomorphismType := by
  intro d a s p
  by_cases hd : d = 0
  · subst d
    refine ⟨1, 1, one_pos, one_pos, fun T => ?_⟩
    obtain ⟨g, hg, hn⟩ := scalar a s p T
    constructor
    · exact iff_of_true (hn ▸ (show ‖g‖ₑ < ∞ from enorm_lt_top))
        ⟨g, hg, fun u hu => regularLp_injective (hu.trans hg.symm)⟩
    intro u
    refine ⟨graph s T (regularLp u), fun hu => ?_⟩
    have he : u = g := regularLp_injective (hu.trans hg.symm)
    rw [he, hn, ENNReal.coe_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  let : Fact (1 < p.val) := ⟨p.one_lt⟩
  let : Fact (p.val < ∞) := ⟨p.lt_top⟩
  obtain ⟨χ⟩ := cutoff_nonempty d
  let r : InhomogeneousResolution d := ⟨canonicalLow χ, canonicalAnnular χ,
    FourierAN06.Scales.canonicalInhomogeneous_partition χ⟩
  obtain ⟨A, B, hA, hB, h⟩ := (C06_01.inhomogeneousTriebelLizorkinBanach
    a s p.val 2 p.one_lt.le p.lt_top (by norm_num)).2 r
  obtain ⟨C, hC, hc⟩ := besselSquareNormEquivalence (Nat.pos_of_ne_zero hd) χ s p
  have hcpos := zero_lt_one.trans_le hC
  refine ⟨C * A, B * C, mul_pos hcpos hA, mul_pos hB hcpos, fun T => ?_⟩
  obtain ⟨h₁, h₂⟩ := h T
  have hm := FourierAN06.Scales.canonicalInhomogeneous_squareNorm_matches χ r rfl rfl s p.val T
  rw [hm] at h₁ h₂
  obtain ⟨hmem, hb⟩ := hc T
  constructor
  · refine Iff.trans ?_ (hasLpRepresentative_iff_existsUnique (p := p.val) (J s T))
    refine Iff.trans ?_ hmem.symm
    exact ⟨fun ht => h₁.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ht),
      fun ht => h₂.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ht)⟩
  intro g
  refine ⟨graph s T (regularLp g), fun hg => ?_⟩
  obtain ⟨hl, hu⟩ := hb g hg
  have hl' := (ENNReal.inv_mul_le_iff (show (C : ℝ≥0∞) ≠ 0 by exact_mod_cast hcpos.ne')
    ENNReal.coe_ne_top).mp hl
  rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
  exact ⟨hl'.trans (mul_le_mul' le_rfl h₁), h₂.trans (mul_le_mul' le_rfl hu)⟩

end JointAnalysis.AN11.BesselSquare
