import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineTwoReadings
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineConditionalHits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecordAccess
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace OrdinaryV89.AffineTwoReadings

open AffineRecords AffineModelSpec AffineFieldsSpec AffineCentreSpec AffineGroupsSpec
  AffineConditionalHitsSpec AffineRecordAccessSpec AffineRecordCodeSpec
open AffineTwoReadingsSpec hiding forms

open private shift_coords ae_inverse_properties reading_after_division probe_in_row
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecordAccess
open private root window_slope_ne window_intercept_ne affine_divides_iff root_eq_iff
  primeDivides_iff fiberLaw fiberLaw_probability fiberLaw_real measurableSet_misses_group
  rectangleSpace_le from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineConditionalHits
open private primeDivides_mul from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePartition

noncomputable section

abbrev forms : formsType := AffineTwoReadingsSpec.forms

local instance (p : Nat.Primes) : Fact (p.val ^ 1).Prime := ⟨by simpa using p.property⟩

theorem addresses : addressesStatement := by
  intro e i z l
  fin_cases l <;> constructor <;>
    norm_num [AffineTwoReadingsSpec.forms, address, argument, probePosition, affineValue] <;> ring

theorem reports : reportsStatement := by
  intro k v A R hR e i
  let P := A.prefixModel
  have hW (l : Fin 2) : ∀ᵐ x ∂reference A,
      R.W l (P.D e (shiftAt A (R.forms l).intercept (P.D (R.forms l).slope x))) =
        readAt R l (R.forms l).intercept x := by
    have hinv : ∀ᵐ x ∂reference A, R.W l (P.D e x) = R.W l x :=
      ((AffineReference.measurable_dilationInvariantUnder A univ (R.W l)).mp
        (R.measurable_W l)).2 e (mem_univ e)
    have hs := (AffineReference.shift_nonsingular A (R.forms l).intercept).quasiMeasurePreserving
    have hd := AffineReference.dilation_nonsingular A (R.forms l).slope
    exact hd.ae (p := fun t =>
      R.W l (P.D e (shiftAt A (R.forms l).intercept t)) =
        R.W l (shiftAt A (R.forms l).intercept t))
      (hs.ae (p := fun t => R.W l (P.D e t) = R.W l t) hinv)
  have hgood := ae_inverse_properties A e _ (ae_all_iff.mpr hW) (i : ℤ)
  filter_upwards [hgood] with y hy hdiv
  have hphase : shiftAt A (i : ℤ) y ∈ P.toPrefixData.phase e := by
    change ProfiniteInt.Divides e.val (P.z (shiftAt A (i : ℤ) y))
    rwa [(shift_coords A i y).1]
  obtain ⟨hd, hw⟩ := hy hphase
  have hread (l : Fin 2) :
      readAt R l (R.forms l).intercept (dividedSample A e (i : ℤ) y) =
        readAt R l (address e (i : ℤ) l) y := by
    rw [← hw l, reading_after_division R e (i : ℤ) l hd,
      show probePosition (R.forms l) e (i : ℤ) = address e (i : ℤ) l by
        rw [hR]
        exact (addresses e (i : ℤ) (shiftedResidue A (i : ℤ) y) l).1]
    rfl
  have h₀ := hread 0
  have h₁ := hread 1
  unfold readAt at h₀ h₁
  rw [hR] at h₀ h₁
  constructor
  · simpa [readAt, hR, AffineTwoReadingsSpec.forms, address, A.prefixModel.dilate_one] using h₀
  · simpa [readAt, hR, AffineTwoReadingsSpec.forms, address] using h₁

theorem recorded : recordedStatement := by
  classical
  intro k v A R hR lambda Y T₀ n i partition e y hy l
  have he := (Finset.mem_filter.mp hy.1).1
  have heT := (AffineCentre.mem_divisorSet _ _ _ _).mp he
  have hj : probePosition (R.forms l) e (i.val : ℤ) = address e (i.val : ℤ) l := by
    rw [hR]
    exact (addresses e _ (shiftedResidue A (i.val : ℤ) y) l).1
  rw [← hj]
  refine ⟨probe_in_row _ _ e heT.1.2 i, ?_⟩
  have hc := AffinePartition.countOfDivisionGate partition R.forms _ T₀.val e he
    (shiftedResidue A (i.val : ℤ) y) hy.2 l
  have ht : affineValue (R.forms l) e (shiftedResidue A (i.val : ℤ) y) =
      (R.forms l).slope.val * A.prefixModel.z y +
        (probePosition (R.forms l) e (i.val : ℤ) : ProfiniteInt) := by
    push_cast [affineValue, shiftedResidue, probePosition]
    ring
  rwa [ht] at hc

theorem factors : factorsStatement := by
  intro P K T₀ e z hdiv
  obtain ⟨x, rfl⟩ := (CodingWeight.divides_iff e z).mp hdiv
  have hf (l : Fin 2) :
      argument e ((e.val : ProfiniteInt) * x) l =
        (e.val : ProfiniteInt) * argument 1 x l := by
    fin_cases l <;> norm_num [argument] <;> ring
  refine ⟨fun l => (CodingWeight.divides_iff e _).mpr ⟨argument 1 x l, (hf l).symm⟩, ?_⟩
  intro he
  obtain ⟨_, S, hS, hK, hprod⟩ := (AffineCentre.mem_divisorSet P K T₀ e).mp he
  refine ⟨S, hS, hK, hprod, ?_⟩
  intro p hp l
  rw [hf]
  exact primeDivides_mul (e := e) (hprod ▸ (AffineCentre.prime_dvd_primeProduct p S).mpr hp) _

theorem residues : residuesStatement := by
  intro repeatFirst p l hp
  let a := forms repeatFirst l
  have hs : a.slope.val < p.val := by
    cases repeatFirst <;> fin_cases l <;> norm_num [a, forms, AffineTwoReadingsSpec.forms] at hp ⊢ <;>
      omega
  have hb : a.intercept.natAbs < p.val := by
    cases repeatFirst <;> fin_cases l <;> norm_num [a, forms, AffineTwoReadingsSpec.forms] at hp ⊢ <;>
      omega
  have hroot (e : ℕ+) : root p a e = targetResidue repeatFirst p e l := by
    cases repeatFirst <;> fin_cases l <;>
      norm_num [a, forms, AffineTwoReadingsSpec.forms, root, targetResidue]
  refine ⟨fun e z => ?_, fun e e' => ?_⟩
  · rw [← hroot e]
    exact affine_divides_iff p a e z (window_slope_ne p a hs)
  · rw [← hroot e, ← hroot e']
    exact root_eq_iff p a e e' (window_slope_ne p a hs) (window_intercept_ne p a hb)

theorem twoHit : twoHitStatement := by
  intro repeatFirst lambda hlambda ε hε
  let τ := ε / 3
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨δ, hδ, hY⟩ :=
    AffineConditionalHits.uniformEstimates lambda 2 (forms repeatFirst) hlambda (by decide) τ hτ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hY] with Y hY
  intro P h β c partition hmass T₀ z E eligible hpos e he e' he' hne
  have hN : 0 < eligibleCount E P (cutoffCount lambda) z :=
    Finset.card_pos.mpr ⟨e, he⟩
  obtain ⟨hm, hg, _⟩ := hY partition hmass T₀ z hpos hN
  refine ⟨?_, ((hg e he).2 e' he' hne).trans (by dsimp [τ]; linarith)⟩
  intro g J M
  let μ := fiberLaw P z
  let : IsProbabilityMeasure μ := fiberLaw_probability hpos
  have hM (d : ℕ+) : MeasurableSet (M d) :=
    rectangleSpace_le _ _ (measurableSet_misses_group J _ d)
  have hpair : μ.real ((M e)ᶜ ∩ (M e')ᶜ) =
      1 - μ.real (M e) - μ.real (M e') + μ.real (M e ∩ M e') := by
    rw [← compl_union, probReal_compl_eq_one_sub ((hM e).union (hM e'))]
    linarith [measureReal_union_add_inter (μ := μ) (s := M e) (hM e')]
  have h₁ : |μ.real (M e) - Real.exp (-β)| < τ := by
    rw [fiberLaw_real]
    exact (hm g e he).1
  have h₂ : |μ.real (M e') - Real.exp (-β)| < τ := by
    rw [fiberLaw_real]
    exact (hm g e' he').1
  have h₃ : |μ.real (M e ∩ M e') - Real.exp (-2 * β)| < τ := by
    rw [fiberLaw_real]
    exact (hm g e he).2 e' he' hne
  have hexp : Real.exp (-2 * β) = Real.exp (-β) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at h₃
  rw [← fiberLaw_real, hpair, abs_lt]
  rw [abs_lt] at h₁ h₂ h₃
  dsimp [τ] at h₁ h₂ h₃
  constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

theorem zeroIntercept : zeroInterceptStatement := by
  intro a Y p z ha hp hz h
  have hap : a.val < p.val := by exact_mod_cast ha.trans hp
  rw [primeDivides_iff] at h hz
  change localResidue p ((a.val : PrimeIntegers p) * z p) = 0 at h
  rw [map_mul, map_natCast] at h
  have ha0 := window_slope_ne p (⟨a, 1, by decide⟩ : Reading) hap
  exact hz ((mul_eq_zero.mp h).resolve_left ha0)

end
end OrdinaryV89.AffineTwoReadings
