import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.FamilySampling
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Families
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.AveragedWeights

open Filter MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.FamilySampling

open CodingTableSpec CodingFamilySamplingSpec CodingSameSpec
open ShiftLimits.Coding

universe u v

theorem blockPrimeCoprime : FamilySamplingSpec.blockPrimeCoprimeStatement.{u} :=
  Families.samplingBounds.{u,0}.1

theorem decodedRowSampling : FamilySamplingSpec.decodedRowSamplingStatement.{u,v} :=
  Families.decodedRowSampling

theorem pairedRowSampling : FamilySamplingSpec.pairedRowSamplingStatement.{u,v} :=
  Families.samplingBounds.{u,v}.2.2.1

theorem rateTendsToZero : FamilySamplingSpec.rateTendsToZeroStatement := by
  intro κ hκ length hlength
  exact (Families.samplingBounds.{0,0}.2.2.2 κ hκ).comp hlength

theorem secondMoment : FamilySamplingSpec.secondMomentStatement :=
  AveragedWeights.secondMoment

theorem separatedMoment : FamilySamplingSpec.separatedMomentStatement.{u} :=
  AveragedWeights.separatedMoment

private theorem rowChoice_isRowStep {κ : ℝ} {n B : ℕ} {E : Finset ℕ}
    {a : Table κ n} (r : RowChoice κ E) (x : r.Draw B a)
    (hpos : 0 < r.step B a x) : RowStep a B E (positiveNat (r.step B a x)) := by
  have hval : (positiveNat (r.step B a x)).val = r.step B a x :=
    max_eq_right hpos
  cases r with
  | level j => exact Or.inl ⟨j, x, hval⟩
  | test t d hd => exact Or.inr ⟨t, d, hd, x.val, x.property, hval⟩

theorem sameSample : FamilySamplingSpec.sameSampleStatement.{u} := by
  intro κ hκ hκ' B hB E hE
  obtain ⟨C, hC, hallowed⟩ := AveragedWeights.allowedRows κ hκ hκ' B hB E hE
  obtain ⟨_, _, _, hsteps, _, _, _⟩ := Families.familyBounds
  obtain ⟨_, _, hband⟩ := hsteps κ hκ hκ' B hB E hE
  refine ⟨C, hC, ?_⟩
  intro Ω _ P length O data hcode
  have hlength := hcode.2.2.1.1
  filter_upwards [hlength.eventually hallowed, hlength.eventually hband,
    blockPrimeCoprime κ B hB E hE O data hcode] with j hrow hband hcop
  intro w r hw
  refine hrow (length j) rfl (data j) O w r ?_ ?_
  · intro a x q hq
    have hscale : 0 < scale a := by
      unfold scale
      positivity
    have hle : scale a ≤ r.step B a x := by
      cases r with
      | level k => exact ((hband a).1 k x).1
      | test t d hd => exact ((hband a).2 t d hd x.val x.property).1
    have hpos := hscale.trans_le hle
    have hs := rowChoice_isRowStep r x hpos
    have h := hcop a _ hs q hq
    rw [show (positiveNat (r.step B a x)).val = r.step B a x from max_eq_right hpos] at h
    exact q.property.coprime_iff_not_dvd.mp h
  · exact fun a x q hq => q.property.coprime_iff_not_dvd.mp (hw a x q hq)

end ComplexShiftLimits.Companion.FamilySampling
