import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_11
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.BesselLog
import MathGenome.Internal.ODEDynamics.D13Unified.Ch09.SingularExamples

noncomputable section
namespace FourVolumes.EQ02.C04_11
open Specs.D13Unified.Ch09.Indicial Specs.D13Unified.Ch09.Resonance
open Specs.D13Unified.Ch09.Frobenius
open D13Unified.Ch09.Frobenius D13Unified.Ch09.Resonance D13Unified.Ch09.SingularExamples

theorem regularSingular : Specs.FourVolumes.EQ02.C04_11.regularSingular := by
  refine ⟨?_, ?_, ?_, ?_, ?_, BesselLog.besselLog⟩
  · intro E L r hr hn
    obtain ⟨a, ⟨_, ha, hy⟩, _⟩ := frobenius E L r hr hn
    exact ⟨series a, ha.1, ha.2.2.1, hy⟩
  · intro E L r s hr hs h
    obtain ⟨_, hn, hk⟩ := rootSeparation E r s hr hs h
    obtain ⟨a, ⟨ca, ha, hy⟩, _⟩ := frobenius E L r hr hn
    obtain ⟨b, ⟨cb, hb, hw⟩, _⟩ := frobenius E L s hs hk
    exact ⟨series a, series b, ⟨ha.1, ha.2.2.1, hy⟩, ⟨hb.1, hb.2.2.1, hw⟩,
      independentSolutions E L r s hr hs h a b ca cb⟩
  · intro E L r s m hrs hm
    obtain ⟨a, ha, ρ, hρ, lt, b, c, hb, hn, hw, hi⟩ := resonance E L r s m hrs hm
    refine ⟨a, ha, ρ, hρ, lt, b, ?_⟩
    by_cases h : m = 0
    · subst m
      have he : r = s := sub_eq_zero.mp (by simpa using hm)
      subst s
      refine ⟨1, hb, fun _ => one_ne_zero, hn, ?_, ?_⟩
      · simpa only [secondFunction, ite_true, one_mul, add_comm, powerValue, restrictBranch] using hw
      · simpa only [secondFunction, ite_true, one_mul, add_comm, powerValue, restrictBranch] using hi
    · simp only [secondFunction, if_neg h] at hw hi
      exact ⟨c, hb, fun he => (h he).elim, hn, hw, hi⟩
  · intro R hR L ν hn
    exact eulerDistinct R hR 1 (-(ν^2)) L ν (-ν) (by ring) (by ring)
      (fun h => hn (by linear_combination h / 2))
  · intro R hR L
    have hz : powerValue L 0 = fun _ => 1 := by funext z; simp [powerValue]
    simpa [hz] using eulerRepeated R hR 1 0 0 L (by ring) (by ring)

end FourVolumes.EQ02.C04_11
