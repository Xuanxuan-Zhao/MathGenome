import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.KoebeCoefficient
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D05_02
import Batteries.Tactic.OpenPrivate

namespace FourVolumeAnalysis.AN04.D05_02
open D12Complex KoebeCoefficient Filter
open scoped Topology
open private holoSlope from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.KoebeCoefficient

private lemma zeroD : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]

theorem omittedValue : Specs.FourVolumeAnalysis.AN04.D05_02.omittedValue_type := by
  intro f hf w hw
  have nw : w ≠ 0 := fun e => hw ⟨0, zeroD, hf.2.2.1.trans e.symm⟩
  let d := fun z => 1 - f z / w
  let g := fun z => f z / d z
  have nd (z : ℂ) (hz : z ∈ unitDisk) : d z ≠ 0 := by
    intro e
    exact hw ⟨z, hz, (div_eq_one_iff_eq nw).mp (sub_eq_zero.mp e).symm⟩
  have dd (z : ℂ) (hz : z ∈ unitDisk) :
      HasDerivAt d (-(deriv f z / w)) z :=
    (((hf.1.2 z hz).hasDerivAt.div_const w).const_sub 1)
  have hs := holoSlope hf.1
  have fact (z : ℂ) : f z = z * dslope f 0 z := by
    simpa [hf.2.2.1] using (sub_smul_dslope f 0 z).symm
  have a := (coefficient_mul (f := f) hs (fun z _ => fact z)).2
  have hu : HolomorphicOn unitDisk (fun z => dslope f 0 z / d z) :=
    ⟨hf.1.1, fun z hz => (hs.2 z hz).div (dd z hz).differentiableAt (nd z hz)⟩
  obtain ⟨dg, ag⟩ := coefficient_mul (f := g) hu (fun z _ => by
    change f z / d z = z * (dslope f 0 z / d z)
    rw [← mul_div_assoc, ← fact])
  have hg : NormalizedUnivalent g := by
    refine ⟨⟨hf.1.1, fun z hz => (hf.1.2 z hz).div
      (dd z hz).differentiableAt (nd z hz)⟩, ?_, by simp [g,hf.2.2.1], ?_⟩
    · intro x hx y hy h
      apply hf.2.1 hx hy
      have cross := (div_eq_div_iff (nd x hx) (nd y hy)).mp h
      simp only [d, div_eq_mul_inv] at cross
      linear_combination cross
    · simpa [d,dslope_same,hf.2.2.1,hf.2.2.2] using dg
  have coeff : secondCoefficient g = secondCoefficient f + 1 / w := by
    rw [ag, ((hs.2 0 zeroD).hasDerivAt.fun_div (dd 0 zeroD) (nd 0 zeroD)).deriv, a]
    simp [d,dslope_same,hf.2.2.1,hf.2.2.2]
  refine ⟨nw, hg, coeff, ?_⟩
  have bound : 1 / ‖w‖ ≤ 4 := by
    calc
      _ = ‖(1 : ℂ) / w‖ := by rw [norm_div,norm_one]
      _ = ‖secondCoefficient g - secondCoefficient f‖ := by rw [coeff, add_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (coefficientBound g hg)
        (coefficientBound f hf)).trans (by norm_num))
  rw [div_le_iff₀ (norm_pos_iff.mpr nw)] at bound
  linarith

theorem rotations : Specs.FourVolumeAnalysis.AN04.D05_02.rotations_type := by
  intro c hc
  obtain ⟨h, a⟩ := koebeRotation c hc
  exact ⟨h, by rw [a, norm_mul, hc, mul_one]; norm_num⟩

theorem quarterTheorem : Specs.FourVolumeAnalysis.AN04.D05_02.quarterTheorem_type := by
  intro f hf
  refine ⟨coefficientBound f hf, ?_, ?_, ?_⟩
  · intro w hw
    by_contra h
    exact (not_lt_of_ge (omittedValue f hf w h).2.2.2) hw
  · intro h
    obtain ⟨c, hc, _, he⟩ := equalityCase f hf h
    exact ⟨c, hc, he⟩
  · rintro ⟨c, hc, he⟩
    have e : f =ᶠ[𝓝 0] fun z => z / (1 - c*z)^2 :=
      Eventually.mono (hf.1.1.mem_nhds zeroD) he
    unfold secondCoefficient
    rw [e.deriv.deriv.self_of_nhds]
    exact (rotations c hc).2

theorem sharpness : Specs.FourVolumeAnalysis.AN04.D05_02.sharpness_type := by
  let k := fun z : ℂ => z / (1 - z)^2
  have ko : NormalizedUnivalent k ∧ secondCoefficient k = 2 := by
    simpa [k] using koebeRotation 1 norm_one
  have om : (-1 / 4 : ℂ) ∉ k '' unitDisk := by
    rintro ⟨z, hz, eq⟩
    have lt : ‖z‖ < 1 := hz
    have nz : 1 - z ≠ 0 := by
      intro h
      rw [← sub_eq_zero.mp h, norm_one] at lt
      exact lt_irrefl _ lt
    have cross := (div_eq_div_iff (pow_ne_zero 2 nz) (by norm_num : (4 : ℂ) ≠ 0)).mp eq
    have sq : (z + 1)^2 = 0 := by linear_combination cross
    have ez : z = -1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp sq)
    rw [ez, norm_neg, norm_one] at lt
    exact lt_irrefl _ lt
  refine ⟨ko.1, ko.2, om, ?_⟩
  intro r hr sub
  apply om
  apply sub
  change ‖(-1 / 4 : ℂ)‖ < r
  rw [norm_div, norm_neg, norm_one, show ‖(4 : ℂ)‖ = 4 by norm_num]
  exact hr

end FourVolumeAnalysis.AN04.D05_02
