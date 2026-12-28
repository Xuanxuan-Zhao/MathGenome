import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.EllipticCounts
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.PositivePeriods
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.DivisorSumConstraint

namespace FourVolumeAnalysis.AN04.EllipticCounts
open Set D12Complex D12Complex.TorusSurface D12Complex.EllipticResidueSum

theorem residues : Specs.FourVolumeAnalysis.AN04.EllipticCounts.residues := by
  intro a b hab F hF hp
  have hm : ∀ z, MeromorphicAt (scalarFinitePart F) z :=
    fun z => LocalQuotientsArithmetic.scalar_meromorphicAt univ F hF z (mem_univ z)
  have hf : Periodic a b (scalarFinitePart F) :=
    fun z l hl => congrArg finiteCoordinate (hp z l hl)
  refine ⟨hm, hf, ?_⟩
  obtain ⟨d, _, ha, hd, he⟩ := PositivePeriods.orient a b hab
  have hfd := (PositivePeriods.periodic_iff a b d he _).mpr hf
  have hfin := finite_poleClasses a d ha hd _ hm hfd
  have hex := exists_complete_representatives a d ha hd _ hm hfd
  have hs := residue_sum a d ha hd _ hm hfd
  apply (PositivePeriods.quotient_iff a b d he (fun _ q =>
    let S := poleSet (scalarFinitePart F)
    let complete := fun s : Finset ℂ =>
      (↑s : Set ℂ) ⊆ S ∧ InjOn q ↑s ∧ q '' ↑s = q '' S
    (q '' S).Finite ∧ (∃ s, complete s) ∧
    ∀ s, complete s → ∑ z ∈ s, Residue.residue (scalarFinitePart F) z = 0)).mp
  exact ⟨hfin, hex, hs⟩

theorem counts : Specs.FourVolumeAnalysis.AN04.EllipticCounts.counts := by
  intro a b hab F hF hp hn
  obtain ⟨d, _, ha, hd, he⟩ := PositivePeriods.orient a b hab
  have hpd := (PositivePeriods.periodic_iff a b d he F).mpr hp
  have h := DivisorDegree.divisor_degree a d ha hd F hF hpd hn
  apply (PositivePeriods.quotient_iff a b d he (fun L q =>
  ∃ N : ℕ, 0 < N ∧ ∃ Z P : (ℂ ⧸ L.toAddSubgroup) →₀ ℕ,
    (∀ z : ℂ,
      meromorphicOrderAt (scalarFinitePart F) z ≠ ⊤ ∧
      Z (q z) = (meromorphicOrderAt (scalarFinitePart F) z).untop₀.toNat ∧
      P (q z) = (-(meromorphicOrderAt (scalarFinitePart F) z).untop₀).toNat) ∧
    Z.sum (fun _ n => n) = N ∧ P.sum (fun _ n => n) = N ∧
    ∀ c : ℂ, ∃ V : (ℂ ⧸ L.toAddSubgroup) →₀ ℕ,
      (∀ z : ℂ,
        meromorphicOrderAt (fun w => scalarFinitePart F w - c) z ≠ ⊤ ∧
        V (q z) =
          (meromorphicOrderAt (fun w => scalarFinitePart F w - c) z).untop₀.toNat ∧
        (V (q z) ≠ 0 ↔ F z = sphereFinite c)) ∧
      V.sum (fun _ n => n) = N)).mp
  obtain ⟨N, hN, Z, P, hz, hZ, hP, hv⟩ := h
  refine ⟨N, hN, Z, P, hz, hZ, hP, fun c => ?_⟩
  obtain ⟨V, hV, ht⟩ := hv c
  exact ⟨V, fun z => ⟨(hV z).1, (hV z).2.1, (hV z).2.2.1⟩, ht⟩

theorem sum_constraint : Specs.FourVolumeAnalysis.AN04.EllipticCounts.sum_constraint := by
  intro a b hab F hF hp hn A B
  obtain ⟨d, _, ha, hd, he⟩ := PositivePeriods.orient a b hab
  have hpd := (PositivePeriods.periodic_iff a b d he F).mpr hp
  have h := DivisorSumConstraint.divisor_sum_constraint a d ha hd F hF hpd hn A B
  classical
  apply (PositivePeriods.quotient_iff a b d he (fun L q =>
    (∀ z : ℂ,
      (A.map q).count (q z) = (meromorphicOrderAt (scalarFinitePart F) z).untop₀.toNat ∧
      (B.map q).count (q z) = (-(meromorphicOrderAt (scalarFinitePart F) z).untop₀).toNat) →
    A.sum - B.sum ∈ L)).mp
  exact h

end FourVolumeAnalysis.AN04.EllipticCounts
