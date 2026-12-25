import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GradedPieces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_05_Dimension
import MathGenome.Internal.AlgebraCore.P103.Ch06.HilbertSerreDimension
import Mathlib.RingTheory.Ideal.Colon

namespace JointGeometry.GEO02.C04_05_Dimension

open ModuleDefs GradedPieces
open Specs.JointGeometry.GEO02.GradedPieces (idealQuotientPiece rankOneSubmodule rankOneQuotientEquiv)
open P103.HilbertSerreLength (RationalPresentation shiftedSeries)
open P103.HilbertSerreDimension (fieldHilbertFunction)
open P103.Specs.Ch06.DimensionConventions (moduleDimensionValue)

noncomputable section

abbrev standardFieldHilbertFunction :=
  @Specs.JointGeometry.GEO02.C04_05_Dimension.standardFieldHilbertFunction

/-- The ordinary ideal quotient and its unshifted rank-one presentation
have the same Hilbert series in every degree. -/
theorem standardFieldHilbertFunction_eq_rankOne {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (Polynomial k n)) :
    standardFieldHilbertFunction I =
      ResolutionDefs.hilbertSeries (fun _ : Fin 1 => 0) (rankOneSubmodule I) := by
  funext j
  let Q := ResolutionDefs.quotientDegreePiece (fun _ : Fin 1 => 0) (rankOneSubmodule I) j
  let E := (rankOneQuotientEquiv I).restrictScalars k
  have hmap : Q.map E.toLinearMap = idealQuotientPiece I j :=
    rankOneQuotientEquiv_map_piece I j
  change (Module.finrank k (idealQuotientPiece I j) : ℤ) = (Module.finrank k Q : ℤ)
  apply congrArg (fun a : ℕ => (a : ℤ))
  exact (congrArg (fun V : Submodule k (Polynomial k n ⧸ I) => Module.finrank k V)
    hmap).symm.trans (E.finrank_map_eq Q)

private theorem shiftedSeries_of_le {h : ℤ → ℤ} {a b : ℤ} (hab : a ≤ b)
    (hb : ∀ j < b, h j = 0) :
    shiftedSeries h a = PowerSeries.X ^ (b - a).toNat * shiftedSeries h b := by
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_X_pow_mul']
  have hcast : (((b - a).toNat : ℕ) : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  split_ifs with hi
  · simp only [shiftedSeries, PowerSeries.coeff_mk]
    have he : a + (i : ℤ) = b + ((i - (b - a).toNat : ℕ) : ℤ) := by omega
    rw [he]
  · simp only [shiftedSeries, PowerSeries.coeff_mk]
    exact hb _ (by omega)

private theorem presentation_at_zero {h : ℤ → ℤ} {b : ℤ} {p : Polynomial ℤ} {d : ℕ}
    (hp : RationalPresentation h b p d) (hneg : ∀ j < 0, h j = 0) :
    ∃ r : Polynomial ℤ, RationalPresentation h 0 r d ∧ r.eval 1 = p.eval 1 := by
  obtain ⟨hb, hp⟩ := hp
  by_cases hzero : 0 ≤ b
  · refine ⟨Polynomial.X ^ (b - 0).toNat * p, ⟨hneg, ?_⟩, by simp⟩
    rw [shiftedSeries_of_le hzero hb, mul_assoc, hp]
    simp
  · let m := (0 - b).toNat
    have hmul :
        PowerSeries.X ^ m * (shiftedSeries h 0 * (1 - PowerSeries.X) ^ d) =
          (p : PowerSeries ℤ) := by
      rw [← mul_assoc, ← shiftedSeries_of_le (le_of_not_ge hzero) hneg]
      exact hp
    have hdvd : Polynomial.X ^ m ∣ p := by
      apply Polynomial.X_pow_dvd_iff.mpr
      intro i hi
      rw [← Polynomial.coeff_coe, ← hmul, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (not_le_of_gt hi)]
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨r, ⟨hneg, ?_⟩, by rw [hr]; simp⟩
    apply mul_left_cancel₀ (a := PowerSeries.X ^ m) (pow_ne_zero _ PowerSeries.X_ne_zero)
    rw [hmul, hr]
    simp

private theorem exponent_le_of_reduced {h : ℤ → ℤ} {d e : ℕ} {p r : Polynomial ℤ}
    (hp : RationalPresentation h 0 p d) (hred : d = 0 ∨ p.eval 1 ≠ 0)
    (hr : RationalPresentation h 0 r e) : d ≤ e := by
  by_contra! he
  have hd : d = e + (d - e) := by omega
  have hpoly : p = r * (1 - Polynomial.X) ^ (d - e) := by
    apply Polynomial.coe_injective ℤ
    calc
      (p : PowerSeries ℤ) = shiftedSeries h 0 * (1 - PowerSeries.X) ^ d := hp.2.symm
      _ = (r : PowerSeries ℤ) * (1 - PowerSeries.X) ^ (d - e) := by
        conv_lhs => rw [hd, pow_add, ← mul_assoc, hr.2]
      _ = ((r * (1 - Polynomial.X) ^ (d - e) : Polynomial ℤ) : PowerSeries ℤ) := by simp
  have hvanish : p.eval 1 = 0 := by
    have hpos : d - e ≠ 0 := by omega
    simp [hpoly, zero_pow hpos]
  rcases hred with hz | hn
  · omega
  · exact hn hvanish

private theorem hilbertFunction_eq_zero_of_piece_eq_bot {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (Polynomial k n)} {j : ℤ} (hj : idealQuotientPiece I j = ⊥) :
    standardFieldHilbertFunction I j = 0 := by
  change (Module.finrank k (idealQuotientPiece I j) : ℤ) = 0
  rw [show Module.finrank k (idealQuotientPiece I j) =
      Module.finrank k (⊥ : Submodule k (Polynomial k n ⧸ I)) from
    congrArg (fun V : Submodule k (Polynomial k n ⧸ I) => Module.finrank k V) hj]
  simp

theorem hilbertSeriesDimension :
    Specs.JointGeometry.GEO02.C04_05_Dimension.hilbertSeriesDimensionType := by
  intro k _ n I hproper hI
  let : Nontrivial (Polynomial k n ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hproper
  let G := polynomialGrading k n
  let U := idealQuotientGrading G (fun _ => rfl) I hI
  let hconn := polynomialGrading_connected k n
  have hfun : fieldHilbertFunction k G U hconn = standardFieldHilbertFunction I := by
    funext j
    rfl
  obtain ⟨_, d, b, p, q, hdim, hp, hred, hq, hz, hdeg⟩ :=
    P103.HilbertSerreDimension.hilbert_serre k G U hconn (polynomialGrading_standard k n)
  change ringKrullDim (Polynomial k n ⧸ Module.annihilator (Polynomial k n)
    (Polynomial k n ⧸ I)) = _ at hdim
  rw [Ideal.annihilator_quotient] at hdim
  rw [hfun] at hp hq
  have hneg : ∀ j < 0, standardFieldHilbertFunction I j = 0 := by
    intro j hj
    have hpiece : idealQuotientPiece I j = ⊥ := by
      simp [idealQuotientPiece, Specs.JointGeometry.GEO02.GradedPieces.polynomialPiece, hj]
    exact hilbertFunction_eq_zero_of_piece_eq_bot hpiece
  obtain ⟨r, hr, hreval⟩ := presentation_at_zero hp hneg
  have hrred : d = 0 ∨ r.eval 1 ≠ 0 := by rwa [hreval]
  refine ⟨d, r, q, hdim, hr, hrred, fun _ _ => exponent_le_of_reduced hr hrred,
    hq, ?_, hdeg⟩
  intro hd
  obtain ⟨hqzero, J, hJ⟩ := hz hd
  exact ⟨hqzero, J, fun j hj => by
    have heq : idealQuotientPiece I j = ⊥ := by
      ext x
      exact SetLike.ext_iff.mp (hJ j hj) x
    exact hilbertFunction_eq_zero_of_piece_eq_bot heq⟩

end

end JointGeometry.GEO02.C04_05_Dimension
