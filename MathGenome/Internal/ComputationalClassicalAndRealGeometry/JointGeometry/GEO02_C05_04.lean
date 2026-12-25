import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_04
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

namespace JointGeometry.GEO02_C05_04

open Polynomial
open scoped NNReal

private theorem nnnorm_intCast_eq_natAbs (z : ℤ) :
    ‖(z : ℂ)‖₊ = (z.natAbs : ℝ≥0) := by
  rw [← nnnorm_natAbs]
  exact Complex.nnnorm_natCast _

/-- Each multiplication by a linear root factor increases a uniform
coefficient bound by at most one plus the norm bound for the root. -/
private theorem coeff_prod_root_factors_le (R : ℝ≥0) (roots : Multiset ℂ)
    (hroots : ∀ z ∈ roots, ‖z‖₊ ≤ R) (i : ℕ) :
    ‖((roots.map (fun z => X - C z)).prod).coeff i‖₊ ≤ (1 + R) ^ roots.card := by
  induction roots using Multiset.induction_on generalizing i with
  | empty =>
    cases i with
    | zero => simp
    | succ i => simp [coeff_one]
  | cons z roots ih =>
    let p : Polynomial ℂ := (roots.map (fun w => X - C w)).prod
    have hp (j : ℕ) : ‖p.coeff j‖₊ ≤ (1 + R) ^ roots.card :=
      ih (fun w hw => hroots w (Multiset.mem_cons_of_mem hw)) j
    have hz : ‖z‖₊ ≤ R := hroots z (Multiset.mem_cons_self _ _)
    have hX : ‖(X * p).coeff i‖₊ ≤ (1 + R) ^ roots.card := by
      cases i with
      | zero => simp
      | succ i => simpa only [coeff_X_mul] using hp i
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    change ‖((X - C z) * p).coeff i‖₊ ≤ _
    rw [sub_mul, coeff_sub, coeff_C_mul, pow_succ', add_mul, one_mul]
    exact (nnnorm_sub_le _ _).trans
      (add_le_add hX (by rw [nnnorm_mul]; exact mul_le_mul' hz (hp i)))

private theorem cauchyBound_map_int_le (f : Polynomial ℤ) (hf : f.leadingCoeff ≠ 0) :
    (f.map (Int.castRingHom ℂ)).cauchyBound ≤
      ((1 + (Finset.range f.natDegree).sup (fun i => (f.coeff i).natAbs) : ℕ) : ℝ≥0) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  let M := (Finset.range f.natDegree).sup (fun i => (f.coeff i).natAbs)
  rw [cauchyBound, natDegree_map_eq_of_injective hinj, leadingCoeff_map_of_injective hinj]
  change _ / ‖(f.leadingCoeff : ℂ)‖₊ + 1 ≤ ((1 + M : ℕ) : ℝ≥0)
  have hlead : 1 ≤ ‖(f.leadingCoeff : ℂ)‖₊ := by
    rw [nnnorm_intCast_eq_natAbs]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hf))
  have hsup : (Finset.range f.natDegree).sup
      (fun i => ‖(f.map (Int.castRingHom ℂ)).coeff i‖₊) ≤ (M : ℝ≥0) := by
    apply Finset.sup_le
    intro i hi
    rw [coeff_map]
    change ‖(f.coeff i : ℂ)‖₊ ≤ _
    rw [nnnorm_intCast_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun j => (f.coeff j).natAbs) hi)
  rw [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ≥0)]
  exact add_le_add_left ((div_le_self (by positivity) hlead).trans hsup) 1

/-- The source's coefficient bound for all nonzero integer polynomial factors. -/
theorem integerFactorCoefficientBound :
    Specs.JointGeometry.GEO02_C05_04.integerFactorCoefficientBound := by
  intro f _ hn
  dsimp only
  intro g hg hgf i
  let R : ℕ := 1 + (Finset.range f.natDegree).sup (fun j => (f.coeff j).natAbs)
  change (g.coeff i).natAbs ≤ f.leadingCoeff.natAbs * (1 + R) ^ f.natDegree
  let φ := Int.castRingHom ℂ
  let F := f.map φ
  let G := g.map φ
  have hφ : Function.Injective φ := Int.cast_injective
  have hf : f ≠ 0 := leadingCoeff_ne_zero.mp hn
  have hF : F ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hf
  have hG : G ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hg
  have hGF : G ∣ F := Polynomial.map_dvd φ hgf
  have hroots (z : ℂ) (hz : z ∈ G.roots) : ‖z‖₊ ≤ (R : ℝ≥0) := by
    have hzF : F.IsRoot z :=
      ((mem_roots hG).mp hz).dvd hGF
    exact (hzF.norm_lt_cauchyBound hF).le.trans (cauchyBound_map_int_le f hn)
  have hsplit : G.Splits := IsAlgClosed.splits G
  let p : Polynomial ℂ := (G.roots.map (fun z => X - C z)).prod
  have hfac : G = C G.leadingCoeff * p := hsplit.eq_prod_roots
  have hp : ‖p.coeff i‖₊ ≤ (1 + (R : ℝ≥0)) ^ g.natDegree := by
    have hcard : G.roots.card = g.natDegree :=
      hsplit.natDegree_eq_card_roots.symm.trans (natDegree_map_eq_of_injective hφ g)
    simpa only [hcard] using coeff_prod_root_factors_le (R : ℝ≥0) G.roots hroots i
  have hlead : g.leadingCoeff.natAbs ≤ f.leadingCoeff.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
      (Int.natAbs_dvd_natAbs.mpr (leadingCoeff_dvd_leadingCoeff hgf))
  have hdeg : g.natDegree ≤ f.natDegree := natDegree_le_of_dvd hgf hf
  have hcoeff : ‖G.coeff i‖₊ = ((g.coeff i).natAbs : ℝ≥0) := by
    rw [show G = g.map φ from rfl, coeff_map]
    exact nnnorm_intCast_eq_natAbs _
  have hGlead : ‖G.leadingCoeff‖₊ = (g.leadingCoeff.natAbs : ℝ≥0) := by
    rw [show G = g.map φ from rfl, leadingCoeff_map_of_injective hφ]
    exact nnnorm_intCast_eq_natAbs _
  have hbound : ‖G.coeff i‖₊ ≤
      (f.leadingCoeff.natAbs : ℝ≥0) * (1 + (R : ℝ≥0)) ^ f.natDegree := by
    calc
      ‖G.coeff i‖₊ = ‖G.leadingCoeff‖₊ * ‖p.coeff i‖₊ := by
        conv_lhs => rw [hfac, coeff_C_mul, nnnorm_mul]
      _ ≤ (f.leadingCoeff.natAbs : ℝ≥0) * (1 + (R : ℝ≥0)) ^ f.natDegree := by
        apply mul_le_mul'
        · rw [hGlead]
          exact_mod_cast hlead
        · exact hp.trans (pow_le_pow_right₀ (by simp) hdeg)
  rw [hcoeff] at hbound
  exact_mod_cast hbound

end JointGeometry.GEO02_C05_04
