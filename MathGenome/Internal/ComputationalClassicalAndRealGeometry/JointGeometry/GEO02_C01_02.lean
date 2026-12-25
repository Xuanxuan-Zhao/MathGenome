import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_02
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.RationalFunctions

open Polynomial
open Specs.GEO02.RationalFunctions (fraction Reduced FractionCode ValidFraction value Canonical)
open Specs.GEO02.UnitDivision
open Specs.GEO02.Xgcd (Valid denote IsMonicGcd)

open private add_spec mul_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private constant_valid constant_denote invLead_value from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd

universe u

abbrev normalize := @Specs.GEO02.RationalFunctions.normalize
abbrev add := @Specs.GEO02.RationalFunctions.add
abbrev mul := @Specs.GEO02.RationalFunctions.mul
abbrev inv := @Specs.GEO02.RationalFunctions.inv

variable {K : Type u} [Field K]

theorem reducedIffMonicGcd : Specs.GEO02.RationalFunctions.reducedIffMonicGcd.{u} := by
  classical
  intro K _ p q
  change (q.Monic ∧ IsCoprime p q) ↔ q.Monic ∧ IsMonicGcd p q 1
  constructor
  · rintro ⟨hm, a, b, hab⟩
    refine ⟨hm, ⟨?_, fun _ => monic_one, one_dvd _, one_dvd _, ?_⟩⟩
    · simp [hm.ne_zero]
    · intro c hp hq
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hp a) (dvd_mul_of_dvd_right hq b)
  · rintro ⟨hm, hg⟩
    let d := EuclideanDomain.gcd p q
    obtain ⟨z, hz⟩ := hg.2.2.2.2 d
      (EuclideanDomain.gcd_dvd_left p q) (EuclideanDomain.gcd_dvd_right p q)
    refine ⟨hm, z * EuclideanDomain.gcdA p q, z * EuclideanDomain.gcdB p q, ?_⟩
    calc
      _ = d * z := by dsimp [d]; rw [EuclideanDomain.gcd_eq_gcd_ab]; ring
      _ = 1 := hz.symm

private theorem fraction_eq_iff {p q r s : Polynomial K} (hq : q ≠ 0) (hs : s ≠ 0) :
    fraction p q = fraction r s ↔ p * s = r * q := by
  unfold fraction
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hq) (RatFunc.algebraMap_ne_zero hs),
    ← map_mul, ← map_mul, (RatFunc.algebraMap_injective K).eq_iff]

private theorem reduced_unique {p q r s : Polynomial K} (hp : Reduced p q) (hr : Reduced r s)
    (h : fraction p q = fraction r s) : (p, q) = (r, s) := by
  have hc := (fraction_eq_iff hp.1.ne_zero hr.1.ne_zero).mp h
  have hqs : q ∣ s :=
    hp.2.symm.dvd_of_dvd_mul_left (hc.symm ▸ dvd_mul_left q r)
  have hsq : s ∣ q :=
    hr.2.symm.dvd_of_dvd_mul_left (hc ▸ dvd_mul_left s p)
  have heq := eq_of_monic_of_dvd_of_natDegree_le hr.1 hp.1 hsq
    (hp.1.natDegree_le_of_dvd hr.1.ne_zero hqs)
  rw [← heq] at hc ⊢
  exact congrArg (fun t => (t, q)) (mul_right_cancel₀ hp.1.ne_zero hc)

theorem canonicalRepresentative : Specs.GEO02.RationalFunctions.canonicalRepresentative.{u} := by
  intro K _ F x
  refine ⟨(x.num, x.denom), ⟨⟨RatFunc.monic_denom x, RatFunc.isCoprime_num_denom x⟩,
    RatFunc.num_div_denom x⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨hred, heq⟩
  exact reduced_unique hred ⟨RatFunc.monic_denom x, RatFunc.isCoprime_num_denom x⟩
    (heq.trans (RatFunc.num_div_denom x).symm)

theorem canonicalZero : Specs.GEO02.RationalFunctions.canonicalZero.{u} := by
  intro K _ p q h
  have hz : fraction (0 : Polynomial K) 1 = 0 := by simp [fraction]
  constructor
  · intro heq
    exact reduced_unique h ⟨monic_one, isCoprime_one_right⟩ (heq.trans hz.symm)
  · intro heq
    have hp := congrArg Prod.fst heq
    have hq := congrArg Prod.snd heq
    change p = 0 at hp
    change q = 1 at hq
    rwa [hp, hq]

theorem canonicalCodesCover : Specs.GEO02.RationalFunctions.canonicalCodesCover.{u} := by
  intro K _ F o x
  obtain ⟨a, ha, ea⟩ := Xgcd.entriesCover F o x.num
  obtain ⟨b, hb, eb⟩ := Xgcd.entriesCover F o x.denom
  refine ⟨(a, b), ⟨ha, hb, ?_⟩, ?_⟩
  · change Reduced (denote (F := F) a) (denote (F := F) b)
    rw [ea, eb]
    exact ⟨RatFunc.monic_denom x, RatFunc.isCoprime_num_denom x⟩
  · change fraction (denote (F := F) a) (denote (F := F) b) = x
    rw [ea, eb]
    exact RatFunc.num_div_denom x

private theorem fraction_scale {c : Polynomial K} (hc : c ≠ 0) (p q : Polynomial K) :
    fraction (c * p) (c * q) = fraction p q := by
  simp only [fraction, map_mul]
  exact mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hc)

theorem normalizeExact : Specs.GEO02.RationalFunctions.normalizeExact.{u} := by
  intro K _ F o r hr
  obtain ⟨ha, hb, hb0⟩ := hr
  let P := denote (F := F)
  let w := Specs.GEO02.Xgcd.xgcd F o r.1 r.2
  obtain ⟨_, _, _, hA, hB, _, hbez, eA, eB⟩ := Xgcd.xgcdExact F o r.1 r.2 ha hb
  change Valid (F := F) o w.leftQuotient at hA
  change Valid (F := F) o w.rightQuotient at hB
  change P w.gcd = P w.left * P r.1 + P w.right * P r.2 at hbez
  change P r.1 = P w.gcd * P w.leftQuotient at eA
  change P r.2 = P w.gcd * P w.rightQuotient at eB
  change P r.2 ≠ 0 at hb0
  have hd : P w.gcd ≠ 0 := fun h => hb0 (by rw [eB, h, zero_mul])
  have hq : P w.rightQuotient ≠ 0 := fun h => hb0 (by rw [eB, h, mul_zero])
  have hc : (P w.rightQuotient).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hcoprime : IsCoprime (P w.leftQuotient) (P w.rightQuotient) := by
    refine ⟨P w.left, P w.right, mul_left_cancel₀ hd ?_⟩
    calc
      _ = P w.left * P r.1 + P w.right * P r.2 := by rw [eA, eB]; ring
      _ = _ := by rw [← hbez, mul_one]
  let i := Specs.GEO02.Xgcd.invCode F (Specs.GEO02.Xgcd.leadCode F w.rightQuotient)
  let c : Entries F.toEffectiveRing := [(fun _ => 0, i)]
  have hi : F.toScalarCoding.value i.val = (P w.rightQuotient).leadingCoeff⁻¹ :=
    invLead_value hB hq
  have hv : Valid (F := F) o c := constant_valid i (hi.symm ▸ inv_ne_zero hc)
  have hC : P c = C (P w.rightQuotient).leadingCoeff⁻¹ :=
    (constant_denote i).trans (congrArg C hi)
  have hu : IsUnit (P c) := hC.symm ▸ ((inv_ne_zero hc).isUnit.map C)
  let a := mulEntries F.toEffectiveRing o c w.leftQuotient
  let b := mulEntries F.toEffectiveRing o c w.rightQuotient
  obtain ⟨hav, hea⟩ := mul_spec hv hA
  obtain ⟨hbv, heb⟩ := mul_spec hv hB
  change P a = P c * P w.leftQuotient at hea
  change P b = P c * P w.rightQuotient at heb
  change Canonical F o (a, b) ∧ value F (a, b) = value F r
  refine ⟨⟨hav, hbv, ?_⟩, ?_⟩
  · change Reduced (P a) (P b)
    rw [hea, heb]
    refine ⟨?_, (isCoprime_mul_units_left hu hu _ _).mpr hcoprime⟩
    rw [Monic.def, hC, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc]
  · change fraction (P a) (P b) = fraction (P r.1) (P r.2)
    rw [hea, heb, fraction_scale hu.ne_zero, eA, eB, fraction_scale hd]

theorem addExact : Specs.GEO02.RationalFunctions.addExact.{u} := by
  intro K _ F o r s hr hs
  let E := F.toEffectiveRing
  let P := denote (F := F)
  let x := mulEntries E o r.1 s.2
  let y := mulEntries E o s.1 r.2
  let b := mulEntries E o r.2 s.2
  let a := addEntries E o x y
  obtain ⟨hx, ex⟩ := mul_spec hr.1 hs.2.1
  obtain ⟨hy, ey⟩ := mul_spec hs.1 hr.2.1
  obtain ⟨hb, eb⟩ := mul_spec hr.2.1 hs.2.1
  obtain ⟨ha, ea⟩ := add_spec hx hy
  change P a = P x + P y at ea
  change P b = P r.2 * P s.2 at eb
  have hr0 : P r.2 ≠ 0 := hr.2.2.1.ne_zero
  have hs0 : P s.2 ≠ 0 := hs.2.2.1.ne_zero
  have hb0 : P b ≠ 0 := eb.symm ▸ mul_ne_zero hr0 hs0
  obtain ⟨hv, he⟩ := normalizeExact F o (a, b) ⟨ha, hb, hb0⟩
  change Canonical F o (normalize F o (a, b)) ∧
    value F (normalize F o (a, b)) = value F r + value F s
  refine ⟨hv, he.trans ?_⟩
  change fraction (P a) (P b) = fraction (P r.1) (P r.2) + fraction (P s.1) (P s.2)
  rw [ea, show P x = P r.1 * P s.2 from ex, show P y = P s.1 * P r.2 from ey, eb]
  simp only [fraction, map_add, map_mul]
  rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hr0) (RatFunc.algebraMap_ne_zero hs0),
    mul_comm (algebraMap (Polynomial K) (RatFunc K) (P r.2))
      (algebraMap (Polynomial K) (RatFunc K) (P s.1))]

theorem mulExact : Specs.GEO02.RationalFunctions.mulExact.{u} := by
  intro K _ F o r s hr hs
  let E := F.toEffectiveRing
  let P := denote (F := F)
  let a := mulEntries E o r.1 s.1
  let b := mulEntries E o r.2 s.2
  obtain ⟨ha, ea⟩ := mul_spec hr.1 hs.1
  obtain ⟨hb, eb⟩ := mul_spec hr.2.1 hs.2.1
  change P a = P r.1 * P s.1 at ea
  change P b = P r.2 * P s.2 at eb
  have hb0 : P b ≠ 0 := eb.symm ▸ mul_ne_zero hr.2.2.1.ne_zero hs.2.2.1.ne_zero
  obtain ⟨hv, he⟩ := normalizeExact F o (a, b) ⟨ha, hb, hb0⟩
  change Canonical F o (normalize F o (a, b)) ∧
    value F (normalize F o (a, b)) = value F r * value F s
  refine ⟨hv, he.trans ?_⟩
  change fraction (P a) (P b) = fraction (P r.1) (P r.2) * fraction (P s.1) (P s.2)
  rw [ea, eb]
  simp only [fraction, map_mul, div_mul_div_comm]

theorem invExact : Specs.GEO02.RationalFunctions.invExact.{u} := by
  intro K _ F o r hr hn
  let P := denote (F := F)
  have h0 : P r.1 ≠ 0 := by
    intro h
    apply hn
    change fraction (P r.1) (P r.2) = 0
    simp [h, fraction]
  obtain ⟨hv, he⟩ := normalizeExact F o (r.2, r.1) ⟨hr.2.1, hr.1, h0⟩
  change Canonical F o (normalize F o (r.2, r.1)) ∧
    value F (normalize F o (r.2, r.1)) = (value F r)⁻¹
  refine ⟨hv, he.trans ?_⟩
  change fraction (P r.2) (P r.1) = (fraction (P r.1) (P r.2))⁻¹
  exact (inv_div _ _).symm

end JointGeometry.GEO02.RationalFunctions
