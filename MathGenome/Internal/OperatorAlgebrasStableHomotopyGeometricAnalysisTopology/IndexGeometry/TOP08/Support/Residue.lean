import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Residue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.WittRelations
import Mathlib.Tactic.Ring

namespace IndexGeometry.TOP08.Witt
noncomputable section
namespace Local
variable (p : ℕ) [hp : Fact p.Prime]
local notation "v" => padicValRat p

private lemma prime_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

private lemma unitNorm (a : Line ℚ) :
    ‖(a.val : ℚ_[p]) / (p : ℚ_[p]) ^ v a.val‖ = 1 := by
  have ha : (a.val : ℚ_[p]) ≠ 0 := by exact_mod_cast a.property
  rw [norm_div, norm_zpow, Padic.norm_eq_zpow_neg_valuation ha,
    Padic.valuation_ratCast, Padic.norm_eq_zpow_neg_valuation (prime_ne p),
    Padic.valuation_p, ← zpow_mul, neg_one_mul, div_self]
  exact zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)

def U (a : Line ℚ) : ℤ_[p] :=
  ⟨(a.val : ℚ_[p]) / (p : ℚ_[p]) ^ v a.val, (unitNorm p a).le⟩

lemma unitU (a : Line ℚ) : IsUnit (U p a) :=
  PadicInt.isUnit_iff.mpr (unitNorm p a)

def red (a : Line ℚ) : Line (ZMod p) :=
  ⟨PadicInt.toZMod (U p a), ((unitU p a).map PadicInt.toZMod).ne_zero⟩

lemma mulRed (a b c : Line ℚ) (h : c.val = a.val * b.val) :
    (red p c).val = (red p a).val * (red p b).val := by
  have e : U p c = U p a * U p b := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul]
    simp only [U, Subtype.coe_mk, h, Rat.cast_mul, padicValRat.mul a.property b.property,
      zpow_add₀ (prime_ne p), div_mul_div_comm]
  exact (congrArg PadicInt.toZMod e).trans (map_mul _ _ _)

lemma negRed (a : Line ℚ) : red p (opp a) = opp (red p a) := by
  have e : U p (opp a) = -U p a := by
    apply PadicInt.ext
    rw [PadicInt.coe_neg]
    simp only [U, Subtype.coe_mk, opp, Rat.cast_neg, padicValRat.neg, neg_div]
  exact Subtype.ext ((congrArg PadicInt.toZMod e).trans (map_neg _ _))

def scaled (j : ℤ) (a : Line ℚ) : ℤ_[p] :=
  U p a * (p : ℤ_[p]) ^ (v a.val - j).toNat

lemma scaledVal (j : ℤ) (a : Line ℚ) (h : j ≤ v a.val) :
    (scaled p j a : ℚ_[p]) = (a.val : ℚ_[p]) / (p : ℚ_[p]) ^ j := by
  unfold scaled
  rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
    ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h), zpow_sub₀ (prime_ne p)]
  change (_ / (p : ℚ_[p]) ^ v a.val) * _ = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ (zpow_ne_zero _ (prime_ne p))]

lemma scaledRed (j : ℤ) (a : Line ℚ) (h : j ≤ v a.val) :
    PadicInt.toZMod (scaled p j a) = if v a.val = j then (red p a).val else 0 := by
  unfold scaled
  rw [map_mul, map_pow, map_natCast, ZMod.natCast_self]
  split
  · next he => rw [he, sub_self, Int.toNat_zero, pow_zero, mul_one]; rfl
  · next he => rw [zero_pow (by omega), mul_zero]

lemma addRed (a b c : Line ℚ) (hc : c.val = a.val + b.val)
    (hab : v a.val ≤ v b.val) :
    (if v c.val = v a.val then (red p c).val else 0) =
      (red p a).val + (if v b.val = v a.val then (red p b).val else 0) := by
  have h : v a.val ≤ v c.val := by
    rw [hc]
    exact padicValRat.le_padicValRat_add_of_le (hc ▸ c.property) hab
  have e : scaled p (v a.val) c = scaled p (v a.val) a + scaled p (v a.val) b := by
    apply PadicInt.ext
    rw [PadicInt.coe_add, scaledVal p _ _ h, scaledVal p _ _ le_rfl,
      scaledVal p _ _ hab, hc, Rat.cast_add, add_div]
  rw [← scaledRed p _ _ h, e, map_add, scaledRed p _ _ le_rfl, ite_eq_left rfl, scaledRed p _ _ hab]

local notation "R" => residueLine p (red p)
local notation "ρ" => red p

lemma square (a c : Line ℚ) (t : ZMod p)
    (hv : v c.val % 2 = v a.val % 2)
    (hr : (ρ c).val = (ρ a).val * t^2) :
    Related (R a) (R c) := by
  unfold residueLine
  rw [hv]
  split
  · exact .refl _
  · exact .move (.square _ _ t hr)

lemma cancel (a b : Line ℚ) (t : ZMod p)
    (hv : v b.val % 2 = v a.val % 2)
    (hr : (ρ b).val = -(ρ a).val * t^2) :
    Related (R a ++ R b) [] := by
  unfold residueLine
  rw [hv]
  split
  · exact .refl _
  · have h : Related [opp (ρ a)] [ρ b] := .move (.square _ _ t hr)
    exact .trans (.symm (.add [ρ a] [] h)) (.move (.opposite _))

lemma swap (a b : Line ℚ) : Related (R a ++ R b) (R b ++ R a) := by
  unfold residueLine
  split <;> split
  · exact .refl _
  · exact .refl _
  · exact .refl _
  · exact .move (.swap _ _)

lemma binaryLE (a b c d : Line ℚ) (hc : c.val = a.val + b.val)
    (hd : d.val = a.val * b.val * c.val) (hab : v a.val ≤ v b.val) :
    Related (R a ++ R b) (R c ++ R d) := by
  have hv : v d.val = v a.val + v b.val + v c.val := by
    rw [hd, padicValRat.mul (mul_ne_zero a.property b.property) c.property,
      padicValRat.mul a.property b.property]
  let ab : Line ℚ := ⟨_, mul_ne_zero a.property b.property⟩
  have hr : (ρ d).val = (ρ a).val * (ρ b).val * (ρ c).val := by
    rw [mulRed p ab c d hd, mulRed p a b ab rfl]
  have e := addRed p a b c hc hab
  by_cases eq : v b.val = v a.val
  · rw [ite_eq_left eq] at e
    by_cases ec : v c.val = v a.val
    · rw [ite_eq_left ec] at e
      have ed : v d.val % 2 = v a.val % 2 := by omega
      unfold residueLine
      rw [ed, ec, eq]
      split
      · exact .refl _
      · exact .move (.binary _ _ _ _ e (by rw [hr, ← e]))
    · rw [ite_eq_right ec] at e
      have en : (ρ b).val = -(ρ a).val := eq_neg_of_add_eq_zero_right e.symm
      exact .trans (cancel p a b 1 (by omega) (by rw [en, one_pow, mul_one]))
        (.symm (cancel p c d (ρ a).val (by omega) (by rw [hr, en]; ring)))
  · rw [ite_eq_right eq, add_zero] at e
    split at e
    · next ec =>
      have E : ρ c = ρ a := Subtype.ext e
      have H : R c = R a := by unfold residueLine; rw [ec, E]
      rw [H]
      have hs := square p b d (ρ a).val (by omega) (by rw [hr, e]; ring)
      simpa only [List.append_nil] using Closure.add (R a) [] hs
    · exact ((ρ a).property e.symm).elim

lemma move {l m : List (Line ℚ)} (h : Relation l m) :
    Related (residue p ρ l) (residue p ρ m) := by
  cases h with
  | swap a b => simpa [residue] using swap p a b
  | opposite a =>
    have E : v (opp a).val = v a.val := padicValRat.neg _
    simpa [residue] using cancel p a (opp a) 1 (by rw [E])
      (by rw [negRed, one_pow, mul_one]; rfl)
  | square a c t h =>
    have ht : t ≠ 0 := by
      intro he
      exact c.property (by simp [h, he])
    let x : Line ℚ := ⟨t, ht⟩
    let y : Line ℚ := ⟨_, mul_ne_zero ht ht⟩
    have h' : c.val = a.val * y.val := by rw [h, sq]
    simp only [residue, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply square p a c (ρ x).val
    · rw [h, padicValRat.mul a.property (pow_ne_zero _ ht), padicValRat.pow]
      norm_num
    · rw [mulRed p a y c h', mulRed p x x y rfl, sq]
  | binary a b c d hc hd =>
    rw [← hc] at hd
    simp only [residue, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases le_total (v a.val) (v b.val) with hab | hab
    · exact binaryLE p a b c d hc hd hab
    · exact .trans (swap p a b) (binaryLE p b a c d (hc.trans (add_comm _ _))
        (by rw [hd, mul_comm a.val]) hab)

lemma descend {l m : List (Line ℚ)} (h : Related l m) :
    Related (residue p ρ l) (residue p ρ m) := by
  induction h with
  | refl => exact .refl _
  | move h => exact move p h
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik
  | add x y _ ih =>
    simp only [residue, List.flatMap_append]
    exact .add _ _ ih

end Local

theorem residueHom : ResidueSpec := by
  intro p hp hodd
  have : NeZero (2 : ZMod p) := ⟨by
    have h : 2 < p := by have := hp.out.two_le; omega
    exact_mod_cast (show (↑(2 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) h)⟩
  refine ⟨Local.red p, fun a => ⟨Local.U p a, Local.unitU p a, rfl, rfl⟩,
    fun l m => List.flatMap_append, ?_⟩
  intro l m h
  exact (presentation _ _).mpr (Local.descend p ((presentation l m).mp h))

private lemma prod_ne (l : List (Line ℚ)) : (l.map Subtype.val).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a l ih => exact mul_ne_zero a.property ih

lemma detParity_append (l m : List (Line ℚ)) :
    detParity (l ++ m) = detParity l + detParity m := by
  unfold detParity
  rw [List.map_append, List.prod_append, padicValRat.mul (prod_ne l) (prod_ne m), Int.cast_add]

private lemma squareParity (a t : ℚ) (ha : a ≠ 0) (ht : t ≠ 0) :
    (padicValRat 2 (a * t^2) : ZMod 2) = (padicValRat 2 a : ZMod 2) := by
  rw [padicValRat.mul ha (pow_ne_zero _ ht), padicValRat.pow, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

private lemma detMove {l m : List (Line ℚ)} (h : Relation l m) :
    detParity l = detParity m := by
  cases h with
  | swap a b => simp [detParity, mul_comm a.val b.val]
  | square a c t h =>
    have ht : t ≠ 0 := by
      intro he
      exact c.property (by simp [h, he])
    simp only [detParity, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, h, squareParity _ _ a.property ht]
  | opposite a =>
    simp only [detParity, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, opp, ← neg_mul_eq_mul_neg, padicValRat.neg, ← sq]
    simpa using squareParity 1 a.val one_ne_zero a.property
  | binary a b c d hc hd =>
    rw [← hc] at hd
    have e : c.val * d.val = a.val * b.val * c.val ^ 2 := by rw [hd]; ring
    simp only [detParity, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, e, squareParity _ _ (mul_ne_zero a.property b.property) c.property]

theorem detParityHom : DetParitySpec := by
  refine ⟨detParity_append, ?_⟩
  intro l m h
  replace h := (presentation l m).mp h
  induction h with
  | refl => rfl
  | move e => exact detMove e
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | add x y _ ih => simp only [detParity_append, ih]

end
end IndexGeometry.TOP08.Witt
