import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05_FormCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_PolynomialDefs
import Mathlib.Algebra.BigOperators.Fin

namespace JointGeometry.GEO02_D02_05_FormCoordinates

open Specs.JointGeometry.PlaneCurve
open Specs.JointGeometry.PlaneCurveRiemannRoch
open Specs.JointGeometry.PlaneCurveSectionsAndJets
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation)
open JointGeometry.GEO02.FieldLinear
open JointGeometry.GEO02.IncrementalLinear (value vectorValue)

namespace RationalCodes
open JointGeometry

abbrev RationalParts := ℕ × ℕ × ℕ

private def pack (p : RationalParts) : ℕ :=
  Nat.pair p.1 (Nat.pair p.2.1 p.2.2)

private def unpack (c : ℕ) : RationalParts :=
  (c.unpair.1, c.unpair.2.unpair.1, c.unpair.2.unpair.2)

private theorem unpack_pack (p : RationalParts) : unpack (pack p) = p := by
  obtain ⟨p,n,d⟩ := p
  simp [pack, unpack]

private def val (p : RationalParts) : ℚ :=
  ((p.1 : ℚ) - (p.2.1 : ℚ)) / ((p.2.2 : ℚ) + 1)

private def den (p : RationalParts) : ℕ := p.2.2 + 1

private def plus (p q : RationalParts) : RationalParts :=
  (p.1 * den q + q.1 * den p, p.2.1 * den q + q.2.1 * den p, den p * den q - 1)

private def times (p q : RationalParts) : RationalParts :=
  (p.1 * q.1 + p.2.1 * q.2.1, p.1 * q.2.1 + p.2.1 * q.1, den p * den q - 1)

private def opposite (p : RationalParts) : RationalParts :=
  (p.2.1, p.1, p.2.2)

private def inverse (p : RationalParts) : RationalParts :=
  if p.1 < p.2.1 then (0, den p, p.2.1 - p.1 - 1)
  else (den p, 0, p.1 - p.2.1 - 1)

private def cross (p q : RationalParts) : ℕ := p.1 * den q + q.2.1 * den p

private def identical (p q : RationalParts) : Bool := decide (cross p q = cross q p)

private theorem den_pos (p : RationalParts) : 0 < den p :=
  Nat.succ_pos _

private theorem den_cast (p : RationalParts) : ((den p : ℕ) : ℚ) = (p.2.2 : ℚ) + 1 := by
  simp [den]

private theorem cast_pred_add_one {n : ℕ} (h : 0 < n) :
    ((n - 1 : ℕ) : ℚ) + 1 = n := by
  exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_of_lt h)

private theorem val_plus (p q : RationalParts) : val (plus p q) = val p + val q := by
  simp only [val, plus]
  rw [cast_pred_add_one (Nat.mul_pos (den_pos p) (den_pos q))]
  push_cast
  rw [den_cast p, den_cast q]
  field_simp
  ring

private theorem val_times (p q : RationalParts) : val (times p q) = val p * val q := by
  simp only [val, times]
  rw [cast_pred_add_one (Nat.mul_pos (den_pos p) (den_pos q))]
  push_cast
  rw [den_cast p, den_cast q, div_mul_div_comm]
  congr 1
  ring

private theorem val_opposite (p : RationalParts) : val (opposite p) = -val p := by
  simp only [val, opposite]
  rw [← neg_div, neg_sub]

private theorem val_inverse (p : RationalParts) (hp : val p ≠ 0) :
    val (inverse p) = (val p)⁻¹ := by
  have hne : p.1 ≠ p.2.1 := by
    intro he
    exact hp (by simp [val, he])
  by_cases h : p.1 < p.2.1
  · rw [inverse, ite_eq_left h]
    simp only [val, Nat.cast_zero, zero_sub, inv_div]
    rw [cast_pred_add_one (Nat.sub_pos_of_lt h), Nat.cast_sub h.le, den_cast]
    rw [neg_div, ← div_neg, neg_sub]
  · rw [inverse, ite_eq_right h]
    simp only [val, Nat.cast_zero, sub_zero, inv_div]
    have hl : p.2.1 < p.1 := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    rw [cast_pred_add_one (Nat.sub_pos_of_lt hl), Nat.cast_sub hl.le, den_cast]

private theorem identical_iff (p q : RationalParts) : identical p q = true ↔ val p = val q := by
  rw [identical, decide_eq_true_eq, val, val,
    div_eq_div_iff (by positivity) (by positivity)]
  simp only [cross, ← den_cast]
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  rw [sub_mul, sub_mul]
  constructor <;> intro h <;> linarith

abbrev encodeRat := Specs.JointGeometry.GEO02_D02_05_FormCoordinates.encodeRat

private theorem val_encode (r : ℚ) : val (unpack (encodeRat r)) = r := by
  change val (unpack (pack (r.num.toNat, (-r.num).toNat, r.den - 1))) = r
  rw [unpack_pack]
  change ((r.num.toNat : ℚ) - ((-r.num).toNat : ℚ)) / (((r.den - 1 : ℕ) : ℚ) + 1) = r
  have hn : ((r.num.toNat : ℤ) - ((-r.num).toNat : ℤ)) = r.num := by omega
  have hn' : ((r.num.toNat : ℚ) - ((-r.num).toNat : ℚ)) = (r.num : ℚ) := by exact_mod_cast hn
  rw [hn', cast_pred_add_one r.den_pos, Rat.num_div_den]

private def coding : ScalarCoding ℚ where
  decode c := some (val (unpack c))
  covers q := ⟨encodeRat q, congrArg some (val_encode q)⟩

private theorem prim_unpack : Primrec unpack := by
  exact (Primrec.fst.comp Primrec.unpair).pair
    (((Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)).pair
      ((Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)))

private theorem prim_pack : Primrec pack := by
  exact Primrec₂.natPair.comp Primrec.fst
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

private theorem prim_add_of {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private theorem prim_mul_of {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg

private theorem prim_sub_of {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x - g x) :=
  Primrec.nat_sub.comp hf hg

private theorem prim_plus : Primrec₂ plus := by
  unfold plus den
  apply_rules [Primrec.pair, prim_add_of, prim_mul_of,
    prim_sub_of, Primrec.const,
    Primrec.fst.comp Primrec.fst, Primrec.fst.comp Primrec.snd,
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst),
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd),
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst),
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)]

private theorem prim_times : Primrec₂ times := by
  unfold times den
  apply_rules [Primrec.pair, prim_add_of, prim_mul_of,
    prim_sub_of, Primrec.const,
    Primrec.fst.comp Primrec.fst, Primrec.fst.comp Primrec.snd,
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst),
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd),
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst),
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)]

private theorem prim_opposite : Primrec opposite :=
  (Primrec.fst.comp Primrec.snd).pair (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))

private theorem prim_inverse : Primrec inverse := by
  unfold inverse den
  apply Primrec.ite (Primrec.nat_lt.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  all_goals
    apply_rules [Primrec.pair, prim_add_of, prim_sub_of, Primrec.const,
      Primrec.fst, Primrec.fst.comp Primrec.snd, Primrec.snd.comp Primrec.snd]

private theorem prim_cross : Primrec₂ cross := by
  unfold cross den
  apply_rules [prim_add_of, prim_mul_of, Primrec.const,
    Primrec.fst.comp Primrec.fst, Primrec.fst.comp (Primrec.snd.comp Primrec.snd),
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst),
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)]

private theorem prim_identical : Primrec₂ identical :=
  ((Primrec.eq.comp prim_cross prim_cross.swap).decide : Primrec₂ identical)

private theorem realizerOfTotal {A B : Type} [Primcodable A] [Primcodable B]
    {pre : A → Prop} {post : A → B → Prop} {f : A → B} (hf : Computable f)
    (h : ∀ a, pre a → post a (f a)) : Nonempty (Realizer A B pre post) := by
  apply Realizer.of_partrec (f := fun a => Part.some (f a)) hf
  · exact fun a _ => ⟨f a, Part.mem_some_iff.mpr rfl⟩
  · intro a ha b hb
    exact (Part.mem_some_iff.mp hb).symm ▸ h a ha

theorem rational_effective_field :
    ∃ E : EffectiveField ℚ, ∀ q, E.toScalarCoding.decode (encodeRat q) = some q := by
  have hleft : Primrec (fun p : ℕ × ℕ => unpack p.1) := prim_unpack.comp Primrec.fst
  have hright : Primrec (fun p : ℕ × ℕ => unpack p.2) := prim_unpack.comp Primrec.snd
  obtain ⟨add⟩ := realizerOfTotal
    (pre := fun p : ℕ × ℕ => coding.Valid p.1 ∧ coding.Valid p.2)
    (post := fun p c => coding.decode c = some (coding.value p.1 + coding.value p.2))
    (prim_pack.comp (prim_plus.comp hleft hright)).to_comp (by
      intro p _
      exact congrArg some (by rw [unpack_pack, val_plus]; rfl))
  obtain ⟨mul⟩ := realizerOfTotal
    (pre := fun p : ℕ × ℕ => coding.Valid p.1 ∧ coding.Valid p.2)
    (post := fun p c => coding.decode c = some (coding.value p.1 * coding.value p.2))
    (prim_pack.comp (prim_times.comp hleft hright)).to_comp (by
      intro p _
      exact congrArg some (by rw [unpack_pack, val_times]; rfl))
  obtain ⟨neg⟩ := realizerOfTotal (pre := coding.Valid)
    (post := fun p c => coding.decode c = some (-coding.value p))
    (prim_pack.comp (prim_opposite.comp prim_unpack)).to_comp (by
      intro p _
      exact congrArg some (by rw [unpack_pack, val_opposite]; rfl))
  obtain ⟨inv⟩ := realizerOfTotal (pre := fun p => coding.Valid p ∧ coding.value p ≠ 0)
    (post := fun p c => coding.decode c = some (coding.value p)⁻¹)
    (prim_pack.comp (prim_inverse.comp prim_unpack)).to_comp (by
      intro p hp
      exact congrArg some (by rw [unpack_pack, val_inverse _ hp.2]; rfl))
  obtain ⟨eq⟩ := realizerOfTotal
    (pre := fun p : ℕ × ℕ => coding.Valid p.1 ∧ coding.Valid p.2)
    (post := fun p b => b = true ↔ coding.value p.1 = coding.value p.2)
    (prim_identical.comp hleft hright).to_comp (fun p _ => identical_iff (unpack p.1) (unpack p.2))
  let R : EffectiveRing ℚ := {
    toScalarCoding := coding
    zeroCode := encodeRat 0
    oneCode := encodeRat 1
    zero_correct := congrArg some (val_encode 0)
    one_correct := congrArg some (val_encode 1)
    equal := eq
    add := add
    mul := mul
    neg := neg }
  exact ⟨{ toEffectiveRing := R, inv := inv }, fun q => congrArg some (val_encode q)⟩
/-- Package an encoded rational as an input for the exact linear analyzer. -/
def encodedCode (E : EffectiveField ℚ)
    (hE : ∀ q, E.toScalarCoding.decode (encodeRat q) = some q)
    (q : ℚ) : JointGeometry.GEO02.IncrementalLinear.Code E :=
  ⟨encodeRat q, q, hE q⟩

@[simp] theorem encodedCode_value (E : EffectiveField ℚ)
    (hE : ∀ q, E.toScalarCoding.decode (encodeRat q) = some q) (q : ℚ) :
    value (encodedCode E hE q) = q := by
  change (E.toScalarCoding.decode (encodeRat q)).getD 0 = q
  rw [hE, Option.getD_some]

end RationalCodes

theorem effective_rationals : EffectiveRationals := by
  obtain ⟨E, hE⟩ := RationalCodes.rational_effective_field
  exact ⟨E, RationalCodes.encodeRat, hE⟩


open Specs.JointGeometry.GEO02_D02_05_FormCoordinates
  (FormDimension DegreeExponentsCorrect FormCoordinatesCorrect shiftedCoefficientMatrix)

abbrev degreeExponents := Specs.JointGeometry.GEO02_D02_05_FormCoordinates.degreeExponents
abbrev homogeneousCode := Specs.JointGeometry.GEO02_D02_05_FormCoordinates.homogeneousCode
abbrev multipleExponents := Specs.JointGeometry.GEO02_D02_05_FormCoordinates.multipleExponents
abbrev equationMatrix := Specs.JointGeometry.GEO02_D02_05_FormCoordinates.equationMatrix
abbrev numeratorCode := @Specs.JointGeometry.GEO02_D02_05_FormCoordinates.numeratorCode

theorem mem_degreeExponents {m : ℕ} {e : Fin 3 → ℕ} :
    e ∈ degreeExponents m ↔ ∑ i, e i = m := by
  change e ∈ (List.range (m + 1)).flatMap (fun a =>
    (List.range (m - a + 1)).map fun b => ![a, b, m - a - b]) ↔ ∑ i, e i = m
  rw [List.mem_flatMap, Fin.sum_univ_three]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    simp only [List.mem_range] at ha hb
    change a+b+(m-a-b) = m
    omega
  · intro h
    refine ⟨e 0, List.mem_range.mpr (by omega), List.mem_map.mpr
      ⟨e 1, List.mem_range.mpr (by omega), ?_⟩⟩
    funext i
    fin_cases i
    · rfl
    · rfl
    · change m - e 0 - e 1 = e 2
      omega

theorem degreeExponents_nodup (m : ℕ) : (degreeExponents m).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro a ha
    apply List.Nodup.map _ List.nodup_range
    intro x y h
    exact congrFun h 1
  · apply List.Nodup.pairwise_of_forall_ne List.nodup_range
    intro a _ b _ hne
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro e ha hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, h⟩ := List.mem_map.mp hb
    exact hne ((congrFun h 0).symm)

theorem degree_exponents_correct : DegreeExponentsCorrect :=
  ⟨fun _ _ => mem_degreeExponents, degreeExponents_nodup⟩

noncomputable section

private abbrev asExponent := (Finsupp.equivFunOnFinite (α := Fin 3) (M := ℕ)).symm

private def exponent (m : ℕ) (i : Fin (FormDimension m)) : Fin 3 →₀ ℕ :=
  asExponent ((degreeExponents m).get i)

private theorem exponent_injective (m : ℕ) : Function.Injective (exponent m) :=
  asExponent.injective.comp (degreeExponents_nodup m).injective_get

private theorem exponent_degree (e : Fin 3 →₀ ℕ) : e.degree = ∑ i, e i := by
  exact e.sum_fintype (fun _ n => n) (fun _ => rfl)

private theorem exponent_homogeneous (m : ℕ) (i : Fin (FormDimension m)) :
    (exponent m i).degree = m := by
  rw [exponent_degree]
  exact mem_degreeExponents.mp (List.get_mem (degreeExponents m) i)

private theorem exists_exponent {m : ℕ} {e : Fin 3 →₀ ℕ} (h : e.degree = m) :
    ∃ i, exponent m i = e := by
  have hi : (e : Fin 3 → ℕ) ∈ degreeExponents m :=
    mem_degreeExponents.mpr ((exponent_degree e).symm.trans h)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hi
  exact ⟨i, (congrArg asExponent hi).trans (Finsupp.equivFunOnFinite_symm_coe e)⟩

private def synthesize (m : ℕ) (x : Fin (FormDimension m) → ℚ) : Equation ℚ m :=
  ∑ i, (⟨MvPolynomial.monomial (exponent m i) (x i),
    MvPolynomial.isHomogeneous_monomial _ (exponent_homogeneous m i)⟩ : Equation ℚ m)

private theorem synthesize_value (m : ℕ) (x : Fin (FormDimension m) → ℚ) :
    (synthesize m x).val = ∑ i, MvPolynomial.monomial (exponent m i) (x i) := by
  exact map_sum (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ m).subtype _ _

private theorem synthesize_coeff (m : ℕ) (x : Fin (FormDimension m) → ℚ)
    (i : Fin (FormDimension m)) :
    (synthesize m x).val.coeff (exponent m i) = x i := by
  rw [synthesize_value, MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_monomial, (exponent_injective m).eq_iff]

private def synthesizeLinear (m : ℕ) : (Fin (FormDimension m) → ℚ) →ₗ[ℚ] Equation ℚ m where
  toFun := synthesize m
  map_add' x y := Subtype.ext (by
    change (synthesize m (x + y)).val = (synthesize m x).val + (synthesize m y).val
    simp only [synthesize_value, Pi.add_apply, map_add, Finset.sum_add_distrib])
  map_smul' a x := Subtype.ext (by
    change (synthesize m (a • x)).val = a • (synthesize m x).val
    simp only [synthesize_value, Pi.smul_apply, Finset.smul_sum, MvPolynomial.smul_monomial])

/-- Interpret the enumerated degree-m monomial coefficients as a homogeneous form. -/
def formEquiv (m : ℕ) : (Fin (FormDimension m) → ℚ) ≃ₗ[ℚ] Equation ℚ m :=
  LinearEquiv.ofLinearMap (synthesizeLinear m)
    { toFun := fun p i => p.val.coeff (exponent m i)
      map_add' := fun p q => funext fun i => map_add (MvPolynomial.lcoeff ℚ (exponent m i)) p.val q.val
      map_smul' := fun a p => funext fun i => MvPolynomial.coeff_smul _ _ _ }
    (by
      apply LinearMap.ext
      intro p
      apply Subtype.ext
      apply MvPolynomial.ext
      intro e
      change (synthesize m (fun i => p.val.coeff (exponent m i))).val.coeff e = p.val.coeff e
      by_cases h : e.degree = m
      · obtain ⟨i, rfl⟩ := exists_exponent h
        exact synthesize_coeff m _ i
      · have hp : p.val.IsHomogeneous m := p.property
        have hs : (synthesize m (fun i => p.val.coeff (exponent m i))).val.IsHomogeneous m :=
          (synthesize m _).property
        rw [hp.coeff_eq_zero h, hs.coeff_eq_zero h])
    (by
      apply LinearMap.ext
      intro x
      funext i
      exact synthesize_coeff m x i)

theorem homogeneousCode_correct (m : ℕ) (x : Fin (FormDimension m) → ℚ) :
    (formEquiv m x).val = (homogeneousCode m x).value := by
  change (synthesize m x).val = _
  rw [synthesize_value]
  simp [homogeneousCode, Specs.JointGeometry.GEO02_D02_05_FormCoordinates.homogeneousCode,
    FormCode.value, List.map_ofFn, List.sum_ofFn, exponent]


theorem formEquiv_symm_apply (m : ℕ) (p : Equation ℚ m) (i : Fin (FormDimension m)) :
    (formEquiv m).symm p i = p.val.coeff (exponent m i) := rfl

private theorem formEquiv_single (m : ℕ) (i : Fin (FormDimension m)) :
    (formEquiv m (Pi.single i 1)).val = MvPolynomial.monomial (exponent m i) 1 := by
  change (synthesize m (Pi.single i 1)).val = _
  rw [synthesize_value]
  simp [Pi.single_apply, apply_ite]

private theorem coefficient_shift (p : FormCode) (b e : Fin 3 → ℕ) :
    (p.map fun (a, c) => if a + b = e then c else 0).sum =
      (p.value * MvPolynomial.monomial (asExponent b) 1).coeff (asExponent e) := by
  induction p with
  | nil => simp [FormCode.value]
  | cons h p ih =>
    obtain ⟨a,c⟩ := h
    have hab : asExponent (a + b) = asExponent a + asExponent b := by
      ext i
      rfl
    simp only [List.map_cons, List.sum_cons, FormCode.value] at ih ⊢
    simp only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← ih,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      ← hab, Equiv.apply_eq_iff_eq]

private theorem shiftedColumn {E : EffectiveField ℚ}
    (hE : ∀ q, E.toScalarCoding.decode (RationalCodes.encodeRat q) = some q)
    (p : FormCode) (m : ℕ) (columns : List (Fin 3 → ℕ))
    (j : Fin columns.length) (i : Fin (FormDimension m)) :
    matrix (shiftedCoefficientMatrix E hE p m columns) i j =
      (p.value * MvPolynomial.monomial (asExponent (columns.get j)) 1).coeff (exponent m i) := by
  let q := (p.map fun (a, c) => if a + columns.get j = (degreeExponents m).get i then c else 0).sum
  simp only [matrix, shiftedCoefficientMatrix, vectorValue, value, Fin.getElem_fin, Vector.getElem_ofFn,
    ScalarCoding.value]
  change (E.toScalarCoding.decode (RationalCodes.encodeRat q)).getD 0 = _
  rw [hE, Option.getD_some]
  exact coefficient_shift p _ _

private theorem multiplication_matrix (E : EffectiveField ℚ)
    (hE : ∀ q, E.toScalarCoding.decode (RationalCodes.encodeRat q) = some q)
    (p : FormCode) (C : Data ℚ) (m : ℕ) (hd : C.degree ≤ m)
    (hp : p.value = C.equation.val) :
    (formEquiv m).toLinearMap.comp
        (matrix (shiftedCoefficientMatrix E hE p m
          (degreeExponents (m - C.degree)))).mulVecLin =
      (multiplyEquation C m hd).comp (formEquiv (m - C.degree)).toLinearMap := by
  apply (Pi.basisFun ℚ (Fin (FormDimension (m - C.degree)))).ext
  intro j
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  apply (formEquiv m).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext i
  rw [Matrix.col_apply, formEquiv_symm_apply, shiftedColumn]
  change _ = (C.equation.val * (formEquiv _ (Pi.single j 1)).val).coeff _
  rw [formEquiv_single, hp]
  rfl

theorem equationMatrix_range (E : EffectiveField ℚ)
    (hE : ∀ q, E.toScalarCoding.decode (RationalCodes.encodeRat q) = some q)
    (input : InputCode) (C : Data ℚ) (D : RationalDivisorInput C)
    (hi : RepresentsInput input C D) (m : ℕ) :
    (LinearMap.range (matrix (equationMatrix E hE input m)).mulVecLin).map
      (formEquiv m).toLinearMap = equationMultiples C m := by
  change (LinearMap.range (matrix (shiftedCoefficientMatrix E hE input.equation m
    (if input.degree ≤ m then degreeExponents (m - input.degree) else []))).mulVecLin).map
      (formEquiv m).toLinearMap = equationMultiples C m
  rw [hi.1]
  by_cases hd : C.degree ≤ m
  · rw [ite_eq_left hd, equationMultiples, dite_eq_left hd, ← LinearMap.range_comp,
      multiplication_matrix E hE input.equation C m hd hi.2.1, LinearMap.range_comp,
      LinearEquiv.range, Submodule.map_top]
  · rw [ite_eq_right hd, equationMultiples, dite_eq_right hd]
    rw [← LinearMap.range_comp, LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro x
    have hx : x = 0 := funext fun i => Fin.elim0 i
    rw [hx, map_zero, LinearMap.zero_apply]

theorem numeratorCode_correct {E : EffectiveField ℚ} {m n : ℕ}
    (B : CodedMatrix E (FormDimension m) n) (x : Fin (rowAnalysis B).nullity → ℚ) :
    (numeratorCode B x).value = (formEquiv m (liftCoordinates B x)).val := by
  simp only [liftCoordinates, map_sum, map_smul]
  change _ = (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ m).subtype (∑ _, _)
  rw [map_sum]
  simp [numeratorCode, Specs.JointGeometry.GEO02_D02_05_FormCoordinates.numeratorCode,
    FormCode.value, List.map_ofFn, List.sum_ofFn, formEquiv_single, exponent,
    MvPolynomial.smul_monomial]

theorem form_coordinates_correct : FormCoordinatesCorrect :=
  fun m => ⟨formEquiv m, homogeneousCode_correct m,
    fun E hE input C D hi => equationMatrix_range E hE input C D hi m,
    numeratorCode_correct⟩

end

end JointGeometry.GEO02_D02_05_FormCoordinates
