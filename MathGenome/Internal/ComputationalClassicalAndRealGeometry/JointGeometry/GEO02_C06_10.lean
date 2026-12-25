import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_10
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_SignCertDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Generated
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Algebra.BigOperators.Fin
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02_C06_10

open _root_.Specs.JointGeometry.GEO02_C06_10
open _root_.Specs.JointGeometry.GEO02_C05_06_Compare
open JointGeometry.GEO02 (SignSystem SignCertificateData)
open MvPolynomial
open scoped BigOperators

private structure CoefficientOps (A V : Type) where
  read : A → Option V
  ofRat : ℚ → V
  add : V → V → V
  mul : V → V → V
  isZero : V → Bool

private structure CoefficientArithmetic (A V L : Type) [Field L] [CharZero L]
    (decode : A → Option L) extends CoefficientOps A V where
  value : V → L
  read_exact : ∀ a, (read a).map value = decode a
  ofRat_exact : ∀ q, value (ofRat q) = (q : L)
  add_exact : ∀ a b, value (add a b) = value a + value b
  mul_exact : ∀ a b, value (mul a b) = value a * value b
  zero_exact : ∀ a, isZero a = true ↔ value a = 0

private theorem sort_injective {k : ℕ} :
    Function.Injective (fun s : Finset (Fin k) => s.sort (· ≤ ·)) := by
  intro s t h
  simpa using congrArg List.toFinset h

private def subsetLE {k : ℕ} (s t : Finset (Fin k)) : Prop :=
  s.sort (· ≤ ·) ≤ t.sort (· ≤ ·)

private instance {k : ℕ} : DecidableRel (@subsetLE k) := fun s t =>
  inferInstanceAs (Decidable (s.sort (· ≤ ·) ≤ t.sort (· ≤ ·)))

private instance {k : ℕ} : IsTrans _ (@subsetLE k) :=
  ⟨fun _ _ _ => le_trans⟩

private instance {k : ℕ} : Std.Antisymm (@subsetLE k) :=
  ⟨fun _ _ h₁ h₂ => sort_injective (le_antisymm h₁ h₂)⟩

private instance {k : ℕ} : Std.Total (@subsetLE k) :=
  ⟨fun s t => le_total (s.sort (· ≤ ·)) (t.sort (· ≤ ·))⟩

private def subsets (k : ℕ) : List (Finset (Fin k)) :=
  Finset.univ.powerset.sort subsetLE

private theorem subsets_nodup (k : ℕ) : (subsets k).Nodup := by
  unfold subsets
  exact Finset.sort_nodup _ _

private theorem subsets_toFinset (k : ℕ) : (subsets k).toFinset = Finset.univ := by
  unfold subsets
  rw [Finset.sort_toFinset]
  simp

private theorem mem_subsets {k : ℕ} (s : Finset (Fin k)) : s ∈ subsets k := by
  rw [← List.mem_toFinset, subsets_toFinset]
  exact Finset.mem_univ s

section Arithmetic

variable {A V L : Type} [Field L] [CharZero L] {d : A → Option L}
variable {n ng nh nu nf : ℕ}

section
variable (C : CoefficientOps A V)

private def readPoly (p : PolynomialCode A n) : PolynomialCode V n :=
  p.map fun (e, a) => (e, (C.read a).getD (C.ofRat 0))

private def liftPoly (p : PolynomialCode ℚ n) : PolynomialCode V n :=
  p.map fun (e, a) => (e, C.ofRat a)

private def polyMul (p q : PolynomialCode V n) : PolynomialCode V n :=
  p.flatMap fun (e, a) => q.map fun (f, b) => (e + f, C.mul a b)

private def polyOne : PolynomialCode V n := [(0, C.ofRat 1)]

private def polyPow (p : PolynomialCode V n) : ℕ → PolynomialCode V n
  | 0 => polyOne C
  | m + 1 => polyMul C (polyPow p m) p

private def polyProd (ps : List (PolynomialCode V n)) : PolynomialCode V n :=
  ps.foldr (polyMul C) (polyOne C)

private def coefficient (e : Exponent n) : PolynomialCode V n → V
  | [] => C.ofRat 0
  | (f, a) :: p => if e = f then C.add a (coefficient e p) else coefficient e p

private def zeroPoly (p : PolynomialCode V n) : Bool :=
  p.all fun t => C.isZero (coefficient C t.1 p)


end

variable (C : CoefficientArithmetic A V L d)

private noncomputable def valuePoly (p : PolynomialCode V n) : MvPolynomial (Fin n) L :=
  PolynomialCode.denote (some ∘ C.value) p

private theorem valuePoly_cons (e : Exponent n) (a : V) (p : PolynomialCode V n) :
    valuePoly C ((e, a) :: p) = monomial (Exponent.toFinsupp e) (C.value a) + valuePoly C p :=
  rfl

private theorem value_read (a : A) : C.value ((C.read a).getD (C.ofRat 0)) = (d a).getD 0 := by
  rw [← C.read_exact]
  cases C.read a <;> simp [C.ofRat_exact]

private theorem value_readPoly (p : PolynomialCode A n) :
    valuePoly C (readPoly C.toCoefficientOps p) = PolynomialCode.denote d p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨e, a⟩ := t
    simp only [readPoly, List.map_cons] at ih ⊢
    rw [valuePoly_cons, value_read, ih]
    rfl

private theorem value_liftPoly (p : PolynomialCode ℚ n) :
    valuePoly C (liftPoly C.toCoefficientOps p) = map (Rat.castHom L) (PolynomialCode.denote some p) := by
  induction p with
  | nil => exact (map_zero _).symm
  | cons t p ih =>
    obtain ⟨e, a⟩ := t
    change valuePoly C ((e, C.ofRat a) :: liftPoly C.toCoefficientOps p) =
      map (Rat.castHom L) (monomial (Exponent.toFinsupp e) a + PolynomialCode.denote some p)
    rw [valuePoly_cons, map_add, map_monomial, C.ofRat_exact, ih]
    rfl

private theorem value_append (p q : PolynomialCode V n) :
    valuePoly C (p ++ q) = valuePoly C p + valuePoly C q := by
  simp [valuePoly, PolynomialCode.denote, List.sum_append]

private theorem exponent_add (e f : Exponent n) :
    Exponent.toFinsupp (e + f) = Exponent.toFinsupp e + Exponent.toFinsupp f := by
  ext i
  rfl

private theorem value_mul (p q : PolynomialCode V n) :
    valuePoly C (polyMul C.toCoefficientOps p q) = valuePoly C p * valuePoly C q := by
  induction p with
  | nil => simp [polyMul, valuePoly, PolynomialCode.denote]
  | cons t p ih =>
    obtain ⟨e, a⟩ := t
    have hm : valuePoly C (q.map fun (f, b) => (e + f, C.mul a b)) =
        monomial (Exponent.toFinsupp e) (C.value a) * valuePoly C q := by
      clear ih
      induction q with
      | nil => simp [valuePoly, PolynomialCode.denote]
      | cons u q ihq =>
        obtain ⟨f, b⟩ := u
        simp only [List.map_cons, valuePoly_cons, C.mul_exact, exponent_add, ihq, mul_add,
          monomial_mul_monomial]
    simp only [polyMul, List.flatMap_cons, value_append, valuePoly_cons, add_mul] at ih ⊢
    rw [hm, ih]

private theorem value_one : valuePoly C (polyOne C.toCoefficientOps : PolynomialCode V n) = 1 := by
  have hz : Exponent.toFinsupp (0 : Exponent n) = 0 := by ext i; rfl
  simp [polyOne, valuePoly, PolynomialCode.denote, hz, C.ofRat_exact]

private theorem value_pow (p : PolynomialCode V n) (m : ℕ) :
    valuePoly C (polyPow C.toCoefficientOps p m) = valuePoly C p ^ m := by
  induction m with
  | zero => simp [polyPow, value_one]
  | succ m ih => simp [polyPow, value_mul, ih, pow_succ]

private theorem value_prod (ps : List (PolynomialCode V n)) :
    valuePoly C (polyProd C.toCoefficientOps ps) = (ps.map (valuePoly C)).prod := by
  induction ps with
  | nil => exact value_one C
  | cons p ps ih =>
    change valuePoly C (polyMul C.toCoefficientOps p (polyProd C.toCoefficientOps ps)) = _
    rw [value_mul, ih]
    rfl

private theorem value_flatten (ps : List (PolynomialCode V n)) :
    valuePoly C ps.flatten = (ps.map (valuePoly C)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change valuePoly C (p ++ ps.flatten) = _
    rw [value_append, ih]
    rfl

private theorem coefficient_exact (e : Exponent n) (p : PolynomialCode V n) :
    C.value (coefficient C.toCoefficientOps e p) = (valuePoly C p).coeff (Exponent.toFinsupp e) := by
  induction p with
  | nil => simp [coefficient, valuePoly, PolynomialCode.denote, C.ofRat_exact]
  | cons t p ih =>
    obtain ⟨f, a⟩ := t
    by_cases h : e = f
    · subst f
      simp [coefficient, valuePoly_cons, C.add_exact, ih, AddMonoidAlgebra.coeff_add]
    · have h' : Exponent.toFinsupp f ≠ Exponent.toFinsupp e :=
        fun h' => h (Exponent.toFinsupp.injective h').symm
      simp [coefficient, h, valuePoly_cons, ih, AddMonoidAlgebra.coeff_add, coeff_monomial, h']

private theorem coefficient_absent (e : Exponent n) (p : PolynomialCode V n)
    (h : ∀ t ∈ p, t.1 ≠ e) : C.value (coefficient C.toCoefficientOps e p) = 0 := by
  induction p with
  | nil => simp [coefficient, C.ofRat_exact]
  | cons t p ih =>
    obtain ⟨f, a⟩ := t
    have hf : e ≠ f := (h (f, a) List.mem_cons_self).symm
    simpa [coefficient, hf] using ih (fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem zeroPoly_exact (p : PolynomialCode V n) :
    zeroPoly C.toCoefficientOps p = true ↔ valuePoly C p = 0 := by
  simp only [zeroPoly, List.all_eq_true, C.zero_exact, coefficient_exact]
  constructor
  · intro h
    ext a
    obtain ⟨e, rfl⟩ := Exponent.toFinsupp.surjective a
    change (valuePoly C p).coeff (Exponent.toFinsupp e) = 0
    by_cases hh : ∃ t ∈ p, t.1 = e
    · obtain ⟨t, ht, rfl⟩ := hh
      exact h t ht
    · exact (coefficient_exact C e p).symm.trans
        (coefficient_absent C e p (fun t ht he => hh ⟨t, ht, he⟩))
  · intro h t _
    rw [h]
    rfl

private def validPoly (C : CoefficientOps A V) (p : PolynomialCode A n) : Bool :=
  p.all fun t => (C.read t.2).isSome

private theorem validPoly_exact (p : PolynomialCode A n) :
    validPoly C.toCoefficientOps p = true ↔ PolynomialCode.Valid d p := by
  have h (a : A) : (C.read a).isSome = (d a).isSome := by rw [← C.read_exact]; simp
  simp [validPoly, PolynomialCode.Valid, h]

private def validCertificate (C : CoefficientOps A V) (c : CertificateCode A n ng nh nu nf) : Bool :=
  (subsets (ng + nh)).all (fun s => (c.squares s).all (validPoly C)) &&
    (List.ofFn c.multiplier).all (validPoly C)

private theorem validCertificate_exact (c : CertificateCode A n ng nh nu nf) :
    validCertificate C.toCoefficientOps c = true ↔ c.Valid d := by
  simp only [validCertificate, Bool.and_eq_true, List.all_eq_true, validPoly_exact,
    CertificateCode.Valid, mem_subsets, true_implies, List.mem_ofFn]
  simp

private def expand (C : CoefficientOps A V) (s : SystemCode n ng nh nu nf) (c : CertificateCode A n ng nh nu nf) :
    PolynomialCode V n :=
  let strict := List.ofFn fun j => polyPow C (liftPoly C (s.strict j)) (2 * c.strictExponent j)
  let nonzero := List.ofFn fun k => polyPow C (liftPoly C (s.nonzero k)) (2 * c.nonzeroExponent k)
  let generator := Fin.append s.weak s.strict
  let sos := (subsets (ng + nh)).map fun t =>
    let squares := (c.squares t).map fun p => polyPow C (readPoly C p) 2
    let gens := (t.sort (· ≤ ·)).map fun i => liftPoly C (generator i)
    polyMul C squares.flatten (polyProd C gens)
  let ideal := List.ofFn fun l =>
    polyMul C (readPoly C (c.multiplier l)) (liftPoly C (s.equalities l))
  polyMul C (polyProd C strict) (polyProd C nonzero) ++ sos.flatten ++ ideal.flatten

set_option maxHeartbeats 1000000 in
private theorem value_expand (s : SystemCode n ng nh nu nf) (c : CertificateCode A n ng nh nu nf) :
    let s' := s.denote.map (Rat.castHom L)
    let c' := c.denote d
    valuePoly C (expand C.toCoefficientOps s c) =
      c'.monoidProduct s' + c'.preorderingTerm s' + ∑ l, c'.equalitySummand s' l := by
  have hgen (i : Fin (ng + nh)) :
      valuePoly C (liftPoly C.toCoefficientOps (Fin.append s.weak s.strict i)) =
        (s.denote.map (Rat.castHom L)).preorderingGenerators i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [SystemCode.denote, _root_.Specs.JointGeometry.GEO02.SignSystem.map,
        _root_.Specs.JointGeometry.GEO02.SignSystem.preorderingGenerators] using value_liftPoly C (s.weak j)
    · intro j
      simpa [SystemCode.denote, _root_.Specs.JointGeometry.GEO02.SignSystem.map,
        _root_.Specs.JointGeometry.GEO02.SignSystem.preorderingGenerators] using value_liftPoly C (s.strict j)
  dsimp only [expand]
  simp only [value_append, value_mul, value_prod, value_flatten, List.map_ofFn,
    List.map_map, Function.comp_def, value_pow, value_liftPoly, value_readPoly, List.prod_ofFn,
    List.sum_ofFn, _root_.Specs.JointGeometry.GEO02.SignCertificateData.monoidProduct,
    _root_.Specs.JointGeometry.GEO02.SignCertificateData.equalitySummand, CertificateCode.denote,
    SystemCode.denote, _root_.Specs.JointGeometry.GEO02.SignSystem.map]
  congr 1
  congr 1
  rw [← List.sum_toFinset _ (subsets_nodup _), subsets_toFinset,
    _root_.Specs.JointGeometry.GEO02.SignCertificateData.preorderingTerm]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  · rw [← List.ofFn_get (c.squares t), List.map_ofFn, List.sum_ofFn]
    rfl
  · let g := (s.denote.map (Rat.castHom L)).preorderingGenerators
    have he (i : Fin (ng + nh)) :
        map (Rat.castHom L) (PolynomialCode.denote some (Fin.append s.weak s.strict i)) = g i :=
      (value_liftPoly C _).symm.trans (hgen i)
    simp only [he]
    rw [← List.prod_toFinset _ (Finset.sort_nodup t (· ≤ ·)), Finset.sort_toFinset]
    rfl

private def verify (C : CoefficientOps A V) (s : SystemCode n ng nh nu nf) (c : CertificateCode A n ng nh nu nf) : Bool :=
  validCertificate C c && zeroPoly C (expand C s c)

private theorem verify_exact (s : SystemCode n ng nh nu nf) (c : CertificateCode A n ng nh nu nf) :
    verify C.toCoefficientOps s c = true ↔ c.Correct d (Rat.castHom L) s := by
  rw [verify, Bool.and_eq_true, validCertificate_exact, zeroPoly_exact, value_expand]
  rfl

end Arithmetic

private theorem certificate_infeasible {L : Type} [Field L] [CharZero L]
    {n ng nh nu nf : ℕ} (s : SignSystem ℚ n ng nh nu nf)
    (c : SignCertificateData L n ng nh nu nf) (ψ : L →+* ℝ)
    (h : c.IsCertificate s (Rat.castHom L)) : ¬ s.Feasible (Rat.castHom ℝ) := by
  rintro ⟨x, hg, hh, hu, hf⟩
  let s' := s.map (Rat.castHom L)
  let E := MvPolynomial.eval₂Hom ψ x
  have he (p : MvPolynomial (Fin n) ℚ) :
      E (map (Rat.castHom L) p) = eval₂ (Rat.castHom ℝ) x p := by
    change eval₂Hom ψ x (map (Rat.castHom L) p) = _
    rw [eval₂Hom_map_hom, show ψ.comp (Rat.castHom L) = Rat.castHom ℝ from RingHom.ext_rat _ _]
    rfl
  have hp : 0 < E (c.monoidProduct s') := by
    change 0 < E ((∏ j, s'.strict j ^ (2 * c.strictExponent j)) *
      (∏ k, s'.nonzero k ^ (2 * c.nonzeroExponent k)))
    rw [map_mul, map_prod, map_prod]
    apply mul_pos
    · apply Finset.prod_pos
      intro j _
      rw [map_pow, show s'.strict j = map (Rat.castHom L) (s.strict j) from rfl, he]
      exact pow_pos (hh j) _
    · apply Finset.prod_pos
      intro k _
      rw [map_pow, show s'.nonzero k = map (Rat.castHom L) (s.nonzero k) from rfl, he, pow_mul]
      exact pow_pos (sq_pos_of_ne_zero (hu k)) _
  have ht : 0 ≤ E (c.preorderingTerm s') := by
    let g : Fin (ng + nh) → MvPolynomial (Fin n) ℝ := fun i =>
      map ψ (s'.preorderingGenerators i)
    have hx : x ∈ GEO13.basicClosedSet g := by
      change ∀ i, 0 ≤ eval x (g i)
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        rw [show g (Fin.castAdd nh j) =
            map ψ (map (Rat.castHom L) (s.weak j)) by
          simp [g, s', _root_.Specs.JointGeometry.GEO02.SignSystem.preorderingGenerators]
          rfl, eval_map]
        change 0 ≤ E (map (Rat.castHom L) (s.weak j))
        rw [he]
        exact hg j
      · intro j
        rw [show g (Fin.natAdd ng j) =
            map ψ (map (Rat.castHom L) (s.strict j)) by
          simp [g, s', _root_.Specs.JointGeometry.GEO02.SignSystem.preorderingGenerators]
          rfl, eval_map]
        change 0 ≤ E (map (Rat.castHom L) (s.strict j))
        rw [he]
        exact (hh j).le
    have hm : map ψ (c.preorderingTerm s') ∈ GEO13.generatedPreordering g := by
      obtain ⟨σ, hσ, hT⟩ := SignCertificateData.preorderingTerm_mem_generatedPreordering c s'
      refine ⟨fun t => map ψ (σ t), ?_, ?_⟩
      · intro t
        obtain ⟨m, q, hq⟩ := hσ t
        exact ⟨m, fun j => map ψ (q j), by simp [hq, map_sum, map_pow]⟩
      · simp [hT, g, map_sum, map_mul, map_prod]
    change 0 ≤ eval₂ ψ x (c.preorderingTerm s')
    rw [← eval_map]
    exact GEO13.eval_nonneg_of_mem_generatedPreordering g hx hm
  have hz : E (∑ l, c.equalitySummand s' l) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro l _
    change E (c.multiplier l * s'.equalities l) = 0
    rw [map_mul,
      show s'.equalities l = map (Rat.castHom L) (s.equalities l) from rfl, he, hf, mul_zero]
  have hid := congrArg E h
  change E (c.monoidProduct s' + c.preorderingTerm s' + ∑ l, c.equalitySummand s' l) = E 0 at hid
  rw [map_add, map_add, hz, add_zero, map_zero] at hid
  exact (add_pos_of_pos_of_nonneg hp ht).ne' hid

private def ratArithmetic : CoefficientArithmetic ℚ ℚ ℚ some where
  read := some
  ofRat := id
  add := (· + ·)
  mul := (· * ·)
  isZero a := decide (a = 0)
  value := id
  read_exact _ := rfl
  ofRat_exact _ := by simp
  add_exact _ _ := rfl
  mul_exact _ _ := rfl
  zero_exact _ := by simp

/-- Verify a rational certificate using exact rational coefficient arithmetic. -/
def verifyRational : RationalChecker := fun s c => verify ratArithmetic.toCoefficientOps s c

theorem verifyRational_exact : RationalVerification verifyRational := by
  intro n ng nh nu nf s c
  have hφ : Rat.castHom ℚ = RingHom.id ℚ := RingHom.ext_rat _ _
  have h := verify_exact ratArithmetic s c
  rw [hφ] at h
  exact ⟨h, fun ha => certificate_infeasible s.denote (c.denote some) (Rat.castHom ℝ)
    (hφ.symm ▸ (h.mp ha).2)⟩

theorem rationalAlgorithm : RationalAlgorithm := ⟨verifyRational, verifyRational_exact⟩

section Algebraic

open _root_.JointGeometry.Specs (RealAlgebraic)
open _root_.Specs.JointGeometry.GEO02_C05_06 (Algorithms result)
open _root_.Specs.JointGeometry.GEO02_C05_06_Enclosures (Operation)
open _root_.Specs.GEO02.EffectiveIndex (realPolynomial)
open private encodeEntries encodeEntries_spec encodeEntries_rational represents_exists
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06
open private rational_map from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06_Compare

private abbrev AlgebraicValue (C : RationalContext rationalSubfield) :=
  {a : RawCode C // CodeValid C a}

private def readRaw {K : Type} [Field K] [LinearOrder K] (C : RationalContext K)
    (a : AlgebraicCoefficientCode) : RawCode C :=
  ⟨encodeEntries C a.1, a.2⟩

private theorem readRaw_spec (C : RationalContext rationalSubfield) (a : AlgebraicCoefficientCode)
    (x : RealAlgebraic) :
    AlgebraicRepresents a x ↔ CodeValid C (readRaw C a) ∧ Represents C (readRaw C a) x := by
  have hQ : rationalPolynomial C (readRaw C a).entries = algebraicPolynomial a :=
    encodeEntries_rational C _
  have hR : realPolynomial C.field (readRaw C a).entries =
      (algebraicPolynomial a).map (Rat.castHom ℝ) := by
    rw [← rational_map, hQ]
    rfl
  simp only [AlgebraicRepresents, CodeValid, Represents, hQ, hR, and_assoc]
  exact ⟨fun h => ⟨(encodeEntries_spec C a.1).1, h⟩, And.right⟩

private noncomputable def algebraicRead (C : RationalContext rationalSubfield) (a : AlgebraicCoefficientCode) :
    Option (AlgebraicValue C) :=
  if h : acceptsCode C (readRaw C a) = true then
    some ⟨readRaw C a, (GEO02_C05_06_Compare.validationExact C _).mp h⟩
  else none

private noncomputable def algebraicOfRat (C : RationalContext rationalSubfield) (q : ℚ) : AlgebraicValue C :=
  ⟨rationalConstant C q, (GEO02_C05_06_Compare.constantsExact C q).1⟩

private noncomputable def algebraicOperate (C : RationalContext rationalSubfield) (alg : Algorithms C)
    (op : Operation) (hop : op ≠ .inv) (a b : AlgebraicValue C) : AlgebraicValue C :=
  let t := alg.operate op a.val b.val a.property b.property (fun h => False.elim (hop h))
  ⟨t.val, t.property.1⟩

private noncomputable def algebraicValue (C : RationalContext rationalSubfield)
    (a : AlgebraicValue C) : RealAlgebraic :=
  (represents_exists C a.val a.property).choose

private theorem algebraicValue_represents (C : RationalContext rationalSubfield) (a : AlgebraicValue C) :
    Represents C a.val (algebraicValue C a) :=
  (represents_exists C a.val a.property).choose_spec

private theorem algebraicValue_unique (C : RationalContext rationalSubfield) (a : AlgebraicValue C)
    {x : RealAlgebraic} (hx : Represents C a.val x) : algebraicValue C a = x := by
  obtain ⟨b, _, _, hb⟩ := GEO02_C05_06_Compare.toAlgebraicCode C a.val a.property
  obtain ⟨y, _, hy⟩ := AlgebraicCode.existsUnique_denotes b
  exact (hy _ ((hb _).mpr (algebraicValue_represents C a))).trans (hy _ ((hb _).mpr hx)).symm

private theorem decode_of_represents {a : AlgebraicCoefficientCode} {x : RealAlgebraic}
    (h : AlgebraicRepresents a x) : algebraicDecode a = some x := by
  have hh : ∃ y, AlgebraicRepresents a y := ⟨x, h⟩
  rw [algebraicDecode, dite_eq_left hh]
  obtain ⟨_, _, hi, hx⟩ := h
  obtain ⟨r, _, hr⟩ := hi.2.2.2
  exact congrArg some (Subtype.ext
    ((hr _ hh.choose_spec.2.2.2).trans (hr _ hx).symm))

private theorem algebraicRead_exact (C : RationalContext rationalSubfield) (a : AlgebraicCoefficientCode) :
    (algebraicRead C a).map (algebraicValue C) = algebraicDecode a := by
  unfold algebraicRead
  split
  · rename_i h
    exact (decode_of_represents ((readRaw_spec C a _).mpr
      ⟨(GEO02_C05_06_Compare.validationExact C _).mp h, algebraicValue_represents C ⟨_, _⟩⟩)).symm
  · rename_i h
    have hh : ¬ ∃ x, AlgebraicRepresents a x := by
      rintro ⟨x, hx⟩
      exact h ((GEO02_C05_06_Compare.validationExact C _).mpr ((readRaw_spec C a x).mp hx).1)
    simp [algebraicDecode, hh]

private noncomputable def algOps (C : RationalContext rationalSubfield) (alg : Algorithms C) :
    CoefficientOps AlgebraicCoefficientCode (AlgebraicValue C) where
  read := algebraicRead C
  ofRat := algebraicOfRat C
  add := algebraicOperate C alg .add (by decide)
  mul := algebraicOperate C alg .mul (by decide)
  isZero a :=
    let z := algebraicOfRat C 0
    (alg.compare a.val z.val a.property z.property).val == .eq

private theorem algebraicOfRat_exact (C : RationalContext rationalSubfield) (q : ℚ) :
    algebraicValue C (algebraicOfRat C q) = (q : RealAlgebraic) := by
  apply algebraicValue_unique
  exact (GEO02_C05_06_Compare.constantsExact C q).2 _ |>.mpr (by simp)

private theorem algebraicOperate_exact (C : RationalContext rationalSubfield) (alg : Algorithms C)
    (op : Operation) (hop : op ≠ .inv) (a b : AlgebraicValue C) :
    algebraicValue C (algebraicOperate C alg op hop a b) =
      result op (algebraicValue C a) (algebraicValue C b) := by
  apply algebraicValue_unique
  exact (alg.operate op a.val b.val a.property b.property
    (fun h => False.elim (hop h))).property.2 _ _
      (algebraicValue_represents C a) (algebraicValue_represents C b)

private noncomputable def algArithmetic (C : RationalContext rationalSubfield) (alg : Algorithms C) :
    CoefficientArithmetic AlgebraicCoefficientCode (AlgebraicValue C) RealAlgebraic algebraicDecode where
  toCoefficientOps := algOps C alg
  value := algebraicValue C
  read_exact := algebraicRead_exact C
  ofRat_exact := algebraicOfRat_exact C
  add_exact := algebraicOperate_exact C alg .add (by decide)
  mul_exact := algebraicOperate_exact C alg .mul (by decide)
  zero_exact a := by
    let z := algebraicOfRat C 0
    change ((alg.compare a.val z.val a.property z.property).val == .eq) = true ↔ _
    rw [beq_iff_eq, ((alg.compare a.val z.val a.property z.property).property _ _
      (algebraicValue_represents C a) (algebraicValue_represents C z)).2.1]
    simp [z, algebraicOfRat_exact]

/-- Verify an algebraic certificate using the exact code operations of GEO02-C05-06.
The algebraic specialization uses the semantic real field instance in its
interfaces. The checker traverses finite lists, with its scalar tests and
operations supplied by the verified code procedures. -/
noncomputable def verifyAlgebraic (C : RationalContext rationalSubfield) (alg : Algorithms C) :
    AlgebraicChecker := fun s c => verify (algOps C alg) s c

theorem verifyAlgebraic_exact (C : RationalContext rationalSubfield) (alg : Algorithms C) :
    AlgebraicVerification (verifyAlgebraic C alg) := by
  intro n ng nh nu nf s c
  have h := verify_exact (algArithmetic C alg) s c
  exact ⟨h, fun ha =>
    certificate_infeasible s.denote (c.denote algebraicDecode)
      (algebraicClosure ℚ ℝ).toSubfield.subtype (h.mp ha).2⟩

theorem algebraicCodeCoverage : AlgebraicCodeCoverage := by
  intro x
  obtain ⟨C⟩ := GEO02_C05_06_Compare.rationalContextExists
  obtain ⟨c, hc, hx⟩ := GEO02_C05_06_Compare.coverage C x
  let f := rationalPolynomial C c.entries
  let p := List.ofFn (fun i : Fin (f.natDegree + 1) => f.coeff i.val)
  have hp := GEO02_C05_06_Candidates.decode_coefficients f
  refine ⟨(p, c.interval), decode_of_represents ?_⟩
  have hQ : algebraicPolynomial (p, c.interval) = rationalPolynomial C c.entries := hp
  have hR : (algebraicPolynomial (p, c.interval)).map (Rat.castHom ℝ) =
      realPolynomial C.field c.entries := by
    rw [hQ]
    exact rational_map C _
  unfold AlgebraicRepresents
  dsimp only
  rw [hR, hQ]
  exact
    (show Squarefree (rationalPolynomial C c.entries) ∧
        0 < (rationalPolynomial C c.entries).natDegree ∧
        IsolatesRoot (realPolynomial C.field c.entries) c.interval.1 c.interval.2 ∧
        Represents C c x from ⟨hc.2.1, hc.2.2.1, hc.2.2.2, hx⟩)

theorem algebraicAlgorithm : AlgebraicAlgorithm := by
  obtain ⟨C⟩ := GEO02_C05_06_Compare.rationalContextExists
  let alg := GEO02_C05_06.algorithms C
  exact ⟨⟨verifyAlgebraic C alg, verifyAlgebraic_exact C alg⟩, algebraicCodeCoverage⟩

end Algebraic

end JointGeometry.GEO02_C06_10
