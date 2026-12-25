import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_04
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace JointGeometry.GEO02.PseudoDivision

open Polynomial
open Specs.GEO02.PseudoDivision

universe u

section Algebra

variable {R : Type u} [CommRing R]

private noncomputable def step (g : Polynomial R) (d : ℕ) (qr : Polynomial R × Polynomial R) :
    Polynomial R × Polynomial R :=
  let v := monomial (d - g.natDegree) (qr.2.coeff d)
  (C g.leadingCoeff * qr.1 + v, C g.leadingCoeff * qr.2 - v * g)

private noncomputable def loop (g : Polynomial R) :
    ℕ → Polynomial R × Polynomial R → Polynomial R × Polynomial R
  | 0, qr => qr
  | k + 1, qr => loop g k (step g (g.natDegree + k) qr)

private theorem step_degree (g r : Polynomial R) (d : ℕ) (hd : g.natDegree ≤ d)
    (hr : r.degree < (↑(d + 1) : WithBot ℕ)) :
    (C g.leadingCoeff * r - monomial (d - g.natDegree) (r.coeff d) * g).degree < d := by
  have hr' : r.degree ≤ (d : WithBot ℕ) := by
    by_contra! h
    cases hdeg : r.degree with
    | bot => simp [hdeg] at h
    | coe m =>
      simp only [hdeg, Nat.cast_withBot, WithBot.coe_lt_coe] at h hr
      omega
  have hv : (monomial (d - g.natDegree) (r.coeff d) * g).degree ≤ (d : WithBot ℕ) := by
    refine (degree_mul_le_of_le (degree_monomial_le _ _) degree_le_natDegree).trans ?_
    rw [← Nat.cast_add, Nat.sub_add_cancel hd]
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, coeff_C_mul]
  rcases eq_or_lt_of_le hm with rfl | hm
  · have he : d = g.natDegree + (d - g.natDegree) := by omega
    have hc := coeff_monomial_mul g (d - g.natDegree) g.natDegree (r.coeff d)
    rw [← he] at hc
    rw [hc, coeff_natDegree, mul_comm, sub_self]
  · have hm' : (d : WithBot ℕ) < m := WithBot.coe_lt_coe.mpr hm
    rw [coeff_eq_zero_of_degree_lt (hr'.trans_lt hm'),
      coeff_eq_zero_of_degree_lt (hv.trans_lt hm'), mul_zero, sub_zero]

private theorem loop_spec (g : Polynomial R) (k : ℕ) (qr : Polynomial R × Polynomial R)
    (hr : qr.2.degree < (↑(g.natDegree + k) : WithBot ℕ)) :
    let out := loop g k qr
    C g.leadingCoeff ^ k * (qr.1 * g + qr.2) = out.1 * g + out.2 ∧
      out.2.degree < (g.natDegree : WithBot ℕ) := by
  induction k generalizing qr with
  | zero => simpa [loop] using hr
  | succ k ih =>
    let next := step g (g.natDegree + k) qr
    have hnext : next.2.degree < (↑(g.natDegree + k) : WithBot ℕ) :=
      step_degree g qr.2 _ (Nat.le_add_right _ _) (by simpa [Nat.add_assoc] using hr)
    obtain ⟨heq, hdeg⟩ := ih next hnext
    refine ⟨?_, hdeg⟩
    change _ = (loop g k next).1 * g + (loop g k next).2
    rw [← heq, pow_succ, mul_assoc]
    congr 1
    simp only [next, step]
    ring

private theorem initial_degree (f g : Polynomial R) :
    f.degree < (↑(g.natDegree + exponent f g) : WithBot ℕ) := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  · simp only [exponent, ite_eq_right hf, degree_eq_natDegree hf, Nat.cast_withBot,
      WithBot.coe_lt_coe]
    omega

end Algebra

section Domain

variable {R : Type u} [CommRing R] [IsDomain R]

private theorem division_unique (f g : Polynomial R) (hg : g ≠ 0)
    (a b : Polynomial R × Polynomial R) (ha : IsDivision f g a) (hb : IsDivision f g b) :
    a = b := by
  have hmul : (a.1 - b.1) * g = b.2 - a.2 := by
    apply eq_sub_of_add_eq
    calc
      (a.1 - b.1) * g + a.2 = (a.1 * g + a.2) - b.1 * g := by ring
      _ = b.2 := by rw [← ha.1, hb.1, add_sub_cancel_left]
  have hq : a.1 = b.1 := by
    by_contra hne
    have hdiv : g ∣ b.2 - a.2 := ⟨a.1 - b.1, by rw [← hmul, mul_comm]⟩
    have hdeg : (b.2 - a.2).degree < g.degree :=
      (degree_sub_le _ _).trans_lt (max_lt hb.2 ha.2)
    have hz := eq_zero_of_dvd_of_degree_lt hdiv hdeg
    exact (mul_ne_zero (sub_ne_zero.mpr hne) hg) (hmul.trans hz)
  have hr : a.2 = b.2 := by
    have he := ha.1.symm.trans hb.1
    rw [hq] at he
    exact add_left_cancel he
  exact Prod.ext hq hr

private theorem fraction_exact (f g q r : Polynomial R) (hg : g ≠ 0)
    (h : IsDivision f g (q, r)) :
    (g.map (algebraMap R (FractionRing R)) ∣ f.map (algebraMap R (FractionRing R))) ↔
      r = 0 := by
  let i := algebraMap R (FractionRing R)
  have hi : Function.Injective i := IsFractionRing.injective R (FractionRing R)
  have hu : IsUnit ((scale f g).map i) := by
    rw [scale, Polynomial.map_pow, Polynomial.map_C]
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (fun hz => (leadingCoeff_ne_zero.mpr hg) (hi (hz.trans i.map_zero.symm))))).pow _
  have he := congrArg (Polynomial.mapRingHom i) h.1
  simp only [map_mul, map_add] at he
  change (scale f g).map i * f.map i = _ at he
  change _ = q.map i * g.map i + r.map i at he
  have hd : g.map i ∣ q.map i * g.map i := dvd_mul_left _ _
  change (g.map i ∣ f.map i) ↔ _
  rw [← hu.dvd_mul_left, he, dvd_add_right hd]
  constructor
  · intro hdiv
    have hdeg : (r.map i).degree < (g.map i).degree := by
      simpa only [degree_map_eq_of_injective hi] using h.2
    exact (Polynomial.map_injective i hi) (by simpa using eq_zero_of_dvd_of_degree_lt hdiv hdeg)
  · rintro rfl
    simp

private theorem exact_of_division (f g : Polynomial R) (hg : g ≠ 0)
    (qr : Polynomial R × Polynomial R) (h : IsDivision f g qr) : Exact f g qr := by
  refine ⟨h, fun other ho => division_unique f g hg other qr ho h,
    fraction_exact f g qr.1 qr.2 hg h, ?_⟩
  constructor
  · rintro ⟨q₀, hq₀⟩
    have hother : IsDivision f g (scale f g * q₀, 0) := by
      refine ⟨?_, ?_⟩
      · change scale f g * f = scale f g * q₀ * g + 0
        rw [hq₀]
        ring
      · rw [degree_eq_natDegree hg, degree_zero]
        exact WithBot.bot_lt_coe _
    have he := division_unique f g hg qr _ h hother
    exact ⟨congrArg Prod.snd he, q₀, congrArg Prod.fst he⟩
  · rintro ⟨hr, q₀, hq₀⟩
    have hc : scale f g ≠ 0 :=
      pow_ne_zero _ (fun hz => (leadingCoeff_ne_zero.mpr hg) (C_injective (by simpa using hz)))
    refine ⟨q₀, mul_left_cancel₀ hc ?_⟩
    simpa [hr, hq₀, mul_assoc, mul_comm q₀ g] using h.1

private theorem semantic_correct (f g : Polynomial R) (hg : g ≠ 0) :
    Exact f g (loop g (exponent f g) (0, f)) := by
  apply exact_of_division f g hg
  obtain ⟨he, hd⟩ := loop_spec g (exponent f g) (0, f) (initial_degree f g)
  exact ⟨by simpa [scale] using he, by simpa [degree_eq_natDegree hg] using hd⟩

theorem pseudoDivision : Specs.GEO02.PseudoDivision.pseudoDivision.{u} := by
  intro R _ _ f g hg
  exact ⟨_, semantic_correct f g hg⟩

end Domain

/-- Exponent order for using pseudo-division with only the coefficient coding supplied. -/
def univariateStorageOrder : StorageOrder 1 where
  less a b := decide (a 0 < b 0)
  computable := by
    have coordinate : Primrec (fun a : Exponent 1 => a 0) :=
      Primrec.fin_app.comp Primrec.id (Primrec.const 0)
    exact (Primrec.nat_lt.decide.comp (coordinate.comp Primrec.fst)
      (coordinate.comp Primrec.snd)).to_comp
  irrefl a := by simp
  trans := by
    intro a b c hab hbc
    simp only [decide_eq_true_eq] at *
    exact hab.trans hbc
  total := by
    intro a b hab
    simp only [decide_eq_true_eq]
    apply lt_or_gt_of_ne
    intro h
    apply hab
    funext i
    rwa [Subsingleton.elim i 0]

section Storage

variable {R : Type u} [CommRing R] {E : EffectiveRing R} {order : StorageOrder 1}

private noncomputable def denote (s : Stored E order) : Polynomial R :=
  s.val.denoteUnivariate E.toScalarCoding

private def empty : Stored E order :=
  ⟨[], by simp [SparseStorage.Valid]⟩

private def add (s t : Stored E order) : Stored E order :=
  ⟨Arithmetic.mergeAdd E order s.val t.val s.property t.property,
    (Arithmetic.mergeAddExact E order s.val t.val s.property t.property).1⟩

private def mul (s t : Stored E order) : Stored E order :=
  ⟨Arithmetic.convolutionMul E order s.val t.val s.property t.property,
    (Arithmetic.convolutionMulExact E order s.val t.val s.property t.property).1⟩

private def neg (s : Stored E order) : Stored E order :=
  ⟨Arithmetic.negate E order s.val s.property,
    (Arithmetic.negateExact E order s.val s.property).1⟩

private def coefficient (s : Stored E order) (k : ℕ) : {c // E.toScalarCoding.Valid c} :=
  ⟨Arithmetic.coefficient E (fun _ => k) s.val,
    (Arithmetic.coefficientExact E order s.val _ s.property).1⟩

private def storedMonomial (k : ℕ) (a : {c // E.toScalarCoding.Valid c}) : Stored E order :=
  if hz : Specs.GEO02.Arithmetic.isZero E a = true then empty
  else
    ⟨[(fun _ => k, a.val)], by
      have he := (E.equal.run (a.val, E.zeroCode)
        ⟨a.property, ⟨0, E.zero_correct⟩⟩).property
      have hzero : E.toScalarCoding.value E.zeroCode = 0 := by
        simp [ScalarCoding.value, E.zero_correct]
      have hn : E.toScalarCoding.value a.val ≠ 0 := by
        intro ha
        exact hz (he.mpr (ha.trans hzero.symm))
      simpa [SparseStorage.Valid] using And.intro a.property hn⟩

private theorem denote_empty : denote (empty : Stored E order) = 0 := by
  simp [denote, empty, SparseStorage.denoteUnivariate, SparseStorage.denote]

private theorem denote_monomial (k : ℕ) (a : {c // E.toScalarCoding.Valid c}) :
    denote (storedMonomial (order := order) k a) = monomial k (E.toScalarCoding.value a.val) := by
  have he := (E.equal.run (a.val, E.zeroCode)
    ⟨a.property, ⟨0, E.zero_correct⟩⟩).property
  have hzero : E.toScalarCoding.value E.zeroCode = 0 := by
    simp [ScalarCoding.value, E.zero_correct]
  unfold storedMonomial
  split
  · rw [denote_empty, (he.mp ‹Specs.GEO02.Arithmetic.isZero E a = true›).trans hzero]
    simp
  · simp only [denote, SparseStorage.denoteUnivariate, SparseStorage.denote, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, MvPolynomial.uniqueAlgEquiv_monomial]
    rfl

private theorem denote_add (s t : Stored E order) : denote (add s t) = denote s + denote t :=
  (Arithmetic.univariateExact E order s.val t.val s.property t.property).1

private theorem denote_mul (s t : Stored E order) : denote (mul s t) = denote s * denote t :=
  (Arithmetic.univariateExact E order s.val t.val s.property t.property).2.1

private theorem denote_neg (s : Stored E order) : denote (neg s) = -denote s :=
  (Arithmetic.univariateExact E order s.val s.val s.property s.property).2.2.1

private theorem denote_coefficient (s : Stored E order) (k : ℕ) :
    E.toScalarCoding.value (coefficient s k).val = (denote s).coeff k :=
  (Arithmetic.univariateExact E order s.val s.val s.property s.property).2.2.2.2 k

private theorem denote_natDegree (s : Stored E order) :
    Arithmetic.natDegree s.val = (denote s).natDegree :=
  (Arithmetic.univariateDegreeExact E order s.val s.property).1

private def storedStep (g c : Stored E order) (n k : ℕ) (qr : Stored E order × Stored E order) :
    Stored E order × Stored E order :=
  let v := storedMonomial k (coefficient qr.2 (n + k))
  (add (mul c qr.1) v, add (mul c qr.2) (neg (mul v g)))

private def storedLoop (g c : Stored E order) (n : ℕ) :
    ℕ → Stored E order × Stored E order → Stored E order × Stored E order
  | 0, qr => qr
  | k + 1, qr => storedLoop g c n k (storedStep g c n k qr)

/-- Pseudo-divide using only finite sparse-list operations and the given coefficient programs. -/
def divide : Procedure.{u} :=
  fun _E _order f g =>
    let n := Arithmetic.natDegree g.val
    let c := storedMonomial 0 (coefficient g n)
    let steps := if f.val.isEmpty then 0 else Arithmetic.natDegree f.val + 1 - n
    storedLoop g c n steps (empty, f)

private noncomputable def denotePair (qr : Stored E order × Stored E order) : Polynomial R × Polynomial R :=
  (denote qr.1, denote qr.2)

private theorem denote_loop (g c : Stored E order) (hc : denote c = C (denote g).leadingCoeff)
    (k : ℕ) (qr : Stored E order × Stored E order) :
    denotePair (storedLoop g c (Arithmetic.natDegree g.val) k qr) =
      loop (denote g) k (denotePair qr) := by
  induction k generalizing qr with
  | zero => rfl
  | succ k ih =>
    rw [storedLoop, loop, ih]
    congr 1
    simp only [storedStep, denotePair, step, denote_add, denote_mul, denote_neg,
      denote_monomial, denote_coefficient, hc, denote_natDegree, add_tsub_cancel_left, sub_eq_add_neg]

private theorem input_steps (f g : Stored E order) :
    (if f.val.isEmpty then 0 else Arithmetic.natDegree f.val + 1 - Arithmetic.natDegree g.val) =
      exponent (denote f) (denote g) := by
  classical
  have hd : Arithmetic.degree f.val = (denote f).degree :=
    (Arithmetic.univariateDegreeExact E order f.val f.property).2.1
  have hz : f.val.isEmpty = true ↔ denote f = 0 := by
    rw [← degree_eq_bot, ← hd]
    change f.val.isEmpty = true ↔
      (if f.val.isEmpty then ⊥ else (Arithmetic.natDegree f.val : WithBot ℕ)) = ⊥
    split <;> simp_all
  simp only [exponent, hz, denote_natDegree]

theorem divide_correct : procedureCorrect divide.{u} := by
  intro R _ _ E order f g
  change denote g ≠ 0 → Exact (denote f) (denote g) (denotePair (divide E order f g))
  intro hg
  unfold divide
  dsimp only
  rw [input_steps, denote_loop, show denotePair (empty, f) = (0, denote f) from
    Prod.ext denote_empty rfl]
  · exact semantic_correct (denote f) (denote g) hg
  · rw [denote_monomial, denote_coefficient, denote_natDegree, coeff_natDegree, monomial_zero_left]

theorem effectivePseudoDivision : Specs.GEO02.PseudoDivision.effectivePseudoDivision.{u} :=
  ⟨divide, divide_correct⟩

end Storage

end JointGeometry.GEO02.PseudoDivision
