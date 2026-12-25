import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_02_Existence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Formula
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Compactness
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Mixed
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.RingTheory.Ideal.Operations

namespace JointGeometry.BoundedCertificate

open OrderedRing MvPolynomial
open Specs.JointGeometry.GEO02
open Specs.JointGeometry.GEO13_D03_Templates (HasBoundedCertificate SizeLE)
open Encodable (sortedUniv fintypeEquivFin)
open scoped BigOperators

open private bindWitnesses_realize signSystem_map_id from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Formula
open private termPower pointTerm allSigns from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_02_Existence

universe u

theorem fullLayoutRepresents : FullLayoutRepresents.{u} := by
  intro R _ _ n ng nh nu nf d S hS
  let ι := InputIndex ng nh nu nf
  let P : ι → MvPolynomial (Fin n) R :=
    Sum.elim S.weak (Sum.elim S.strict (Sum.elim S.nonzero S.equalities))
  have hP (i : ι) : (P i).totalDegree ≤ d := by
    rcases i with i | i
    · exact hS.1 i
    rcases i with i | i
    · exact hS.2.1 i
    rcases i with i | i
    · exact hS.2.2.1 i
    · exact hS.2.2.2 i
  let e : ι × BoundedGram.Index n d ≃ Fin (parameterCount n ng nh nu nf d) :=
    fintypeEquivFin
  let x : Fin (parameterCount n ng nh nu nf d) → R := fun i =>
    (P (e.symm i).1).coeff (BoundedGram.exponent (e.symm i).2)
  have h (i : ι) :
      (inputTerms 0 ((sortedUniv (BoundedGram.Index n d)).map
        fun j => (j.val, e (i, j)))).polynomial (Rat.castHom R) x = P i := by
    rw [← BoundedGram.coefficientExpansion (P i) (hP i)]
    simp only [inputTerms, Sparse.polynomial, List.map_map, BoundedGram.ofCoefficients]
    rw [← Encodable.sortedUniv_toFinset (BoundedGram.Index n d), List.sum_toFinset
      _ (Encodable.sortedUniv_nodup _)]
    simp [Function.comp_def, Term.eval, x, BoundedGram.exponent]
  refine ⟨x, ?_⟩
  cases S
  change SignSystem.mk _ _ _ _ = SignSystem.mk _ _ _ _
  congr 1
  · exact funext fun i => h (.inl i)
  · exact funext fun j => h (.inr (.inl j))
  · exact funext fun k => h (.inr (.inr (.inl k)))
  · exact funext fun l => h (.inr (.inr (.inr l)))

private theorem eval_termPower {R : Type*} [Field R] [CharZero R]
    {p : ℕ} (t : Term ℚ p) (x : Fin p → R) (k : ℕ) :
    (termPower t k).eval (Rat.castHom R) x = t.eval (Rat.castHom R) x ^ k := by
  induction k with
  | zero => simp [termPower, Term.eval]
  | succ k ih => simp only [termPower, Term.eval, ih, pow_succ]

private theorem eval_termProduct {R : Type*} [Field R] [CharZero R]
    {p : ℕ} (l : List (Term ℚ p)) (x : Fin p → R) :
    (l.foldr Term.mul (.const 1)).eval (Rat.castHom R) x =
      (l.map (Term.eval (Rat.castHom R) x)).prod := by
  induction l with
  | nil => simp [Term.eval]
  | cons t l ih => simp only [List.foldr_cons, Term.eval, List.map_cons, List.prod_cons, ih]

private theorem eval_pointTerm {R : Type*} [Field R] [CharZero R]
    {n p : ℕ} (l : List ((Fin n → ℕ) × Fin p)) (y : Fin (p + n) → R) :
    (pointTerm l).eval (Rat.castHom R) y =
      eval (y ∘ Fin.natAdd p)
        ((inputTerms 0 l).polynomial (Rat.castHom R) (y ∘ Fin.castAdd n)) := by
  induction l with
  | nil => simp [pointTerm, inputTerms, Sparse.polynomial, Term.eval]
  | cons a l ih =>
    obtain ⟨e, j⟩ := a
    simp only [pointTerm, List.foldr_cons, Term.eval] at ih ⊢
    rw [eval_termProduct, ih]
    simp [inputTerms, Sparse.polynomial, Term.eval, eval_monomial,
      Finsupp.prod_fintype, List.map_ofFn, List.prod_ofFn, eval_termPower, Function.comp_def, -Rat.coe_castHom]

private theorem realize_allSigns {R : Type*} [Field R] [CharZero R] [LT R]
    {k p : ℕ} (f : Fin k → Formula ℚ p) (y : Fin p → R) :
    (allSigns f).realize (Rat.castHom R) y ↔ ∀ i, (f i).realize (Rat.castHom R) y := by
  have aux (l : List (Formula ℚ p)) :
      (l.foldr Formula.conj .verum).realize (Rat.castHom R) y ↔
        ∀ t ∈ l, t.realize (Rat.castHom R) y := by
    induction l with
    | nil => simp [Formula.realize, Formula.interpret]
    | cons t l ih =>
      change (t.realize _ y ∧ (l.foldr Formula.conj .verum).realize _ y) ↔ _
      simp [ih]
  exact (aux _).trans List.forall_mem_ofFn_iff

theorem infeasibleTestCorrect : InfeasibleTestCorrect.{u} := by
  intro R _ _ _ n ng nh nu nf p L x
  unfold infeasibleTest
  change ¬ (bindWitnesses n _).realize (Rat.castHom R) x ↔ _
  rw [bindWitnesses_realize]
  apply not_congr
  have h (y : Fin (p + n) → R) (hy : ∀ i, y (Fin.castAdd n i) = x i) :
      (L.system (y ∘ Fin.castAdd n) : SignSystem R n ng nh nu nf) = L.system x :=
    congrArg (fun z => L.system z) (funext hy)
  have signs (y : Fin (p + n) → R) :
      (Formula.conj (allSigns fun i => .neg (.atom .negative (pointTerm (L.weak i))))
        (.conj (allSigns fun j => .atom .positive (pointTerm (L.strict j)))
          (.conj (allSigns fun k => .neg (.atom .zero (pointTerm (L.nonzero k))))
            (allSigns fun l => .atom .zero (pointTerm (L.equalities l)))))).realize
        (Rat.castHom R) y ↔
      (L.system (y ∘ Fin.castAdd n)).IsSolution (RingHom.id R) (y ∘ Fin.natAdd p) := by
    simp only [show ∀ a b : Formula ℚ (p + n),
      (a.conj b).realize (Rat.castHom R) y ↔
        a.realize (Rat.castHom R) y ∧ b.realize (Rat.castHom R) y from fun _ _ => Iff.rfl,
      realize_allSigns]
    simp [Formula.realize, Formula.interpret, Sign.holds, eval_pointTerm,
      SignSystem.IsSolution, Layout.system, eval₂_id, not_lt, -Rat.coe_castHom]
  constructor
  · rintro ⟨y, hy, hs⟩
    exact ⟨y ∘ Fin.natAdd p, h y hy ▸ (signs y).1 hs⟩
  · rintro ⟨z, hz⟩
    refine ⟨Fin.append x z, fun i => Fin.append_left x z i, (signs _).2 ?_⟩
    simpa [Function.comp_def] using hz

theorem boundedCertificateExists : BoundedCertificateExists.{u} := by
  intro R _ _ _ _ n ng nh nu nf S hn
  classical
  obtain ⟨s, hs, t, ht, i, hi, heq⟩ :=
    (GEO13.mixed_infeasible_iff_certificate S.weak S.strict S.nonzero S.equalities).mp
      (by simpa only [SignSystem.Feasible, SignSystem.IsSolution, eval₂_id] using hn)
  obtain ⟨a, ha⟩ := Submonoid.mem_closure_range_iff_of_fintype.mp hs
  obtain ⟨σ, hσ, ht⟩ := ht
  choose m q hq using hσ
  obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hi
  let c : SignCertificateData R n ng nh nu nf :=
    ⟨a ∘ Fin.castAdd nu, a ∘ Fin.natAdd nh, m, q, v⟩
  have hc : c.IsCertificate S (RingHom.id R) := by
    unfold SignCertificateData.IsCertificate
    rw [signSystem_map_id]
    have hsquare : c.monoidProduct S = s ^ 2 := by
      rw [ha, Fin.prod_univ_add, mul_pow]
      simp only [SignCertificateData.monoidProduct, c, Function.comp_apply,
        Fin.append_left, Fin.append_right]
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      simp only [← pow_mul, Nat.mul_comm 2]
    have hpre : c.preorderingTerm S = t := by
      rw [ht]
      simp only [SignCertificateData.preorderingTerm, SignSystem.squarefreeProduct,
        SignSystem.preorderingGenerators, c, hq]
    have hideal : (∑ l, c.equalitySummand S l) = i := hv
    change c.monoidProduct S + c.preorderingTerm S + (∑ l, c.equalitySummand S l) = 0
    rw [hsquare, hpre, hideal]
    exact heq
  let b₁ := Finset.univ.sup c.strictExponent
  let b₂ := Finset.univ.sup c.nonzeroExponent
  let b₃ := Finset.univ.sup fun s => Finset.univ.sup fun t => (c.square s t).totalDegree
  let b₄ := Finset.univ.sup fun l => (c.multiplier l).totalDegree
  refine ⟨max (max b₁ b₂) (max b₃ b₄), c, hc, ?_⟩
  refine ⟨fun j => ?_, fun k => ?_, fun s t => ?_, fun l => ?_⟩
  · exact (Finset.le_sup (Finset.mem_univ j)).trans
      ((le_max_left b₁ b₂).trans (le_max_left _ _))
  · exact (Finset.le_sup (Finset.mem_univ k)).trans
      ((le_max_right b₁ b₂).trans (le_max_left _ _))
  · exact (Finset.le_sup (Finset.mem_univ t)).trans
      ((Finset.le_sup (Finset.mem_univ s)).trans
        ((le_max_left b₃ b₄).trans (le_max_right _ _)))
  · exact (Finset.le_sup (Finset.mem_univ l)).trans
      ((le_max_right b₃ b₄).trans (le_max_right _ _))

private theorem degree_prod_le {R : Type*} [CommSemiring R] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∏ i ∈ s, f i).totalDegree ≤ d * s.card := by
  refine (totalDegree_finsetProd s f).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, d := Finset.sum_le_sum hf
    _ = _ := by simp [Nat.mul_comm]

theorem displayedDegreeBounds : DisplayedDegreeBounds.{u} := by
  intro R _ n ng nh nu nf d B S c hS hc
  have hpow (p : MvPolynomial (Fin n) R) (b : ℕ) (hp : p.totalDegree ≤ d) (hb : b ≤ B) :
      (p ^ (2 * b)).totalDegree ≤ 2 * B * d :=
    (totalDegree_pow p _).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hp)
  have h₁ := degree_prod_le Finset.univ (fun j => S.strict j ^ (2 * c.strictExponent j))
    (2 * B * d) (fun j _ => hpow _ _ (hS.2.1 j) (hc.1 j))
  have h₂ := degree_prod_le Finset.univ (fun k => S.nonzero k ^ (2 * c.nonzeroExponent k))
    (2 * B * d) (fun k _ => hpow _ _ (hS.2.2.1 k) (hc.2.1 k))
  have hgen (s : Finset (Fin (ng + nh))) :
      (S.squarefreeProduct s).totalDegree ≤ (ng + nh) * d := by
    refine (degree_prod_le s _ d (fun i _ => ?_)).trans ?_
    · refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simpa [SignSystem.preorderingGenerators] using hS.1 j
      · simpa [SignSystem.preorderingGenerators] using hS.2.1 k
    · rw [Nat.mul_comm (ng + nh)]
      exact Nat.mul_le_mul_left d (by simpa using s.card_le_univ)
  have hsq (s : Finset (Fin (ng + nh))) (t : Fin (c.squareCount s)) :
      (c.square s t ^ 2).totalDegree ≤ 2 * B :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hc.2.2.1 s t))
  refine ⟨?_, fun s => ?_, fun s t => ?_, fun l => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    simpa [Fintype.card_fin, Nat.mul_add] using Nat.add_le_add h₁ h₂
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_finsetSum_le fun t _ => hsq s t) (hgen s))
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hsq s t) (hgen s))
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hc.2.2.2 l) (hS.2.2.2 l))


/-- Give each free coefficient coordinate a constant symbol. Rational constants
are named as well, and the theory below includes their ring equations. -/
private abbrev Name (p : ℕ) := ULift.{u} (ℚ ⊕ Fin p)

private def closeWithNames {p : ℕ} (f : Formula ℚ p) : Formula (Name.{u} p) 0 :=
  f.replace (fun q => .const ⟨.inl q⟩) (fun i => .const ⟨.inr i⟩)

private theorem interpret_closeWithNames {R : Type*} [Field R] [CharZero R] [LT R]
    {p : ℕ} (f : Formula ℚ p) (c : Name.{u} p → R)
    (hc : ∀ q, c ⟨.inl q⟩ = (q : R)) :
    (closeWithNames f).interpret c Fin.elim0 ↔
      f.realize (Rat.castHom R) (fun i => c ⟨.inr i⟩) := by
  rw [closeWithNames, Formula.interpret_replace]
  simp only [Term.eval, hc, Formula.realize, Rat.coe_castHom]

private def namedRat {p : ℕ} (q : ℚ) : Term (Name.{u} p) 0 := .const ⟨.inl q⟩

private def rationalAdd {p : ℕ} (a b : ℚ) : Formula (Name.{u} p) 0 :=
  .atom .zero (.add (.add (namedRat a) (namedRat b)) (.neg (namedRat (a + b))))

private def rationalMul {p : ℕ} (a b : ℚ) : Formula (Name.{u} p) 0 :=
  .atom .zero (.add (.mul (namedRat a) (namedRat b)) (.neg (namedRat (a * b))))

private def rationalUnits (p : ℕ) : Formula (Name.{u} p) 0 :=
  .conj (.atom .zero (namedRat 0)) (.neg (.atom .zero (namedRat 1)))

private def rationalEquations (p : ℕ) : Set (Formula (Name.{u} p) 0) :=
  {rationalUnits p} ∪ Set.range (fun ab : ℚ × ℚ => rationalAdd ab.1 ab.2) ∪
    Set.range (fun ab : ℚ × ℚ => rationalMul ab.1 ab.2)

private theorem rationalEquations_sound {R : Type*} [Field R] [CharZero R] [LT R]
    {p : ℕ} (c : Name.{u} p → R) (hc : ∀ q, c ⟨.inl q⟩ = (q : R))
    {f : Formula (Name.{u} p) 0} (hf : f ∈ rationalEquations p) :
    f.interpret c Fin.elim0 := by
  rcases hf with (rfl | ⟨⟨a,b⟩, rfl⟩) | ⟨⟨a,b⟩, rfl⟩
  all_goals
    simp [rationalUnits, rationalAdd, rationalMul, namedRat, Formula.interpret,
      Term.eval, Sign.holds, hc]

private theorem rationalEquations_complete {R : Type*} [Field R] [CharZero R] [LT R]
    {p : ℕ} (c : Name.{u} p → R)
    (hc : ∀ f ∈ rationalEquations p, Formula.interpret c f Fin.elim0) :
    ∀ q, c ⟨.inl q⟩ = (q : R) := by
  have hu := hc (rationalUnits p) (Or.inl (Or.inl rfl))
  change c ⟨.inl 0⟩ = 0 ∧ c ⟨.inl 1⟩ ≠ 0 at hu
  have ha (a b : ℚ) :
      c ⟨.inl a⟩ + c ⟨.inl b⟩ = c ⟨.inl (a + b)⟩ := by
    have h := hc (rationalAdd a b) (Or.inl (Or.inr ⟨(a,b), rfl⟩))
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg, rationalAdd, namedRat, Formula.interpret,
      Sign.holds, Term.eval] using h
  have hm (a b : ℚ) :
      c ⟨.inl a⟩ * c ⟨.inl b⟩ = c ⟨.inl (a * b)⟩ := by
    have h := hc (rationalMul a b) (Or.inr ⟨(a,b), rfl⟩)
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg, rationalMul, namedRat, Formula.interpret,
      Sign.holds, Term.eval] using h
  have h1 : c ⟨.inl 1⟩ = 1 := by
    have h := hm 1 1
    rw [mul_one] at h
    exact mul_left_cancel₀ hu.2 (h.trans (mul_one _).symm)
  let g : ℚ →+* R :=
    { toFun := fun q => c ⟨.inl q⟩
      map_zero' := hu.1
      map_one' := h1
      map_add' := fun a b => (ha a b).symm
      map_mul' := fun a b => (hm a b).symm }
  exact fun q => eq_ratCast g q

set_option linter.style.haveILetI false in
theorem uniformLayoutBound : UniformLayoutBound.{u} := by
  classical
  intro n ng nh nu nf p L
  by_contra h
  have counter (D : ℕ) :
      ∃ (R : Type u) (field : Field R) (order : LinearOrder R),
        letI := field
        letI := order
        ∃ (strict : IsStrictOrderedRing R), letI := strict
        ∃ (_ : IsRealClosed R) (x : Fin p → R),
          ¬ (L.system x).Feasible (RingHom.id R) ∧
            ¬ (test L D).realize (Rat.castHom R) x := by
    by_contra hD
    apply h
    refine ⟨D, ?_⟩
    intro R field order strict closed x hx
    by_contra ht
    exact hD ⟨R, field, order, strict, closed, x, hx, ht⟩
  let I : Formula (Name.{u} p) 0 := closeWithNames (infeasibleTest L)
  let E : ℕ → Formula (Name.{u} p) 0 := fun B => .neg (closeWithNames (test L B))
  let T := (rationalEquations p ∪ {I}) ∪ Set.range E
  have hmodel : Specs.GEO13_Compactness.HasFormulaModel T := by
    apply (JointGeometry.GEO13_Compactness.formulaCompactness T).2
    intro F hF
    let index (f : Formula (Name.{u} p) 0) :=
      if hf : f ∈ Set.range E then Classical.choose hf else 0
    let D := F.sup index
    obtain ⟨R, field, order, strict, closed, x, hx, hD⟩ := counter D
    letI := field
    letI := order
    letI := strict
    letI := closed
    let c : Name.{u} p → R := fun a => Sum.elim (Rat.castHom R) x a.down
    have hc (q : ℚ) : c ⟨.inl q⟩ = (q : R) := rfl
    refine ⟨R, field, order, strict, closed, c, ?_⟩
    intro f hf
    rcases hF hf with (hRat | rfl) | hE
    · exact rationalEquations_sound c hc hRat
    · exact (interpret_closeWithNames _ c hc).2 ((infeasibleTestCorrect L x).2 hx)
    · have he : E (index f) = f := by
        simpa only [index, dite_eq_left hE] using (Classical.choose_spec hE)
      rw [← he]
      change ¬ (closeWithNames (test L (index f))).interpret c Fin.elim0
      intro heB
      have hB : (test L (index f)).realize (Rat.castHom R) x :=
        (interpret_closeWithNames _ c hc).1 heB
      exact hD (test_monotone L x (Finset.le_sup (f := index) hf) hB)
  obtain ⟨R, field, order, strict, closed, c, hT⟩ := hmodel
  letI := field
  letI := order
  letI := strict
  letI := closed
  have hc := rationalEquations_complete c (fun f hf => hT f (Or.inl (Or.inl hf)))
  let x : Fin p → R := fun j => c ⟨.inr j⟩
  have hx : ¬ (L.system x).Feasible (RingHom.id R) :=
    (infeasibleTestCorrect L x).1 ((interpret_closeWithNames _ c hc).1 (hT I (Or.inl (Or.inr rfl))))
  obtain ⟨B, hB⟩ := boundedCertificateExists (L.system x) hx
  exact hT (E B) (Or.inr ⟨B, rfl⟩)
    ((interpret_closeWithNames _ c hc).2 ((test_correct L x).2 hB))

theorem uniformBound : UniformBound.{u} := by
  intro n ng nh nu nf d
  obtain ⟨B, hB⟩ := uniformLayoutBound.{u} (fullLayout n ng nh nu nf d)
  refine ⟨B, ?_⟩
  intro R _ _ _ _ S hS h
  obtain ⟨x, rfl⟩ := fullLayoutRepresents S hS
  exact (test_correct _ x).1 (hB x h)

end JointGeometry.BoundedCertificate
