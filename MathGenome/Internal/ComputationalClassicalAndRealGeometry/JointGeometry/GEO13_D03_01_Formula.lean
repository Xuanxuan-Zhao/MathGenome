import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_01_Formula
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_Gram

namespace JointGeometry.BoundedCertificate

open OrderedRing MvPolynomial
open Specs.JointGeometry.GEO02
open Specs.JointGeometry.GEO13_D03_Templates (HasBoundedCertificate SizeLE)
open Encodable (sortedUniv fintypeEquivFin)

def boundedTest : TestType := @test

def coefficientMatrix : MatrixType := @matrix

namespace Sparse

variable {R : Type*} [CommRing R] (c : ℚ →+* R) (x : Fin a → R)

private theorem polynomial_cons (e : Fin n → ℕ) (t : Term ℚ a) (s : Sparse n a) :
    polynomial c x ((e, t) :: s) =
      monomial (Finsupp.equivFunOnFinite.symm e) (t.eval c x) + polynomial c x s := rfl

private theorem polynomial_append (s t : Sparse n a) :
    polynomial c x (s ++ t) = polynomial c x s + polynomial c x t := by
  simp [polynomial, List.sum_append]

private theorem polynomial_one : polynomial (n := n) c x (one (a := a)) = 1 := by
  simp [one, polynomial, Term.eval]
  rw [← C_1, C_apply]
  congr
  ext i
  rfl

private theorem polynomial_map_mul (e : Fin n → ℕ) (u : Term ℚ a) (t : Sparse n a) :
    polynomial c x (t.map fun (f, v) => (e + f, .mul u v)) =
      monomial (Finsupp.equivFunOnFinite.symm e) (u.eval c x) * polynomial c x t := by
  induction t with
  | nil => simp [polynomial]
  | cons r t ih =>
    obtain ⟨f, v⟩ := r
    simp only [List.map_cons, polynomial_cons, ih, mul_add, Term.eval, monomial_mul_monomial]
    have he : Finsupp.equivFunOnFinite.symm (e + f) =
        Finsupp.equivFunOnFinite.symm e + Finsupp.equivFunOnFinite.symm f := by
      ext i
      rfl
    rw [he]

private theorem polynomial_mul (s t : Sparse n a) :
    polynomial c x (mul s t) = polynomial c x s * polynomial c x t := by
  induction s with
  | nil => simp [mul, polynomial]
  | cons r s ih =>
    obtain ⟨e, u⟩ := r
    simp only [mul, List.flatMap_cons, polynomial_append, polynomial_cons, add_mul]
    rw [polynomial_map_mul, ← ih]
    rfl

private theorem polynomial_pow (s : Sparse n a) (b : ℕ) :
    polynomial c x (pow s b) = polynomial c x s ^ b := by
  induction b with
  | zero => simp [pow, polynomial_one]
  | succ b ih => simp [pow, polynomial_mul, ih, pow_succ]

private theorem polynomial_sum_list {ι : Type} (l : List ι) (f : ι → Sparse n a) :
    polynomial c x (sum l f) = (l.map fun i => polynomial c x (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [sum, polynomial_append, ← ih]

private theorem polynomial_prod_list {ι : Type} (l : List ι) (f : ι → Sparse n a) :
    polynomial c x (prod l f) = (l.map fun i => polynomial c x (f i)).prod := by
  induction l with
  | nil => exact polynomial_one c x
  | cons i l ih => simp only [prod, List.foldr_cons, polynomial_mul, ← ih, List.map_cons,
      List.prod_cons]

private theorem polynomial_sum {ι : Type} [Fintype ι] [Encodable ι] (f : ι → Sparse n a) :
    polynomial c x (sum (sortedUniv ι) f) = ∑ i, polynomial c x (f i) := by
  classical
  rw [polynomial_sum_list, ← List.sum_toFinset _ (Encodable.sortedUniv_nodup ι),
    Encodable.sortedUniv_toFinset]

private theorem polynomial_prod {ι : Type} [DecidableEq ι] (l : List ι) (h : l.Nodup)
    (f : ι → Sparse n a) :
    polynomial c x (prod l f) = ∏ i ∈ l.toFinset, polynomial c x (f i) := by
  rw [polynomial_prod_list, List.prod_toFinset _ h]

private theorem coefficient_eval (s : Sparse n a) (e : Fin n → ℕ) :
    (coefficient s e).eval c x =
      (polynomial c x s).coeff (Finsupp.equivFunOnFinite.symm e) := by
  induction s with
  | nil => simp [coefficient, polynomial, Term.eval]
  | cons r s ih =>
    obtain ⟨f, u⟩ := r
    simp only [coefficient, List.foldr_cons, polynomial_cons, AddMonoidAlgebra.coeff_add]
    split <;> simp_all [Term.eval, coefficient]

private theorem zeroTest_realize [LT R] (s : Sparse n a) :
    (zeroTest s).realize c x ↔ polynomial c x s = 0 := by
  have hAll (l : Sparse n a) :
      (l.foldr (fun (e, _) t => .conj (.atom .zero (coefficient s e)) t)
        (.verum : Formula ℚ a)).realize c x ↔
      ∀ r ∈ l, (polynomial c x s).coeff (Finsupp.equivFunOnFinite.symm r.1) = 0 := by
    induction l with
    | nil => simp [Formula.realize, Formula.interpret]
    | cons r l ih =>
      obtain ⟨e, t⟩ := r
      change ((coefficient s e).eval c x = 0 ∧
        (l.foldr (fun (d, _) t => .conj (.atom .zero (coefficient s d)) t)
          (.verum : Formula ℚ a)).realize c x) ↔ _
      rw [coefficient_eval, ih]
      simp
  rw [zeroTest, hAll]
  constructor
  · intro h
    ext d
    rw [AddMonoidAlgebra.coeff_zero]
    change (polynomial c x s).coeff d = 0
    let e : Fin n → ℕ := Finsupp.equivFunOnFinite d
    have he : Finsupp.equivFunOnFinite.symm e = d := Equiv.symm_apply_apply _ _
    by_cases hm : ∃ r ∈ s, r.1 = e
    · obtain ⟨r, hr, hre⟩ := hm
      rw [← he, ← hre]
      exact h r hr
    · rw [← he, ← coefficient_eval]
      have absent (l : Sparse n a) (hl : ∀ r ∈ l, r.1 ≠ e) :
          (coefficient l e).eval c x = 0 := by
        induction l with
        | nil => simp [coefficient, Term.eval]
        | cons r l ih =>
          obtain ⟨f, u⟩ := r
          have hfe : f ≠ e := hl (f, u) List.mem_cons_self
          simpa [coefficient, hfe] using ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
      exact absent s (fun r hr hre => hm ⟨r, hr, hre⟩)
  · intro h r hr
    simp [h]

end Sparse

private theorem inputTerms_polynomial {R : Type*} [Field R] [CharZero R]
    (s : List ((Fin n → ℕ) × Fin p)) (y : Fin (p + k) → R) :
    (inputTerms k s).polynomial (Rat.castHom R) y =
      (inputTerms 0 s).polynomial (Rat.castHom R) (y ∘ Fin.castAdd k) := by
  induction s with
  | nil => rfl
  | cons r s ih =>
    obtain ⟨e, i⟩ := r
    change monomial _ (y (Fin.castAdd k i)) + _ =
      monomial (Finsupp.equivFunOnFinite.symm e) (y (Fin.castAdd k i)) + _
    exact congrArg (monomial (Finsupp.equivFunOnFinite.symm e) (y (Fin.castAdd k i)) + ·) ih

private theorem witnessTerms_polynomial {R : Type*} [CommRing R] (c : ℚ →+* R)
    (n ng nh nf B p : ℕ)
    (j : (Finset (Fin (ng + nh)) × SquareIndex n B) ⊕ Fin nf)
    (y : Fin (p + witnessCount n ng nh nf B) → R) :
    (witnessTerms n ng nh nf B p j).polynomial c y =
      BoundedGram.ofCoefficients
        (fun e => y (Fin.natAdd p (fintypeEquivFin ((j, e) : WitnessSlot n ng nh nf B)))) := by
  classical
  unfold Sparse.polynomial witnessTerms BoundedGram.ofCoefficients
  rw [List.map_map]
  exact (List.sum_toFinset _ (Encodable.sortedUniv_nodup _)).symm.trans
    (by rw [Encodable.sortedUniv_toFinset]; rfl)

theorem decoded_bound : DecodedBound := by
  intro R _ _ n ng nh nu nf p B b y
  refine ⟨fun j => by exact Nat.le_of_lt_succ (b.1 j).isLt,
    fun k => by exact Nat.le_of_lt_succ (b.2 k).isLt, ?_, ?_⟩
  · intro s t
    change (Sparse.polynomial _ y (witnessTerms n ng nh nf B p (.inl (s, t)))).totalDegree ≤ B
    rw [witnessTerms_polynomial]
    exact BoundedGram.coefficientDegree _
  · intro l
    change (Sparse.polynomial _ y (witnessTerms n ng nh nf B p (.inr l))).totalDegree ≤ B
    rw [witnessTerms_polynomial]
    exact BoundedGram.coefficientDegree _

private theorem signSystem_map_id {R : Type*} [CommRing R] (S : SignSystem R n ng nh nu nf) :
    S.map (RingHom.id R) = S := by
  cases S
  simp [SignSystem.map, MvPolynomial.map_id]

theorem matrix_correct : MatrixCorrect := by
  intro R _ _ _ n ng nh nu nf p B L b y
  dsimp only
  rw [matrix, Sparse.zeroTest_realize]
  unfold SignCertificateData.IsCertificate
  rw [signSystem_map_id]
  unfold certificateTerms
  classical
  simp only [Sparse.polynomial_append, Sparse.polynomial_mul, Sparse.polynomial_sum,
    Sparse.polynomial_prod _ _ _ (Encodable.sortedUniv_nodup _),
    Sparse.polynomial_prod _ _ _ (Finset.sort_nodup _ _),
    Encodable.sortedUniv_toFinset, Finset.sort_toFinset, Sparse.polynomial_pow]
  have hgen (i : Fin (ng + nh)) :
      (Fin.append (inputTerms (witnessCount n ng nh nf B) ∘ L.weak)
        (inputTerms (witnessCount n ng nh nf B) ∘ L.strict) i).polynomial (Rat.castHom R) y =
      (L.system (y ∘ Fin.castAdd (witnessCount n ng nh nf B))).preorderingGenerators i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left, Function.comp_apply, SignSystem.preorderingGenerators,
        Layout.system] using inputTerms_polynomial (L.weak i) y
    · simpa only [Fin.append_right, Function.comp_apply, SignSystem.preorderingGenerators,
        Layout.system] using inputTerms_polynomial (L.strict i) y
  simp only [hgen, inputTerms_polynomial, SignCertificateData.monoidProduct,
    SignCertificateData.preorderingTerm, SignCertificateData.equalitySummand,
    SignSystem.squarefreeProduct, decode]
  rfl

private theorem bindWitnesses_realize {R : Type*} [CommRing R] [LT R] (c : ℚ →+* R)
    {p : ℕ} (k : ℕ) (f : Formula ℚ (p + k)) (x : Fin p → R) :
    (bindWitnesses k f).realize c x ↔
      ∃ y : Fin (p + k) → R, (∀ i, y (Fin.castAdd k i) = x i) ∧ f.realize c y := by
  induction k with
  | zero =>
    constructor
    · exact fun h => ⟨x, fun _ => rfl, h⟩
    · rintro ⟨y, hy, h⟩
      have : y = x := funext hy
      exact this ▸ h
  | succ k ih =>
    rw [bindWitnesses, ih]
    constructor
    · rintro ⟨y, hy, t, ht⟩
      exact ⟨Fin.snoc y t, fun i => by rw [Fin.snoc_castAdd]; exact hy i, ht⟩
    · rintro ⟨y, hy, hf⟩
      refine ⟨Fin.init y, fun i => hy i, y (Fin.last (p + k)), ?_⟩
      change f.realize c (Fin.snoc (Fin.init y) (y (Fin.last (p + k))))
      have hsnoc : Fin.snoc (α := fun _ => R) (Fin.init y) (y (Fin.last (p + k))) = y :=
        Fin.snoc_init_self y
      rw [hsnoc]
      exact hf

theorem test_witnesses : TestWitnesses := by
  intro R _ _ _ n ng nh nu nf p B L x
  have aux (l : List (Exponents nh nu B)) :
      (l.foldr (fun b t => Formula.disj (bindWitnesses _ (matrix L B b)) t) Formula.falsum).realize
        (Rat.castHom R) x ↔
      ∃ b ∈ l, (bindWitnesses _ (matrix L B b)).realize (Rat.castHom R) x := by
    induction l with
    | nil => simp [Formula.realize, Formula.interpret]
    | cons b l ih =>
      change ((bindWitnesses _ (matrix L B b)).realize (Rat.castHom R) x ∨
        (l.foldr (fun b t => Formula.disj (bindWitnesses _ (matrix L B b)) t)
          Formula.falsum).realize (Rat.castHom R) x) ↔ _
      rw [ih]
      simp
  simp only [test, aux, Encodable.mem_sortedUniv, true_and, bindWitnesses_realize]

private theorem encode_certificate {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (S : SignSystem R n ng nh nu nf)
    (c : SignCertificateData R n ng nh nu nf) (B : ℕ) (hc : c.IsCertificate S (RingHom.id R))
    (hB : SizeLE c B) (x : Fin p → R) :
    ∃ (b : Exponents nh nu B) (y : Fin (p + witnessCount n ng nh nf B) → R),
      (∀ i, y (Fin.castAdd (witnessCount n ng nh nf B) i) = x i) ∧
      (decode n ng nh nu nf B p b y).IsCertificate S (RingHom.id R) := by
  classical
  choose q hqdeg hq using fun s => BoundedGram.compressSquares (c.square s) (hB.2.2.1 s)
  let b : Exponents nh nu B :=
    (fun j => ⟨c.strictExponent j, Nat.lt_succ_of_le (hB.1 j)⟩,
      fun k => ⟨c.nonzeroExponent k, Nat.lt_succ_of_le (hB.2.1 k)⟩)
  let w : WitnessSlot n ng nh nf B → R := fun (j, e) =>
    ((Sum.elim (fun st => q st.1 st.2) c.multiplier j)).coeff (BoundedGram.exponent e)
  let y := Fin.append x (w ∘ fintypeEquivFin.symm)
  refine ⟨b, y, Fin.append_left _ _, ?_⟩
  let c' := decode n ng nh nu nf B p b y
  change c'.IsCertificate S _
  have hw (j : (Finset (Fin (ng + nh)) × SquareIndex n B) ⊕ Fin nf) :
      (witnessTerms n ng nh nf B p j).polynomial (Rat.castHom R) y =
        Sum.elim (fun st => q st.1 st.2) c.multiplier j := by
    rw [witnessTerms_polynomial]
    have hfun : (fun e => y (Fin.natAdd p (fintypeEquivFin ((j, e) : WitnessSlot n ng nh nf B)))) =
        fun e => (Sum.elim (fun st => q st.1 st.2) c.multiplier j).coeff
          (BoundedGram.exponent e) := by
      funext e
      simp [y, w]
    rw [hfun]
    apply BoundedGram.coefficientExpansion
    cases j with
    | inl st => exact hqdeg st.1 st.2
    | inr l => exact hB.2.2.2 l
  have hs (s : Finset (Fin (ng + nh))) (t : SquareIndex n B) : c'.square s t = q s t :=
    hw (.inl (s, t))
  have hm (l : Fin nf) : c'.multiplier l = c.multiplier l := hw (.inr l)
  have hmono : c'.monoidProduct (S.map (RingHom.id R)) =
      c.monoidProduct (S.map (RingHom.id R)) := rfl
  have hpre : c'.preorderingTerm (S.map (RingHom.id R)) =
      c.preorderingTerm (S.map (RingHom.id R)) := by
    unfold SignCertificateData.preorderingTerm
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    refine Eq.trans ?_ (hq s).symm
    exact Finset.sum_congr rfl (fun t _ => congrArg (· ^ 2) (hs s t))
  simp only [SignCertificateData.IsCertificate, hmono, hpre,
    SignCertificateData.equalitySummand, hm]
  exact hc

theorem test_correct : TestCorrect := by
  intro R _ _ _ _ n ng nh nu nf p B L x
  rw [test_witnesses]
  constructor
  · rintro ⟨b, y, hy, h⟩
    refine ⟨decode n ng nh nu nf B p b y, ?_, decoded_bound b y⟩
    have hxy : (fun i : Fin p => y (Fin.castAdd (witnessCount n ng nh nf B) i)) = x := funext hy
    simpa only [hxy] using (matrix_correct L b y).mp h
  · rintro ⟨c, hc, hB⟩
    obtain ⟨b, y, hy, h⟩ := encode_certificate (L.system x) c B hc hB x
    refine ⟨b, y, hy, (matrix_correct L b y).mpr ?_⟩
    have hxy : (fun i : Fin p => y (Fin.castAdd (witnessCount n ng nh nf B) i)) = x := funext hy
    simpa only [hxy] using h

theorem test_monotone : TestMonotone := by
  intro R _ _ _ _ n ng nh nu nf p B D L x hBD h
  obtain ⟨c, hc, hB⟩ := (test_correct L x).mp h
  exact (test_correct L x).mpr ⟨c, hc, fun j => (hB.1 j).trans hBD,
    fun k => (hB.2.1 k).trans hBD, fun s t => (hB.2.2.1 s t).trans hBD,
    fun l => (hB.2.2.2 l).trans hBD⟩

theorem certificate_sound : CertificateSound := by
  intro R _ _ _ n ng nh nu nf S c hc hf
  obtain ⟨x, hg, hh, hu, he⟩ := hf
  rw [SignCertificateData.IsCertificate, signSystem_map_id] at hc
  simp only [eval₂_id] at hg hh hu he
  let ev := MvPolynomial.eval x
  have hfirst : 0 < ev (c.monoidProduct S) := by
    simp only [SignCertificateData.monoidProduct, map_mul, map_prod, map_pow]
    apply mul_pos
    · exact Finset.prod_pos fun j _ => pow_pos (hh j) _
    · refine Finset.prod_pos fun k _ => ?_
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero (hu k)) _
  have hsecond : 0 ≤ ev (c.preorderingTerm S) := by
    simp only [SignCertificateData.preorderingTerm, SignSystem.squarefreeProduct, map_sum,
      map_mul, map_pow, map_prod]
    refine Finset.sum_nonneg fun s _ => mul_nonneg
      (Finset.sum_nonneg fun t _ => sq_nonneg _) (Finset.prod_nonneg fun i _ => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [SignSystem.preorderingGenerators, Fin.append_left] using hg j
    · simpa only [SignSystem.preorderingGenerators, Fin.append_right] using (hh j).le
  have hthird : ev (∑ l, c.equalitySummand S l) = 0 := by
    simp only [SignCertificateData.equalitySummand, map_sum, map_mul]
    change (∑ l, ev (c.multiplier l) * (MvPolynomial.eval x) (S.equalities l)) = 0
    simp [he]
  have h := congrArg ev hc
  simp only [map_add, map_zero, hthird, add_zero] at h
  exact (ne_of_gt (add_pos_of_pos_of_nonneg hfirst hsecond)) h

theorem matrix_isQF : MatrixIsQF := by
  intro n ng nh nu nf p B L b
  let s := certificateTerms L B b
  change (s.zeroTest).isQF = true
  have aux (l : Sparse n (p + witnessCount n ng nh nf B)) :
      (l.foldr (fun (e, _) t => .conj (.atom .zero (s.coefficient e)) t)
        (.verum : Formula ℚ _)).isQF = true := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      obtain ⟨e, t⟩ := r
      simpa [Formula.isQF] using ih
  exact aux s

theorem layout_represents : LayoutRepresents := by
  intro R _ _ n ng nh nu nf S
  classical
  let ι := Fin ng ⊕ (Fin nh ⊕ (Fin nu ⊕ Fin nf))
  let P : ι → MvPolynomial (Fin n) R :=
    Sum.elim S.weak (Sum.elim S.strict (Sum.elim S.nonzero S.equalities))
  let d := Finset.univ.sup (fun i : ι => (P i).totalDegree)
  let α := ι × BoundedGram.Index n d
  let e : α ≃ Fin (Fintype.card α) := fintypeEquivFin
  let l := fun i : ι => (sortedUniv (BoundedGram.Index n d)).map
    fun j => (j.val, e (i, j))
  let L : Layout n ng nh nu nf (Fintype.card α) :=
    ⟨l ∘ Sum.inl, l ∘ Sum.inr ∘ Sum.inl, l ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl,
      l ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr⟩
  let x : Fin (Fintype.card α) → R := fun u =>
    (P (e.symm u).1).coeff (BoundedGram.exponent (e.symm u).2)
  have h (i : ι) : (inputTerms 0 (l i)).polynomial (Rat.castHom R) x = P i := by
    calc
      _ = BoundedGram.ofCoefficients (fun j : BoundedGram.Index n d =>
            (P i).coeff (BoundedGram.exponent j)) := by
          unfold l inputTerms Sparse.polynomial BoundedGram.ofCoefficients
          simp only [List.map_map]
          rw [← Encodable.sortedUniv_toFinset (BoundedGram.Index n d), List.sum_toFinset
            _ (Encodable.sortedUniv_nodup _)]
          congr 1
          apply List.map_congr_left
          intro j _
          simp [Function.comp_def, Term.eval, x, BoundedGram.exponent]
      _ = P i := BoundedGram.coefficientExpansion _ (Finset.le_sup (f := fun i : ι => (P i).totalDegree) (Finset.mem_univ i))
  refine ⟨_, L, x, ?_⟩
  cases S
  change SignSystem.mk _ _ _ _ = SignSystem.mk _ _ _ _
  congr 1
  · exact funext fun i => h (.inl i)
  · exact funext fun j => h (.inr (.inl j))
  · exact funext fun k => h (.inr (.inr (.inl k)))
  · exact funext fun l => h (.inr (.inr (.inr l)))

end JointGeometry.BoundedCertificate
