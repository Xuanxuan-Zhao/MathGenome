import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_ResolutionDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_MonomialCount
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FreeSeries
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Finite.Sigma

namespace JointGeometry.GEO02.FreeSeries

open ModuleDefs ResolutionDefs MonomialCount

noncomputable section

abbrev shiftedCoeff := Specs.JointGeometry.GEO02.FreeSeries.shiftedCoeff
abbrev polynomialRingSeries := Specs.JointGeometry.GEO02.FreeSeries.polynomialRingSeries

theorem polynomialRingSeries_eq_geometric_pow (n : ℕ) :
    polynomialRingSeries n = (PowerSeries.mk (1 : ℕ → ℤ)) ^ n := by
  cases n with
  | zero => simp [polynomialRingSeries, Specs.JointGeometry.GEO02.FreeSeries.polynomialRingSeries,
      PowerSeries.invOneSubPow_zero]
  | succ n =>
      rw [PowerSeries.mk_one_pow_eq_mk_choose_add]
      exact PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose ℤ n

theorem polynomialRingSeries_coeff (n m : ℕ) :
    (polynomialRingSeries n).coeff m = (Nat.choose (n + m - 1) m : ℤ) := by
  cases n with
  | zero =>
    change PowerSeries.coeff m ((PowerSeries.invOneSubPow ℤ 0).val) = _
    rw [PowerSeries.invOneSubPow_zero]
    cases m with
    | zero => simp
    | succ m => simp
  | succ n =>
    rw [show polynomialRingSeries (n + 1) = _ from
        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose ℤ n, PowerSeries.coeff_mk]
    rw [show n + 1 + m - 1 = n + m by omega, Nat.choose_symm_add]

private abbrev DegreeExponents (n : ℕ) (d : ℤ) :=
  {a : Exponent n // (exponentDegree a : ℤ) = d}

private def degreeExponentsEmbedding (n : ℕ) (d : ℤ) :
    DegreeExponents n d ↪ (exponentsOfDegree n d.toNat) where
  toFun a := ⟨a.val, (memExponentsOfDegree _ _ _).mpr (by
    simpa using congrArg Int.toNat a.property)⟩
  inj' := fun a b h => Subtype.ext <| DFunLike.ext _ _ <|
    congrFun (congrArg Subtype.val h)

private instance (n : ℕ) (d : ℤ) : Finite (DegreeExponents n d) :=
  Finite.of_injective _ (degreeExponentsEmbedding n d).injective

private def degreeExponentsEquiv (n : ℕ) {d : ℤ} (hd : 0 ≤ d) :
    DegreeExponents n d ≃ (exponentsOfDegree n d.toNat) where
  toFun := degreeExponentsEmbedding n d
  invFun a := ⟨Finsupp.equivFunOnFinite.symm a.val, by
    change (exponentDegree a.val : ℤ) = d
    rw [(memExponentsOfDegree _ _ _).mp a.property, Int.toNat_of_nonneg hd]⟩
  left_inv a := Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply a.val)
  right_inv a := Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply a.val)

private theorem card_degreeExponents (n : ℕ) (a d : ℤ) :
    (Nat.card (DegreeExponents n (d - a)) : ℤ) =
      shiftedCoeff (polynomialRingSeries n) a d := by
  change _ = if a ≤ d then _ else _
  split_ifs with h
  · rw [Nat.card_congr (degreeExponentsEquiv n (sub_nonneg.mpr h)), Nat.card_eq_fintype_card,
      Fintype.card_coe, cardExponentsOfDegree, polynomialRingSeries_coeff]
  · have : IsEmpty (DegreeExponents n (d - a)) := ⟨fun x => by
      have hx := x.property
      have hn : 0 ≤ (exponentDegree x.val : ℤ) := Int.natCast_nonneg _
      omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

private theorem exponentDegree_add {n : ℕ} (a b : Exponent n) :
    exponentDegree (a + b) = exponentDegree a + exponentDegree b := by
  simp only [exponentDegree, Finsupp.add_apply, Finset.sum_add_distrib]

private theorem termDegree_eq {n r : ℕ} (shifts : Fin r → ℤ) (t : Term n r) :
    termDegree shifts t = (exponentDegree t.1 : ℤ) + shifts t.2 := rfl

private def multiplesEquiv {n r : ℕ} (shifts : Fin r → ℤ) (u : Term n r) (d : ℤ) :
    {v : Term n r // divides u v ∧ termDegree shifts v = d} ≃
      DegreeExponents n (d - termDegree shifts u) where
  toFun v := ⟨v.val.1 - u.1, by
    have hv : termDegree shifts v.val = d := v.property.2
    obtain ⟨hpos, hle⟩ := v.property.1
    have hsub : v.val.1 - u.1 + u.1 = v.val.1 := by
      ext i
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Nat.sub_add_cancel (hle i)]
    have hdeg := congrArg (fun x : Exponent n => (exponentDegree x : ℤ)) hsub
    rw [exponentDegree_add, Nat.cast_add] at hdeg
    rw [termDegree_eq] at hv ⊢
    rw [← hpos] at hv
    omega⟩
  invFun b := ⟨(b.val + u.1, u.2), by
    refine ⟨⟨rfl, fun i => ?_⟩, ?_⟩
    · exact Nat.le_add_left _ _
    · rw [termDegree_eq]
      change (exponentDegree (b.val + u.1) : ℤ) + shifts u.2 = d
      rw [exponentDegree_add, Nat.cast_add, b.property, termDegree_eq]
      omega⟩
  left_inv v := by
    obtain ⟨hpos, hle⟩ := v.property.1
    apply Subtype.ext
    refine Prod.ext ?_ hpos
    ext i
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Nat.sub_add_cancel (hle i)]
  right_inv b := by
    apply Subtype.ext
    ext i
    rw [Finsupp.tsub_apply, Finsupp.add_apply, Nat.add_sub_cancel]

theorem finite_monomialMultiples {n r : ℕ} (shifts : Fin r → ℤ) (u : Term n r) (d : ℤ) :
    Finite {v : Term n r // divides u v ∧ termDegree shifts v = d} :=
  Finite.of_injective _ (multiplesEquiv shifts u d).injective

theorem monomialMultipleCount_eq {n r : ℕ} (shifts : Fin r → ℤ) (u : Term n r) (d : ℤ) :
    (Nat.card {v : Term n r // divides u v ∧ termDegree shifts v = d} : ℤ) =
      shiftedCoeff (polynomialRingSeries n) (termDegree shifts u) d := by
  rw [Nat.card_congr (multiplesEquiv shifts u d), card_degreeExponents]

private abbrev DegreeTerms {r : ℕ} (n : ℕ) (shifts : Fin r → ℤ) (d : ℤ) :=
  {t : Term n r // termDegree shifts t = d}

private def degreeTermsEquiv {n r : ℕ} (shifts : Fin r → ℤ) (d : ℤ) :
    DegreeTerms n shifts d ≃ Σ i : Fin r, DegreeExponents n (d - shifts i) where
  toFun t := ⟨t.val.2, t.val.1, by
    have ht := t.property
    rw [termDegree_eq] at ht
    exact eq_sub_of_add_eq ht⟩
  invFun a := ⟨(a.2.val, a.1), by
    rw [termDegree_eq]
    change (exponentDegree a.2.val : ℤ) + shifts a.1 = d
    rw [a.2.property, sub_add_cancel]⟩
  left_inv t := Subtype.ext (Prod.eta t.val)
  right_inv a := by cases a; rfl

private instance {r : ℕ} (n : ℕ) (shifts : Fin r → ℤ) (d : ℤ) :
    Finite (DegreeTerms n shifts d) :=
  Finite.of_injective _ (degreeTermsEquiv shifts d).injective

private theorem coefficient_smul_termVector {k : Type*} [Field k] {n r : ℕ}
    (c : k) (u v : Term n r) :
    coefficient (c • termVector u) v = if u = v then c else 0 := by
  classical
  obtain ⟨a, i⟩ := u
  obtain ⟨b, j⟩ := v
  change (c • (if j = i then MvPolynomial.monomial a 1 else 0)).coeff b = _
  rw [MvPolynomial.coeff_smul]
  by_cases h : i = j
  · subst j
    simp [Prod.mk.injEq]
  · simp [Ne.symm h, h, Prod.mk.injEq]

private def degreePieceCoordinates {k : Type*} [Field k] {n r : ℕ}
    (shifts : Fin r → ℤ) (d : ℤ) :
    freeDegreePiece (k := k) (n := n) shifts d ≃ₗ[k] (DegreeTerms n shifts d → k) := by
  classical
  letI := Fintype.ofFinite (DegreeTerms n shifts d)
  let L : freeDegreePiece (k := k) (n := n) shifts d →ₗ[k] (DegreeTerms n shifts d → k) :=
    { toFun := fun f t => coefficient f.val t.val
      map_add' := by
        intro f g
        funext t
        change ((f.val t.val.2 + g.val t.val.2).coeff t.val.1) = _
        exact map_add (MvPolynomial.lcoeff (R := k) t.val.1) (f.val t.val.2) (g.val t.val.2)
      map_smul' := by
        intro c f
        funext t
        exact MvPolynomial.coeff_smul _ _ _ }
  apply LinearEquiv.ofBijective L
  constructor
  · intro f g h
    apply Subtype.ext
    funext i
    apply MvPolynomial.ext
    intro a
    by_cases ht : termDegree shifts (a, i) = d
    · exact congrFun h ⟨(a, i), ht⟩
    · change coefficient f.val (a, i) = coefficient g.val (a, i)
      have vanishes (p : freeDegreePiece (k := k) (n := n) shifts d) :
          coefficient p.val (a, i) = 0 :=
        not_ne_iff.mp fun hp => ht (p.property _ ((mem_support _ _).mpr hp))
      rw [vanishes f, vanishes g]
  · intro c
    let f : FreeModule k n r := ∑ t : DegreeTerms n shifts d, c t • termVector t.val
    have hf (v : Term n r) : coefficient f v =
        ∑ t : DegreeTerms n shifts d, (if t.val = v then c t else 0) := by
      change ((∑ t : DegreeTerms n shifts d,
        (c t • termVector t.val : FreeModule k n r)) v.2).coeff v.1 = _
      rw [Finset.sum_apply, MvPolynomial.coeff_sum]
      exact Finset.sum_congr rfl fun t _ => coefficient_smul_termVector (c t) t.val v
    have hmem : f ∈ freeDegreePiece shifts d := by
      intro v hv
      by_contra h
      apply (mem_support _ _).mp hv
      rw [hf]
      apply Finset.sum_eq_zero
      intro t _
      have hne : t.val ≠ v := fun he => h (he ▸ t.property)
      exact ite_eq_right (fun he => (hne he).elim)
    refine ⟨⟨f, hmem⟩, funext fun t => ?_⟩
    change coefficient f t.val = c t
    rw [hf]
    simp only [Subtype.val_inj]
    simp

theorem freeHilbertSeries_eq (k : Type*) [Field k] (n : ℕ) {r : ℕ} (shifts : Fin r → ℤ) (d : ℤ) :
    freeHilbertSeries k n shifts d =
      ∑ i, shiftedCoeff (polynomialRingSeries n) (shifts i) d := by
  classical
  let := Fintype.ofFinite (DegreeTerms n shifts d)
  change (Module.finrank k (freeDegreePiece (k := k) (n := n) shifts d) : ℤ) = _
  rw [(degreePieceCoordinates shifts d).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card, Nat.card_congr (degreeTermsEquiv shifts d), Nat.card_sigma,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => card_degreeExponents n (shifts i) d

end

end JointGeometry.GEO02.FreeSeries
