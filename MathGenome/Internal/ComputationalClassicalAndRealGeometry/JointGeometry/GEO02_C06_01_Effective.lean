import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Sides
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_01_Effective

namespace JointGeometry.GEO02.EffectiveIndex

open Filter Polynomial SignType
open scoped Topology Classical
open Specs.GEO02.EffectiveIndex hiding divide chain shift pointSign sideSign variation
open Specs.GEO02.Arithmetic (Entry isZero consNonzero)
open Specs.GEO02.UnitDivision (Entries storage lookup addEntries mulEntries negEntries divideLoop IsDivision)
open Specs.JointGeometry.GEO02_IndexDefs
open JointGeometry.GEO02_C06_01_Sides (eventualSign_of_eventually_sign finite_signs infinite_signs)

open private lookup_raw add_spec mul_spec neg_spec nil_spec loop_spec degreeFuel
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private exponent_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage

abbrev divide := @Specs.GEO02.EffectiveIndex.divide
abbrev chain := @Specs.GEO02.EffectiveIndex.chain
abbrev shift := @Specs.GEO02.EffectiveIndex.shift
abbrev pointSign := @Specs.GEO02.EffectiveIndex.pointSign
abbrev sideSign := @Specs.GEO02.EffectiveIndex.sideSign
abbrev variation := @Specs.GEO02.EffectiveIndex.variation

theorem mapDivision : MapDivision := by
  intro K p q _
  exact ⟨Polynomial.map_div K.subtype, Polynomial.map_mod K.subtype⟩

private theorem sturm_map (K : Subfield ℝ) (p q : K[X]) :
    (sturmSeq p q).map (Polynomial.map K.subtype) =
      sturmSeq (p.map K.subtype) (q.map K.subtype) := by
  classical
  induction p, q using sturmSeq.induct with
  | case1 q => simp
  | case2 p q hp ih =>
    rw [sturmSeq_cons hp, List.map_cons, ih, sturmSeq_cons (Polynomial.map_ne_zero hp),
      Polynomial.map_mod, Polynomial.map_neg]

theorem mapChain : MapChain := by
  intro K a b
  unfold signedRemainders
  rw [sturm_map, Polynomial.map_mod]

private theorem sign_coe {K : Subfield ℝ} (a : K) : sign (a : ℝ) = sign a := by
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · exact (sign_neg (show (a : ℝ) < 0 from hn)).trans (sign_neg hn).symm
  · simp
  · exact (sign_pos (show 0 < (a : ℝ) from hp)).trans (sign_pos hp).symm

theorem mapEvaluation : MapEvaluation := by
  intro K p t
  have he := eval_map_apply (p := p) K.subtype t
  change (p.map K.subtype).eval (t : ℝ) = ((p.eval t : K) : ℝ) at he
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · rw [he]
    exact sign_coe (p.eval t)

section Arithmetic

variable {F : Type*} [Field F] {E : EffectiveField F} {order : StorageOrder 1}

@[simp] private theorem polynomial_nil : polynomial E [] = 0 :=
  by simp [polynomial, storage, SparseStorage.denoteUnivariate, SparseStorage.denote]

private theorem polynomial_cons (e : Entry E.toEffectiveRing 1) (p : CodedPolynomial E) :
    polynomial E (e :: p) = monomial (e.1 0) (scalar E e.2) + polynomial E p := by
  unfold polynomial
  simp only [storage, List.map_cons, SparseStorage.denoteUnivariate, SparseStorage.denote,
    List.sum_cons, map_add, MvPolynomial.uniqueAlgEquiv_monomial, exponent_apply]
  rfl

private theorem lookup_exact {p : CodedPolynomial E} (hp : Valid E order p) (n : ℕ) :
    scalar E (lookup E.toEffectiveRing (fun _ => n) p) = (polynomial E p).coeff n := by
  unfold scalar
  rw [lookup_raw]
  exact (Arithmetic.univariateExact E.toEffectiveRing order _ _ hp hp).2.2.2.2 n

private theorem nil_iff_zero {p : CodedPolynomial E} (hp : Valid E order p) :
    p = [] ↔ polynomial E p = 0 := by
  refine ⟨fun h => h.symm ▸ polynomial_nil, fun h => ?_⟩
  have hd := (Arithmetic.univariateDegreeExact E.toEffectiveRing order _ hp).2.1
  change Specs.GEO02.Arithmetic.degree (storage p) = (polynomial E p).degree at hd
  rw [h, degree_zero] at hd
  cases p with
  | nil => rfl
  | cons e p => simp [Specs.GEO02.Arithmetic.degree, storage] at hd

private theorem divide_correct {p q : CodedPolynomial E}
    (hp : Valid E order p) (hq : Valid E order q) (hq0 : polynomial E q ≠ 0) :
    let r := divide E order p q
    Valid E order r.1 ∧ Valid E order r.2 ∧
      polynomial E r.1 = polynomial E p / polynomial E q ∧
      polynomial E r.2 = polynomial E p % polynomial E q := by
  let n := Specs.GEO02.Arithmetic.natDegree (storage q)
  let lc := lookup E.toEffectiveRing (fun _ => n) q
  have hn : n = (polynomial E q).natDegree :=
    (Arithmetic.univariateDegreeExact E.toEffectiveRing order _ hq).1
  have hdeg : (polynomial E q).degree = (n : WithBot ℕ) := by
    rw [hn, degree_eq_natDegree hq0]
  have hlc : scalar E lc = (polynomial E q).leadingCoeff := by
    dsimp only [lc]
    rw [lookup_exact hq, hn, coeff_natDegree]
  have hlc0 : scalar E lc ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr hq0
  have hnz : ¬ isZero E.toEffectiveRing lc = true := fun h => hlc0 ((isZero_iff E lc).mp h)
  let inv := E.inv.run lc.val ⟨lc.property, hlc0⟩
  let i : Code E := ⟨inv.val, ⟨_, inv.property⟩⟩
  have hi : scalar E i * (polynomial E q).leadingCoeff = 1 := by
    change (E.toScalarCoding.decode inv.val).getD 0 * _ = 1
    rw [inv.property, Option.getD_some, ← hlc]
    exact inv_mul_cancel₀ hlc0
  change _ ∧ _ ∧ _ ∧ _
  have hr : divide E order p q =
      divideLoop E.toEffectiveRing order i q n
        (Specs.GEO02.Arithmetic.natDegree (storage p) + 1) p := by
    unfold JointGeometry.GEO02.EffectiveIndex.divide Specs.GEO02.EffectiveIndex.divide
    dsimp only
    rw [dite_eq_right hnz]
  rw [hr]
  have hfuel : degreeFuel (polynomial E p) ≤ Specs.GEO02.Arithmetic.natDegree (storage p) + 1 := by
    have hd : Specs.GEO02.Arithmetic.natDegree (storage p) = (polynomial E p).natDegree :=
      (Arithmetic.univariateDegreeExact E.toEffectiveRing order _ hp).1
    rw [hd]
    unfold degreeFuel
    split <;> simp
  obtain ⟨hquo, hrem, hdiv⟩ := loop_spec i q n hq hdeg hi _ p hp hfuel
  refine ⟨hquo, hrem, ?_⟩
  apply UnitDivision.divisionUnique _ _ n (scalar E i) hdeg hi _ _ _ _ hdiv
  constructor
  · rw [mul_comm]
    exact (EuclideanDomain.div_add_mod (polynomial E p) (polynomial E q)).symm
  · exact Or.inr (hdeg ▸ degree_mod_lt _ hq0)

theorem divideExact : DivideExact := fun _ _ _ _ _ => divide_correct

private theorem chainLoop_correct [DecidableEq F] (fuel : ℕ) {p q : CodedPolynomial E}
    (hp : Valid E order p) (hq : Valid E order q)
    (hfuel : polynomial E p = 0 ∨ (polynomial E p).natDegree < fuel)
    (hdegree : polynomial E q = 0 ∨ (polynomial E q).degree < (polynomial E p).degree) :
    let l := chainLoop E order fuel p q
    (∀ s ∈ l, Valid E order s ∧ polynomial E s ≠ 0) ∧
      l.map (polynomial E) = sturmSeq (polynomial E p) (polynomial E q) := by
  induction fuel generalizing p q with
  | zero =>
    have h : polynomial E p = 0 := hfuel.resolve_right (Nat.not_lt_zero _)
    simp [chainLoop, h]
  | succ fuel ih =>
    by_cases h : polynomial E p = 0
    · simp [chainLoop, (nil_iff_zero hp).mpr h]
    cases p with
    | nil => exact (h polynomial_nil).elim
    | cons e p =>
      simp only [chainLoop, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      rw [sturmSeq_cons h, List.map_cons, List.cons.injEq]
      by_cases hz : polynomial E q = 0
      · rw [(nil_iff_zero hq).mpr hz]
        cases fuel <;> simp [chainLoop, hp, h]
      · let r := (divide E order (e :: p) q).2
        have hd := divide_correct hp hq hz
        have hn := neg_spec hd.2.1
        have hneg : polynomial E (negEntries E.toEffectiveRing r) =
            -polynomial E (e :: p) % polynomial E q := by
          rw [neg_mod, ← hd.2.2.2]
          exact hn.2
        have hlt : (polynomial E q).natDegree < fuel :=
          Nat.lt_of_lt_of_le (natDegree_lt_natDegree hz (hdegree.resolve_left hz))
            (Nat.lt_succ_iff.mp (hfuel.resolve_left h))
        have h' := ih hq hn.1 (Or.inr hlt) (Or.inr (hneg ▸ degree_mod_lt _ hz))
        refine ⟨?_, rfl, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨hp, h⟩
          · exact h'.1 s hs
        · have hh := h'.2
          rw [hneg] at hh
          exact hh

theorem chainExact : ChainExact := by
  intro K E order a b ha hb hb0
  have hr := divide_correct ha hb hb0
  have hn : Specs.GEO02.Arithmetic.natDegree (storage b) = (polynomial E b).natDegree :=
    (Arithmetic.univariateDegreeExact E.toEffectiveRing order _ hb).1
  have hdegree : (polynomial E (divide E order a b).2).degree < (polynomial E b).degree := by
    rw [hr.2.2.2]
    exact degree_mod_lt _ hb0
  have h := chainLoop_correct _ hb hr.2.1 (Or.inr (show (polynomial E b).natDegree < Specs.GEO02.Arithmetic.natDegree (storage b) + 1 by
      rw [hn]; exact Nat.lt_succ_self _))
    (Or.inr hdegree)
  refine ⟨h.1, ?_⟩
  change (chain E order a b).map ((Polynomial.map K.subtype) ∘ (polynomial E)) = _
  rw [← List.map_map]
  change ((chainLoop E order _ _ _).map (polynomial E)).map _ = _
  rw [h.2, hr.2.2.2]
  exact mapChain K _ _

private theorem monomial_exact (n : ℕ) (c : Code E) :
    Valid E order (monomialCode E n c) ∧
      polynomial E (monomialCode E n c) = monomial n (scalar E c) := by
  unfold monomialCode consNonzero
  by_cases h : isZero E.toEffectiveRing c = true
  · have hz := (isZero_iff E c).mp h
    rw [ite_eq_left h, hz, monomial_zero_right]
    exact nil_spec
  · rw [ite_eq_right h, polynomial_cons, polynomial_nil, add_zero]
    exact ⟨by simpa [Valid, storage, Entry.raw, SparseStorage.Valid, scalar] using
      And.intro c.property (fun hz => h ((isZero_iff E c).mpr hz)), rfl⟩

private theorem scalar_one : scalar E (oneCode E) = 1 := by
  simp [scalar, oneCode, ScalarCoding.value, E.one_correct]

private theorem add_correct {p q : CodedPolynomial E} (hp : Valid E order p) (hq : Valid E order q) :
    Valid E order (addEntries E.toEffectiveRing order p q) ∧
      polynomial E (addEntries E.toEffectiveRing order p q) = polynomial E p + polynomial E q :=
  add_spec hp hq

private theorem mul_correct {p q : CodedPolynomial E} (hp : Valid E order p) (hq : Valid E order q) :
    Valid E order (mulEntries E.toEffectiveRing order p q) ∧
      polynomial E (mulEntries E.toEffectiveRing order p q) = polynomial E p * polynomial E q :=
  mul_spec hp hq

private theorem pow_exact {p : CodedPolynomial E} (hp : Valid E order p) (n : ℕ) :
    Valid E order (powEntries E order p n) ∧
      polynomial E (powEntries E order p n) = (polynomial E p) ^ n := by
  induction n with
  | zero =>
    have h := monomial_exact (E := E) (order := order) 0 (oneCode E)
    exact ⟨h.1, by rw [powEntries, h.2, scalar_one, monomial_zero_left, map_one, pow_zero]⟩
  | succ n ih =>
    have h := mul_correct ih.1 hp
    exact ⟨h.1, by rw [powEntries, h.2, ih.2, pow_succ]⟩

private theorem shift_correct (t : Code E) (p : CodedPolynomial E) :
    Valid E order (shift E order t p) ∧
      polynomial E (shift E order t p) = (polynomial E p).taylor (scalar E t) := by
  induction p with
  | nil =>
    exact ⟨nil_spec.1, by simp [shift, Specs.GEO02.EffectiveIndex.shift, polynomial_nil]⟩
  | cons e p ih =>
    have hx := monomial_exact (E := E) (order := order) 1 (oneCode E)
    have hc := monomial_exact (E := E) (order := order) 0 t
    have hy := add_correct hx.1 hc.1
    have hy' : polynomial E (addEntries E.toEffectiveRing order
        (monomialCode E 1 (oneCode E)) (monomialCode E 0 t)) = X + C (scalar E t) := by
      rw [hy.2, hx.2, hc.2, scalar_one, monomial_one_one_eq_X, monomial_zero_left]
    have hn := pow_exact hy.1 (e.1 0)
    have he := monomial_exact (E := E) (order := order) 0 e.2
    have hm := mul_correct he.1 hn.1
    have ha := add_correct hm.1 ih.1
    refine ⟨ha.1, ?_⟩
    change polynomial E (addEntries E.toEffectiveRing order _ (shift E order t p)) = _
    rw [ha.2, hm.2, he.2, hn.2, hy', monomial_zero_left, polynomial_cons,
      map_add, taylor_monomial]
    exact congrArg (_ + ·) ih.2

theorem shiftExact : ShiftExact := fun _ _ _ => shift_correct

end Arithmetic

section Signs

variable {K : Subfield ℝ} {E : EffectiveField K} {order : StorageOrder 1}

private theorem signCode_correct (O : EffectiveOrder E.toEffectiveRing) (c : Code E) :
    signCode E O c = sign (scalar E c) := by
  have hz : scalar E (zeroCode E) = 0 := by
    simp [scalar, zeroCode, ScalarCoding.value, E.zero_correct]
  have hl : (O.less.run (c.val, E.zeroCode) ⟨c.property, (zeroCode E).property⟩).val = true ↔
      scalar E c < 0 := by
    rw [← hz]
    exact (O.less.run (c.val, E.zeroCode) ⟨c.property, (zeroCode E).property⟩).property
  unfold signCode
  simp only [isZero_iff E c, hl]
  rcases lt_trichotomy (scalar E c) 0 with hn | he | hp
  · simp [hn, ne_of_lt hn, sign_neg hn]
  · simp [he]
  · simp [ne_of_gt hp, not_lt_of_gt hp, sign_pos hp]

theorem pointSignExact : PointSignExact := by
  intro K E O order t p
  have h := shift_correct (order := order) t p
  unfold Specs.GEO02.EffectiveIndex.pointSign
  rw [signCode_correct, lookup_exact h.1, h.2, taylor_coeff_zero]
  exact (mapEvaluation K (polynomial E p) (scalar E t)).2.2.symm

private theorem sign_parity (c : ℝ) (n : ℕ) :
    sign (c * (-1 : ℝ) ^ n) = sign c * (-1 : SignType) ^ n := by
  rw [sign_mul, sign_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]

theorem sideSignExact : SideSignExact := by
  intro K E O order right t p hp hp0
  let P := realPolynomial E p
  have hP : P ≠ 0 := Polynomial.map_ne_zero hp0
  let d := Specs.GEO02.Arithmetic.natDegree (storage p)
  have hd : d = P.natDegree := by
    change d = ((polynomial E p).map K.subtype).natDegree
    rw [Polynomial.natDegree_map]
    exact (Arithmetic.univariateDegreeExact E.toEffectiveRing order _ hp).1
  have hl : signCode E O (lookup E.toEffectiveRing (fun _ => d) p) = sign P.leadingCoeff := by
    rw [signCode_correct, lookup_exact hp, hd]
    change sign ((polynomial E p).coeff ((polynomial E p).map K.subtype).natDegree) =
      sign ((polynomial E p).map K.subtype).leadingCoeff
    rw [Polynomial.natDegree_map, coeff_natDegree, Polynomial.leadingCoeff_map]
    exact (sign_coe (polynomial E p).leadingCoeff).symm
  cases t with
  | bot =>
    change signCode E O (lookup E.toEffectiveRing (fun _ => d) p) * (-1 : SignType) ^ d =
      eventualSign P (atBot : Filter ℝ)
    rw [hl, hd, ← sign_parity]
    exact (eventualSign_of_eventually_sign _ _ _ (infinite_signs P hP).2).symm
  | top =>
    change signCode E O (lookup E.toEffectiveRing (fun _ => d) p) = eventualSign P (atTop : Filter ℝ)
    rw [hl]
    exact (eventualSign_of_eventually_sign _ _ _ (infinite_signs P hP).1).symm
  | finite t =>
    let x : ℝ := (scalar E t : K)
    let q := shift E order t p
    let c := fun k => lookup E.toEffectiveRing (fun _ => k) q
    let m := P.rootMultiplicity x
    have hs := shift_correct (order := order) t p
    have hc (k : ℕ) : ((scalar E (c k) : K) : ℝ) = (P.taylor x).coeff k := by
      change ((scalar E (lookup E.toEffectiveRing (fun _ => k) q) : K) : ℝ) = _
      rw [lookup_exact hs.1, hs.2]
      change K.subtype (((polynomial E p).taylor (scalar E t)).coeff k) = _
      rw [← coeff_map, map_taylor]
      rfl
    obtain ⟨hvanish, hm, hplus, hminus⟩ := finite_signs P x hP
    have hsearch : (List.range (d + 1)).find?
        (fun k => !isZero E.toEffectiveRing (c k)) = some m := by
      rw [List.find?_range_eq_some]
      refine ⟨?_, ?_, ?_⟩
      · have hzero : isZero E.toEffectiveRing (c m) ≠ true := by
          intro h
          apply hm
          rw [← hc, (isZero_iff E (c m)).mp h]
          rfl
        cases h : isZero E.toEffectiveRing (c m) <;> simp_all
      · apply List.mem_range.mpr
        rw [hd]
        suffices m ≤ P.natDegree from Nat.lt_succ_of_le this
        by_contra! h
        exact hm (coeff_eq_zero_of_natDegree_lt (by simpa using h))
      · intro j hj
        rw [Bool.not_not, isZero_iff]
        apply Subtype.ext
        exact (hc j).trans (hvanish j hj)
    change (match (List.range (d + 1)).find? (fun k => !isZero E.toEffectiveRing (c k)) with
      | none => 0
      | some k => signCode E O (c k) * (if right then 1 else (-1 : SignType) ^ k)) =
      eventualSign P (endpointFilter right (x : EReal))
    rw [hsearch]
    change signCode E O (c m) * (if right then 1 else (-1 : SignType) ^ m) = _
    rw [signCode_correct, ← sign_coe, hc]
    cases right
    · change sign ((P.taylor x).coeff m) * (-1 : SignType) ^ m = eventualSign P (𝓝[<] x)
      rw [← sign_parity]
      exact (eventualSign_of_eventually_sign _ _ _ hminus).symm
    · change sign ((P.taylor x).coeff m) * 1 = eventualSign P (𝓝[>] x)
      rw [mul_one]
      exact (eventualSign_of_eventually_sign _ _ _ hplus).symm

theorem variationExact : VariationExact := by
  intro K E O order right t l hl
  unfold Specs.GEO02.EffectiveIndex.variation oneSidedVariation
  rw [List.map_map]
  congr 2
  exact List.map_congr_left fun p hp =>
    sideSignExact K E O order right t p (hl p hp).1 (hl p hp).2

end Signs

end JointGeometry.GEO02.EffectiveIndex
