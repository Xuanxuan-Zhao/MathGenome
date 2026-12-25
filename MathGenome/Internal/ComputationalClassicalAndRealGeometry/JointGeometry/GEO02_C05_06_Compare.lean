import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_RootIsolation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_SquareFreeLoop
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_AlgebraicDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06_Compare
import Mathlib.RingTheory.Polynomial.Radical

namespace JointGeometry.GEO02_C05_06_Compare

open Polynomial
open JointGeometry.Specs (Denotes RealAlgebraic IsolatesRoot IsCompleteIsolation)
open _root_.Specs.JointGeometry.GEO02_C05_06_Compare
open _root_.Specs.GEO02.EffectiveIndex
open _root_.Specs.GEO02.Xgcd (IsMonicGcd)
open _root_.Specs.GEO02.SquareFreeLoop (derivativeEntries)
open _root_.Specs.GEO02.UnitDivision (storage)
open _root_.Specs.JointGeometry.GEO02_RootIsolation
  (Interval acceptsInterval candidate firstAccepted Refines)

open private acceptsInterval_iff acceptedCandidate_exists firstAccepted_passes
  strict_refinement_exists from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_RootIsolation
open private empty_iff_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd
open private add_spec mul_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private monomial_exact scalar_one from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Effective

local notation "Q" => rationalSubfield

private theorem rational_map (C : RationalContext Q) (p : Entries C) :
    (rationalPolynomial C p).map (algebraMap ℚ ℝ) = realPolynomial C.field p := by
  rw [rationalPolynomial, realPolynomial, Polynomial.map_map]
  congr 1
  ext q
  exact rationalEmbedding.rangeRestrictFieldEquiv_apply_symm_apply q

theorem inputCoverage : InputCoverage := by
  intro C p
  let e := rationalEmbedding.rangeRestrictFieldEquiv
  obtain ⟨s, hs, he⟩ := GEO02.Xgcd.entriesCover C.field C.storageOrder (p.map e.toRingHom)
  change polynomial C.field s = p.map e.toRingHom at he
  refine ⟨s, hs, ?_⟩
  rw [rationalPolynomial, he, Polynomial.map_map]
  have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id ℚ :=
    RingHom.ext fun x => e.symm_apply_apply x
  rw [hid, Polynomial.map_id]

private theorem rational_degree (C : RationalContext Q) (p : Entries C) :
    (rationalPolynomial C p).natDegree = (polynomial C.field p).natDegree :=
  natDegree_map_eq_of_injective
    rationalEmbedding.rangeRestrictFieldEquiv.symm.toRingHom.injective _

private theorem rational_squarefree (C : RationalContext Q) (p : Entries C) :
    Squarefree (rationalPolynomial C p) ↔ Squarefree (polynomial C.field p) := by
  rw [← PerfectField.separable_iff_squarefree, ← PerfectField.separable_iff_squarefree,
    rationalPolynomial, separable_map]

private theorem nonzero_real (C : RationalContext Q) (p : Entries C)
    (hp : polynomial C.field p ≠ 0) : realPolynomial C.field p ≠ 0 :=
  (Polynomial.map_ne_zero_iff rationalSubfield.subtype_injective).mpr hp

private theorem positive_of_root {p : ℝ[X]} (h : p ≠ 0) {x : ℝ} (hx : p.eval x = 0) :
    0 < p.natDegree := by
  by_contra! hn
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)] at h hx
  exact h (by simpa using hx)

private theorem real_degree (C : RationalContext Q) (p : Entries C) :
    (realPolynomial C.field p).natDegree = (rationalPolynomial C p).natDegree := by
  rw [← rational_map]
  exact natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective _

private theorem reduction {K : Type*} [Field K] {f d s : K[X]}
    (hf : f ≠ 0) (hg : IsMonicGcd f f.derivative d) (hs : f = d * s) :
    Squarefree s := by
  classical
  open EuclideanDomain UniqueFactorizationMonoid in
  obtain ⟨u, hu⟩ := hg.2.2.2.2 (divRadical f)
    (divRadical_dvd_self f) (divRadical_dvd_derivative f)
  open EuclideanDomain UniqueFactorizationMonoid in
  have he : divRadical f * (u * s) = divRadical f * radical f := by
    rw [← mul_assoc, ← hu, ← hs, divRadical_mul_radical]
  open EuclideanDomain UniqueFactorizationMonoid in
  exact squarefree_radical.squarefree_of_dvd
    ⟨u, (mul_left_cancel₀ (divRadical_ne_zero hf) he).symm.trans (mul_comm _ _)⟩

private theorem reduction_roots {K : Type*} [Field K] {f d s : K[X]}
    (i : K →+* ℝ) (hf : f ≠ 0) (hg : IsMonicGcd f f.derivative d) (hs : f = d * s)
    (x : ℝ) : (s.map i).eval x = 0 ↔ (f.map i).eval x = 0 := by
  constructor
  · intro hx
    rw [hs, Polynomial.map_mul, eval_mul, hx, mul_zero]
  · intro hx
    apply isRoot_of_isRoot_of_dvd_derivative_mul ((Polynomial.map_ne_zero_iff i.injective).mpr hf) _ hx
    obtain ⟨u, hu⟩ := hg.2.2.2.1
    have h : f ∣ f.derivative * s := ⟨u, by nth_rw 1 [hu]; rw [mul_right_comm, ← hs]⟩
    simpa only [Polynomial.map_mul, derivative_map] using Polynomial.map_dvd i h

theorem squareFreeExact : SquareFreeExact := by
  intro C p hp hp0
  obtain ⟨hv, he⟩ := GEO02.SquareFreeLoop.derivativeExact C.field C.storageOrder p hp
  obtain ⟨_, _, _, hvalid, _, hg, _, hprod, _⟩ :=
    GEO02.Xgcd.xgcdExact C.field C.storageOrder p _ hp hv
  rw [he] at hg
  exact ⟨hvalid, (rational_squarefree C _).mpr (reduction hp0 hg hprod),
    reduction_roots rationalSubfield.subtype hp0 hg hprod⟩

private theorem squarefree_iff_isUnit_gcd {K : Type*} [Field K] [PerfectField K]
    {f d : K[X]} (hg : IsMonicGcd f f.derivative d)
    (hb : ∃ a b, d = a * f + b * f.derivative) : Squarefree f ↔ IsUnit d := by
  rw [← PerfectField.separable_iff_squarefree]
  change IsCoprime f f.derivative ↔ IsUnit d
  constructor
  · rintro ⟨a, b, hab⟩
    exact isUnit_iff_dvd_one.mpr (hab ▸
      dvd_add (dvd_mul_of_dvd_right hg.2.2.1 _) (dvd_mul_of_dvd_right hg.2.2.2.1 _))
  · intro hd
    obtain ⟨a, b, hab⟩ := hb
    obtain ⟨e, he⟩ := isUnit_iff_dvd_one.mp hd
    exact ⟨e * a, e * b, by rw [mul_assoc, mul_assoc, ← mul_add, ← hab, mul_comm, ← he]⟩

private theorem storage_iff (C : RationalContext Q) (p : Entries C) :
    acceptsStorage C p = true ↔ Valid C.field C.storageOrder p := by
  simp only [acceptsStorage, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Valid,
    JointGeometry.SparseStorage.Valid, storage, List.pairwise_map, List.mem_map]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.2.property, fun hz => h₂ _ ha ((isZero_iff C.field a.2).mpr hz)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun a ha hz => (h₂ _ ⟨a, ha, rfl⟩).2 ((isZero_iff C.field a.2).mp hz)⟩

set_option maxHeartbeats 800000 in
theorem validationExact : ValidationExact := by
  intro C c
  unfold acceptsCode CodeValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, storage_iff]
  by_cases hv : Valid C.field C.storageOrder c.entries
  · obtain ⟨hder, he⟩ := GEO02.SquareFreeLoop.derivativeExact C.field C.storageOrder c.entries hv
    let w := _root_.Specs.GEO02.Xgcd.xgcd C.field C.storageOrder c.entries
      (derivativeEntries C.field C.storageOrder c.entries)
    obtain ⟨hw, _, _, _, _, hg, hb, _, _⟩ :=
      GEO02.Xgcd.xgcdExact C.field C.storageOrder c.entries _ hv hder
    rw [he] at hg hb
    have hdeg := (GEO02.Arithmetic.univariateDegreeExact C.field.toEffectiveRing
      C.storageOrder (storage c.entries) hv).1
    have hdg := (GEO02.Arithmetic.univariateDegreeExact C.field.toEffectiveRing
      C.storageOrder (storage w.gcd) hw).1
    have hsf := (rational_squarefree C c.entries).trans
      (squarefree_iff_isUnit_gcd hg ⟨_, _, hb⟩)
    change _ = (polynomial C.field c.entries).natDegree at hdeg
    change _ = (polynomial C.field w.gcd).natDegree at hdg
    change Squarefree (rationalPolynomial C c.entries) ↔ IsUnit (polynomial C.field w.gcd) at hsf
    rw [hdeg, rational_degree, hsf]
    by_cases hpos : 0 < (polynomial C.field c.entries).natDegree
    · have hp := ne_zero_of_natDegree_gt hpos
      have hzero : w.gcd.isEmpty = true ↔ polynomial C.field w.gcd = 0 := empty_iff_zero hw
      have hu : w.gcd.isEmpty = false ∧
          _root_.Specs.GEO02.Arithmetic.natDegree (storage w.gcd) = 0 ↔
          IsUnit (polynomial C.field w.gcd) := by
        rw [hdg, isUnit_iff_degree_eq_zero]
        constructor
        · rintro ⟨hn, hdeg⟩
          have hz : polynomial C.field w.gcd ≠ 0 :=
            fun he => Bool.false_ne_true (hn.symm.trans (hzero.mpr he))
          rw [degree_eq_natDegree hz, hdeg]
          rfl
        · intro hdeg
          have hz : polynomial C.field w.gcd ≠ 0 := by
            intro hz
            simp [hz] at hdeg
          refine ⟨Bool.eq_false_iff.mpr (fun ht => hz (hzero.mp ht)), ?_⟩
          exact natDegree_eq_of_degree_eq_some hdeg
      have hi := acceptsInterval_iff C.field C.order C.storageOrder c.entries hv hp c.interval
      change (((( _ ∧ _) ∧ w.gcd.isEmpty = false) ∧
        _root_.Specs.GEO02.Arithmetic.natDegree (storage w.gcd) = 0) ∧ _) ↔ _
      rw [hi]
      constructor
      · rintro ⟨⟨⟨⟨_, _⟩, h₁⟩, h₂⟩, h₃⟩
        exact ⟨hv, hu.mp ⟨h₁, h₂⟩, hpos, h₃⟩
      · rintro ⟨_, hunit, _, h₃⟩
        obtain ⟨h₁, h₂⟩ := hu.mpr hunit
        exact ⟨⟨⟨⟨hv, hpos⟩, h₁⟩, h₂⟩, h₃⟩
    · simp [hpos]
  · simp [hv]

theorem toAlgebraicCode : ToAlgebraicCode := by
  intro C c ⟨_, hsf, hdeg, hi⟩
  refine ⟨⟨rationalPolynomial C c.entries, c.interval.1, c.interval.2, hsf, hdeg,
    (rational_map C c.entries).symm ▸ hi⟩, rfl, rfl, ?_⟩
  intro x
  change (_ ∧ _ ∧ (rationalPolynomial C c.entries).eval₂ (algebraMap ℚ ℝ) (x : ℝ) = 0) ↔
    (_ ∧ _ ∧ (realPolynomial C.field c.entries).eval (x : ℝ) = 0)
  have he := congrArg (Polynomial.eval (x : ℝ)) (rational_map C c.entries)
  rw [eval_map] at he
  rw [he]

theorem fromAlgebraicCode : FromAlgebraicCode := by
  intro C a
  obtain ⟨s, hv, hs⟩ := inputCoverage C a.polynomial
  have hreal : realPolynomial C.field s = a.polynomial.map (algebraMap ℚ ℝ) := by
    rw [← rational_map, hs]
  refine ⟨⟨s, (a.lower, a.upper)⟩, ⟨hv, hs.symm ▸ a.squarefree, hs.symm ▸ a.positive_degree,
    hreal.symm ▸ a.isolates⟩, hs, rfl, ?_⟩
  intro x
  change (_ ∧ _ ∧ (realPolynomial C.field s).eval (x : ℝ) = 0) ↔
    (_ ∧ _ ∧ a.polynomial.eval₂ (algebraMap ℚ ℝ) (x : ℝ) = 0)
  rw [hreal, eval_map]

private theorem same_isolators {f g : ℝ[X]}
    (h : ∀ x : ℝ, f.eval x = 0 ↔ g.eval x = 0) (I : Interval) :
    JointGeometry.Specs.IsolatesRoot f I.1 I.2 ↔ JointGeometry.Specs.IsolatesRoot g I.1 I.2 := by
  unfold JointGeometry.Specs.IsolatesRoot
  simp only [ne_eq, h]

private theorem isolate_exact (C : RationalContext Q) (p : Entries C)
    (hp : Valid C.field C.storageOrder p) (hp0 : polynomial C.field p ≠ 0) :
    ∃ h : ∃ n, (candidate (isolateTest C p) n).isSome,
      IsCompleteIsolation (realPolynomial C.field (squareFreePart C p))
        (firstAccepted (isolateTest C p) h) ∧
      IsCompleteIsolation (realPolynomial C.field p) (firstAccepted (isolateTest C p) h) := by
  obtain ⟨hv, hsf, hroots⟩ := squareFreeExact C p hp hp0
  have hs0 : polynomial C.field (squareFreePart C p) ≠ 0 := by
    intro hz
    apply hsf.ne_zero
    simp [rationalPolynomial, hz]
  obtain ⟨h, hi⟩ := GEO02_RootIsolation.isolation Q C.field C.order C.storageOrder
    (squareFreePart C p) hv hs0
  exact ⟨h, hi, nonzero_real C p hp0,
    fun I hI => (same_isolators hroots I).mp (hi.2.1 I hI),
    hi.2.2.1, fun x hx => hi.2.2.2 x ((hroots x).mpr hx)⟩

theorem isolationExact : IsolationExact := by
  intro C p hp hp0
  obtain ⟨h, hs, hi⟩ := isolate_exact C p hp hp0
  obtain ⟨hv, hsf, _⟩ := squareFreeExact C p hp hp0
  refine ⟨h, ?_, ?_⟩
  · simpa only [isolateCodes, List.map_map, Function.comp_def, show (fun x : Interval => x) = id from rfl, List.map_id] using hi
  · intro c hc
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hc
    have hiso := hs.2.1 I hI
    obtain ⟨x, hx, _⟩ := hiso.2.2.2
    exact ⟨hv, hsf, real_degree C _ ▸ positive_of_root hs.1 hx.2.2, hiso⟩

theorem coverage : Coverage := by
  intro C x
  obtain ⟨f, hf, hx⟩ := (mem_algebraicClosure_iff.mp x.property)
  let e := rationalEmbedding.rangeRestrictFieldEquiv.toRingHom
  obtain ⟨p, hp, he⟩ := GEO02.Xgcd.entriesCover C.field C.storageOrder (f.map e)
  change polynomial C.field p = f.map e at he
  have hp0 : polynomial C.field p ≠ 0 := by
    rw [he]
    exact (Polynomial.map_ne_zero_iff e.injective).mpr hf
  have hreal : realPolynomial C.field p = f.map (algebraMap ℚ ℝ) := by
    unfold realPolynomial
    rw [he, Polynomial.map_map]
    rfl
  obtain ⟨h, hi, hall⟩ := isolationExact C p hp hp0
  obtain ⟨I, hI, ha, hb⟩ := hi.2.2.2 x (by
    rw [hreal, eval_map]
    simpa only [aeval_def] using hx)
  obtain ⟨c, hc, heq⟩ := List.mem_map.mp hI
  have hentry : c.entries = squareFreePart C p := by
    obtain ⟨J, _, rfl⟩ := List.mem_map.mp hc
    rfl
  refine ⟨c, hall c hc, ?_⟩
  unfold Represents
  rw [heq, hentry, (squareFreeExact C p hp hp0).2.2, hreal, eval_map]
  exact ⟨ha, hb, by simpa only [aeval_def] using hx⟩

theorem constantsExact : ConstantsExact := by
  intro C q
  let E := C.field
  let o := C.storageOrder
  let c := rationalConstant C q
  have h₁ := monomial_exact (order := o) 1 (oneCode E)
  have h₂ := monomial_exact (order := o) 0
    (_root_.Specs.JointGeometry.GEO02_RootIsolation.rationalCode E (-q))
  obtain ⟨hv, h⟩ := add_spec h₁.1 h₂.1
  change polynomial E c.entries = polynomial E _ + polynomial E _ at h
  rw [h₁.2, h₂.2, scalar_one, GEO02_RootIsolation.rationalCode_exact] at h
  have hr : realPolynomial E c.entries = X - Polynomial.C (q : ℝ) := by
    rw [realPolynomial, h]
    simp [monomial_one_one_eq_X, monomial_zero_left, sub_eq_add_neg]
  have hq : rationalPolynomial C c.entries = X - Polynomial.C q := by
    apply (Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective)
    have hcast : (algebraMap ℚ ℝ) q = (q : ℝ) := by
      simp
    rwa [rational_map, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hcast]
  have hleft : ((c.interval.1 : ℚ) : ℝ) < (q : ℝ) := by
    change ((q - 1 : ℚ) : ℝ) < _
    push_cast
    linarith
  have hright : (q : ℝ) < ((c.interval.2 : ℚ) : ℝ) := by
    change _ < ((q + 1 : ℚ) : ℝ)
    push_cast
    linarith
  have heval (r : ℝ) : (realPolynomial E c.entries).eval r = 0 ↔ r = (q : ℝ) := by
    rw [hr]
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero]
  refine ⟨⟨hv, hq ▸ separable_X_sub_C.squarefree, ?_, ?_⟩, ?_⟩
  · rw [hq, natDegree_X_sub_C]
    decide
  · refine ⟨by exact_mod_cast hleft.trans hright, (heval _).not.mpr hleft.ne,
      (heval _).not.mpr hright.ne.symm, ?_⟩
    exact ⟨q, ⟨hleft, hright, (heval _).mpr rfl⟩, fun y hy => (heval y).mp hy.2.2⟩
  · intro x
    refine ⟨fun hx => (heval _).mp hx.2.2, fun hx => ?_⟩
    change (c.interval.1 : ℝ) < (x : ℝ) ∧ (x : ℝ) < (c.interval.2 : ℝ) ∧
      (realPolynomial E c.entries).eval (x : ℝ) = 0
    rw [hx]
    exact ⟨hleft, hright, (heval _).mpr rfl⟩

private theorem in_located (C : RationalContext Q) (c : RawCode C) {L : List Interval}
    (hc : CodeValid C c)
    (h : ∃ n, (candidate (locateTest C c L) n).isSome) {x : ℝ}
    (ha : (c.interval.1 : ℝ) < x) (hb : x < (c.interval.2 : ℝ))
    (hx : (realPolynomial C.field c.entries).eval x = 0) :
    let I := locate C c L h
    I ∈ L ∧ (I.1 : ℝ) < x ∧ x < (I.2 : ℝ) := by
  have hq0 : polynomial C.field c.entries ≠ 0 :=
    ne_zero_of_natDegree_gt (rational_degree C c.entries ▸ hc.2.2.1)
  let IJ := firstAccepted (locateTest C c L) h
  have ht : locateTest C c L IJ = true := firstAccepted_passes _ h
  simp only [locateTest, inside, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ht
  obtain ⟨⟨⟨hm, hinside⟩, hinside'⟩, ht⟩ := ht
  have hi := (acceptsInterval_iff C.field C.order C.storageOrder c.entries hc.1 hq0 IJ.2).mp ht
  obtain ⟨y, ⟨hy₁, hy₂, hy⟩, _⟩ := hi.2.2.2
  obtain ⟨z, _, hz⟩ := hc.2.2.2.2.2.2
  have h1 : (c.interval.1 : ℝ) < (IJ.2.1 : ℝ) := by exact_mod_cast hinside.1
  have h2 : (IJ.2.2 : ℝ) < (c.interval.2 : ℝ) := by exact_mod_cast hinside.2
  have he : y = x := (hz y ⟨h1.trans hy₁, hy₂.trans h2, hy⟩).trans (hz x ⟨ha, hb, hx⟩).symm
  refine ⟨hm, ?_, ?_⟩
  · exact (Rat.cast_lt.mpr hinside'.1).trans (he ▸ hy₁)
  · exact (he ▸ hy₂).trans (Rat.cast_lt.mpr hinside'.2)

private theorem can_locate (C : RationalContext Q) (c : RawCode C) {L : List Interval}
    (hc : CodeValid C c) {x : ℝ}
    (ha : (c.interval.1 : ℝ) < x) (hb : x < (c.interval.2 : ℝ))
    (hx : (realPolynomial C.field c.entries).eval x = 0)
    (hI : ∃ I ∈ L, (I.1 : ℝ) < x ∧ x < (I.2 : ℝ)) :
    ∃ n, (candidate (locateTest C c L) n).isSome := by
  obtain ⟨I, hIL, hIx, hxI⟩ := hI
  have hq0 : polynomial C.field c.entries ≠ 0 :=
    ne_zero_of_natDegree_gt (rational_degree C c.entries ▸ hc.2.2.1)
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (max_lt ha hIx)
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (lt_min hb hxI)
  have hca : (c.interval.1 : ℝ) < (a : ℝ) := (le_max_left _ _).trans_lt ha₁
  have hbc : (b : ℝ) < (c.interval.2 : ℝ) := hb₂.trans_le (min_le_left _ _)
  have hIa : (I.1 : ℝ) < (a : ℝ) := (le_max_right _ _).trans_lt ha₁
  have hbI : (b : ℝ) < (I.2 : ℝ) := hb₂.trans_le (min_le_right _ _)
  obtain ⟨z, _, hz⟩ := hc.2.2.2.2.2.2
  have uniq (y : ℝ) (h₁ : (c.interval.1 : ℝ) < y) (h₂ : y < (c.interval.2 : ℝ))
      (h₃ : (realPolynomial C.field c.entries).eval y = 0) : y = x :=
    (hz y ⟨h₁, h₂, h₃⟩).trans (hz x ⟨ha, hb, hx⟩).symm
  have hab := ha₂.trans hb₁
  have hi : IsolatesRoot (realPolynomial C.field c.entries) a b := by
    refine ⟨by exact_mod_cast hab, fun hv => ha₂.ne (uniq _ hca (hab.trans hbc) hv),
      fun hv => hb₁.ne.symm (uniq _ (hca.trans hab) hbc hv), ?_⟩
    exact ⟨x, ⟨ha₂, hb₁, hx⟩, fun y hy =>
      uniq y (hca.trans hy.1) (hy.2.1.trans hbc) hy.2.2⟩
  apply acceptedCandidate_exists (a := (I, (a, b)))
  simp only [locateTest, inside, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
  exact ⟨⟨⟨hIL, by exact_mod_cast And.intro hca hbc⟩, by exact_mod_cast And.intro hIa hbI⟩,
    (acceptsInterval_iff C.field C.order C.storageOrder c.entries hc.1 hq0 (a, b)).mpr hi⟩

private theorem interval_cases {L : List Interval} (h : L.Pairwise fun I J => I.2 ≤ J.1)
    {I J : Interval} (hI : I ∈ L) (hJ : J ∈ L) :
    I = J ∨ I.2 ≤ J.1 ∨ J.2 ≤ I.1 := by
  induction L with
  | nil => simp at hI
  | cons A L ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hI with hIA | hI <;> rcases List.mem_cons.mp hJ with hJA | hJ
    · rw [hIA, hJA]; exact Or.inl rfl
    · rw [hIA]; exact Or.inr (Or.inl (ha _ hJ))
    · rw [hJA]; exact Or.inr (Or.inr (ha _ hI))
    · exact ih hs hI hJ

theorem comparisonExact : ComparisonExact := by
  intro C c d hc hd
  let p := product C c d
  obtain ⟨hv, hprod⟩ := mul_spec hc.1 hd.1
  change Valid C.field C.storageOrder p at hv
  change polynomial C.field p = polynomial C.field c.entries * polynomial C.field d.entries at hprod
  have hp0 : polynomial C.field p ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero (ne_zero_of_natDegree_gt (rational_degree C _ ▸ hc.2.2.1))
      (ne_zero_of_natDegree_gt (rational_degree C _ ▸ hd.2.2.1))
  have hreal : realPolynomial C.field p =
      realPolynomial C.field c.entries * realPolynomial C.field d.entries := by
    simp only [realPolynomial, hprod, Polynomial.map_mul]
  obtain ⟨h, _, hL⟩ := isolate_exact C p hv hp0
  obtain ⟨a, ⟨ha₁, ha₂, ha⟩, _⟩ := hc.2.2.2.2.2.2
  obtain ⟨b, ⟨hb₁, hb₂, hb⟩, _⟩ := hd.2.2.2.2.2.2
  have hra {x : ℝ} (hx : (realPolynomial C.field c.entries).eval x = 0) :
      (realPolynomial C.field p).eval x = 0 := by rw [hreal, eval_mul, hx, zero_mul]
  have hrb {x : ℝ} (hx : (realPolynomial C.field d.entries).eval x = 0) :
      (realPolynomial C.field p).eval x = 0 := by rw [hreal, eval_mul, hx, mul_zero]
  have hc' := can_locate C c hc ha₁ ha₂ ha (hL.2.2.2 a (hra ha))
  have hd' := can_locate C d hd hb₁ hb₂ hb (hL.2.2.2 b (hrb hb))
  refine ⟨h, hc', hd', ?_⟩
  intro x y hx hy
  obtain ⟨hmx, hxl, hxu⟩ := in_located C c hc hc' hx.1 hx.2.1 hx.2.2
  obtain ⟨hmy, hyl, hyu⟩ := in_located C d hd hd' hy.1 hy.2.1 hy.2.2
  let I := locate C c _ hc'
  let J := locate C d _ hd'
  change (compare I.1 J.1 = .lt ↔ _) ∧ (compare I.1 J.1 = .eq ↔ _) ∧
    (compare I.1 J.1 = .gt ↔ _)
  rw [compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt]
  rcases interval_cases hL.2.2.1 hmx hmy with he | hlt | hgt
  · change I = J at he
    obtain ⟨z, _, hu⟩ := (hL.2.1 I hmx).2.2.2
    change (J.1 : ℝ) < (y : ℝ) at hyl
    change (y : ℝ) < (J.2 : ℝ) at hyu
    rw [← he] at hyl hyu
    have hxy : x = y := Subtype.ext
      ((hu x ⟨hxl, hxu, hra hx.2.2⟩).trans (hu y ⟨hyl, hyu, hrb hy.2.2⟩).symm)
    simp [he, hxy]
  · have hxy := hxu.trans_le (Rat.cast_le.mpr hlt) |>.trans hyl
    have hIJ : I.1 < J.1 := (hL.2.1 I hmx).1.trans_le hlt
    have hne : x ≠ y := fun he => hxy.ne (congrArg Subtype.val he)
    simp [hxy, hIJ, hne, hxy.asymm, hIJ.le, hIJ.ne]
  · have hyx := hyu.trans_le (Rat.cast_le.mpr hgt) |>.trans hxl
    have hJI : J.1 < I.1 := (hL.2.1 J hmy).1.trans_le hgt
    have hne : x ≠ y := fun he => hyx.ne (congrArg Subtype.val he.symm)
    simp [hyx, hJI, hne, hyx.asymm, hJI.le, hJI.ne.symm]


section RationalPrograms

open private univariateStorageOrder from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03

/-- The tuple (a,b,d) represents (a-b)/(d+1). Every natural code can be read
as such a tuple, and reduction to lowest terms is unnecessary. -/
private abbrev Fraction := ℕ × ℕ × ℕ

private def readFraction (n : ℕ) : Fraction :=
  (Encodable.decode n).getD (0, 0, 0)

private def fractionValue (z : Fraction) : ℚ :=
  ((z.1 : ℚ) - z.2.1) / (z.2.2 + 1)

private noncomputable def embedRat : ℚ →+* Q := rationalEmbedding.rangeRestrictField

private noncomputable def fractionCoding : ScalarCoding Q where
  decode n := some (embedRat (fractionValue (readFraction n)))
  covers := by
    intro x
    obtain ⟨q, hq⟩ := RingHom.mem_fieldRange.mp x.property
    let z : Fraction := (q.num.toNat, (-q.num).toNat, q.den - 1)
    refine ⟨Encodable.encode z, ?_⟩
    simp only [readFraction, Encodable.encodek, Option.getD_some]
    have hz : fractionValue z = q := by
      unfold fractionValue z
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr q.den_nz), Nat.cast_one, sub_add_cancel]
      conv_rhs => rw [← q.num_div_den]
      congr 1
      change ((q.num.toNat : ℕ) : ℚ) - (((-q.num).toNat : ℕ) : ℚ) = (q.num : ℚ)
      exact_mod_cast (show (q.num.toNat : ℤ) - ((-q.num).toNat : ℤ) = q.num by omega)
    rw [hz]
    exact congrArg some (Subtype.ext hq)

private theorem fraction_value (n : ℕ) :
    fractionCoding.value n = embedRat (fractionValue (readFraction n)) := rfl

private theorem fraction_encode (z : Fraction) :
    fractionCoding.decode (Encodable.encode z) = some (embedRat (fractionValue z)) := by
  change some (embedRat (fractionValue (readFraction (Encodable.encode z)))) = _
  rw [readFraction, Encodable.encodek]
  rfl

private def fractionAdd (u v : Fraction) : Fraction :=
  (u.1 * (v.2.2 + 1) + v.1 * (u.2.2 + 1),
   u.2.1 * (v.2.2 + 1) + v.2.1 * (u.2.2 + 1),
   (u.2.2 + 1) * (v.2.2 + 1) - 1)

private def fractionMul (u v : Fraction) : Fraction :=
  (u.1 * v.1 + u.2.1 * v.2.1,
   u.1 * v.2.1 + u.2.1 * v.1,
   (u.2.2 + 1) * (v.2.2 + 1) - 1)

private def fractionNeg (u : Fraction) : Fraction :=
  (u.2.1, u.1, u.2.2)

private def fractionInv (u : Fraction) : Fraction :=
  if u.2.1 ≤ u.1 then (u.2.2 + 1, 0, u.1 - u.2.1 - 1)
  else (0, u.2.2 + 1, u.2.1 - u.1 - 1)

private def crossLeft (u v : Fraction) : ℕ :=
  u.1 * (v.2.2 + 1) + v.2.1 * (u.2.2 + 1)

private theorem cast_den (a b : ℕ) :
    (((a + 1) * (b + 1) - 1 : ℕ) : ℚ) + 1 = (a + 1) * (b + 1) := by
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity)), Nat.cast_one, sub_add_cancel]
  push_cast
  rfl

private theorem fractionAdd_exact (u v : Fraction) :
    fractionValue (fractionAdd u v) = fractionValue u + fractionValue v := by
  simp only [fractionValue, fractionAdd, cast_den, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  field_simp
  ring

private theorem fractionMul_exact (u v : Fraction) :
    fractionValue (fractionMul u v) = fractionValue u * fractionValue v := by
  simp only [fractionValue, fractionMul, cast_den, Nat.cast_add, Nat.cast_mul, div_mul_div_comm]
  congr 1
  ring

private theorem fractionNeg_exact (u : Fraction) :
    fractionValue (fractionNeg u) = -fractionValue u := by
  simp [fractionValue, fractionNeg, ← neg_div]

private theorem fractionInv_exact (u : Fraction) (hu : fractionValue u ≠ 0) :
    fractionValue (fractionInv u) = (fractionValue u)⁻¹ := by
  have hn : u.1 ≠ u.2.1 := by
    intro h
    exact hu (by simp [fractionValue, h])
  unfold fractionInv
  split
  · next h =>
    have hp : 1 ≤ u.1 - u.2.1 := by omega
    simp only [fractionValue, Nat.cast_succ, Nat.cast_zero, sub_zero,
      Nat.cast_sub hp, Nat.cast_sub h, zero_add, sub_add_cancel, inv_div]
  · next h =>
    have hp : 1 ≤ u.2.1 - u.1 := by omega
    have hle : u.1 ≤ u.2.1 := by omega
    simp only [fractionValue, Nat.cast_succ, Nat.cast_zero, zero_sub,
      Nat.cast_sub hp, Nat.cast_sub hle, zero_add, sub_add_cancel, inv_div]
    rw [neg_div, ← div_neg, neg_sub]

private theorem cross_lt (u v : Fraction) :
    crossLeft u v < crossLeft v u ↔ fractionValue u < fractionValue v := by
  have hu : (0 : ℚ) < (u.2.2 : ℚ) + 1 := by positivity
  have hv : (0 : ℚ) < (v.2.2 : ℚ) + 1 := by positivity
  rw [fractionValue, fractionValue, div_lt_div_iff₀ hu hv, ← Nat.cast_lt (α := ℚ)]
  simp only [crossLeft, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [sub_mul, sub_mul]
  constructor <;> intro h <;> linarith only [h]

private theorem cross_eq (u v : Fraction) :
    crossLeft u v = crossLeft v u ↔ fractionValue u = fractionValue v := by
  apply not_iff_not.mp
  exact ne_iff_lt_or_gt.trans ((or_congr (cross_lt u v) (cross_lt v u)).trans ne_iff_lt_or_gt.symm)

private theorem readFraction_primrec : Primrec readFraction :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

private theorem denominator_primrec : Primrec (fun z : Fraction => z.2.2 + 1) :=
  Primrec.succ.comp (Primrec.snd.comp Primrec.snd)

private theorem productDen_primrec :
    Primrec (fun p : Fraction × Fraction => (p.1.2.2 + 1) * (p.2.2.2 + 1) - 1) :=
  Primrec.nat_sub.comp
    (Primrec.nat_mul.comp (denominator_primrec.comp Primrec.fst)
      (denominator_primrec.comp Primrec.snd)) (Primrec.const 1)

private theorem fractionAdd_primrec :
    Primrec (fun p : Fraction × Fraction => fractionAdd p.1 p.2) := by
  let a : Fraction → ℕ := Prod.fst
  let b : Fraction → ℕ := fun z => z.2.1
  have ha : Primrec a := Primrec.fst
  have hb : Primrec b := Primrec.fst.comp Primrec.snd
  have sum {f : Fraction → ℕ} (hf : Primrec f) :
      Primrec (fun p : Fraction × Fraction =>
        f p.1 * (p.2.2.2 + 1) + f p.2 * (p.1.2.2 + 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (hf.comp Primrec.fst) (denominator_primrec.comp Primrec.snd))
      (Primrec.nat_mul.comp (hf.comp Primrec.snd) (denominator_primrec.comp Primrec.fst))
  exact (sum ha).pair ((sum hb).pair productDen_primrec)

private theorem fractionMul_primrec :
    Primrec (fun p : Fraction × Fraction => fractionMul p.1 p.2) := by
  have ha : Primrec (fun z : Fraction => z.1) := Primrec.fst
  have hb : Primrec (fun z : Fraction => z.2.1) := Primrec.fst.comp Primrec.snd
  have prod {f g : Fraction → ℕ} (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun p : Fraction × Fraction => f p.1 * g p.2) :=
    Primrec.nat_mul.comp (hf.comp Primrec.fst) (hg.comp Primrec.snd)
  exact (Primrec.nat_add.comp (prod ha ha) (prod hb hb)).pair
    ((Primrec.nat_add.comp (prod ha hb) (prod hb ha)).pair productDen_primrec)

private theorem fractionNeg_primrec : Primrec fractionNeg :=
  (Primrec.fst.comp Primrec.snd).pair
    (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))

private theorem fractionInv_primrec : Primrec fractionInv := by
  have ha : Primrec (fun z : Fraction => z.1) := Primrec.fst
  have hb : Primrec (fun z : Fraction => z.2.1) := Primrec.fst.comp Primrec.snd
  have d {f g : Fraction → ℕ} (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun z => f z - g z - 1) :=
    Primrec.nat_sub.comp (Primrec.nat_sub.comp hf hg) (Primrec.const 1)
  exact Primrec.ite (Primrec.nat_le.comp hb ha)
    (denominator_primrec.pair ((Primrec.const 0).pair (d ha hb)))
    ((Primrec.const 0).pair (denominator_primrec.pair (d hb ha)))

private theorem crossLeft_primrec : Primrec₂ crossLeft :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (denominator_primrec.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (denominator_primrec.comp Primrec.fst))

private theorem machine {A B : Type} [Primcodable A] [Primcodable B]
    {pre : A → Prop} {post : A → B → Prop} {f : A → B} (hf : Primrec f)
    (h : ∀ a, pre a → post a (f a)) : Nonempty (Realizer A B pre post) :=
  Realizer.of_partrec hf.to_comp (fun a _ => ⟨f a, Part.mem_some_iff.mpr rfl⟩)
    (fun a ha _ hb => (Part.mem_some_iff.mp hb) ▸ h a ha)

theorem rationalContextExists : RationalContextExists := by
  let D := fractionCoding
  let f : ℕ × ℕ → Fraction × Fraction := fun (a, b) => (readFraction a, readFraction b)
  have hf : Primrec f := (readFraction_primrec.comp Primrec.fst).pair
    (readFraction_primrec.comp Primrec.snd)
  obtain ⟨eq⟩ : Nonempty (Realizer (ℕ × ℕ) Bool (fun p => D.Valid p.1 ∧ D.Valid p.2)
      (fun p b => b = true ↔ D.value p.1 = D.value p.2)) := machine
    ((Primrec.eq.comp crossLeft_primrec crossLeft_primrec.swap).decide.comp hf) (by
      intro p _
      simp only [D, f, decide_eq_true_eq, cross_eq, fraction_value, embedRat.injective.eq_iff])
  obtain ⟨add⟩ : Nonempty (Realizer (ℕ × ℕ) ℕ (fun p => D.Valid p.1 ∧ D.Valid p.2)
      (fun p c => D.decode c = some (D.value p.1 + D.value p.2))) := machine
    (Primrec.encode.comp (fractionAdd_primrec.comp hf)) (by
      intro p _
      simp only [D, f, fraction_encode, fraction_value, fractionAdd_exact, map_add])
  obtain ⟨mul⟩ : Nonempty (Realizer (ℕ × ℕ) ℕ (fun p => D.Valid p.1 ∧ D.Valid p.2)
      (fun p c => D.decode c = some (D.value p.1 * D.value p.2))) := machine
    (Primrec.encode.comp (fractionMul_primrec.comp hf)) (by
      intro p _
      simp only [D, f, fraction_encode, fraction_value, fractionMul_exact, map_mul])
  obtain ⟨neg⟩ : Nonempty (Realizer ℕ ℕ D.Valid
      (fun a c => D.decode c = some (-D.value a))) := machine
    (Primrec.encode.comp (fractionNeg_primrec.comp readFraction_primrec)) (by
      intro a _
      simp only [D, fraction_encode, fraction_value, fractionNeg_exact, map_neg])
  obtain ⟨inv⟩ : Nonempty (Realizer ℕ ℕ (fun a => D.Valid a ∧ D.value a ≠ 0)
      (fun a c => D.decode c = some (D.value a)⁻¹)) := machine
    (Primrec.encode.comp (fractionInv_primrec.comp readFraction_primrec)) (by
      intro a ha
      have h : fractionValue (readFraction a) ≠ 0 := by
        intro hz
        exact ha.2 (by rw [show D = fractionCoding from rfl, fraction_value, hz, map_zero])
      simp only [D, fraction_encode, fraction_value, fractionInv_exact _ h, map_inv₀])
  obtain ⟨lt⟩ : Nonempty (Realizer (ℕ × ℕ) Bool (fun p => D.Valid p.1 ∧ D.Valid p.2)
      (fun p b => b = true ↔ D.value p.1 < D.value p.2)) := machine
    ((Primrec.nat_lt.comp crossLeft_primrec crossLeft_primrec.swap).decide.comp hf) (by
      intro p _
      simp only [D, f, decide_eq_true_eq, cross_lt, fraction_value]
      change _ ↔ rationalEmbedding (fractionValue (readFraction p.1)) <
        rationalEmbedding (fractionValue (readFraction p.2))
      exact Rat.cast_lt.symm)
  let E : EffectiveField Q :=
    { toScalarCoding := D
      zeroCode := Encodable.encode ((0, 0, 0) : Fraction)
      oneCode := Encodable.encode ((1, 0, 0) : Fraction)
      zero_correct := by
        rw [show D = fractionCoding from rfl, fraction_encode,
          show fractionValue (0, 0, 0) = 0 by norm_num [fractionValue], map_zero]
      one_correct := by
        rw [show D = fractionCoding from rfl, fraction_encode,
          show fractionValue (1, 0, 0) = 1 by norm_num [fractionValue], map_one]
      equal := eq
      add := add
      neg := neg
      mul := mul
      inv := inv }
  exact ⟨⟨E, ⟨lt⟩, univariateStorageOrder⟩⟩

end RationalPrograms

end JointGeometry.GEO02_C05_06_Compare
