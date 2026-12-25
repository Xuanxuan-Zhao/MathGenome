import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_RootIsolation
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Sort

namespace JointGeometry.GEO02_RootIsolation

open Polynomial
open JointGeometry.Specs (IsCompleteIsolation IsolatesRoot)
open Specs.GEO02.EffectiveIndex
open Specs.GEO02.Arithmetic (isZero)
open Specs.JointGeometry.GEO02_C06_02 (natCode intervalRoots)
open Specs.JointGeometry.GEO02_RootIsolation hiding count acceptsList acceptsRefinement firstAccepted

def count : CountType := @Specs.JointGeometry.GEO02_RootIsolation.count
def acceptsList : ListTestType := @Specs.JointGeometry.GEO02_RootIsolation.acceptsList
def acceptsRefinement : RefinementTestType :=
  @Specs.JointGeometry.GEO02_RootIsolation.acceptsRefinement
def firstAccepted : SearchType := @Specs.JointGeometry.GEO02_RootIsolation.firstAccepted

open private scalar_natCode from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_02
open private mul_value neg_value from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
open private integerCode from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_RootIsolation

private theorem integerCode_exact {F : Type*} [Field F] (E : EffectiveField F) (z : ℤ) :
    scalar E (integerCode E z) = (z : F) := by
  cases z with
  | ofNat n =>
    change scalar E (natCode E n) = ((n : ℤ) : F)
    rw [Int.cast_natCast, scalar_natCode]
  | negSucc n =>
    rw [integerCode, Int.cast_negSucc]
    change E.toScalarCoding.value _ = _
    rw [neg_value]
    change -scalar E (natCode E (n + 1)) = _
    rw [scalar_natCode, Nat.cast_succ]

theorem rationalCode_exact {F : Type*} [Field F] [CharZero F] (E : EffectiveField F) (q : ℚ) :
    scalar E (rationalCode E q) = (q : F) := by
  have hn : scalar E (natCode E q.den) ≠ 0 := by
    simpa only [scalar_natCode, Nat.cast_ne_zero] using q.den_nz
  have hd : isZero E.toEffectiveRing (natCode E q.den) = false := by
    cases h : isZero E.toEffectiveRing (natCode E q.den) with
    | false => rfl
    | true => exact (hn ((isZero_iff E _).mp h)).elim
  unfold rationalCode
  rw [dite_eq_left hd]
  change E.toScalarCoding.value _ = _
  rw [mul_value]
  change scalar E (integerCode E q.num) * E.toScalarCoding.value _ = _
  rw [integerCode_exact, Rat.cast_def, div_eq_mul_inv]
  congr 1
  rw [← scalar_natCode E q.den]
  exact congrArg (fun o : Option F => o.getD 0) (E.inv.run (natCode E q.den).val ⟨(natCode E q.den).property, hn⟩).property

private theorem rationalCode_real {K : Subfield ℝ} (E : EffectiveField K) (q : ℚ) :
    ((scalar E (rationalCode E q) : K) : ℝ) = (q : ℝ) := by
  rw [rationalCode_exact]
  exact map_ratCast K.subtype q

private theorem root_mem {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) :
    x ∈ p.roots.toFinset ↔ p.eval x = 0 := by
  rw [Multiset.mem_toFinset, mem_roots hp]
  rfl

private theorem open_mem {p : ℝ[X]} (hp : p ≠ 0) (a b : ℚ) (x : ℝ) :
    x ∈ intervalRoots p ((a : ℝ) : EReal) ((b : ℝ) : EReal) false false ↔
      (a : ℝ) < x ∧ x < (b : ℝ) ∧ p.eval x = 0 := by
  simp only [intervalRoots, Finset.mem_filter, root_mem hp, Bool.false_eq_true,
    false_and, or_false, EReal.coe_lt_coe_iff]
  tauto

section CorrectTests

variable {K : Subfield ℝ} (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
  (order : StorageOrder 1) (P : CodedPolynomial E)
  (hP : Valid E order P) (hP0 : polynomial E P ≠ 0)

include hP0 in
private theorem realPolynomial_ne_zero : realPolynomial E P ≠ 0 :=
  (Polynomial.map_ne_zero_iff K.subtype_injective).mpr hP0

include hP hP0 in
private theorem count_all :
    count E O order P .bot .top = ((realPolynomial E P).roots.toFinset.card : ℤ) := by
  have h := GEO02_C06_02.effectiveRootCount K E O order P .bot .top false false
    hP hP0 (show (⊥ : EReal) < ⊤ from bot_lt_top)
  simpa [count, Specs.JointGeometry.GEO02_RootIsolation.count, realEndpoint, intervalRoots] using h

include hP hP0 in
private theorem count_one_iff (I : Interval) (hI : I.1 < I.2) :
    count E O order P (.finite (rationalCode E I.1)) (.finite (rationalCode E I.2)) = 1 ↔
      ∃! x : ℝ, (I.1 : ℝ) < x ∧ x < (I.2 : ℝ) ∧ (realPolynomial E P).eval x = 0 := by
  have h (q : ℚ) : realEndpoint E (.finite (rationalCode E q)) = ((q : ℝ) : EReal) := by
    simp only [realEndpoint, rationalCode_real]
  have hlt : realEndpoint E (.finite (rationalCode E I.1)) <
      realEndpoint E (.finite (rationalCode E I.2)) := by
    rw [h, h, EReal.coe_lt_coe_iff, Rat.cast_lt]
    exact hI
  rw [count, Specs.JointGeometry.GEO02_RootIsolation.count,
    GEO02_C06_02.effectiveRootCount K E O order P _ _ false false hP hP0 hlt, h, h]
  change (_ : ℤ) = ((1 : ℕ) : ℤ) ↔ _
  rw [Int.ofNat_inj, Finset.card_eq_one_iff_existsUnique]
  simp only [open_mem (realPolynomial_ne_zero E P hP0)]

include hP hP0 in
private theorem acceptsInterval_iff (I : Interval) :
    acceptsInterval E O order P I = true ↔ IsolatesRoot (realPolynomial E P) I.1 I.2 := by
  simp only [acceptsInterval, Bool.and_eq_true, decide_eq_true_eq,
    GEO02.EffectiveIndex.pointSignExact K E O order, rationalCode_real, ne_eq, sign_eq_zero_iff]
  by_cases hI : I.1 < I.2
  · rw [IsolatesRoot, show Specs.JointGeometry.GEO02_RootIsolation.count E O order P =
        count E O order P from rfl, count_one_iff E O order P hP hP0 I hI]
    tauto
  · simp [IsolatesRoot, hI]

end CorrectTests

private theorem acceptedCandidate_exists {A : Type} [Encodable A] {test : A → Bool}
    {a : A} (ha : test a = true) : ∃ n, (candidate test n).isSome := by
  exact ⟨Encodable.encode a, by simp [candidate, Encodable.encodek, ha]⟩

private theorem firstAccepted_passes {A : Type} [Encodable A] (test : A → Bool)
    (h : ∃ n, (candidate test n).isSome) : test (firstAccepted test h) = true := by
  have he := (Option.some_get (Nat.find_spec h)).symm
  exact (Option.filter_eq_some_iff.mp he).2

/-- A single positive radius that separates all distinct points in a finite set. -/
private theorem separation (S : Finset ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * ε ≤ y - x := by
  classical
  let pairs := (S ×ˢ S).filter (fun z => z.1 < z.2)
  let distances := insert (1 : ℝ) (pairs.image fun z => z.2 - z.1)
  have hs : distances.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let d := distances.min' hs
  have hd : 0 < d := by
    have hm := distances.min'_mem hs
    rcases Finset.mem_insert.mp hm with h | h
    · change d = 1 at h
      simp [h]
    · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
      change z.2 - z.1 = d at he
      rw [← he]
      exact sub_pos.mpr (Finset.mem_filter.mp hz).2
  refine ⟨d / 2, by positivity, ?_⟩
  intro x hx y hy hxy
  have hpair : (x, y) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  have hmem : y - x ∈ distances :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), hpair, rfl⟩)
  have hle : d ≤ y - x := distances.min'_le _ hmem
  linarith

open scoped Classical in
private theorem isolation_list_exists {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ L : List Interval, L.length = p.roots.toFinset.card ∧
      L.Pairwise (fun I J => I.2 ≤ J.1) ∧
      ∀ I ∈ L, IsolatesRoot p I.1 I.2 := by
  let S := p.roots.toFinset
  obtain ⟨ε, hε, hsep⟩ := separation S
  have lower (x : ℝ) : ∃ a : ℚ, x - ε < (a : ℝ) ∧ (a : ℝ) < x :=
    exists_rat_btwn (by linarith)
  have upper (x : ℝ) : ∃ b : ℚ, x < (b : ℝ) ∧ (b : ℝ) < x + ε :=
    exists_rat_btwn (by linarith)
  choose a ha using lower
  choose b hb using upper
  let L := S.sort.map (fun x => (a x, b x))
  refine ⟨L, by simp [L, S], ?_, ?_⟩
  · rw [List.pairwise_map]
    apply S.sortedLT_sort.pairwise.imp_of_mem
    intro x y hx hy hxy
    have hs := hsep x ((Finset.mem_sort _).mp hx) y ((Finset.mem_sort _).mp hy) hxy
    have : (b x : ℝ) ≤ (a y : ℝ) := by linarith [(hb x).2, (ha y).1]
    exact_mod_cast this
  · intro I hI
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hI
    have hxS : x ∈ S := (Finset.mem_sort _).mp hx
    have hnear (y : ℝ) (hy : p.eval y = 0)
        (hay : (a x : ℝ) ≤ y) (hyb : y ≤ (b x : ℝ)) : y = x := by
      have hyS : y ∈ S := (root_mem hp y).mpr hy
      rcases lt_trichotomy y x with h | h | h
      · have := hsep y hyS x hxS h
        linarith [(ha x).1]
      · exact h
      · have := hsep x hxS y hyS h
        linarith [(hb x).2]
    refine ⟨Rat.cast_lt (K := ℝ) |>.mp ((ha x).2.trans (hb x).1), ?_, ?_, ?_⟩
    · intro hr
      exact (ha x).2.ne (hnear _ hr le_rfl ((ha x).2.trans (hb x).1).le)
    · intro hr
      exact (hb x).1.ne.symm (hnear _ hr ((ha x).2.trans (hb x).1).le le_rfl)
    · exact ⟨x, ⟨(ha x).2, (hb x).1, (root_mem hp x).mp hxS⟩,
        fun y hy => hnear y hy.2.2 hy.1.le hy.2.1.le⟩

private theorem complete_of_count {p : ℝ[X]} (hp : p ≠ 0) {L : List Interval}
    (hlen : L.length = p.roots.toFinset.card) (horder : L.Pairwise (fun I J => I.2 ≤ J.1))
    (hiso : ∀ I ∈ L, IsolatesRoot p I.1 I.2) : IsCompleteIsolation p L := by
  classical
  let root (I : Interval) (h : IsolatesRoot p I.1 I.2) := Classical.choose h.2.2.2.exists
  have hroot (I : Interval) (h : IsolatesRoot p I.1 I.2) :
      (I.1 : ℝ) < root I h ∧ root I h < (I.2 : ℝ) ∧ p.eval (root I h) = 0 :=
    Classical.choose_spec h.2.2.2.exists
  let roots := L.pmap root hiso
  have hsorted : roots.Pairwise (· < ·) := by
    refine horder.pmap hiso ?_
    intro I hI J hJ hIJ
    have hr : (I.2 : ℝ) ≤ (J.1 : ℝ) := by exact_mod_cast hIJ
    exact (hroot I hI).2.1.trans_le (hr.trans (hroot J hJ).1.le)
  have hn : roots.Nodup := hsorted.imp (fun h => h.ne)
  have hcard : roots.toFinset.card = L.length := by
    rw [List.card_toFinset, List.dedup_eq_self.mpr hn, List.length_pmap]
  have hsub : roots.toFinset ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨I, hI, rfl⟩ := List.mem_pmap.mp (List.mem_toFinset.mp hx)
    exact (root_mem hp _).mpr (hroot I (hiso I hI)).2.2
  have he := Finset.eq_of_subset_of_card_le hsub (hlen ▸ hcard.ge)
  refine ⟨hp, hiso, horder, fun x hx => ?_⟩
  have hx' : x ∈ roots.toFinset := he ▸ (root_mem hp x).mpr hx
  obtain ⟨I, hI, rfl⟩ := List.mem_pmap.mp (List.mem_toFinset.mp hx')
  exact ⟨I, hI, (hroot I (hiso I hI)).1, (hroot I (hiso I hI)).2.1⟩

private theorem strict_refinement_exists {p : ℝ[X]} {I : Interval}
    (hI : IsolatesRoot p I.1 I.2) {width : ℚ} (hw : 0 < width) :
    ∃ J : Interval, Refines I J width ∧ IsolatesRoot p J.1 J.2 := by
  obtain ⟨x, ⟨hax, hxb, hx⟩, huniq⟩ := hI.2.2.2
  have hw' : 0 < (width : ℝ) := by exact_mod_cast hw
  obtain ⟨a, ha, hax'⟩ := exists_rat_btwn
    (show max (I.1 : ℝ) (x - (width : ℝ) / 2) < x from max_lt hax (by linarith))
  obtain ⟨b, hxb', hb⟩ := exists_rat_btwn
    (show x < min (I.2 : ℝ) (x + (width : ℝ) / 2) from lt_min hxb (by linarith))
  have hal : (I.1 : ℝ) < (a : ℝ) := (le_max_left _ _).trans_lt ha
  have hbu : (b : ℝ) < (I.2 : ℝ) := hb.trans_le (min_le_left _ _)
  have hab := hax'.trans hxb'
  have hwidth : (b : ℝ) - (a : ℝ) ≤ (width : ℝ) := by
    have := (le_max_right (I.1 : ℝ) _).trans_lt ha
    have := hb.trans_le (min_le_right (I.2 : ℝ) _)
    linarith
  refine ⟨(a, b), ⟨by exact_mod_cast hal, by exact_mod_cast hbu, by exact_mod_cast hwidth⟩,
    ⟨by exact_mod_cast hab, ?_, ?_, ?_⟩⟩
  · intro hr
    exact hax'.ne (huniq _ ⟨hal, hab.trans hbu, hr⟩)
  · intro hr
    exact hxb'.ne.symm (huniq _ ⟨hal.trans hab, hbu, hr⟩)
  · exact ⟨x, ⟨hax', hxb', hx⟩, fun y hy =>
      huniq y ⟨hal.trans hy.1, hy.2.1.trans hbu, hy.2.2⟩⟩

theorem isolation : Isolation := by
  intro K E O order P hP hP0
  have hp := realPolynomial_ne_zero E P hP0
  have test_iff (L : List Interval) :
      acceptsList E O order P L = true ↔
        L.length = (realPolynomial E P).roots.toFinset.card ∧
        L.Pairwise (fun I J => I.2 ≤ J.1) ∧ ∀ I ∈ L, IsolatesRoot (realPolynomial E P) I.1 I.2 := by
    have hcount := count_all E O order P hP hP0
    simp only [acceptsList, Specs.JointGeometry.GEO02_RootIsolation.acceptsList,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      acceptsInterval_iff E O order P hP hP0]
    change (((L.length : ℤ) = count E O order P .bot .top) ∧ _) ∧ _ ↔ _
    rw [hcount, Int.ofNat_inj, and_assoc]
  obtain ⟨L, hL⟩ := isolation_list_exists hp
  have h := acceptedCandidate_exists ((test_iff L).mpr hL)
  refine ⟨h, ?_⟩
  obtain ⟨hlen, horder, hiso⟩ := (test_iff _).mp (firstAccepted_passes _ h)
  exact complete_of_count hp hlen horder hiso

theorem refinement : Refinement := by
  intro K E O order P I width hP hP0 hI hw
  have test_iff (J : Interval) :
      acceptsRefinement E O order P I width J = true ↔
        Refines I J width ∧ IsolatesRoot (realPolynomial E P) J.1 J.2 := by
    simp only [acceptsRefinement, Specs.JointGeometry.GEO02_RootIsolation.acceptsRefinement,
      Bool.and_eq_true, decide_eq_true_eq, acceptsInterval_iff E O order P hP hP0]
  obtain ⟨J, hJ⟩ := strict_refinement_exists hI hw
  have h := acceptedCandidate_exists ((test_iff J).mpr hJ)
  exact ⟨h, (test_iff _).mp (firstAccepted_passes _ h)⟩

end JointGeometry.GEO02_RootIsolation
