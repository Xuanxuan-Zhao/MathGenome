import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_06_FiniteTest
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_05
import Batteries.Tactic.OpenPrivate

open scoped WeierstrassCurve.Affine

set_option linter.style.haveILetI false

universe u

namespace JointGeometry.ShortWeierstrass.PointCount

open Specs.JointGeometry.ShortWeierstrass
open Specs.JointGeometry.ShortWeierstrass.PointCount
open Specs.JointGeometry.ShortWeierstrass.FiniteTest
open Specs.JointGeometry.ShortWeierstrass.CurveDegree (compEndomorphism idEndomorphism)
open Specs.JointGeometry.ShortWeierstrass.Frobenius (geometric)
open Specs.JointGeometry.ShortWeierstrass.PrimeTorsion (torsionModule)

open private coordinates_injective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_06_FiniteTest
open private pointCongr pointCongr_coordinates coordinates_eq baseChange_eq from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Frobenius_Geometry

section Geometric
attribute [local instance] Classical.decEq

variable {k : Type u} [Field k] [Fintype k]

private theorem trace_identity (hp : 3 < ringChar k) (E : Data k) :
    InHasseInterval (Fintype.card k) (trace E (Fintype.card k)) ∧
      ∀ P : Point E (AlgebraicClosure k),
        let π := Specs.JointGeometry.ShortWeierstrass.frobenius E (AlgebraicClosure k)
        π (π P) + Fintype.card k • P = trace E (Fintype.card k) • π P := by
  classical
  obtain ⟨⟨π, hπ, G, _, hadd, hsmul, hhasse, htrace⟩, _⟩ := frobeniusHasseTorsion hp E
  refine ⟨by simpa [InHasseInterval, trace] using hhasse, ?_⟩
  let K := AlgebraicClosure k
  let W := geometric E
  letI := G
  let h := baseChange_eq (K := K) (L := K) E
  let e : Point W K ≃+ Point E K := pointCongr h
  let F := Specs.JointGeometry.ShortWeierstrass.frobenius E K
  have hF (P : Point W K) : e (π.mapPoint K P) = F (e P) := by
    apply coordinates_injective
    funext i
    rw [JointGeometry.ShortWeierstrass.frobenius_coordinates]
    simp only [e, coordinates_eq, pointCongr_coordinates]
    simpa only [coordinates_eq] using hπ K P i
  intro P
  let Q := e.symm P
  let ev : Endomorphism W →+ Point W K :=
    { toFun := fun a => a.mapPoint K Q
      map_zero' := by
        have h0 := hadd 0 0 K Q
        rw [zero_add] at h0
        have hz : (0 : Endomorphism W).mapPoint K Q + (0 : Endomorphism W).mapPoint K Q =
            (0 : Endomorphism W).mapPoint K Q + 0 := by
          rw [add_zero]
          exact h0.symm
        exact add_left_cancel hz
      map_add' := fun a b => hadd a b K Q }
  have he := congrArg ev htrace
  change ev (compEndomorphism π π - trace E (Fintype.card k) • π +
    (Fintype.card k : ℤ) • idEndomorphism W) = ev 0 at he
  rw [map_add, map_sub, map_zero] at he
  change (compEndomorphism π π).mapPoint K Q -
    (trace E (Fintype.card k) • π).mapPoint K Q +
    ((Fintype.card k : ℤ) • idEndomorphism W).mapPoint K Q = 0 at he
  rw [hsmul, hsmul] at he
  change π.mapPoint K (π.mapPoint K Q) - trace E (Fintype.card k) • π.mapPoint K Q +
    (Fintype.card k : ℤ) • Q = 0 at he
  have he' := congrArg e he
  simp only [map_add, map_sub, map_zsmul, map_nsmul, map_zero, hF, AddEquiv.apply_symm_apply, Q,
    natCast_zsmul] at he'
  change F (F P) + Fintype.card k • P = trace E (Fintype.card k) • F P
  rw [← sub_eq_zero]
  calc
    _ = F (F P) - trace E (Fintype.card k) • F P + Fintype.card k • P := by abel
    _ = 0 := he'

private theorem frob_injective (E : Data k) :
    Function.Injective (Specs.JointGeometry.ShortWeierstrass.frobenius E (AlgebraicClosure k)) := by
  classical
  exact WeierstrassCurve.Affine.Point.map_injective (FiniteField.frobeniusAlgHom k _)

open Specs.JointGeometry.ShortWeierstrass in
theorem uniqueResidue : UniqueResidue.{u} := by
  classical
  intro k _ _ hp E ℓ hℓ _ hne r
  let K := AlgebraicClosure k
  let F := Specs.JointGeometry.ShortWeierstrass.frobenius E K
  let t := trace E (Fintype.card k)
  have htrace := (trace_identity hp E).2
  have hkill (P : torsion E ℓ) : ℓ • F P.val = 0 := by
    rw [← map_nsmul]
    exact (congrArg F P.property).trans (map_zero _)
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  letI := torsionModule E ℓ
  obtain ⟨equiv⟩ := (frobeniusHasseTorsion hp E).2 ℓ hℓ hne
  letI : Finite (torsion E ℓ) := Finite.of_injective equiv equiv.injective
  let FT : torsion E ℓ → torsion E ℓ := fun Q => ⟨F Q.val, hkill Q⟩
  have hFT : Function.Bijective FT :=
    (show Function.Injective FT from fun _ _ h =>
      Subtype.ext (frob_injective E (congrArg Subtype.val h))).bijective_of_finite
  let Q : torsion E ℓ := equiv.symm (fun _ => 1)
  have hQ : Q.val ≠ 0 := by
    intro hz
    have hQzero : Q = 0 := Subtype.ext hz
    have he := congrArg (fun x => equiv x 0) hQzero
    simp [Q] at he
  obtain ⟨P, hP⟩ := hFT.surjective Q
  have hFP : F P.val ≠ 0 := by
    change (FT P).val ≠ 0
    rwa [hP]
  have horder : addOrderOf (F P.val) = ℓ :=
    addOrderOf_eq_prime_iff.mpr ⟨hkill P, hFP⟩
  change (∀ P : torsion E ℓ, F (F P.val) + Fintype.card k • P.val = r • F P.val) ↔
    (ℓ : ℤ) ∣ r - t
  constructor
  · intro hr
    rw [← horder, addOrderOf_dvd_iff_zsmul_eq_zero, sub_zsmul, ← sub_eq_add_neg, sub_eq_zero]
    exact (hr P).symm.trans (htrace P.val)
  · rintro ⟨j, hj⟩ T
    have hzero : (r - t) • F T.val = 0 := by
      rw [hj, mul_comm, mul_zsmul, natCast_zsmul, hkill T, smul_zero]
    rw [sub_zsmul, ← sub_eq_add_neg, sub_eq_zero] at hzero
    exact (htrace T.val).trans hzero.symm

end Geometric

private theorem find_unique {α : Type*} {xs : List α} {f : α → Bool} {v : α}
    (hv : v ∈ xs) (hf : f v = true) (hu : ∀ z ∈ xs, f z = true → z = v) :
    xs.find? f = some v := by
  cases h : xs.find? f with
  | none => exact False.elim (List.find?_eq_none.mp h v hv hf)
  | some z => rw [hu z (List.mem_of_find?_eq_some h) (List.find?_some h)]

private theorem base_card {k : Type u} [Field k] [Fintype k] {E : Data k} {q : ℕ}
    (C : Labeling E q) : Fintype.card k = q := by
  letI := C.tables.field C.valid
  exact (Fintype.card_congr C.decode.toEquiv).symm.trans (card_code q)

private theorem power_coords {q n : ℕ} {s : Tables q} (hs : s.Valid) (t : Extension q n)
    (h : t.Valid s) (a b : Code q) :
    letI := t.tables.field h.1
    ∀ (P : (curve t h a b).Point) (i : Fin 3),
      pointCoordinates (powerPoint hs t h a b P) i = pointCoordinates P i ^ q := by
  letI := s.field hs
  letI := t.tables.field h.1
  have hq : q ≠ 0 := by
    rw [← card_code q]
    exact Fintype.card_ne_zero
  intro P i
  cases P <;> fin_cases i <;> simp [powerPoint, pointCoordinates, hq]

theorem finiteResidueExact : FiniteResidueExact.{u} := by
  classical
  intro k _ _ hp E q n C t ℓ hℓ hodd hne h hlen
  let K := AlgebraicClosure k
  let F := Specs.JointGeometry.ShortWeierstrass.frobenius E K
  letI := t.tables.field h.1
  have hcard := base_card C
  obtain ⟨_, j, hj, _, hexact⟩ := FiniteTest.successfulStageExact hp E ℓ hℓ hodd hne C t ⟨h, hlen⟩
  let J := FiniteTest.comparisonHom C t h j hj
  have hJ := FiniteTest.comparison_injective C t h j hj
  have hcoord := FiniteTest.comparison_coords C t h j hj
  let π := powerPoint C.valid t h C.a C.b
  have hmap (P) : J (π P) = F (J P) := by
    apply coordinates_injective
    funext i
    rw [JointGeometry.ShortWeierstrass.frobenius_coordinates, hcard]
    rw [hcoord, hcoord, power_coords, map_pow]
  have htest (r : ℕ) : test C.valid t h C.a C.b ℓ r = true ↔ Passes E ℓ r := by
    change ((torsionList t h C.a C.b ℓ).all fun P => decide (π (π P) + q • P = r • π P)) =
      true ↔ _
    rw [List.all_eq_true]
    simp only [decide_eq_true_eq]
    constructor
    · intro ht Q
      obtain ⟨P, hP, hPcoord⟩ := (hexact Q.val).mp Q.property
      have heq : J P = Q.val :=
        coordinates_injective (funext fun i => (hcoord P i).trans (hPcoord i))
      have hrel := congrArg J (ht P hP)
      simp only [map_add, map_nsmul, hmap, heq] at hrel
      simpa [Passes, F, hcard] using hrel
    · intro ht P hP
      have hmem : J P ∈ torsion E ℓ := (hexact (J P)).mpr
        ⟨P, hP, fun i => (hcoord P i).symm⟩
      apply hJ
      change J (π (π P) + q • P) = J (r • π P)
      rw [map_add J, map_nsmul J, map_nsmul J, hmap, hmap]
      have he := ht ⟨J P, hmem⟩
      simpa [Passes, F, hcard] using he
  refine ⟨htest, ?_⟩
  let τ := trace E q
  let r := τ % (ℓ : ℤ)
  have hpos : 0 < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hpos.ne'
  have hrℓ : r < (ℓ : ℤ) := Int.emod_lt_of_pos _ hpos
  have hrnat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hcorrect (i : ℕ) :
      test C.valid t h C.a C.b ℓ i = true ↔ (ℓ : ℤ) ∣ (i : ℤ) - τ := by
    rw [htest, uniqueResidue hp E ℓ hℓ hodd hne i, hcard]
  rw [findResidue, List.head?_filter]
  apply find_unique
  · rw [List.mem_range]
    have : (r.toNat : ℤ) < (ℓ : ℤ) := by rwa [hrnat]
    exact_mod_cast this
  · rw [hcorrect, hrnat, Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_emod]
  · intro z hz hztest
    apply Int.ofNat_inj.mp
    rw [hrnat]
    have hzℓ : (z : ℤ) < ℓ := by exact_mod_cast List.mem_range.mp hz
    have hh := (hcorrect z).mp hztest
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_of_lt (by omega) hzℓ] at hh
    exact hh

private theorem hasse_iff (q : ℕ) (x : ℤ) :
    InHasseInterval q x ↔ x.natAbs ≤ centerBound q := by
  unfold centerBound InHasseInterval
  rw [Nat.le_sqrt']
  have hs : (Real.sqrt q)^2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hb : |(2 * Real.sqrt q : ℝ)| = 2 * Real.sqrt q :=
    abs_of_nonneg (by positivity)
  rw [← hb, ← sq_le_sq]
  have he : (2 * Real.sqrt q)^2 = ((4 * q : ℕ) : ℝ) := by
    push_cast
    nlinarith
  rw [he, ← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
  norm_cast

private theorem mem_interval (q : ℕ) (x : ℤ) :
    x ∈ ((List.range (2 * centerBound q + 1)).map fun (n : ℕ) => (n : ℤ) - centerBound q) ↔
      InHasseInterval q x := by
  rw [hasse_iff, ← Int.ofNat_le, Int.natCast_natAbs, abs_le]
  constructor
  · rintro hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hn
    omega
  · intro hx
    let n := (x + centerBound q).toNat
    have hn : (n : ℤ) = x + centerBound q := Int.toNat_of_nonneg (by omega)
    exact List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), by omega⟩

theorem reconstructionExact : ReconstructionExact := by
  intro s q p m a hq hm hbound t ht hres
  let mi : Fin s → ℤ := fun i => m i
  have hne : 0 < s := by
    by_contra! hn
    have hzero : s = 0 := by omega
    subst s
    have hs : (1 : ℝ) ≤ Real.sqrt q := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ q by exact_mod_cast hq)
    simp [modulus] at hbound
    linarith
  have hgood : Specs.GEO02.CRT.GoodModuli mi := by
    refine ⟨hne, ?_, ?_⟩
    · intro i
      have h := (hm.2 i).1
      refine ⟨by simpa [mi] using h.ne_zero, ?_⟩
      simpa [mi, Int.isUnit_iff_natAbs_eq] using h.ne_one
    · intro i j hij
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa [mi] using (Nat.coprime_primes (hm.2 i).1 (hm.2 j).1).mpr
        (fun eq => hij (hm.1 eq))
  let M := modulus m
  let r := Specs.GEO02.CRT.intReconstruct mi a
  have hM : (∏ i, mi i) = (M : ℤ) := by simp [mi, M, modulus]
  obtain ⟨hcrt, _, _, hverify⟩ := JointGeometry.GEO02.CRT.intExact mi a hgood
  rw [hM] at hcrt
  have hunique (x : ℤ) (hx : InHasseInterval q x)
      (hrx : Specs.GEO02.CRT.Satisfies mi a x) : x = t := by
    have hdiv : (M : ℤ) ∣ x - t := by
      have h := dvd_sub ((hcrt x).mp hrx) ((hcrt t).mp hres)
      convert h using 1
      ring
    have hsmall : |((x - t : ℤ) : ℝ)| < (M : ℝ) := by
      rw [Int.cast_sub]
      calc
        _ ≤ |(x : ℝ)| + |(t : ℝ)| := abs_sub _ _
        _ ≤ 4 * Real.sqrt q := by
          unfold InHasseInterval at ht hx
          linarith
        _ < _ := hbound
    have hn : (x - t).natAbs < M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs] at hsmall
      exact_mod_cast hsmall
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hn)
  refine ⟨hunique, ?_⟩
  have hcheck : Specs.GEO02.CRT.intVerify mi a r = true := (hverify r).mpr rfl
  unfold liftTrace
  rw [ite_eq_left hcheck]
  apply find_unique ((mem_interval q t).mpr ht)
  · exact decide_eq_true (Int.emod_eq_zero_of_dvd ((hcrt t).mp hres))
  · intro x hx hdiv
    exact hunique x ((mem_interval q x).mp hx) ((hcrt x).mpr
      (Int.dvd_of_emod_eq_zero (of_decide_eq_true hdiv)))

private theorem eligible_spec {p n ℓ : ℕ} (h : ℓ ∈ eligiblePrimes p n) :
    ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ p := by
  simpa [eligiblePrimes] using (List.mem_filter.mp h).2

private theorem eligible_primeList (p n : ℕ) :
    PrimeList p (eligiblePrimes p n).get :=
  ⟨(List.nodup_range.filter _).injective_get, fun i => eligible_spec (List.get_mem _ i)⟩

theorem primeSearchTerminates : PrimeSearchTerminates := by
  intro p q
  obtain ⟨ℓ, hlarge, hp⟩ := Nat.exists_infinite_primes (p + 16 * q + 3)
  have hmem : ℓ ∈ eligiblePrimes p (ℓ + 1) := by
    simp only [eligiblePrimes, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_self _, hp, by omega, by omega⟩
  refine ⟨ℓ + 1, ?_⟩
  have hprod := List.single_le_prod
    (fun x hx => (eligible_spec hx).1.one_lt.le) ℓ hmem
  have hsq := Nat.le_mul_self (eligiblePrimes p (ℓ + 1)).prod
  rw [pow_two]
  omega

private theorem selected_large (p q : ℕ) (halt : ∃ n, 16 * q < (eligiblePrimes p n).prod ^ 2) :
    4 * Real.sqrt q < (modulus (selectPrimes p q halt).get : ℝ) := by
  have hh := Nat.find_spec halt
  change 16 * q < (selectPrimes p q halt).prod ^ 2 at hh
  have hr : (16 : ℝ) * q < ((selectPrimes p q halt).prod : ℝ)^2 := by exact_mod_cast hh
  have hs : (Real.sqrt q)^2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have h : (4 * Real.sqrt q)^2 < ((selectPrimes p q halt).prod : ℝ)^2 := by nlinarith
  change 4 * Real.sqrt q < ((∏ i : Fin (selectPrimes p q halt).length,
    (selectPrimes p q halt)[i.val] : ℕ) : ℝ)
  rw [Fin.prod_univ_getElem]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h

theorem countForPrimesCorrect : CountForPrimesCorrect.{u} := by
  classical
  intro k _ _ hp E q s C m hm hM halt
  let τ := trace E q
  let rs : Fin s → ℕ := fun i => (τ % (m i : ℤ)).toNat
  have hcard := base_card C
  have hq : 0 < q := hcard ▸ Fintype.card_pos
  have hτ : InHasseInterval q τ := by
    simpa only [hcard] using (trace_identity hp E).1
  have hr (i : Fin s) : residueForPrime C (m i) (halt i) = some (rs i) := by
    let f := search C.tables C.a C.b (m i) (halt i)
    obtain ⟨h, hlength⟩ := FiniteTest.good_of_stage f.2.property
    have he := (finiteResidueExact hp C f.2.val (m i) (hm.2 i).1
      (hm.2 i).2.1 (hm.2 i).2.2 h hlength).2
    unfold residueForPrime
    rw [dite_eq_left h]
    exact he
  have hres : Specs.GEO02.CRT.Satisfies (fun i => (m i : ℤ)) (fun i => (rs i : ℤ)) τ := by
    intro i
    have hpos : 0 < (m i : ℤ) := by exact_mod_cast (hm.2 i).1.pos
    change (m i : ℤ) ∣ τ - (((τ % (m i : ℤ)).toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
    exact Int.dvd_self_sub_emod
  obtain ⟨_, hlift⟩ := reconstructionExact m (fun i => (rs i : ℤ)) hq hm hM τ hτ hres
  unfold countForPrimes countResult
  simp only [hr, Option.isSome_some, List.all_eq_true, implies_true, ite_true,
    Option.getD_some, hlift]
  change some ((q : ℤ) + 1 - τ) = _
  congr 1
  change (q : ℤ) + 1 - ((q : ℤ) + 1 - Nat.card (Point E k)) = _
  ring

theorem automaticCountCorrect : AutomaticCountCorrect.{u} := by
  intro k _ _ hp E q C p hp' halt
  subst p
  let ps := selectPrimes (ringChar k) q halt
  have hm : PrimeList (ringChar k) ps.get := eligible_primeList _ _
  have reads (i : Fin ps.length) :
      ∃ n, (stage C.tables C.a C.b (ps.get i) n).isSome :=
    FiniteTest.finiteSearchTerminates hp E (ps.get i) (hm.2 i).1
      (hm.2 i).2.1 (hm.2 i).2.2 C
  exact ⟨reads, countForPrimesCorrect hp C ps.get hm (selected_large _ _ halt) reads⟩

/-- Count on the supplied prime list, with termination furnished by the torsion search. -/
def pointCount {k : Type u} [Field k] [Finite k] (hp : 3 < ringChar k)
    {E : Data k} {q s : ℕ} (C : Labeling E q) (m : Fin s → ℕ)
    (hm : PrimeList (ringChar k) m) : Option ℤ :=
  countForPrimes C m fun i =>
    FiniteTest.finiteSearchTerminates hp E (m i) (hm.2 i).1 (hm.2 i).2.1 (hm.2 i).2.2 C

/-- Automatically choose a prime list and count using the same finite tests and CRT. -/
def pointCountAuto {k : Type u} [Field k] [Finite k] (hp : 3 < ringChar k)
    {E : Data k} {q : ℕ} (C : Labeling E q) (p : ℕ) (h : p = ringChar k) : Option ℤ :=
  let halt := primeSearchTerminates p q
  let ps := selectPrimes p q halt
  have hm : PrimeList (ringChar k) ps.get := h ▸ eligible_primeList p (Nat.find halt)
  pointCount hp C ps.get hm

theorem pointCount_eq {k : Type u} [Field k] [Finite k] (hp : 3 < ringChar k)
    {E : Data k} {q s : ℕ} (C : Labeling E q) (m : Fin s → ℕ)
    (hm : PrimeList (ringChar k) m) (hM : 4 * Real.sqrt q < (modulus m : ℝ)) :
    pointCount hp C m hm = some (Nat.card (Point E k) : ℤ) := by
  letI := Fintype.ofFinite k
  exact countForPrimesCorrect hp C m hm hM _

theorem pointCountAuto_eq {k : Type u} [Field k] [Finite k] (hp : 3 < ringChar k)
    {E : Data k} {q : ℕ} (C : Labeling E q) (p : ℕ) (h : p = ringChar k) :
    pointCountAuto hp C p h = some (Nat.card (Point E k) : ℤ) := by
  letI := Fintype.ofFinite k
  obtain ⟨_, he⟩ := automaticCountCorrect hp C p h (primeSearchTerminates p q)
  exact he

end JointGeometry.ShortWeierstrass.PointCount
