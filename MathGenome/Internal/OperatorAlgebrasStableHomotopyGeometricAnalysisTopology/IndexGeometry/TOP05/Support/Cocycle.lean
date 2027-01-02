import Mathlib.Algebra.EuclideanDomain.Int
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Cocycle
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PrincipalIdealDomain
open Finset

namespace IndexGeometry.TOP05.Lazard
universe u
variable {A : Type u} [AddCommGroup A]

theorem gcdChoose_conditional : gcdChooseType := by
  intro i hi
  unfold d
  split
  · exact Choose.gcd_choose_eq_minFac_of_isPrimePow ‹_›
  · exact Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega) ‹_›

private def q (i k : ℕ) := (i+1).choose k / d i

private lemma dpos (i : ℕ) : 0 < d i := by
  unfold d
  split
  · exact Nat.minFac_pos _
  · exact Nat.one_pos

private lemma dq {i k : ℕ} (hi : 0 < i) (hk : 0 < k) (h : k < i+1) :
    d i * q i k = (i+1).choose k := by
  apply Nat.mul_div_cancel'
  rw [← gcdChoose_conditional i hi]
  exact gcd_dvd (mem_Icc.mpr ⟨hk, by omega⟩)

private lemma standard {i : ℕ} (hi : 0 < i) (x : A) :
    IsCocycle (i+1) (fun k => q i k • x) := by
  constructor
  · intro k hk h
    simp only [q, Nat.choose_symm h.le]
  intro a b ha hab hb
  rw [← mul_smul, ← mul_smul]
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (dpos i)
  rw [mul_comm (b.choose a), mul_comm ((i+1-a).choose (b-a)), ← mul_assoc, ← mul_assoc,
    dq hi (by omega) hb, dq hi ha (by omega), Nat.choose_mul hab.le]

private lemma castGcd (s : Finset ℕ) (f : ℕ → ℕ) :
    s.gcd (fun k => (f k : ℤ)) = ↑(s.gcd f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [gcd_insert, gcd_insert, ih, ← Int.coe_gcd, Int.gcd_eq_natAbs,
      Int.natAbs_natCast, Int.natAbs_natCast, gcd_eq_nat_gcd]

private lemma primitive {i : ℕ} (hi : 0 < i) :
    ∃ w : ℕ → ℤ, ∑ k ∈ Icc 1 i, (q i k : ℤ) * w k = 1 := by
  have h : (Icc 1 i).gcd (q i) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (dpos i)
    rw [mul_one]
    simpa only [Finset.gcd_mul_left, normalize_eq] using
      ((gcd_congr (s₁ := Icc 1 i) (f := fun k => d i * q i k)
        (g := Nat.choose (i+1)) rfl fun k hk =>
          dq hi (mem_Icc.mp hk).1 (Nat.lt_succ_of_le (mem_Icc.mp hk).2)).trans
        (gcdChoose_conditional i hi))
  obtain ⟨w, hw⟩ := (Icc 1 i).gcd_eq_sum_mul (fun k => (q i k : ℤ))
  exact ⟨w, hw.symm.trans (by rw [castGcd, h, Nat.cast_one])⟩

private def First (n : ℕ) (c : ℕ → A) (k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ c k ≠ 0 ∧ ∀ j, 0 < j → j < k → c j = 0

private lemma firstExists {n : ℕ} {c : ℕ → A}
    (h : ∃ j, 0 < j ∧ j < n ∧ c j ≠ 0) : ∃ k, First n c k := by
  classical
  obtain ⟨hk, hn, hc⟩ := Nat.find_spec h
  refine ⟨Nat.find h, hk, hn, hc, fun j hj hjk => ?_⟩
  by_contra he
  exact Nat.find_min h hjk ⟨hj, hjk.trans hn, he⟩

/-- Two nonzero cocycles killed by the same prime have the same leading index. -/
private lemma firstNotLt {n p k l : ℕ} [Fact p.Prime] {c e : ℕ → A}
    (hc : IsCocycle n c) (he : IsCocycle n e)
    (fk : First n c k) (fl : First n e l)
    (pc : ∀ j, 0 < j → j < n → p • c j = 0) (pe : p • e l = 0) (h : k < l) : False := by
  obtain ⟨hk, hkn, ck, _⟩ := fk
  obtain ⟨hl, hln, el, low⟩ := fl
  have transfer (m : ℕ) (hm : m • e l = 0) : m • c k = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_eq_prime (pc k hk hkn) ck]
    rwa [← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_eq_prime pe el] at hm
  have half : l ≤ n-l := by
    by_contra! h'
    exact el ((he.1 l hl hln).trans (low _ (by omega) h'))
  have kill (j : ℕ) (hj : 0 < j) (hjl : j < l) : (n-l).choose j • c k = 0 := by
    apply transfer
    rw [he.1 l hl hln, he.2 j (n-l) hj (by omega) (by omega), low j hj hjl, smul_zero]
  have hz : (n-k).choose (l-k) • c k = 0 := by
    rw [← hc.2 k l hk h hln]
    have hd : p ∣ l.choose k := by
      rw [← addOrderOf_eq_prime pe el, addOrderOf_dvd_iff_nsmul_eq_zero,
        he.2 k l hk h hln, low k hk h, smul_zero]
    obtain ⟨m, hm⟩ := hd
    rw [hm, mul_comm, mul_smul, pc l hl hln, smul_zero]
  -- Vandermonde leaves just the term with j = 0, hence c k = 0.
  rw [show n-k = (n-l)+(l-k) by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_smul] at hz
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))] at hz
  · exact ck (by simpa using hz)
  · intro j hj hj0
    simp only [mem_range] at hj
    rw [mul_comm, mul_smul, kill j (by omega) (by omega), smul_zero]

private lemma scaleCocycle {n : ℕ} {c : ℕ → A} (h : IsCocycle n c) (m : ℕ) :
    IsCocycle n (fun k => m • c k) := by
  refine ⟨fun k hk hn => congrArg (m • ·) (h.1 k hk hn), ?_⟩
  intro a b ha hab hb
  rw [smul_comm _ m, h.2 a b ha hab hb, smul_comm]

private lemma subCocycle {n : ℕ} {c e : ℕ → A} (h : IsCocycle n c) (g : IsCocycle n e) :
    IsCocycle n (fun k => c k - e k) := by
  constructor
  · intro k hk hn
    dsimp only
    rw [h.1 k hk hn, g.1 k hk hn]
  intro a b ha hab hb
  rw [smul_sub, smul_sub, h.2 a b ha hab hb, g.2 a b ha hab hb]

private def extract (i : ℕ) (w : ℕ → ℤ) (c : ℕ → A) : A :=
  ∑ k ∈ Icc 1 i, w k • c k

variable {i : ℕ} {w : ℕ → ℤ}

private lemma extractScale (i : ℕ) (w : ℕ → ℤ) (c : ℕ → A) (m : ℕ) :
    extract i w (fun k => m • c k) = m • extract i w c := by
  unfold extract
  rw [smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

private lemma recover (hw : ∑ k ∈ Icc 1 i, (q i k : ℤ) * w k = 1)
    (x : A) : extract i w (fun k => q i k • x) = x := by
  have h := congrArg (fun z : ℤ => z • x) hw
  simp only [sum_smul, mul_smul, natCast_zsmul, one_smul] at h
  exact (sum_congr rfl fun k (_ : k ∈ Icc 1 i) => smul_comm (w k) (q i k) x).trans h

/-- If c starts at k, compare it with e = q • c k. Both start at k.
Then q k • c - e vanishes through k, but its extraction is -c k,
so it would have to start strictly later, contradicting firstNotLt. -/
private lemma primeKernel (hi : 0 < i)
    (hw : ∑ k ∈ Icc 1 i, (q i k : ℤ) * w k = 1)
    {p : ℕ} [Fact p.Prime] {c : ℕ → A} (hc : IsCocycle (i+1) c)
    (h0 : extract i w c = 0) (pc : ∀ j, 0 < j → j < i+1 → p • c j = 0) :
    ∀ j, 0 < j → j < i+1 → c j = 0 := by
  by_contra! h
  obtain ⟨k, fk⟩ := firstExists h
  let e := fun j => q i j • c k
  have he : IsCocycle (i+1) e := standard hi _
  have pe (j : ℕ) : p • e j = 0 := by
    unfold e
    rw [smul_comm, pc k fk.1 fk.2.1, smul_zero]
  have ee : extract i w e = c k := recover hw _
  have existsFirst (f : ℕ → A) (hf : extract i w f ≠ 0) : ∃ j, First (i+1) f j := by
    apply firstExists
    by_contra! hz
    apply hf
    apply sum_eq_zero
    intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    rw [hz j a (by omega), smul_zero]
  obtain ⟨l, fl⟩ := existsFirst e (ee ▸ fk.2.2.1)
  have eq : k = l := le_antisymm
    (le_of_not_gt (firstNotLt he hc fl fk (fun j _ _ => pe j) (pc k fk.1 fk.2.1)))
    (le_of_not_gt (firstNotLt hc he fk fl pc (pe l)))
  subst l
  let f := fun j => q i k • c j - e j
  have hf : IsCocycle (i+1) f := subCocycle (scaleCocycle hc _) he
  have ef : extract i w f ≠ 0 := by
    change extract i w (fun j => q i k • c j - e j) ≠ 0
    have hs : extract i w (fun j => q i k • c j - e j) =
        extract i w (fun j => q i k • c j) - extract i w e := by
      simp only [extract, smul_sub, sum_sub_distrib]
    rw [hs, extractScale, h0, smul_zero, ee, zero_sub]
    exact neg_ne_zero.mpr fk.2.2.1
  obtain ⟨j, fj⟩ := existsFirst f ef
  have pf : p • f j = 0 := by
    unfold f
    rw [smul_sub, pe, smul_comm, pc j fj.1 fj.2.1, smul_zero, sub_zero]
  apply firstNotLt hc hf fk fj pc pf
  by_contra! hj
  apply fj.2.2.1
  rcases hj.eq_or_lt with heq | hlt
  · subst j
    exact sub_self _
  · unfold f
    rw [fk.2.2.2 j fj.1 hlt, fl.2.2.2 j fj.1 hlt, smul_zero, sub_zero]

private lemma torsionKernel (hi : 0 < i)
    (hw : ∑ k ∈ Icc 1 i, (q i k : ℤ) * w k = 1)
    (m : ℕ) (hm : 0 < m) {c : ℕ → A} (hc : IsCocycle (i+1) c)
    (h0 : extract i w c = 0) (mc : ∀ j, 0 < j → j < i+1 → m • c j = 0) :
    ∀ j, 0 < j → j < i+1 → c j = 0 := by
  induction m using Nat.strong_induction_on generalizing c with
  | h m ih =>
    by_cases h1 : m = 1
    · simpa [h1] using mc
    obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd h1
    have : Fact p.Prime := ⟨hp⟩
    have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hm : 0 < p * t)
    have hlt : t < m := by
      rw [ht]
      exact (one_mul t).symm.le.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt ht0)
    apply primeKernel (p := p) hi hw hc h0
    apply ih t hlt ht0 (scaleCocycle hc p)
    · rw [extractScale, h0, smul_zero]
    · intro j hj hjn
      rw [← mul_smul, mul_comm, ← ht, mc j hj hjn]

/-- Multiplying by a common factorial clears every interior index in
the cocycle equations with first exponent one. -/
private lemma kernel (hi : 0 < i)
    (hw : ∑ k ∈ Icc 1 i, (q i k : ℤ) * w k = 1)
    {c : ℕ → A} (hc : IsCocycle (i+1) c) (h0 : extract i w c = 0) :
    ∀ j, 0 < j → j < i+1 → c j = 0 := by
  have hq : 0 < q i 1 := by
    have hh := dq hi (k := 1) (by omega) (by omega)
    rw [Nat.choose_one_right] at hh
    exact Nat.pos_of_mul_pos_left (hh.symm ▸ Nat.succ_pos i : 0 < d i * q i 1)
  let M := i.factorial
  have proportional (j : ℕ) (hj : 0 < j) (hjn : j < i+1) :
      (M * q i 1) • c j = q i j • (M • c 1) := by
    rw [mul_smul, ← smul_comm M]
    by_cases he : j = 1
    · subst j
      rfl
    obtain ⟨b, hb⟩ := Nat.dvd_factorial hj (show j ≤ i by omega)
    have h := hc.2 1 j (by omega) (by omega) hjn
    have g := (standard hi (c 1)).2 1 j (by omega) (by omega) hjn
    rw [Nat.choose_one_right] at h g
    unfold M
    rw [hb, mul_comm j, mul_smul, mul_smul, smul_comm j (q i 1), h, g, smul_comm (q i 1)]
  have zero : M • c 1 = 0 := by
    calc
      M • c 1 = extract i w (fun j => q i j • (M • c 1)) := (recover hw _).symm
      _ = extract i w (fun j => (M * q i 1) • c j) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨a,b⟩ := mem_Icc.mp hj
        dsimp only
        rw [proportional j a (by omega)]
      _ = 0 := by rw [extractScale, h0, smul_zero]
  apply torsionKernel hi hw (M * q i 1) (Nat.mul_pos (Nat.factorial_pos _) hq) hc h0
  intro j hj hjn
  rw [proportional j hj hjn, zero, smul_zero]

theorem cocycle_conditional : cocycleType.{u} := by
  intro A inst i hi c
  obtain ⟨w, hw⟩ := primitive hi
  have unique (x : A) (hx : ∀ k, 0 < k → k < i+1 → c k = q i k • x) :
      x = extract i w c := by
    calc
      x = extract i w (fun k => q i k • x) := (recover hw _).symm
      _ = extract i w c := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨a,b⟩ := mem_Icc.mp hj
        rw [hx j a (by omega)]
  constructor
  · intro hc
    refine ⟨extract i w c, ?_, unique⟩
    let x := extract i w c
    have h0 : extract i w (fun k => c k - q i k • x) = 0 := by
      have h := recover hw x
      unfold extract at h ⊢
      simp only [smul_sub, sum_sub_distrib, h]
      exact sub_self _
    intro k hk hkn
    exact sub_eq_zero.mp (kernel hi hw (subCocycle hc (standard hi x)) h0 k hk hkn)
  · rintro ⟨x, hx, _⟩
    have hs := standard hi x
    constructor
    · intro k hk hkn
      rw [hx k hk hkn, hx (i+1-k) (by omega) (by omega)]
      exact hs.1 k hk hkn
    · intro a b ha hab hb
      rw [hx b (by omega) hb, hx a ha (by omega)]
      exact hs.2 a b ha hab hb

end IndexGeometry.TOP05.Lazard

universe v8_closure_2d99fa792396651d_u0
theorem _root_.«IndexGeometry».«TOP05».«Lazard».«cocycle» : _root_.«IndexGeometry».«TOP05».«Lazard».«cocycleType».{v8_closure_2d99fa792396651d_u0} :=
  @_root_.«IndexGeometry».«TOP05».«Lazard».«cocycle_conditional».{v8_closure_2d99fa792396651d_u0}
theorem _root_.«IndexGeometry».«TOP05».«Lazard».«gcdChoose» : _root_.«IndexGeometry».«TOP05».«Lazard».«gcdChooseType» :=
  @_root_.«IndexGeometry».«TOP05».«Lazard».«gcdChoose_conditional»
