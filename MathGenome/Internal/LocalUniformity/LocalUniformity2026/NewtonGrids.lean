import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.NewtonGrids
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open scoped BigOperators
open Polynomial LocalUniformity.NewtonGridSpec

namespace LocalUniformity.NewtonGrids

noncomputable section

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

private theorem eval_succ (d : ℕ) (c : ℕ → V) (t : ℝ) :
    evalCoefficients (d + 1) c t = evalCoefficients d c t + t ^ (d + 1) • c (d + 1) := by
  exact Finset.sum_range_succ _ _

private theorem eval_sub_coeff (d : ℕ) (c e : ℕ → V) (t : ℝ) :
    evalCoefficients d (fun j => c j - e j) t =
      evalCoefficients d c t - evalCoefficients d e t := by
  simp [evalCoefficients, smul_sub, Finset.sum_sub_distrib]

private theorem eval_add_coeff (d : ℕ) (c e : ℕ → V) (t : ℝ) :
    evalCoefficients d (fun j => c j + e j) t =
      evalCoefficients d c t + evalCoefficients d e t := by
  simp [evalCoefficients, smul_add, Finset.sum_add_distrib]

private def binomialCoeff (s : ℝ) (d j : ℕ) : ℝ :=
  (d.factorial : ℝ)⁻¹ * (descPochhammer ℝ d).coeff j * s ^ j

private theorem binomialCoeff_top (s : ℝ) (d : ℕ) :
    binomialCoeff s d d = (d.factorial : ℝ)⁻¹ * s ^ d := by
  have h := (monic_descPochhammer (R := ℝ) d).coeff_natDegree
  rw [descPochhammer_natDegree] at h
  simp [binomialCoeff, h]

private theorem binomialCoeff_eval (s t : ℝ) (d : ℕ) (v : V) :
    evalCoefficients d (fun j => binomialCoeff s d j • v) t =
      Ring.choose (s * t) d • v := by
  have hm : (descPochhammer ℤ d).map (Int.castRingHom ℝ) = descPochhammer ℝ d :=
    descPochhammer_map _ _
  rw [Ring.choose_eq_smul, ← eval₂_smulOneHom_eq_smeval, show
    (RingHom.smulOneHom : ℤ →+* ℝ) = Int.castRingHom ℝ from RingHom.ext_int _ _,
    ← eval_map, hm, eval_eq_sum_range, descPochhammer_natDegree, smul_eq_mul, Finset.mul_sum,
    Finset.sum_smul]
  unfold evalCoefficients
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  congr 1
  simp only [binomialCoeff, mul_pow]
  ring

private theorem degree_weaken (d : ℕ) {P : ℝ → V}
    (hP : HasDegreeAtMost d P) : HasDegreeAtMost (d + 1) P := by
  obtain ⟨c, hc⟩ := hP
  refine ⟨Function.update c (d + 1) 0, fun t => ?_⟩
  rw [hc, eval_succ, Function.update_self, smul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (by have := Finset.mem_range.mp hj; omega)]

private theorem degree_add (d : ℕ) {P Q : ℝ → V}
    (hP : HasDegreeAtMost d P) (hQ : HasDegreeAtMost d Q) :
    HasDegreeAtMost d (fun t => P t + Q t) := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨e, he⟩ := hQ
  exact ⟨fun j => c j + e j, fun t => by dsimp; rw [hc, he, eval_add_coeff]⟩

private theorem degree_drop (d : ℕ) (c e : ℕ → V) (h : c (d + 1) = e (d + 1)) (t : ℝ) :
    evalCoefficients (d + 1) c t - evalCoefficients (d + 1) e t =
      evalCoefficients d (fun j => c j - e j) t := by
  rw [eval_succ, eval_succ, eval_sub_coeff, h]
  abel

private theorem choose_smul_mem (Λ : AddSubgroup V) (z : ℤ) (d : ℕ) {v : V} (h : v ∈ Λ) :
    Ring.choose (z : ℝ) d • v ∈ Λ := by
  have he : ((Ring.choose z d : ℤ) : ℝ) = Ring.choose (z : ℝ) d :=
    Ring.map_choose (Int.castRingHom ℝ) z d
  rw [← he]
  change ((Ring.choose z d : ℤ) : ℝ) • v ∈ Λ
  rw [Int.cast_smul_eq_zsmul]
  exact Λ.zsmul_mem h _

private theorem bezout_pow (a b d : ℕ) (hab : a.Coprime b) :
    ∃ u v : ℤ, (u : ℝ) * (a : ℝ) ^ d + (v : ℝ) * (b : ℝ) ^ d = 1 := by
  have h := Nat.gcd_eq_gcd_ab (a ^ d) (b ^ d)
  rw [(hab.pow d d).gcd_eq_one] at h
  refine ⟨(a ^ d).gcdA (b ^ d), (a ^ d).gcdB (b ^ d), ?_⟩
  have hr := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at hr
  linarith only [hr]

/-- The last Newton coefficient is the leading ordinary coefficient times `d! r^d`. -/
private theorem newton_coefficients (d : ℕ) (c : ℕ → V) (r : ℝ) (hr : r ≠ 0) :
    ∃ n : ℕ → V, n d = ((d.factorial : ℝ) * r ^ d) • c d ∧
      ∀ t, evalCoefficients d c t =
        ∑ j ∈ Finset.range (d + 1), Ring.choose (t / r) j • n j := by
  induction d generalizing c with
  | zero =>
      exact ⟨c, by simp, fun t => by simp [evalCoefficients]⟩
  | succ d ih =>
      let v := (((d + 1).factorial : ℝ) * r ^ (d + 1)) • c (d + 1)
      let e := fun j => binomialCoeff r⁻¹ (d + 1) j • v
      have he : c (d + 1) = e (d + 1) := by
        dsimp [e, v]
        rw [binomialCoeff_top, smul_smul]
        have hf : (((d + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
        have hm : (↑(d + 1).factorial : ℝ)⁻¹ * (r⁻¹) ^ (d + 1) *
            (↑(d + 1).factorial * r ^ (d + 1)) = 1 := by
          rw [inv_pow]
          field_simp
        rw [hm, one_smul]
      obtain ⟨n, _, hn⟩ := ih (fun j => c j - e j)
      refine ⟨Function.update n (d + 1) v, Function.update_self .., fun t => ?_⟩
      rw [Finset.sum_range_succ, Function.update_self]
      have hs : (∑ j ∈ Finset.range (d + 1), Ring.choose (t / r) j •
          Function.update n (d + 1) v j) =
          ∑ j ∈ Finset.range (d + 1), Ring.choose (t / r) j • n j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (by have := Finset.mem_range.mp hj; omega)]
      rw [hs, ← hn, ← degree_drop d c e he, show evalCoefficients (d + 1) e t =
        Ring.choose (t / r) (d + 1) • v by
          rw [binomialCoeff_eval, div_eq_mul_inv, mul_comm]]
      abel

private theorem expansion_samples (Λ : AddSubgroup V) (d : ℕ) (r : ℝ) {P : ℝ → V}
    {c : ℕ → V} (hP : ∀ t, P t = ∑ j ∈ Finset.range (d + 1), Ring.choose (t / r) j • c j)
    (hr : r ≠ 0) :
    (∀ j : ℕ, j ≤ d → P (r * j) ∈ Λ) ↔ ∀ j ≤ d, c j ∈ Λ := by
  constructor
  · intro hs k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hsum : (∑ j ∈ Finset.range (d + 1), Ring.choose (k : ℝ) j • c j) ∈ Λ := by
        have h := hs k hk
        rwa [hP, show r * (k : ℝ) / r = k by field_simp] at h
      have hsplit : (∑ j ∈ Finset.range (d + 1), Ring.choose (k : ℝ) j • c j) =
          c k + ∑ j ∈ (Finset.range (d + 1)).erase k, Ring.choose (k : ℝ) j • c j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : k < d + 1))]
        simp [Ring.choose_natCast]
      rw [hsplit] at hsum
      have hrest : (∑ j ∈ (Finset.range (d + 1)).erase k, Ring.choose (k : ℝ) j • c j) ∈ Λ := by
        apply Λ.sum_mem
        intro j hj
        have hjk := (Finset.mem_erase.mp hj).1
        by_cases hlt : j < k
        · exact_mod_cast choose_smul_mem Λ (k : ℤ) j (ih j hlt (by omega))
        · simp [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (show k < j by omega)]
      simpa using Λ.sub_mem hsum hrest
  · intro hc j hj
    rw [hP, show r * (j : ℝ) / r = j by field_simp]
    apply Λ.sum_mem
    intro i hi
    exact_mod_cast choose_smul_mem Λ (j : ℤ) i (hc i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private theorem expansion_grid (Λ : AddSubgroup V) (d : ℕ) (r : ℝ) {P : ℝ → V}
    {c : ℕ → V} (hP : ∀ t, P t = ∑ j ∈ Finset.range (d + 1), Ring.choose (t / r) j • c j)
    (hr : r ≠ 0) :
    GridValued Λ r P ↔ ∀ j ≤ d, c j ∈ Λ := by
  constructor
  · intro h
    apply (expansion_samples Λ d r hP hr).mp
    intro j _
    simpa using h (j : ℤ)
  · intro h z
    rw [hP, show r * (z : ℝ) / r = z by field_simp]
    exact Λ.sum_mem fun j hj =>
      choose_smul_mem Λ z j (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

theorem newtonExpansion_conditional : NewtonExpansion.{u} := by
  intro V _ _ Λ d r P hr hP
  obtain ⟨c, hc⟩ := hP
  obtain ⟨n, _, hn⟩ := newton_coefficients d c r hr
  have h : ∀ t, P t = _ := fun t => (hc t).trans (hn t)
  exact ⟨n, h, expansion_grid Λ d r h hr⟩

theorem firstSamples_conditional : FirstSamples.{u} := by
  intro V _ _ Λ d r P hr hP
  obtain ⟨n, hn, hg⟩ := newtonExpansion_conditional Λ d r P hr.ne' hP
  exact hg.trans (expansion_samples Λ d r hn hr.ne').symm

private theorem leading_mem (Λ : AddSubgroup V) (d : ℕ) (c : ℕ → V) (r : ℝ)
    (hr : r ≠ 0) (h : GridValued Λ r (evalCoefficients d c)) :
    ((d.factorial : ℝ) * r ^ d) • c d ∈ Λ := by
  obtain ⟨v, hv, hP⟩ := newton_coefficients d c r hr
  rw [← hv]
  exact (expansion_grid Λ d r hP hr).mp h d le_rfl

omit [Module ℝ V] in
private theorem grid_mono (Λ : AddSubgroup V) {P : ℝ → V} (r : ℝ) (k : ℕ)
    (h : GridValued Λ r P) : GridValued Λ (r * (k : ℝ)) P := by
  intro z
  simpa [mul_assoc] using h ((k : ℤ) * z)

private theorem coarse_grid (Λ : AddSubgroup V) (d a b : ℕ) (r : ℝ) (hr : r ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) (c : ℕ → V)
    (hA : GridValued Λ (r * a) (evalCoefficients d c))
    (hB : GridValued Λ (r * b) (evalCoefficients d c)) :
    GridValued Λ r (evalCoefficients d c) := by
  induction d generalizing c with
  | zero =>
      have h := hA 0
      intro z
      simpa [evalCoefficients] using h
  | succ d ih =>
      let k := d + 1
      let v := ((k.factorial : ℝ) * r ^ k) • c k
      have mem_scaled (p : ℕ) (hp : p ≠ 0)
          (h : GridValued Λ (r * p) (evalCoefficients k c)) :
          (p : ℝ) ^ k • v ∈ Λ := by
        have hrv : r * (p : ℝ) ≠ 0 := mul_ne_zero hr (by exact_mod_cast hp)
        simpa only [v, mul_pow, smul_smul, mul_left_comm ((p : ℝ) ^ k),
          mul_comm ((p : ℝ) ^ k) (r ^ k)] using leading_mem Λ k c (r * p) hrv h
      obtain ⟨u, w, huw⟩ := bezout_pow a b k hab
      have hv : v ∈ Λ := by
        have h := Λ.add_mem (Λ.zsmul_mem (mem_scaled a ha hA) u)
          (Λ.zsmul_mem (mem_scaled b hb hB) w)
        rwa [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
          smul_smul (u : ℝ) ((a : ℝ) ^ k) v, smul_smul (w : ℝ) ((b : ℝ) ^ k) v,
          ← add_smul, huw, one_smul] at h
      let e := fun j => binomialCoeff r⁻¹ k j • v
      have he : c k = e k := by
        dsimp [e, v]
        rw [binomialCoeff_top, smul_smul]
        have hf : (k.factorial : ℝ) ≠ 0 := by positivity
        have hm : (k.factorial : ℝ)⁻¹ * (r⁻¹) ^ k * (↑k.factorial * r ^ k) = 1 := by
          rw [inv_pow]
          field_simp
        rw [hm, one_smul]
      have heGrid : GridValued Λ r (evalCoefficients k e) := by
        intro z
        dsimp [e]
        rw [binomialCoeff_eval, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
        exact choose_smul_mem Λ z k hv
      have residual (s : ℝ) (hP : GridValued Λ s (evalCoefficients k c))
          (hE : GridValued Λ s (evalCoefficients k e)) :
          GridValued Λ s (evalCoefficients d (fun j => c j - e j)) := by
        intro z
        rw [← degree_drop d c e he]
        exact Λ.sub_mem (hP z) (hE z)
      have h := ih (fun j => c j - e j)
        (residual _ hA (grid_mono Λ r a heGrid))
        (residual _ hB (grid_mono Λ r b heGrid))
      intro z
      have hz := Λ.add_mem (h z) (heGrid z)
      rwa [← degree_drop d c e he, sub_add_cancel] at hz

theorem gcdGrid_conditional : GcdGrid.{u} := by
  intro V _ _ Λ d m n P hm hn hP
  let g := m.gcd n
  let a := m / g
  let b := n / g
  have hma : m = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hnb : n = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have hm' : (m : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast hma
  have hn' : (n : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hnb
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have ha : 0 < a := Nat.div_gcd_pos_of_pos_left n hm
  have hb : 0 < b := Nat.div_gcd_pos_of_pos_right m hn
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · intro h
    rw [hm', hn']
    exact ⟨grid_mono Λ _ a h, grid_mono Λ _ b h⟩
  · rintro ⟨hA, hB⟩
    obtain ⟨c, hc⟩ := hP
    have hPc : P = evalCoefficients d c := funext hc
    rw [hPc, hm'] at hA
    rw [hPc, hn'] at hB
    rw [hPc]
    exact coarse_grid Λ d a b (g : ℝ) (by positivity) ha.ne' hb.ne' hab c hA hB

private theorem reciprocal_split (Λ : AddSubgroup V) (d a b : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) (c : ℕ → V)
    (h : GridValued Λ 1 (evalCoefficients d c)) :
    ∃ Q R : ℝ → V, HasDegreeAtMost d Q ∧ HasDegreeAtMost d R ∧
      GridValued Λ (a : ℝ)⁻¹ Q ∧ GridValued Λ (b : ℝ)⁻¹ R ∧
      ∀ t, evalCoefficients d c t = Q t + R t := by
  induction d generalizing c with
  | zero =>
      use evalCoefficients 0 c, fun _ => 0
      refine ⟨⟨c, fun _ => rfl⟩, ⟨fun _ => 0, by simp [evalCoefficients]⟩, ?_, ?_, by simp⟩
      · intro z
        simpa [evalCoefficients] using h 0
      · intro z
        exact Λ.zero_mem
  | succ d ih =>
      let k := d + 1
      let v := (k.factorial : ℝ) • c k
      have hv : v ∈ Λ := by
        simpa [v] using leading_mem Λ k c 1 one_ne_zero h
      obtain ⟨u, w, huw⟩ := bezout_pow a b k hab
      let ea := fun j => binomialCoeff a k j • (u • v)
      let eb := fun j => binomialCoeff b k j • (w • v)
      have htop : c k = ea k + eb k := by
        have hf : (k.factorial : ℝ) ≠ 0 := by positivity
        dsimp [ea, eb, v]
        simp only [binomialCoeff_top, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← add_smul]
        have hs : (k.factorial : ℝ)⁻¹ * (a : ℝ) ^ k * ((u : ℝ) * k.factorial) +
            (k.factorial : ℝ)⁻¹ * (b : ℝ) ^ k * ((w : ℝ) * k.factorial) = 1 := by
          have hEq : (↑k.factorial : ℝ)⁻¹ * ↑k.factorial = 1 := inv_mul_cancel₀ hf
          calc
            _ = ((↑k.factorial : ℝ)⁻¹ * ↑k.factorial) *
                ((u : ℝ) * (a : ℝ) ^ k + (w : ℝ) * (b : ℝ) ^ k) := by ring
            _ = 1 := by rw [hEq, huw, one_mul]
        rw [hs, one_smul]
      have mem_fine (p : ℕ) (hp : p ≠ 0) (z : ℤ) :
          GridValued Λ (p : ℝ)⁻¹
            (evalCoefficients k (fun j => binomialCoeff (p : ℝ) k j • (z • v))) := by
        intro l
        rw [binomialCoeff_eval, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hp), one_mul]
        exact choose_smul_mem Λ l k (Λ.zsmul_mem hv z)
      have hA := mem_fine a ha u
      have hB := mem_fine b hb w
      have fine_to_unit (p : ℕ) (hp : p ≠ 0) (F : ℝ → V)
          (hF : GridValued Λ (p : ℝ)⁻¹ F) : GridValued Λ 1 F := by
        simpa only [inv_mul_cancel₀ (show (p : ℝ) ≠ 0 by exact_mod_cast hp)]
          using grid_mono Λ (p : ℝ)⁻¹ p hF
      have hrest : GridValued Λ 1 (evalCoefficients d (fun j => c j - (ea j + eb j))) := by
        intro z
        rw [← degree_drop d c (fun j => ea j + eb j) htop, eval_add_coeff]
        exact Λ.sub_mem (h z) (Λ.add_mem (fine_to_unit a ha _ hA z) (fine_to_unit b hb _ hB z))
      obtain ⟨Q, R, hQ, hR, hQa, hRb, hQR⟩ := ih _ hrest
      refine ⟨fun t => Q t + evalCoefficients k ea t, fun t => R t + evalCoefficients k eb t,
        degree_add k (degree_weaken d hQ) ⟨ea, fun _ => rfl⟩,
        degree_add k (degree_weaken d hR) ⟨eb, fun _ => rfl⟩,
        fun z => Λ.add_mem (hQa z) (hA z), fun z => Λ.add_mem (hRb z) (hB z), fun t => ?_⟩
      have ht := hQR t
      rw [← degree_drop d c (fun j => ea j + eb j) htop, eval_add_coeff] at ht
      rw [sub_eq_iff_eq_add] at ht
      rw [ht]
      dsimp [k]
      abel

theorem reciprocalGrids_conditional : ReciprocalGrids.{u} := by
  intro V _ _ Λ d a b P ha hb hab hP
  constructor
  · obtain ⟨c, hc⟩ := hP
    rw [show P = evalCoefficients d c from funext hc]
    exact reciprocal_split Λ d a b ha.ne' hb.ne' hab c
  · rintro ⟨Q, R, _, _, hQ, hR, hPQR⟩ z
    rw [hPQR]
    have hA := grid_mono Λ (a : ℝ)⁻¹ a hQ
    have hB := grid_mono Λ (b : ℝ)⁻¹ b hR
    rw [inv_mul_cancel₀ (by positivity : (a : ℝ) ≠ 0)] at hA
    rw [inv_mul_cancel₀ (by positivity : (b : ℝ) ≠ 0)] at hB
    exact Λ.add_mem (hA z) (hB z)

private def scalarPolynomial (d : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1), monomial j (c j)

private theorem scalarPolynomial_eval (d : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (scalarPolynomial d c).eval t = evalCoefficients d c t := by
  simp [scalarPolynomial, evalCoefficients, eval_finsetSum, smul_eq_mul, mul_comm]

private theorem scalarPolynomial_degree (d : ℕ) (c : ℕ → ℝ) :
    (scalarPolynomial d c).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le (m := j) (c j)).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private theorem scalarPolynomial_coeff (d : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    (scalarPolynomial d c).coeff j = if j ≤ d then c j else 0 := by
  classical
  simp only [scalarPolynomial, finsetSum_coeff, coeff_monomial]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro k _ h
      simp [h]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    simp [show k ≠ j by omega]

private theorem mem_integerLattice (x : ℝ) :
    x ∈ integerLattice ↔ ∃ z : ℤ, (z : ℝ) = x := Iff.rfl

private theorem cleared_binomialCoeff (q d k j : ℕ) (hq : q ≠ 0) (hk : k ≤ d) (hj : j ≤ k) :
    (q : ℝ) ^ d * (d.factorial : ℝ) * binomialCoeff (q : ℝ)⁻¹ k j ∈ integerLattice := by
  obtain ⟨l, hl⟩ := Nat.factorial_dvd_factorial hk
  have hqi : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hki : (k.factorial : ℝ) ≠ 0 := by positivity
  have hfac : (d.factorial : ℝ) = (k.factorial : ℝ) * (l : ℝ) := by exact_mod_cast hl
  refine (mem_integerLattice _).2 ⟨(q : ℤ) ^ (d-j) * (l : ℤ) * (descPochhammer ℤ k).coeff j, ?_⟩
  have hc := congrArg (fun p : ℝ[X] => p.coeff j)
    (descPochhammer_map (Int.castRingHom ℝ) k)
  rw [coeff_map] at hc
  change (((descPochhammer ℤ k).coeff j : ℤ) : ℝ) = _ at hc
  push_cast
  rw [hc, binomialCoeff, inv_pow, hfac, ← Nat.sub_add_cancel (hj.trans hk), pow_add]
  -- Restore the exponent of the explicit integer witness.
  rw [show (d - j + j - j) = d - j by omega]
  field_simp

private theorem scalar_coefficient_denominator (d q : ℕ) (c : ℕ → ℝ) (hq : q ≠ 0)
    (hc : GridValued integerLattice (q : ℝ) (evalCoefficients d c)) (j : ℕ) (hj : j ≤ d) :
    (q : ℝ) ^ d * (d.factorial : ℝ) * c j ∈ integerLattice := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨n, _, hn⟩ := newton_coefficients d c (q : ℝ) hqr
  have hni := (expansion_grid integerLattice d (q : ℝ) hn hqr).mp hc
  let term := fun k => scalarPolynomial k (fun i => binomialCoeff (q : ℝ)⁻¹ k i * n k)
  have hpol : scalarPolynomial d c = ∑ k ∈ Finset.range (d + 1), term k := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    simp only [Set.mem_ofPred_eq, eval_finsetSum, scalarPolynomial_eval, term]
    rw [hn]
    apply Finset.sum_congr rfl
    intro k _
    rw [div_eq_mul_inv, mul_comm t]
    exact (binomialCoeff_eval (q : ℝ)⁻¹ t k (n k)).symm
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff j) hpol
  simp only [scalarPolynomial_coeff, ite_eq_left hj, finsetSum_coeff, term] at hcoeff
  rw [hcoeff, Finset.mul_sum]
  apply integerLattice.sum_mem
  intro k hk
  by_cases hjk : j ≤ k
  · rw [ite_eq_left hjk, ← mul_assoc]
    obtain ⟨v, hv⟩ := (mem_integerLattice _).mp
      (cleared_binomialCoeff q d k j hq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hjk)
    obtain ⟨w, hw⟩ := (mem_integerLattice _).mp (hni k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    exact (mem_integerLattice _).mpr ⟨v*w, by push_cast; rw [hv, hw]⟩
  · rw [ite_eq_right hjk, mul_zero]
    exact integerLattice.zero_mem

theorem coefficientDenominators_conditional : CoefficientDenominators := by
  intro d s b q c _ hq hc j hj i
  let e := fun k => (b : ℝ) * c k i
  have he : GridValued integerLattice (q : ℝ) (evalCoefficients d e) := by
    intro z
    have hz := hc z i
    convert hz using 1
    simp only [e, evalCoefficients, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hh := scalar_coefficient_denominator d q e hq.ne' he j hj
  convert hh using 1
  push_cast
  dsimp [e]
  ring

private theorem eval_horner (d : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    evalCoefficients (d + 1) c t = c 0 + t * evalCoefficients d (fun j => c (j + 1)) t := by
  simp only [evalCoefficients, smul_eq_mul, Finset.sum_range_succ' _ (d + 1),
    pow_zero, one_mul, Finset.mul_sum]
  rw [add_comm]
  apply congrArg (c 0 + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ']
  ring

/-- Horner's rule gives both estimates on the half-unit interval by induction. -/
private theorem eval_bounds (d : ℕ) (c : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ j ≤ d, |c j| ≤ A) (s t : ℝ) (hs : |s| ≤ 1/2) (ht : |t| ≤ 1/2) :
    |evalCoefficients d c s| ≤ 2*A ∧
      |evalCoefficients d c s - evalCoefficients d c t| ≤ 4*A*|s-t| := by
  induction d generalizing c with
  | zero =>
      have h := hc 0 le_rfl
      simp only [evalCoefficients, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
        pow_zero, one_smul, sub_self, abs_zero]
      exact ⟨by linarith, by positivity⟩
  | succ d ih =>
      obtain ⟨hu, huv⟩ := ih (fun j => c (j+1)) (fun j hj => hc (j+1) (by omega))
      let U := evalCoefficients d (fun j => c (j+1)) s
      let W := evalCoefficients d (fun j => c (j+1)) t
      constructor
      · rw [eval_horner]
        change |c 0 + s * U| ≤ 2*A
        calc
          _ ≤ |c 0| + |s| * |U| := by simpa [abs_mul] using abs_add_le (c 0) (s * U)
          _ ≤ A + (1/2)* (2*A) := by
            exact add_le_add (hc 0 (Nat.zero_le _))
              (mul_le_mul hs hu (abs_nonneg _) (by norm_num))
          _ = _ := by ring
      · rw [eval_horner, eval_horner]
        change |(c 0 + s*U) - (c 0 + t*W)| ≤ _
        rw [show (c 0 + s*U) - (c 0 + t*W) = (s-t)*U + t*(U-W) by ring]
        calc
          _ ≤ |s-t| * |U| + |t| * |U-W| := by
            simpa [abs_mul] using abs_add_le ((s-t)*U) (t*(U-W))
          _ ≤ |s-t| * (2*A) + (1/2)*(4*A*|s-t|) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
              (mul_le_mul ht huv (abs_nonneg _) (by norm_num))
          _ = _ := by ring

private theorem integerLattice_eq_of_abs_sub_lt_one {y z : ℝ}
    (hy : y ∈ integerLattice) (hz : z ∈ integerLattice) (h : |y-z| < 1) : y = z := by
  obtain ⟨i, rfl⟩ := (mem_integerLattice _).mp hy
  obtain ⟨j, rfl⟩ := (mem_integerLattice _).mp hz
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hl' : (-1 : ℤ) < i - j := by exact_mod_cast hl
  have hu' : i - j < (1 : ℤ) := by exact_mod_cast hu
  rw [show i = j by omega]

theorem errorRigidity_conditional : ErrorRigidity := by
  intro d m n x h A f Em En Rm Rn hm hn hA hh _ _ _ hRm _ hfm hfn hgm hgn hEm hEn
  let L : ℝ := m.lcm n
  have hL : 0 < L := by
    dsimp [L]
    exact_mod_cast Nat.lcm_pos hm hn
  have h16 : 16*A*L ≤ h :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith : 0 ≤ A)) hL.le).trans hh
  have hcount : ((d : ℝ) + 1) * L ≤ h := by
    calc
      _ ≤ ((d : ℝ) + 3) * L := mul_le_mul_of_nonneg_right (by linarith) hL.le
      _ ≤ ((d : ℝ) + 3) * A * L :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hA) hL.le
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith : 0 ≤ A)) hL.le).trans hh
  have hhpos : 0 < h := lt_of_lt_of_le (by positivity) hcount
  let D := fun t => Em t - En t
  have hD (t : ℝ) : D t = Rn t - Rm t := by
    have he := (hfm t).symm.trans (hfn t)
    dsimp [D]
    linarith
  have hCommon : GridValued integerLattice L D := by
    obtain ⟨a, ha⟩ := Nat.dvd_lcm_left m n
    obtain ⟨b, hb⟩ := Nat.dvd_lcm_right m n
    have hla : L = (m : ℝ) * (a : ℝ) := by
      dsimp [L]
      exact_mod_cast ha
    have hlb : L = (n : ℝ) * (b : ℝ) := by
      dsimp [L]
      exact_mod_cast hb
    intro z
    rw [hD]
    refine integerLattice.sub_mem ?_ ?_
    · rw [hlb]
      exact grid_mono integerLattice _ b hgn z
    · rw [hla]
      exact grid_mono integerLattice _ a hgm z
  obtain ⟨c, hc, hcb⟩ := hEm
  obtain ⟨e, he, heb⟩ := hEn
  let k₀ : ℤ := ⌈(x - h/2) / L⌉
  let s := fun j : ℕ => (L * ((k₀ + (j : ℤ) : ℤ) : ℝ) - x) / h
  have hs (j : ℕ) : s j = (L * ((k₀ : ℝ) + (j : ℝ)) - x) / h := by
    dsimp [s]
    push_cast
    rfl
  have hleft : x - h/2 ≤ L * (k₀ : ℝ) := by
    have hz : (x - h/2) / L ≤ (k₀ : ℝ) := Int.le_ceil _
    simpa [mul_comm] using (div_le_iff₀ hL).mp hz
  have hright : L * (k₀ : ℝ) < x - h/2 + L := by
    have hz : (k₀ : ℝ) < (x - h/2) / L + 1 := Int.ceil_lt_add_one _
    calc
      _ = (k₀ : ℝ) * L := mul_comm _ _
      _ < ((x - h/2) / L + 1) * L := mul_lt_mul_of_pos_right hz hL
      _ = _ := by field_simp
  have hsBound (j : ℕ) (hj : j ≤ d) : |s j| ≤ 1/2 := by
    rw [hs, abs_le, le_div_iff₀ hhpos, div_le_iff₀ hhpos]
    have hjr : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hj
    have hj₀ : 0 ≤ (j : ℝ) := by positivity
    constructor <;> nlinarith only [hleft, hright, hcount,
      mul_nonneg hL.le hj₀, mul_le_mul_of_nonneg_left hjr hL.le]
  have hsEval (j : ℕ) : x + h * s j = L * ((k₀ + (j : ℤ) : ℤ) : ℝ) := by
    dsimp [s]
    field_simp
    ring
  have hstep (j : ℕ) (hj : j < d) :
      D (x + h*s (j+1)) = D (x + h*s j) := by
    have hsDiff : |s (j+1) - s j| = L / h := by
      rw [hs, hs, Nat.cast_add, Nat.cast_one]
      rw [show (L * ((k₀ : ℝ) + ((j : ℝ) + 1)) - x) / h -
          (L * ((k₀ : ℝ) + (j : ℝ)) - x) / h = L / h by ring,
        abs_of_nonneg (div_nonneg hL.le hhpos.le)]
    have hs₁ := hsBound (j+1) (by omega)
    have hs₀ := hsBound j (by omega)
    have hcLip := (eval_bounds d c A (by linarith) hcb _ _ hs₁ hs₀).2
    have heLip := (eval_bounds d e A (by linarith) heb _ _ hs₁ hs₀).2
    have hLip : |D (x + h*s (j+1)) - D (x + h*s j)| ≤ 8*A*(L/h) := by
      dsimp [D]
      rw [hc, hc, he, he]
      rw [show evalCoefficients d c (s (j+1)) - evalCoefficients d e (s (j+1)) -
          (evalCoefficients d c (s j) - evalCoefficients d e (s j)) =
          (evalCoefficients d c (s (j+1)) - evalCoefficients d c (s j)) -
          (evalCoefficients d e (s (j+1)) - evalCoefficients d e (s j)) by ring]
      have htri := abs_sub_le
        (evalCoefficients d c (s (j+1)) - evalCoefficients d c (s j)) (0 : ℝ)
        (evalCoefficients d e (s (j+1)) - evalCoefficients d e (s j))
      rw [sub_zero, abs_sub_comm 0, sub_zero] at htri
      rw [hsDiff] at hcLip heLip
      linarith only [htri, hcLip, heLip]
    have hhalf : 8*A*(L/h) ≤ 1/2 := by
      rw [← mul_div_assoc, div_le_iff₀ hhpos]
      linarith only [h16]
    apply integerLattice_eq_of_abs_sub_lt_one
    · rw [hsEval]
      exact hCommon _
    · rw [hsEval]
      exact hCommon _
    · linarith only [hLip, hhalf]
  have heq (j : ℕ) (hj : j ≤ d) : D (x + h*s j) = D (x + h*s 0) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hstep j (by omega)).trans (ih (by omega))
  obtain ⟨k, hk⟩ := (mem_integerLattice _).mp (by simpa [hsEval] using hCommon k₀ :
    D (x + h*s 0) ∈ integerLattice)
  have hpoly : scalarPolynomial d (fun j => c j - e j) = Polynomial.C (k : ℝ) := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (f := fun j : Fin (d+1) => s j)
    · intro i j hij
      simp only [hs] at hij
      apply Fin.ext
      have hj : (i.val : ℝ) = (j.val : ℝ) := by
        have hEq := (div_left_inj' hhpos.ne').mp hij
        have hz : L * ((i.val : ℝ) - (j.val : ℝ)) = 0 := by linarith only [hEq]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hL.ne')
      exact_mod_cast hj
    · intro j
      rw [scalarPolynomial_eval, eval_C, eval_sub_coeff, ← hc, ← he]
      exact (heq j (by omega : j.val ≤ d)).trans hk.symm
    · simpa using Nat.lt_succ_of_le ((max_le_iff).2
        ⟨scalarPolynomial_degree d _, by simp⟩ :
          max (scalarPolynomial d (fun j => c j - e j)).natDegree
            (Polynomial.C (k : ℝ)).natDegree ≤ d)
  have hconst (t : ℝ) : D t = (k : ℝ) := by
    have ht := congrArg (Polynomial.eval ((t-x)/h)) hpoly
    rw [scalarPolynomial_eval, eval_sub_coeff, eval_C, ← hc, ← he,
      show x + h*((t-x)/h) = t by
        field_simp
        ring] at ht
    exact ht
  refine ⟨⟨k, hconst⟩, (gcdGrid_conditional integerLattice d m n Rm hm hn hRm).mpr ⟨hgm, ?_⟩⟩
  intro z
  have h := integerLattice.sub_mem (hgn z) ((mem_integerLattice _).mpr ⟨k, rfl⟩)
  rw [← hconst ((n : ℝ)*z), hD, sub_sub_cancel] at h
  exact h

end

end LocalUniformity.NewtonGrids

universe v8_closure_c62ab5421fd81835_u0
theorem _root_.«LocalUniformity».«NewtonGrids».«coefficientDenominators» : _root_.«LocalUniformity».«NewtonGridSpec».«CoefficientDenominators» :=
  @_root_.«LocalUniformity».«NewtonGrids».«coefficientDenominators_conditional»
theorem _root_.«LocalUniformity».«NewtonGrids».«errorRigidity» : _root_.«LocalUniformity».«NewtonGridSpec».«ErrorRigidity» :=
  @_root_.«LocalUniformity».«NewtonGrids».«errorRigidity_conditional»
theorem _root_.«LocalUniformity».«NewtonGrids».«firstSamples» : _root_.«LocalUniformity».«NewtonGridSpec».«FirstSamples».{v8_closure_c62ab5421fd81835_u0} :=
  @_root_.«LocalUniformity».«NewtonGrids».«firstSamples_conditional».{v8_closure_c62ab5421fd81835_u0}
theorem _root_.«LocalUniformity».«NewtonGrids».«gcdGrid» : _root_.«LocalUniformity».«NewtonGridSpec».«GcdGrid».{v8_closure_c62ab5421fd81835_u0} :=
  @_root_.«LocalUniformity».«NewtonGrids».«gcdGrid_conditional».{v8_closure_c62ab5421fd81835_u0}
theorem _root_.«LocalUniformity».«NewtonGrids».«newtonExpansion» : _root_.«LocalUniformity».«NewtonGridSpec».«NewtonExpansion».{v8_closure_c62ab5421fd81835_u0} :=
  @_root_.«LocalUniformity».«NewtonGrids».«newtonExpansion_conditional».{v8_closure_c62ab5421fd81835_u0}
theorem _root_.«LocalUniformity».«NewtonGrids».«reciprocalGrids» : _root_.«LocalUniformity».«NewtonGridSpec».«ReciprocalGrids».{v8_closure_c62ab5421fd81835_u0} :=
  @_root_.«LocalUniformity».«NewtonGrids».«reciprocalGrids_conditional».{v8_closure_c62ab5421fd81835_u0}
