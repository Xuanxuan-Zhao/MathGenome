import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DiscreteHensel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div

namespace JointFoundations.FND03.Valued
open Polynomial
variable {K : Type*} [Field K] (A : ValuationSubring K)

private theorem mul_bound (x y : A) :
    value A x ≤ value A ((x*y : A) : K) := by
  change _ ≤ value A ((x : K) * y)
  rw [value_mul]
  exact le_add_of_nonneg_right ((mem_iff_value_nonneg A y).mp y.property)

private theorem newtonStep (p : Polynomial A) (x : A)
    (h : IsLocalRing.residue A (p.eval x) = 0)
    (hu : IsUnit (p.derivative.eval x)) :
    ∃ y : A, IsLocalRing.residue A y = IsLocalRing.residue A x ∧
      value A (p.eval x : A) ≤ value A ((y : K) - x) ∧
      value A (p.eval x : A) + value A (p.eval x : A) ≤ value A (p.eval y : A) := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  let d := p.eval x * (-b)
  have hd : value A (p.eval x : A) ≤ value A d := mul_bound A _ _
  refine ⟨x+d, ?_, ?_, ?_⟩
  · simp [d,h]
  · change _ ≤ value A ((x : K) + d - x)
    rwa [add_sub_cancel_left]
  · obtain ⟨c,hc⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add x d
    have he : p.derivative.eval x * d = -p.eval x := by
      rw [show d = p.eval x * (-b) from rfl, mul_left_comm, mul_neg, hb]
      simp
    rw [← hc, he, add_assoc, neg_add_cancel, add_zero, mul_comm, sq]
    apply le_trans _ (mul_bound A _ _)
    change _ ≤ value A ((d : K) * d)
    rw [value_mul]
    exact add_le_add hd hd

private theorem tail_bound (s : ℕ → K) (g : Gamma A) (N : ℕ)
    (h : ∀ i, N ≤ i → ↑g ≤ value A (s (i+1) - s i)) :
    ∀ m n, N ≤ m → N ≤ n → ↑g ≤ value A (s m - s n) := by
  have aux (i : ℕ) (hi : N ≤ i) : ↑g ≤ value A (s i - s N) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      simpa only [sub_add_sub_cancel] using
        (le_trans (le_min (h i hi) ih) (value_add_ge A _ _))
  intro m n hm hn
  have hn' := aux n hn
  rw [← value_neg, neg_sub] at hn'
  simpa only [sub_add_sub_cancel] using
    (le_trans (le_min (aux m hm) hn') (value_add_ge A _ _))

private theorem newtonSeq (p : Polynomial A) (a : Residue A)
    (h : (p.map (IsLocalRing.residue A)).eval a = 0)
    (hu : (derivative (p.map (IsLocalRing.residue A))).eval a ≠ 0) :
    ∃ s : ℕ → A, (∀ n, IsLocalRing.residue A (s n) = a) ∧
      0 < value A (p.eval (s 0) : A) ∧
      ∀ n, value A (p.eval (s n) : A) ≤ value A ((s (n+1) : K) - s n) ∧
        value A (p.eval (s n) : A) + value A (p.eval (s n) : A) ≤
          value A (p.eval (s (n+1)) : A) := by
  let L := {x : A // IsLocalRing.residue A x = a}
  have hz (x : L) : IsLocalRing.residue A (p.eval x.val) = 0 := by
    rw [← eval_map_apply, x.property, h]
  have hd (x : L) : IsUnit (p.derivative.eval x.val) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← eval_map_apply, x.property,
      ← derivative_map]
    exact hu
  choose y hy using fun x : L => newtonStep A p x.val (hz x) (hd x)
  obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective (R := A) a
  let s : ℕ → L := Nat.rec ⟨x,hx⟩ (fun _ z => ⟨y z, (hy z).1.trans z.property⟩)
  exact ⟨fun n => (s n).val, fun n => (s n).property,
    (mem_maximalIdeal_iff_value_pos A _).mp ((IsLocalRing.residue_eq_zero_iff _).mp (hz (s 0))),
    fun n => (hy (s n)).2⟩

private theorem growth (e : Gamma A ≃+o ℤ) (v : ℕ → WithTop (Gamma A))
    (h : 0 < v 0) (hs : ∀ n, v n + v n ≤ v (n+1)) (g : Gamma A) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ↑g ≤ v n := by
  have h1 : ↑(e.symm 1) ≤ v 0 := by
    cases hv : v 0 with
    | top => exact le_top
    | coe b =>
      rw [hv, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h
      have hb : 0 < e b := by simpa using e.strictMono h
      rw [WithTop.coe_le_coe]
      simpa using e.symm.strictMono.monotone (show (1 : ℤ) ≤ e b by omega)
  have aux (n : ℕ) : ↑(e.symm (n+1 : ℤ)) ≤ v n := by
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      have hn : e.symm 1 ≤ e.symm (n+1 : ℤ) := e.symm.strictMono.monotone (by omega)
      rw [Nat.cast_succ, map_add, WithTop.coe_add]
      exact (add_le_add ih ((WithTop.coe_le_coe.mpr hn).trans ih)).trans (hs n)
  refine ⟨(e g).toNat, fun n hn => le_trans ?_ (aux n)⟩
  rw [WithTop.coe_le_coe]
  simpa using e.symm.strictMono.monotone (show e g ≤ (n+1 : ℤ) by omega)

private theorem lift_limit (s : ℕ → A) (x : K)
    (hx : ∀ g : Gamma A, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ↑g ≤ value A ((s n : K) - x))
    (a : Residue A) (ha : ∀ n, IsLocalRing.residue A (s n) = a)
    (g : Gamma A) (hg : 0 < g) :
    ∃ y : A, (y : K) = x ∧ IsLocalRing.residue A y = a := by
  obtain ⟨n,hn⟩ := hx g
  have hp : 0 < value A ((s n : K) - x) :=
    lt_of_lt_of_le (by simpa using (WithTop.coe_lt_coe.mpr hg)) (hn n le_rfl)
  have hm := (mem_iff_value_nonneg A _).mpr hp.le
  have hi : x ∈ A := by simpa using A.sub_mem (s n).property hm
  refine ⟨⟨x,hi⟩, rfl, Eq.trans ?_ (ha n)⟩
  symm
  rw [← residue_integral, ← residue_integral, residue_eq_iff]
  exact hp

private theorem limit_root (p : Polynomial A) (s : ℕ → A) (y : A)
    (hy : ∀ g : Gamma A, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ↑g ≤ value A ((s n : K) - y))
    (hv : ∀ g : Gamma A, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ↑g ≤ value A (p.eval (s n) : A))
    (d : Gamma A) (hd : 0 < d) : p.eval y = 0 := by
  have bound (g : Gamma A) : ↑g ≤ value A (p.eval y : A) := by
    obtain ⟨m,hm⟩ := hy g
    obtain ⟨n,hn⟩ := hv g
    let i := max m n
    obtain ⟨b,hb⟩ := sub_dvd_eval_sub (s i) y p
    have hsub : ↑g ≤ value A ((p.eval (s i) - p.eval y : A) : K) := by
      rw [hb]
      exact (hm i (le_max_left _ _)).trans (mul_bound A (s i - y) b)
    change ↑g ≤ value A ((p.eval (s i) : A) - (p.eval y : A) : K) at hsub
    rw [← value_neg, neg_sub] at hsub
    simpa only [sub_add_cancel] using
      (le_trans (le_min hsub (hn i (le_max_right _ _))) (value_add_ge A _ _))
  apply Subtype.ext
  apply (value_eq_top_iff A _).mp
  cases he : value A (p.eval y : A) with
  | top => rfl
  | coe b =>
    have hb := bound (b+d)
    rw [he, WithTop.coe_le_coe] at hb
    exact False.elim ((not_lt_of_ge hb) (lt_add_of_pos_right _ hd))

theorem discreteHensel :
  ∀ {K : Type*} [Field K] (A : ValuationSubring K) (_ : Gamma A ≃+o ℤ),
    (∀ s : ℕ → K,
      (∀ g : Gamma A, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        ↑g ≤ value A (s m - s n)) →
      ∃ x : K, ∀ g : Gamma A, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ↑g ≤ value A (s n - x)) →
    Henselian A := by
  intro K inst A e complete p a h hu
  obtain ⟨s,ha,h0,hs⟩ := newtonSeq A p a h hu
  have hv := growth A e (fun n => value A (p.eval (s n) : A)) h0 (fun n => (hs n).2)
  have hc (g : Gamma A) : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ↑g ≤ value A ((s m : K) - s n) := by
    obtain ⟨N,hN⟩ := hv g
    exact ⟨N, tail_bound A (fun i => s i) g N (fun i hi => (hN i hi).trans (hs i).1)⟩
  obtain ⟨x,hx⟩ := complete (fun n => s n) hc
  have hd : 0 < e.symm 1 := by simpa using e.symm.strictMono (show (0 : ℤ) < 1 by decide)
  obtain ⟨y,rfl,hy⟩ := lift_limit A s x hx a ha _ hd
  exact ⟨y,hy,limit_root A p s y hx hv _ hd⟩

end JointFoundations.FND03.Valued
