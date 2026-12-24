import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.GenExp
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCriticalTargets
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

open Filter Set Function
open scoped Topology

namespace YeChenII

private theorem iterate_dist_le {m : ℂ → ℂ} {a z : ℂ} {b : ℝ} {L : ℕ}
    (hz : dist z a < 1 / 10) (hb : 0 ≤ b) (hL : (L : ℝ) * b ≤ 1 / 2)
    (hstep : ∀ w, dist w a < 1 → dist (m w) w ≤ b) :
    ∀ k ≤ L, dist (m^[k] z) a ≤ 1 / 10 + (k : ℝ) * b := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using hz.le
  | succ k ih =>
    intro hk
    have hkle : k ≤ L := Nat.le_of_succ_le hk
    have hkb : (k : ℝ) * b ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hkle) hb).trans hL
    have hclose : dist (m^[k] z) a < 1 := by
      linarith [ih hkle]
    rw [iterate_succ_apply']
    calc
      dist (m (m^[k] z)) a ≤ dist (m (m^[k] z)) (m^[k] z) + dist (m^[k] z) a :=
        dist_triangle _ _ _
      _ ≤ b + (1 / 10 + (k : ℝ) * b) := add_le_add (hstep _ hclose) (ih hkle)
      _ = 1 / 10 + ((k + 1 : ℕ) : ℝ) * b := by push_cast; ring

private theorem target_centers_separated (v : ℂ) {i j : ℤ} (h : i ≠ j) :
    2 < dist
      (Complex.I * (((2 * (i : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ))
      (Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ)) := by
  have hi : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have hint : (1 : ℤ) ≤ |i - j| := Int.one_le_abs (sub_ne_zero.mpr h)
    exact_mod_cast hint
  rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have heq : (2 * (i : ℝ) + 1) * Real.pi - v.arg -
      ((2 * (j : ℝ) + 1) * Real.pi - v.arg) =
      (2 * Real.pi) * ((i : ℝ) - (j : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * Real.pi)]

private theorem floor_horizon {e c : ℝ} {B : ℕ} (he : 0 < e) (hes : e < c / 2)
    (hB : 4 / c < (B : ℝ)) :
    ⌊2 / e⌋₊ ≤ B * ⌊c / e⌋₊ := by
  have hc : 0 < c := by linarith
  have hce : 2 < c / e := (lt_div_iff₀ he).mpr (by linarith)
  have hfl : c / (2 * e) ≤ (⌊c / e⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one (c / e)
    rw [mul_comm, div_mul_eq_div_div]
    linarith
  have hBe : 4 < (B : ℝ) * c := (div_lt_iff₀ hc).mp hB
  have hh : 2 / e ≤ (B : ℝ) * (⌊c / e⌋₊ : ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hfl (by positivity : 0 ≤ (B : ℝ)))
    calc
      2 / e = 4 / (2 * e) := by
        field_simp
        norm_num
      _ ≤ ((B : ℝ) * c) / (2 * e) :=
        div_le_div_of_nonneg_right hBe.le (by positivity)
      _ = (B : ℝ) * (c / (2 * e)) := by rw [mul_div_assoc]
  have h := (Nat.floor_le (by positivity : 0 ≤ 2 / e)).trans hh
  exact_mod_cast h

theorem genExp : GenExpSpec.genExp_type := by
  intro ι d l hl f y s hs p ε v m hdata hjoins hε hlim hv hexp
  classical
  obtain ⟨C, hC, hram⟩ := rat_total_ramification hdata.1 f
  let b : ℝ := Real.exp 1 + 1
  have hb : 0 < b := by dsimp [b]; positivity
  let c₀ : ℝ := 1 / (2 * b)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let B := ⌊4 / c₀⌋₊ + 1
  have hB : 4 / c₀ < (B : ℝ) := by
    simpa [B] using Nat.lt_floor_add_one (4 / c₀)
  let N := (2 * d - 2) * (B + 1) + 1
  let a (j : Fin N) : ℂ :=
    Complex.I * (((2 * ((j : ℕ) : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ)
  have ha (j : Fin N) : (a j).re = 0 := by simp [a, Complex.mul_re]
  let R : ℝ := (∑ j : Fin N, ‖a j‖) + 2
  have hR (j : Fin N) {w : ℂ} (hw : dist w (a j) < 1) :
      w ∈ Metric.closedBall (0 : ℂ) R := by
    have hs' : ‖a j‖ ≤ ∑ k : Fin N, ‖a k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (a k)) (Finset.mem_univ j)
    rw [Metric.mem_closedBall]
    have hh := dist_triangle w (a j) 0
    simp only [dist_zero_right] at hh ⊢
    dsimp [R]
    linarith
  have htargets := criticalTargets l f y s hs p ε v m hdata hε hlim hv hexp
  have hall : ∀ᶠ n in l, ∀ j : Fin N,
      ∃ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∃ t : ℕ, 1 ≤ t ∧
        t ≤ p n * ⌊2 / ε n⌋₊ ∧
        RatdefsSpec.ratIterate f t c ∈
          (fun z : ℂ => DiskSpec.sphereFinite (y n + s n * z)) ''
            Metric.ball (a j) (1 / 10 : ℝ) := by
    rw [eventually_all]
    intro j
    simpa [a] using htargets ((j : ℕ) : ℤ)
  have hsmall : ∀ᶠ n in l, ε n < c₀ / 2 :=
    hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c₀ / 2))
  have hev := hexp (Metric.closedBall (0 : ℂ) R) (isCompact_closedBall _ _) 1 one_pos
  suffices hfalse : ∀ᶠ n in l, False from hfalse.exists.elim (fun _ h => h)
  filter_upwards [hall, hε, hsmall, hev, hjoins R] with n hn hen hsn hret hjoin
  let L := ⌊c₀ / ε n⌋₊
  have hL : (L : ℝ) * (ε n * b) ≤ 1 / 2 := by
    have hh := Nat.floor_le (by positivity : 0 ≤ c₀ / ε n)
    calc
      (L : ℝ) * (ε n * b) ≤ (c₀ / ε n) * (ε n * b) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = 1 / 2 := by
        have he0 := ne_of_gt hen
        have hb0 := ne_of_gt hb
        dsimp [c₀]
        field_simp
  have hstep (j : Fin N) (w : ℂ) (hw : dist w (a j) < 1) :
      dist (m n w) w ≤ ε n * b := by
    have hre : w.re ≤ 1 := by
      have h := Complex.abs_re_le_norm (w - a j)
      rw [Complex.sub_re, ha j, sub_zero] at h
      rw [dist_eq_norm] at hw
      linarith [le_abs_self w.re]
    have hterm : ‖(ε n : ℂ) * v * Complex.exp w‖ ≤ ε n * Real.exp 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hen, hv, mul_one,
        Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) hen.le
    rw [dist_eq_norm]
    calc
      ‖m n w - w‖ ≤ ‖m n w - w - (ε n : ℂ) * v * Complex.exp w‖ +
          ‖(ε n : ℂ) * v * Complex.exp w‖ := by rw [add_comm]; exact norm_le_insert' _ _
      _ ≤ 1 * ε n + ε n * Real.exp 1 := add_le_add (hret w (hR j hw)).2 hterm
      _ = ε n * b := by dsimp [b]; ring
  have hstay (j : Fin N) {z : ℂ} (hz : z ∈ Metric.ball (a j) (1 / 10 : ℝ))
      {k : ℕ} (hk : k ≤ L) : dist ((m n)^[k] z) (a j) < 1 := by
    have h := iterate_dist_le hz (by positivity : 0 ≤ ε n * b) hL (hstep j) k hk
    have hkb := mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k : ℝ) ≤ L)
      (by positivity : 0 ≤ ε n * b)
    linarith
  let Y (z : ℂ) := DiskSpec.sphereFinite (y n + s n * z)
  have hiter (j : Fin N) {z : ℂ} (hz : z ∈ Metric.ball (a j) (1 / 10 : ℝ))
      (k : ℕ) (hk : k ≤ L) :
      RatdefsSpec.ratIterate f (p n * k) (Y z) = Y ((m n)^[k] z) := by
    induction k with
    | zero => simp [RatdefsSpec.ratIterate]
    | succ k ih =>
      have hkle := Nat.le_of_succ_le hk
      have heq := (hret _ (hR j (hstay j hz hkle))).1
      have hA := (affineLagChart (y n) (s n) (hs n)).symm_apply_eq.mp heq
      rw [Nat.mul_succ, Nat.add_comm (p n * k), RatdefsSpec.ratIterate, iterate_add_apply,
        iterate_succ_apply']
      change RatdefsSpec.ratIterate f (p n)
        (RatdefsSpec.ratIterate f (p n * k) (Y z)) = _
      rw [ih hkle]
      exact hA
  choose crit hcrit time _htime hbound hhit using hn
  choose point hpoint hhit using hhit
  change ∀ j, Y (point j) = RatdefsSpec.ratIterate f (time j) (crit j) at hhit
  -- A short time difference gives either a return-step overlap or a proper join.
  have hgap {i j : Fin N} (hne : i ≠ j) (hc : crit i = crit j)
      (ht : time i ≤ time j) (hshort : time j - time i ≤ p n * L) : False := by
    let diff := time j - time i
    let q := diff / p n
    let r := diff % p n
    have hp : 0 < p n := hdata.2.2.2 n
    have hq : q ≤ L :=
      Nat.div_le_of_le_mul (show diff ≤ p n * L from hshort)
    have hr : r < p n := Nat.mod_lt _ hp
    have hdecomp : time j = r + (p n * q + time i) := by
      have hmod : r + p n * q = diff := Nat.mod_add_div _ _
      omega
    have hlink : RatdefsSpec.ratIterate f r (Y ((m n)^[q] (point i))) = Y (point j) := by
      calc
        _ = RatdefsSpec.ratIterate f r
            (RatdefsSpec.ratIterate f (p n * q) (Y (point i))) := by
          rw [hiter i (hpoint i) q hq]
        _ = RatdefsSpec.ratIterate f (time j) (crit j) := by
          rw [hhit i, hc, hdecomp]
          simp only [RatdefsSpec.ratIterate, iterate_add_apply]
        _ = Y (point j) := (hhit j).symm
    by_cases hr0 : r = 0
    · rw [hr0] at hlink
      have hY : Injective Y := by
        intro x w heq
        apply OnePoint.coe_injective
        apply (affineLagChart (y n) (s n) (hs n)).injective
        exact heq
      have heq := hY (show Y ((m n)^[q] (point i)) = Y (point j) from hlink)
      have hi := hstay i (hpoint i) hq
      rw [heq] at hi
      have hj : dist (point j) (a j) < 1 / 10 := hpoint j
      have hsep := target_centers_separated v
        (show ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) from fun he => hne (Fin.ext (by exact_mod_cast he)))
      have htri := dist_triangle (a i) (point j) (a j)
      change 2 < dist (a i) (a j) at hsep
      rw [dist_comm (a i) (point j)] at htri
      linarith
    · have hj : dist (point j) (a j) < 1 := by
        have hh : dist (point j) (a j) < 1 / 10 := hpoint j
        linarith
      exact hjoin r _ _ (hR i (hstay i (hpoint i) hq)) (hR j hj)
        ⟨⟨Nat.pos_of_ne_zero hr0, hr⟩, mem_univ _, mem_univ _, hlink⟩
  let W := p n * L
  have hW : 0 < W := by
    apply Nat.mul_pos (hdata.2.2.2 n)
    have hh : 1 ≤ c₀ / ε n := (le_div_iff₀ hen).mpr (by linarith)
    exact (Nat.le_floor_iff (by positivity)).2 (by simpa using hh)
  have hmax (j : Fin N) : time j ≤ B * W := by
    refine (hbound j).trans ?_
    simpa [W, L, Nat.mul_left_comm] using
      Nat.mul_le_mul_left (p n) (floor_horizon hen hsn hB)
  -- The critical point and the time interval together determine the target.
  let pack (j : Fin N) : C × Fin (B + 1) :=
    (⟨crit j, (hC _).2 (hcrit j)⟩,
      ⟨time j / W, Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
        simpa [Nat.mul_comm] using hmax j))⟩)
  have hpack : Injective pack := by
    intro i j heq
    have hc : crit i = crit j := congrArg (fun a => (a.1 : DiskSpec.S)) heq
    have ht : time i / W = time j / W := congrArg (fun a => (a.2 : ℕ)) heq
    by_contra hne
    have hi := Nat.mod_add_div (time i) W
    have hj := Nat.mod_add_div (time j) W
    have hib := Nat.mod_lt (time i) hW
    have hjb := Nat.mod_lt (time j) hW
    rw [ht] at hi
    rcases le_total (time i) (time j) with hij | hji
    · exact hgap hne hc hij (by omega)
    · exact hgap (Ne.symm hne) hc.symm hji (by omega)
  have hcard : C.card ≤ 2 * d - 2 := by
    rw [← hram]
    calc
      C.card = ∑ _x ∈ C, 1 := by simp
      _ ≤ ∑ x ∈ C, (DegreeDefsSpec.localDegree f.val x - 1) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := (hC x).1 hx
        have hd : 1 < DegreeDefsSpec.localDegree f.val x := hx'.2
        omega
  have hN : N ≤ C.card * (B + 1) := by
    simpa using Fintype.card_le_of_injective pack hpack
  have hh := Nat.mul_le_mul_right (B + 1) hcard
  dsimp [N] at hN
  omega

end YeChenII
