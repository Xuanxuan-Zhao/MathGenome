import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvExtension
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Matrix NNReal

namespace LocalUniformity.InvExtension
open InvExtensionSpec InvSizeSpec

open ChainMetric (chainDistance_mul_right)
open private chainCost_nonneg chainDistance_nonneg chainDistance_le_stepCost
  chainDistance_comm quotientDistance_le quotientDistance_self quotientDistance_comm
  quotientDistance_triangle from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

universe u v

private theorem denominatorGrid_gap {d D : ℕ} {x : Fin d → ℝ} (hD : 0 < D)
    (hgrid : x ∈ GridsSpec.DenominatorGrid d D) (hx : x ≠ 0) :
    1 / (D : ℝ) ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨z, hz⟩ := hgrid i
  have hpos : (0 : ℝ) < D := by positivity
  have hz0 : z ≠ 0 := by
    intro heq
    rw [heq, Int.cast_zero] at hz
    exact (mul_ne_zero hpos.ne' hi) hz
  have hzi : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |z| by rw [le_abs]; omega)
  rw [← hz, abs_mul, abs_of_pos hpos] at hzi
  exact ((div_le_iff₀ hpos).mpr (by simpa only [Real.norm_eq_abs, mul_comm] using hzi)).trans
    (norm_le_pi_norm x i)

theorem projectionGap : projectionGapStatement := by
  classical
  intro c
  refine ⟨3 * c + 1, ?_⟩
  intro A d e M q hA hd he hM hq hMA hqA T hT
  obtain ⟨D, hDM, hD, hnum⟩ := RationalOps.commonDenominator
    (fun i : Fin e × Fin d => T i.1 i.2) M hM
    (fun i => (le_max_right _ _).trans (hT i.1 i.2))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hDM
  refine ⟨D * q, Nat.mul_pos hD hq, ?_, ?_⟩
  · have hA0 : 0 ≤ A := by linarith
    have hp : 1 ≤ A ^ c := one_le_pow₀ (by linarith)
    have hj : (e : ℝ) * (d : ℝ) ≤ A ^ c * A ^ c :=
      mul_le_mul he hd (Nat.cast_nonneg _) (by positivity)
    have hpow : ((e : ℝ) * (d : ℝ)) * A ^ c + A ^ c ≤ A ^ (3 * c + 1) := by
      rw [show 3 * c + 1 = c * 3 + 1 by omega, pow_succ, pow_mul]
      have hcube : A ^ c ≤ (A ^ c) ^ 3 := by
        simpa using (pow_le_pow_right₀ hp (show 1 ≤ 3 by decide))
      calc
        _ ≤ (A ^ c * A ^ c) * A ^ c + A ^ c := by gcongr
        _ ≤ 2 * (A ^ c) ^ 3 := by nlinarith
        _ ≤ (A ^ c) ^ 3 * A := by rw [mul_comm 2]; gcongr
    calc
      ((D * q : ℕ) : ℝ) ≤ (M : ℝ) ^ (e * d) * (q : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right q hDM)
      _ ≤ (Real.exp (A ^ c)) ^ (e * d) * Real.exp (A ^ c) := by
        exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hMA _) hqA
          (Nat.cast_nonneg _) (by positivity)
      _ ≤ Q A (3 * c + 1) := by
        rw [Q, power, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_mul]
        exact Real.exp_le_exp.mpr hpow
  · intro x hx y
    choose z hz using hx
    obtain ⟨a, ha⟩ : ∃ a : Fin e → Fin d → ℤ,
        ∀ i j, (D : ℝ) * (T i j : ℝ) = (a i j : ℝ) := by
      choose b hb using hnum
      refine ⟨fun i j => b (i,j), ?_⟩
      intro i j
      have h := congrArg ((↑) : ℚ → ℝ) (hb (i,j))
      push_cast at h
      have hD0 : (D : ℝ) ≠ 0 := by positivity
      exact (mul_comm _ _).trans ((eq_div_iff hD0).mp h)
    have hgrid : y ∈ GridsSpec.DenominatorGrid e (D * q) := by
      intro i
      refine ⟨∑ j, a i j * z j, ?_⟩
      change ((D * q : ℕ) : ℝ) * (∑ j, (T i j : ℝ) * x j) = _
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← ha i j, ← hz j]
      ring
    exact ⟨hgrid, denominatorGrid_gap (Nat.mul_pos hD hq) hgrid⟩

section QuotientDistance

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d)

private abbrev representativeDistances (x y : X.Quotient) : Set ℝ :=
  {r | ∃ a b : N.G, QuotientGroup.mk a = x ∧ QuotientGroup.mk b = y ∧
    r = B.chainDistance a b}

private theorem representativeDistances_nonempty (x y : X.Quotient) :
    (representativeDistances B x y).Nonempty :=
  ⟨_, x.out, y.out, x.out_eq', y.out_eq', rfl⟩

@[instance_reducible] private noncomputable def quotientPseudoMetric : PseudoMetricSpace X.Quotient where
  dist := B.quotientDistance
  dist_self := quotientDistance_self B
  dist_comm := quotientDistance_comm B
  dist_triangle := quotientDistance_triangle B

end QuotientDistance

private theorem extend_bounded_real {X : Type v} [PseudoMetricSpace X] {S : Set X}
    (f : S → ℝ) {K : ℝ≥0} {b : ℝ} (hb : ∀ x, |f x| ≤ b)
    (hf : ∀ x y : S, dist (f x) (f y) ≤ (K : ℝ) * dist x.1 y.1) (hb0 : 0 ≤ b) :
    ∃ g : X → ℝ, (∀ x : S, g x = f x) ∧ (∀ x, |g x| ≤ b) ∧ LipschitzWith K g := by
  classical
  let F (x : X) := if h : x ∈ S then f ⟨x,h⟩ else 0
  have hF : LipschitzOnWith K F S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [F, hx, hy] using hf ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨G, hG, hGF⟩ := hF.extend_real
  refine ⟨fun x => max (-b) (min b (G x)), ?_, ?_, (hG.const_min b).const_max (-b)⟩
  · intro x
    have h := hGF x.2
    change F x.1 = G x.1 at h
    change max (-b) (min b (G x.1)) = f x
    rw [← h]
    have hb' := abs_le.mp (hb x)
    simp only [F, dite_eq_left x.2, min_eq_right hb'.2, max_eq_right hb'.1]
  · intro x
    refine abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem extension : extensionStatement.{u,v} := by
  classical
  intro N k d X B S F b L hb hL hF hLip
  let : PseudoMetricSpace X.Quotient := quotientPseudoMetric B
  let K : ℝ≥0 := ⟨L, hL⟩
  obtain ⟨R, hR, hbR, hRLip⟩ := extend_bounded_real (fun x => (F x).re) (K := K)
    (fun x => (Complex.abs_re_le_norm _).trans (hF x))
    (fun x y => by
      rw [Real.dist_eq, ← Complex.sub_re]
      change |(F x - F y).re| ≤ L * B.quotientDistance x y
      exact (Complex.abs_re_le_norm _).trans (by simpa only [dist_eq_norm] using hLip x y)) hb
  obtain ⟨I, hI, hbI, hILip⟩ := extend_bounded_real (fun x => (F x).im) (K := K)
    (fun x => (Complex.abs_im_le_norm _).trans (hF x))
    (fun x y => by
      rw [Real.dist_eq, ← Complex.sub_im]
      change |(F x - F y).im| ≤ L * B.quotientDistance x y
      exact (Complex.abs_im_le_norm _).trans (by simpa only [dist_eq_norm] using hLip x y)) hb
  use fun x => (R x : ℂ) + (I x : ℂ) * Complex.I
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · change (R x : ℂ) + (I x : ℂ) * Complex.I = F x
    rw [hR x, hI x, Complex.re_add_im]
  · calc
      _ ≤ ‖(R x : ℂ)‖ + ‖(I x : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ 2 * b := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        exact (add_le_add (hbR x) (hbI x)).trans_eq (two_mul b).symm
  · rw [dist_eq_norm, show (R x : ℂ) + (I x : ℂ) * Complex.I -
        ((R y : ℂ) + (I y : ℂ) * Complex.I) = ((R x - R y : ℝ) : ℂ) +
          ((I x - I y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    have h1 := hRLip.dist_le_mul x y
    have h2 := hILip.dist_le_mul x y
    rw [dist_eq_norm] at h1 h2
    calc
      _ ≤ ‖((R x - R y : ℝ) : ℂ)‖ + ‖((I x - I y : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, two_mul, add_mul]
        exact add_le_add h1 h2

/-- A finite net yields a partition by normalized metric tents. -/
private theorem partition_of_net {Y : Type v} [PseudoMetricSpace Y] {m : ℕ}
    (center : Fin m → Y) {r : ℝ} (hr : 0 < r)
    (cover : ∀ x, ∃ j, dist x (center j) ≤ r / 2) :
    ∃ w : Fin m → Y → ℝ,
      (∀ j x, 0 ≤ w j x ∧ w j x ≤ 1) ∧
      (∀ j x y, dist (w j x) (w j y) ≤ ((1 + (m : ℝ)) / (r / 2)) * dist x y) ∧
      (∀ x, ∑ j, w j x = 1) ∧
      ∀ j x, w j x ≠ 0 → dist x (center j) ≤ r := by
  classical
  let t (j : Fin m) (x : Y) := max (r - dist x (center j)) 0
  let S (x : Y) := ∑ j, t j x
  have ht (j : Fin m) (x : Y) : 0 ≤ t j x := le_max_right _ _
  have htS (j : Fin m) (x : Y) : t j x ≤ S x :=
    Finset.single_le_sum (fun j _ => ht j x) (Finset.mem_univ j)
  have hS (x : Y) : r / 2 ≤ S x := by
    obtain ⟨j, hj⟩ := cover x
    exact (show r / 2 ≤ r - dist x (center j) by linarith).trans
      ((le_max_left _ _).trans (htS j x))
  have hp (x : Y) : 0 < S x := (half_pos hr).trans_le (hS x)
  have htlip (j : Fin m) (x y : Y) : |t j x - t j y| ≤ dist x y := by
    have h : LipschitzWith 1 (fun x : Y => r - dist x (center j)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_left]
      simpa only [dist_comm y x] using abs_dist_sub_le y x (center j)
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (h.max_const 0).dist_le_mul x y
  have hSlip (x y : Y) : |S x - S y| ≤ (m : ℝ) * dist x y := by
    simp only [S, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |t j x - t j y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin m, dist x y := Finset.sum_le_sum (fun j _ => htlip j x y)
      _ = _ := by simp
  let w (j : Fin m) (x : Y) := t j x / S x
  have hw (j : Fin m) (x : Y) : 0 ≤ w j x ∧ w j x ≤ 1 :=
    ⟨div_nonneg (ht j x) (hp x).le, (div_le_one (hp x)).mpr (htS j x)⟩
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · intro j x y
    have hw_eq : w j x - w j y =
        ((t j x - t j y) + w j y * (S y - S x)) / S x := by
      dsimp only [w]
      field_simp [(hp x).ne', (hp y).ne']
      ring
    rw [Real.dist_eq, hw_eq, abs_div, abs_of_pos (hp x)]
    calc
      _ ≤ (|t j x - t j y| + |w j y * (S y - S x)|) / S x := by
        gcongr
        exact abs_add_le _ _
      _ ≤ (dist x y + (m : ℝ) * dist x y) / S x := by
        rw [abs_mul, abs_of_nonneg (hw j y).1]
        apply div_le_div_of_nonneg_right _ (hp x).le
        apply add_le_add (htlip j x y)
        calc
          _ ≤ 1 * |S y - S x| :=
            mul_le_mul_of_nonneg_right (hw j y).2 (abs_nonneg _)
          _ ≤ (m : ℝ) * dist x y := by
            simpa only [one_mul, dist_comm y x] using hSlip y x
      _ ≤ _ := by
        rw [← one_add_mul, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (half_pos hr) (hS x)
  · intro x
    rw [show (∑ j, w j x) = S x / S x from (Finset.sum_div _ _ _).symm, div_self (hp x).ne']
  · intro j x hx
    by_contra! h
    apply hx
    simp [w, t, max_eq_right (sub_nonpos.mpr h.le)]

private theorem product_difference {ι : Type*} (a b : ι → ℝ) (s : Finset ι)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    let x := ∏ j ∈ s, a j
    let y := ∏ j ∈ s, b j
    change |a i * x - b i * y| ≤ |a i - b i| + _
    have hx0 : 0 ≤ x := Finset.prod_nonneg (fun j _ => (ha j).1)
    have hx1 : x ≤ 1 := by
      exact Finset.prod_le_one₀ (fun j _ => (ha j).1) (fun j _ => (ha j).2)
    rw [show a i * x - b i * y = (a i - b i) * x + b i * (x - y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg (hb i).1]
    apply add_le_add
    · simpa using mul_le_mul_of_nonneg_left hx1 (abs_nonneg (a i - b i))
    · calc
        b i * |x - y| ≤ 1 * |x - y| :=
          mul_le_mul_of_nonneg_right (hb i).2 (abs_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using ih

private theorem product_partition_of_nets {n : ℕ}
    {Y : Fin n → Type v} [∀ i, PseudoMetricSpace (Y i)]
    {m : Fin n → ℕ} (center : ∀ i, Fin (m i) → Y i)
    {r K η L : ℝ} (hr : 0 < r) (_hη : 0 ≤ η) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hdiam : 2 * r ≤ η) (herror : L * r ≤ η)
    (cover : ∀ i x, ∃ j, dist x (center i j) ≤ r / 2)
    (hsize : ∀ i, (1 + (m i : ℝ)) / (r / 2) ≤ K) :
    ∃ w : ∀ i, Fin (m i) → Y i → ℝ,
      (∀ i j x, 0 ≤ w i j x ∧ w i j x ≤ 1) ∧
      (∀ i j x y, dist (w i j x) (w i j y) ≤ K * dist x y) ∧
      (∀ i x, ∑ j, w i j x = 1) ∧
      (∀ x : ∀ i, Y i, ∑ j : (∀ i, Fin (m i)), ∏ i, w i (j i) (x i) = 1) ∧
      (∀ j : (∀ i, Fin (m i)), ∀ x y : ∀ i, Y i,
        (∏ i, w i (j i) (x i)) ≠ 0 → (∏ i, w i (j i) (y i)) ≠ 0 →
        dist x y ≤ η) ∧
      (∀ j : (∀ i, Fin (m i)), ∀ x y : ∀ i, Y i,
        dist (∏ i, w i (j i) (x i)) (∏ i, w i (j i) (y i)) ≤
          ((n : ℝ) * K) * dist x y) ∧
      ∀ F : (∀ i, Y i) → ℂ, (∀ x y, dist (F x) (F y) ≤ L * dist x y) →
        ∀ x, dist (F x)
          (∑ j : (∀ i, Fin (m i)), F (fun i => center i (j i)) *
            ∏ i, (w i (j i) (x i) : ℂ)) ≤ η := by
  classical
  choose w hw hl hs hnear using fun i => partition_of_net (center i) hr (cover i)
  have hwLip i j x y : dist (w i j x) (w i j y) ≤ K * dist x y :=
    (hl i j x y).trans (mul_le_mul_of_nonneg_right (hsize i) dist_nonneg)
  let W (j : ∀ i, Fin (m i)) (x : ∀ i, Y i) := ∏ i, w i (j i) (x i)
  have hWsum (x : ∀ i, Y i) : ∑ j, W j x = 1 := by
    dsimp only [W]
    calc
      _ = ∏ i, ∑ j, w i j (x i) := (Fintype.prod_sum (fun i j => w i j (x i))).symm
      _ = 1 := by simp only [hs, Finset.prod_const_one]
  have hWnear (j : ∀ i, Fin (m i)) (x : ∀ i, Y i) (h : W j x ≠ 0) :
      dist x (fun i => center i (j i)) ≤ r := by
    apply (dist_pi_le_iff hr.le).mpr
    intro i
    apply hnear
    intro he
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) he)
  refine ⟨w, hw, hwLip, hs, hWsum, ?_, ?_, ?_⟩
  · intro j x y hx hy
    exact (dist_triangle x (fun i => center i (j i)) y).trans
      ((add_le_add (hWnear j x hx) (by rw [dist_comm]; exact hWnear j y hy)).trans
        ((two_mul r).symm ▸ hdiam))
  · intro j x y
    rw [Real.dist_eq]
    refine (product_difference _ _ _ (fun i => hw i _ _) (fun i => hw i _ _)).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, K * dist x y := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Real.dist_eq]
        exact (hwLip i _ _ _).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) hK)
      _ = _ := by simp [mul_assoc]
  · intro F hF x
    have hc (j : ∀ i, Fin (m i)) : (W j x : ℂ) = ∏ i, (w i (j i) (x i) : ℂ) :=
      map_prod Complex.ofRealHom _ _
    simp_rw [← hc]
    rw [dist_eq_norm]
    have h1 : ∑ j, (W j x : ℂ) = 1 := by
      exact_mod_cast hWsum x
    have hEq : F x - ∑ j, F (fun i => center i (j i)) * (W j x : ℂ) =
        ∑ j, (F x - F (fun i => center i (j i))) * (W j x : ℂ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one]
    rw [hEq]
    calc
      _ ≤ ∑ j, ‖(F x - F (fun i => center i (j i))) * (W j x : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j, η * W j x := by
        apply Finset.sum_le_sum
        intro j _
        have hW : 0 ≤ W j x := Finset.prod_nonneg (fun i _ => (hw i _ _).1)
        by_cases hz : W j x = 0
        · simp [hz]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right ((hF _ _).trans
          ((mul_le_mul_of_nonneg_left (hWnear j x hz) hL).trans herror)) hW
      _ = η := by rw [← Finset.mul_sum, hWsum, mul_one]

private theorem boundedMap_dist {ι : Type} [Fintype ι] {d M D C : ℕ}
    {f : (ι → ℝ) → Fin d → ℝ} (hf : ChartSpec.BoundedMap d M D C f)
    {x y : ι → ℝ} (hx : ‖x‖ ≤ (M : ℝ)) (hy : ‖y‖ ≤ (M : ℝ)) :
    ‖f x - f y‖ ≤ (GridsSpec.budget d M C : ℝ) * ‖x - y‖ := by
  let S := Metric.closedBall (0 : ι → ℝ) M
  let H := (GridsSpec.budget d M C : ℝ)
  have hd (z : ι → ℝ) (hz : z ∈ S) : ∃ L : (ι → ℝ) →L[ℝ] (Fin d → ℝ),
      HasFDerivAt f L z ∧ ‖L‖ ≤ H := by
    have hz' : ‖z‖ ≤ (M : ℝ) := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hz
    obtain ⟨_, _, _, _, _, h⟩ := hf
    exact (h z hz').2
  have hdiff (z : ι → ℝ) (hz : z ∈ S) : DifferentiableAt ℝ f z :=
    ((hd z hz).choose_spec.1).differentiableAt
  have hnorm (z : ι → ℝ) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ H := by
    rw [(hd z hz).choose_spec.1.fderiv]
    exact (hd z hz).choose_spec.2
  apply (convex_closedBall (0 : ι → ℝ) (M : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    hdiff hnorm
  · simpa [S, Metric.mem_closedBall, dist_zero_right] using hy
  · simpa [S, Metric.mem_closedBall, dist_zero_right] using hx

private theorem boundedMap_norm {ι : Type} [Fintype ι] {d M D C : ℕ}
    {f : (ι → ℝ) → Fin d → ℝ} (hf : ChartSpec.BoundedMap d M D C f)
    {x : ι → ℝ} (hx : ‖x‖ ≤ (M : ℝ)) :
    ‖f x‖ ≤ (GridsSpec.budget d M C : ℝ) := by
  obtain ⟨_, _, _, _, _, h⟩ := hf
  exact (h x hx).1

private theorem logCoords_exp {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (x : Fin d → ℝ) :
    ChartSpec.logCoords b (N.exp (ChartSpec.fromCoords b x)) = x := by
  have hx : ChartSpec.fromCoords b x = b.equivFun.symm x :=
    (b.equivFun_symm_apply x).symm
  rw [hx]
  funext i
  exact congrFun (by
    change b.equivFun (N.log (N.exp (b.equivFun.symm x))) = x
    rw [(Bch.diffeomorphism N).1 _, b.equivFun.apply_symm_apply]) i

private theorem logCoords_inv {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (g : N.G) :
    ChartSpec.logCoords b g⁻¹ = -ChartSpec.logCoords b g := by
  have h := Bch.integerPower N g (-1)
  have h' : N.exp (-N.log g) = g⁻¹ := by
    simpa [NilpotentLieGroup.realPower] using h
  rw [← h']
  funext i
  change b.repr (N.log (N.exp (-N.log g))) i = -b.repr (N.log g) i
  rw [(Bch.diffeomorphism N).1 _, map_neg, Finsupp.neg_apply]

private def coordinatePair {d : ℕ} (x y : Fin d → ℝ) : Fin 2 × Fin d → ℝ :=
  fun p => if p.1 = 0 then x p.2 else y p.2

private theorem coordinatePair_norm {d : ℕ} (x y : Fin d → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖coordinatePair x y‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  rintro ⟨i,j⟩
  by_cases hi : i = 0
  · simpa [coordinatePair, hi] using (norm_le_pi_norm x j).trans hx
  · simpa [coordinatePair, hi] using (norm_le_pi_norm y j).trans hy

private theorem coordinatePair_dist_left {d : ℕ} (x y z : Fin d → ℝ) :
    ‖coordinatePair x z - coordinatePair y z‖ ≤ ‖x - y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro ⟨i,j⟩
  by_cases hi : i = 0
  · simpa [coordinatePair, hi] using norm_le_pi_norm (x - y) j
  · simp [coordinatePair, hi]

private theorem coord_mul_input {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (g h : N.G) :
    let p := coordinatePair (ChartSpec.logCoords b g) (ChartSpec.logCoords b h)
    N.exp (ChartSpec.fromCoords b (fun i => p (0,i))) = g ∧
    N.exp (ChartSpec.fromCoords b (fun i => p (1,i))) = h := by
  have he (g : N.G) : N.exp (ChartSpec.fromCoords b (ChartSpec.logCoords b g)) = g := by
    have := logCoords_exp b (ChartSpec.logCoords b g)
    have hlog : Function.Injective (ChartSpec.logCoords b) :=
      b.equivFun.injective.comp (Bch.diffeomorphism N).2.1.injective
    exact hlog this
  exact ⟨by simpa [coordinatePair] using he g, by simpa [coordinatePair] using he h⟩

private theorem ordered_box_comparison (s k : ℕ) :
    ∃ c cm : ℕ,
      ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
        (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d),
        N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
        let H₁ := max M (GridsSpec.budget d M c)
        let H₂ := max H₁ (GridsSpec.budget d H₁ cm)
        let H₃ := GridsSpec.budget d H₂ c
        ∀ x y : Fin d → ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        B.quotientDistance (QuotientGroup.mk (orderedExponential B.basis x))
          (QuotientGroup.mk (orderedExponential B.basis y)) ≤
          (H₃ : ℝ) * (H₂ : ℝ) * (H₁ : ℝ) * ‖x - y‖ := by
  obtain ⟨a, c, hcharts⟩ := Chart.coordinateChanges.{u,v} s k
  obtain ⟨b, cm, hmul⟩ := Chart.multiplication.{u,v} s
  refine ⟨c, cm, ?_⟩
  intro N d M X B hN hM hB H₁ H₂ H₃ x y hx hy
  let E := orderedExponential (fun j => B.basis j)
  let log := ChartSpec.logCoords B.basis
  have hF : ChartSpec.RespectsFiltration B.basis X.toFilteredLieGroup := by
    intro j
    obtain ⟨i, _, hi⟩ := B.adapted_tail j
    exact ⟨{a | i ≤ a.val}, hi⟩
  obtain ⟨_, _, _, hlog, _, _, _⟩ := hcharts N d M X.toFilteredLieGroup B.basis hN hM hB hF
  have hH₁ : M ≤ H₁ := le_max_left _ _
  have hH₂ : H₁ ≤ H₂ := le_max_left _ _
  have hB₁ : ChartSpec.RationalBasis B.basis H₁ := fun i j l =>
    let ⟨r, heq, hr⟩ := hB i j l
    ⟨r, heq, hr.trans (by exact_mod_cast hH₁)⟩
  have hB₂ : ChartSpec.RationalBasis B.basis H₂ := fun i j l =>
    let ⟨r, heq, hr⟩ := hB₁ i j l
    ⟨r, heq, hr.trans (by exact_mod_cast hH₂)⟩
  obtain ⟨hprod, _⟩ := hmul N d H₁ B.basis hN (hM.trans hH₁) hB₁
  obtain ⟨T, hT, _, _, hTbound, _, hT0⟩ :=
    hcharts N d H₂ X.toFilteredLieGroup B.basis hN (hM.trans (hH₁.trans hH₂)) hB₂ hF
  let p := coordinatePair (log (E x)) (log ((E y)⁻¹))
  let q := coordinatePair (log (E y)) (log ((E y)⁻¹))
  let F (z : Fin 2 × Fin d → ℝ) :=
    log (N.exp (ChartSpec.fromCoords B.basis (fun i => z (0,i))) *
      N.exp (ChartSpec.fromCoords B.basis (fun i => z (1,i))))
  have hpF := coord_mul_input B.basis (E x) (E y)⁻¹
  have hqF := coord_mul_input B.basis (E y) (E y)⁻¹
  have hFp : F p = log (E x * (E y)⁻¹) := by
    change log (_ * _) = _
    rw [hpF.1, hpF.2]
  have hFq : F q = 0 := by
    change log (_ * _) = _
    rw [hqF.1, hqF.2, mul_inv_cancel]
    rw [← (ExpDerivative.exponential N).1.1]
    funext i
    change B.basis.repr (N.log (N.exp 0)) i = 0
    rw [(Bch.diffeomorphism N).1 _, map_zero, Finsupp.zero_apply]
  have hC₁ : (GridsSpec.budget d M c : ℝ) ≤ (H₁ : ℝ) := by
    exact_mod_cast (le_max_right M (GridsSpec.budget d M c))
  have hC₂ : (GridsSpec.budget d H₁ cm : ℝ) ≤ (H₂ : ℝ) := by
    exact_mod_cast (le_max_right H₁ (GridsSpec.budget d H₁ cm))
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hxM := hx.trans hMr
  have hyM := hy.trans hMr
  have hxl : ‖log (E x)‖ ≤ (H₁ : ℝ) := (boundedMap_norm hlog hxM).trans hC₁
  have hyl : ‖log (E y)‖ ≤ (H₁ : ℝ) := (boundedMap_norm hlog hyM).trans hC₁
  have hyi : ‖log ((E y)⁻¹)‖ ≤ (H₁ : ℝ) := by
    change ‖ChartSpec.logCoords _ _‖ ≤ _
    rw [logCoords_inv, norm_neg]
    exact hyl
  have hp : ‖p‖ ≤ (H₁ : ℝ) := coordinatePair_norm _ _ (Nat.cast_nonneg _) hxl hyi
  have hq : ‖q‖ ≤ (H₁ : ℝ) := coordinatePair_norm _ _ (Nat.cast_nonneg _) hyl hyi
  have hp' : ‖F p‖ ≤ (H₂ : ℝ) := (boundedMap_norm hprod hp).trans hC₂
  have hq' : ‖F q‖ ≤ (H₂ : ℝ) := (boundedMap_norm hprod hq).trans hC₂
  have hTapply (g : N.G) : T (log g) = B.orderedChart g := by
    have hg : E (B.orderedChart g) = g := B.orderedChart.symm_apply_apply g
    have hh := hT (B.orderedChart g)
    change T (log (E (B.orderedChart g))) = B.orderedChart g at hh
    rwa [hg] at hh
  have hstep :
      B.chainDistance (E x) (E y) ≤ ‖T (F p) - T (F q)‖ := by
    refine (chainDistance_le_stepCost B _ _).trans ?_
    rw [hFp, hFq, hTapply, hT0, sub_zero]
    exact min_le_left _ _
  have hdist := boundedMap_dist hprod hp hq
  have hlogdist := boundedMap_dist hlog hxM hyM
  calc
    _ ≤ B.chainDistance (E x) (E y) := quotientDistance_le B _ _
    _ ≤ ‖T (F p) - T (F q)‖ := hstep
    _ ≤ (H₃ : ℝ) * ‖F p - F q‖ := boundedMap_dist hTbound hp' hq'
    _ ≤ (H₃ : ℝ) * ((H₂ : ℝ) * ((H₁ : ℝ) * ‖x - y‖)) := by
      gcongr
      calc
        _ ≤ (GridsSpec.budget d H₁ cm : ℝ) * ‖p - q‖ := hdist
        _ ≤ (H₂ : ℝ) * ‖log (E x) - log (E y)‖ :=
          mul_le_mul hC₂ (coordinatePair_dist_left _ _ _) (norm_nonneg _) (Nat.cast_nonneg _)
        _ ≤ _ := by
          gcongr
          exact hlogdist.trans (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _))
    _ = _ := by ring

private theorem one_le_Q {A : ℝ} (hA : 2 ≤ A) (c : ℕ) : 1 ≤ Q A c := by
  have h : 0 ≤ A ^ c := by positivity
  have he := Real.add_one_le_exp (A ^ c)
  dsimp [Q, power]
  linarith

private theorem two_le_Q {A : ℝ} (hA : 2 ≤ A) (c : ℕ) : 2 ≤ Q A c := by
  have h : 1 ≤ A ^ c := one_le_pow₀ (by linarith)
  have he := Real.add_one_le_exp (A ^ c)
  dsimp [Q, power]
  linarith

private theorem Q_mono {A : ℝ} (hA : 2 ≤ A) {a b : ℕ} (h : a ≤ b) :
    Q A a ≤ Q A b :=
  Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) h)

private theorem Q_mul_bound {A : ℝ} (hA : 2 ≤ A) (a b : ℕ) :
    Q A a * Q A b ≤ Q A (max a b + 1) := by
  rw [Q, Q, Q, ← Real.exp_add, Real.exp_le_exp]
  simp only [power, pow_succ]
  have h₁ : A ^ a ≤ A ^ max a b := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  have h₂ : A ^ b ≤ A ^ max a b := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  calc
    _ ≤ 2 * A ^ max a b := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity) |>.trans_eq (mul_comm _ _)

private theorem Q_pow_card_bound {A x : ℝ} {a c d : ℕ} (hA : 2 ≤ A) (hx : 0 ≤ x)
    (hxA : x ≤ Q A a) (hd : (d : ℝ) ≤ A ^ c) :
    x ^ d ≤ Q A (c + a) := by
  refine (pow_le_pow_left₀ hx hxA _).trans ?_
  rw [Q, Q, ← Real.exp_nat_mul, Real.exp_le_exp, power, power, pow_add]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

private theorem ordered_box_controlled (hb : GridsSpec.budgetStatement) (s k c : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
      ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (X : FilteredNilmanifold N k)
        (B : AdaptedIntegralBasis X d),
        N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c →
        ∀ x y : Fin d → ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        B.quotientDistance (QuotientGroup.mk (orderedExponential B.basis x))
          (QuotientGroup.mk (orderedExponential B.basis y)) ≤ Q A C * ‖x - y‖ := by
  obtain ⟨b₁,b₂,hbox⟩ := ordered_box_comparison.{u,v} s k
  obtain ⟨c₁,h₁⟩ := hb.2.2 b₁ c c
  let e₁ := max c c₁
  obtain ⟨c₂,h₂⟩ := hb.2.2 b₂ c e₁
  let e₂ := max e₁ c₂
  obtain ⟨e₃,h₃⟩ := hb.2.2 b₁ c e₂
  refine ⟨max (max e₃ e₂ + 1) e₁ + 1, ?_⟩
  intro A hA N d X B hN ⟨hd,M,hM,hMA,hB⟩ x y hx hy
  let H₁ := max M (GridsSpec.budget d M b₁)
  let H₂ := max H₁ (GridsSpec.budget d H₁ b₂)
  let H₃ := GridsSpec.budget d H₂ b₁
  have hH₁ : (H₁ : ℝ) ≤ Q A e₁ := by
    dsimp only [H₁]
    rw [Nat.cast_max]
    exact max_le (hMA.trans (Q_mono hA (le_max_left _ _)))
      ((h₁ A d M hA hM hd hMA).trans (Q_mono hA (le_max_right _ _)))
  have hM₁ : 1 ≤ H₁ := hM.trans (le_max_left _ _)
  have hH₂ : (H₂ : ℝ) ≤ Q A e₂ := by
    dsimp only [H₂]
    rw [Nat.cast_max]
    exact max_le (hH₁.trans (Q_mono hA (le_max_left _ _)))
      ((h₂ A d H₁ hA hM₁ hd hH₁).trans (Q_mono hA (le_max_right _ _)))
  have hH₃ : (H₃ : ℝ) ≤ Q A e₃ :=
    h₃ A d H₂ hA (hM₁.trans (le_max_left _ _)) hd hH₂
  apply (hbox N d M X B hN hM hB x y hx hy).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (Q A e₃ * Q A e₂) * Q A e₁ := by
      apply mul_le_mul _ hH₁ (Nat.cast_nonneg _) (by unfold Q; positivity)
      exact mul_le_mul hH₃ hH₂ (Nat.cast_nonneg _) (by unfold Q; positivity)
    _ ≤ Q A (max e₃ e₂ + 1) * Q A e₁ :=
      mul_le_mul_of_nonneg_right (Q_mul_bound hA _ _) (by exact (Real.exp_pos _).le)
    _ ≤ _ := Q_mul_bound hA _ _

private theorem unit_box_grid {d m : ℕ} (hm : 0 < m) (x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) :
    ∃ j : Fin d → Fin m, let y := fun i => ((j i : ℕ) : ℝ) / (m : ℝ)
      ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖x - y‖ ≤ 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let j (i : Fin d) : Fin m :=
    ⟨⌊(m : ℝ) * x i⌋₊, Nat.floor_lt (mul_nonneg hm'.le (hx i).1) |>.mpr (by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (hx i).2 hm')⟩
  refine ⟨j, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_), ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]
    exact (hx i).2.le
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one hm']
    exact_mod_cast (j i).isLt.le
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have ht : (0 : ℝ) ≤ (m : ℝ) * x i := mul_nonneg hm'.le (hx i).1
    have hlow := Nat.floor_le ht
    have hupp := Nat.lt_floor_add_one ((m : ℝ) * x i)
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hm').mpr (by linear_combination hlow)))]
    apply (le_div_iff₀ hm').mpr
    have he : (⌊(m : ℝ) * x i⌋₊ : ℝ) / (m : ℝ) * (m : ℝ) =
        (⌊(m : ℝ) * x i⌋₊ : ℝ) := div_mul_cancel₀ _ hm'.ne'
    change (x i - (⌊(m : ℝ) * x i⌋₊ : ℝ) / (m : ℝ)) * (m : ℝ) ≤ 1
    rw [sub_mul, he]
    linarith

private theorem productFromGrids (hb : GridsSpec.budgetStatement)
    (hfund : GridsSpec.fundamentalBoxStatement.{u,v}) : productStatement.{u,v} := by
  classical
  intro n s k c p
  obtain ⟨uBound, hbox⟩ := ordered_box_controlled.{u,v} hb s k c
  obtain ⟨fBound, hfund'⟩ := hfund s k
  let vBound := max p (max 2 c + 1) + 1
  let uvBound := max uBound vBound + 1
  let meshBound := max 0 uvBound + 1
  let indexBound := c + meshBound
  let bumpBound := max (max 0 indexBound + 1) vBound + 1
  let totalBound := max n bumpBound + 1
  refine ⟨max (n + indexBound) totalBound, ?_⟩
  intro A hA N d X B hX Z D
  let U := Q A uBound
  let V := Q A p * (4 * Q A c)
  let r := 2 / V
  let m₀ := ⌈U * V⌉₊
  have hU : 0 < U := Real.exp_pos _
  have hP : 0 < Q A p := Real.exp_pos _
  have hL : 0 < Q A c := Real.exp_pos _
  have hV : 0 < V := by dsimp [V]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have h4 : 4 ≤ Q A 2 := by
    have hAp : 4 ≤ A ^ 2 := by nlinarith
    have h := Real.add_one_le_exp (A ^ 2)
    dsimp [Q, power]
    linarith
  have hVb : V ≤ Q A vBound := by
    dsimp only [V, vBound]
    apply le_trans _ (Q_mul_bound hA p _)
    apply mul_le_mul_of_nonneg_left _ hP.le
    exact (mul_le_mul_of_nonneg_right h4 hL.le).trans (Q_mul_bound hA 2 c)
  have hUV : U * V ≤ Q A uvBound :=
    (mul_le_mul_of_nonneg_left hVb hU.le).trans (Q_mul_bound hA _ _)
  have hm0 : (0 : ℝ) < m₀ := (mul_pos hU hV).trans_le (Nat.le_ceil _)
  have hm : 0 < m₀ := by exact_mod_cast hm0
  have hmub : (m₀ : ℝ) ≤ Q A meshBound := by
    have h := (Nat.ceil_lt_add_one (mul_nonneg hU.le hV.le)).le
    calc
      _ ≤ _ := h
      _ ≤ Q A 0 * Q A uvBound := by
        have H := one_le_Q hA uvBound
        have H' := two_le_Q hA 0
        nlinarith [mul_nonneg (sub_nonneg.mpr H') (sub_nonneg.mpr H)]
      _ ≤ _ := Q_mul_bound hA 0 uvBound
  have hn : (n : ℝ) ≤ A ^ n := by
    calc
      _ ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hA _
  let m (i : Fin n) := m₀ ^ d i
  have hmB (i : Fin n) : (m i : ℝ) ≤ Q A indexBound := by
    dsimp only [m, indexBound]
    rw [Nat.cast_pow]
    exact Q_pow_card_bound hA hm0.le hmub (hX i).2.1
  have hcard : (Fintype.card (∀ i, Fin (m i)) : ℝ) ≤ Q A (n + indexBound) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∏ _ : Fin n, Q A indexBound :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hmB i)
      _ = (Q A indexBound) ^ n := by simp
      _ ≤ _ := Q_pow_card_bound hA (Real.exp_pos _).le le_rfl hn
  have equip (i : Fin n) : (Fin (d i) → Fin m₀) ≃ Fin (m i) :=
    Fintype.equivFinOfCardEq (by simp [m])
  let center (i : Fin n) (j : Fin (m i)) : (X i).Quotient :=
    QuotientGroup.mk (orderedExponential (B i).basis
      (fun a => ((equip i).symm j a : ℕ) / (m₀ : ℝ)))
  let : ∀ i, PseudoMetricSpace ((X i).Quotient) := fun i => quotientPseudoMetric (B i)
  have cover (i : Fin n) (q : (X i).Quotient) : ∃ j, dist q (center i j) ≤ r / 2 := by
    obtain ⟨M,hM,_,hBM⟩ := (hX i).2.2
    have hrep := (hfund' (N i) (d i) M (X i) (B i) (hX i).1 hM hBM).1.2.2.2.1
    obtain ⟨g, ⟨hgbox, hgq⟩, _⟩ := hrep q
    obtain ⟨x,hx,rfl⟩ := hgbox
    have hx' (j : Fin (d i)) : 0 ≤ x j ∧ x j < 1 := hx j (Set.mem_univ _)
    obtain ⟨y, hxn, hyn, hxy⟩ := unit_box_grid hm x hx'
    refine ⟨equip i y, ?_⟩
    have h := hbox A hA (N i) (d i) (X i) (B i) (hX i).1 (hX i).2 x
      (fun a => (y a : ℕ) / (m₀ : ℝ)) hxn hyn
    change (B i).quotientDistance q _ ≤ _
    rw [← hgq]
    dsimp only [center]
    simp only [Equiv.symm_apply_apply]
    refine h.trans ((mul_le_mul_of_nonneg_left hxy hU.le).trans ?_)
    dsimp only [r]
    rw [show (2 / V) / 2 = (1 : ℝ) / V by ring,
      mul_one_div, div_le_div_iff₀ hm0 hV, one_mul]
    exact Nat.le_ceil _
  have hrV : r / 2 = (1 : ℝ) / V := by dsimp [r]; ring
  have hbump (i : Fin n) : (1 + (m i : ℝ)) / (r / 2) ≤ Q A bumpBound := by
    rw [hrV, div_div_eq_mul_div, div_one]
    have hsum : 1 + (m i : ℝ) ≤ Q A (max 0 indexBound + 1) := by
      apply le_trans _ (Q_mul_bound hA 0 indexBound)
      have h := one_le_Q hA indexBound
      have h' := two_le_Q hA 0
      nlinarith [hmB i, mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]
    exact (mul_le_mul hsum hVb hV.le (Real.exp_pos _).le).trans (Q_mul_bound hA _ _)
  have hrEq : r = precision A p / (2 * Q A c) := by
    dsimp [r, V, precision]
    field_simp [hP.ne', hL.ne']
    ring
  have hp0 : 0 ≤ precision A p := div_nonneg zero_le_one hP.le
  have hdiam : 2 * r ≤ precision A p := by
    rw [hrEq, ← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2 * Q A c by positivity)).mpr
    have h := one_le_Q hA c
    nlinarith [mul_nonneg hp0 (sub_nonneg.mpr h)]
  have herror : Q A c * r ≤ precision A p := by
    rw [hrEq, ← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2 * Q A c by positivity)).mpr
    nlinarith [mul_nonneg hL.le hp0]
  obtain ⟨w, hw, hwl, hws, hwp, hwd, hwpl, hwapprox⟩ :=
    product_partition_of_nets center hr hp0 (Real.exp_pos _).le hL.le hdiam herror cover hbump
  have hnQ : (n : ℝ) ≤ Q A n := hn.trans (by
    have h := Real.add_one_le_exp (A ^ n)
    dsimp [Q, power]
    linarith)
  have hprodL : (n : ℝ) * Q A bumpBound ≤ Q A totalBound :=
    (mul_le_mul_of_nonneg_right hnQ (Real.exp_pos _).le).trans (Q_mul_bound hA _ _)
  have hdist (x y : Z) : dist x y = D x y := by
    have hp (i : Fin n) : 0 ≤ (B i).quotientDistance (x i) (y i) :=
      @dist_nonneg _ (quotientPseudoMetric (B i)) _ _
    apply le_antisymm
    · exact (dist_pi_le_iff (norm_nonneg _)).mpr (fun i => by
        change (B i).quotientDistance (x i) (y i) ≤ D x y
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hp i)] using
          norm_le_pi_norm (fun i => (B i).quotientDistance (x i) (y i)) i)
    · exact (pi_norm_le_iff_of_nonneg dist_nonneg).mpr (fun i => by
        change ‖(B i).quotientDistance (x i) (y i)‖ ≤ dist x y
        rw [Real.norm_eq_abs, abs_of_nonneg (hp i)]
        exact dist_le_pi_dist x y i)
  refine ⟨m, center, w, hcard.trans (Q_mono hA (le_max_left _ _)), hw,
    ?_, hws, hwp, ?_, ?_, ?_⟩
  · intro i j x y
    exact (hwl i j x y).trans (mul_le_mul_of_nonneg_right
      (Q_mono hA (by dsimp [totalBound]; omega))
      (@dist_nonneg _ (quotientPseudoMetric (B i)) _ _))
  · intro j x y hx hy
    rw [← hdist]
    exact hwd j x y hx hy
  · intro j x y
    rw [← hdist]
    exact (hwpl j x y).trans (mul_le_mul_of_nonneg_right
      (hprodL.trans (Q_mono hA (le_max_right _ _))) dist_nonneg)
  · intro F _ hF x
    apply hwapprox F _ x
    intro a b
    rw [hdist]
    exact hF a b

section Matching

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis X d)

private theorem coset_small_match (x y : N.G) {ε : ℝ}
    (h : B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) < ε) :
    ∃ γ : X.lattice, B.chainDistance 1 (x * γ * y⁻¹) < ε := by
  obtain ⟨_, ⟨a,b,ha,hb,rfl⟩, hr⟩ :=
    exists_lt_of_csInf_lt (representativeDistances_nonempty B _ _) h
  have ha' : x⁻¹ * a ∈ X.lattice := QuotientGroup.eq.mp ha.symm
  have hb' : y⁻¹ * b ∈ X.lattice := QuotientGroup.eq.mp hb.symm
  let γ : X.lattice := ⟨(x⁻¹ * a) * (y⁻¹ * b)⁻¹, X.lattice.mul_mem ha' (X.lattice.inv_mem hb')⟩
  refine ⟨γ, ?_⟩
  have hγ : x * (γ : N.G) * y⁻¹ = a * b⁻¹ := by
    dsimp [γ]
    group
  rw [hγ, chainDistance_comm B 1]
  simpa only [mul_inv_cancel] using
    (chainDistance_mul_right B a b b⁻¹).trans_lt hr

private theorem coset_le_match (x y : N.G) (γ : X.lattice) :
    B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) ≤
      B.chainDistance 1 (x * γ * y⁻¹) := by
  have h := quotientDistance_le B (x * γ) y
  rwa [QuotientGroup.mk_mul_of_mem x γ.2, ← chainDistance_mul_right B (x * γ) y y⁻¹,
    mul_inv_cancel, chainDistance_comm B ((x * γ) * y⁻¹) 1] at h

private theorem quotient_bound_from_matches {a r K D : ℝ}
    (hK : 0 ≤ K) (hKD : D ≤ K * r) (haD : a ≤ D)
    (b : ℝ) (hsmall : ∀ ε, b < ε → ε ≤ r → a ≤ K * ε) :
    a ≤ K * b := by
  by_cases hbr : r ≤ b
  · exact haD.trans (hKD.trans (mul_le_mul_of_nonneg_left hbr hK))
  · apply le_of_forall_pos_le_add
    intro ε hε
    let t := min r (b + ε / (1 + K))
    have ht : b < t := lt_min (lt_of_not_ge hbr)
      (lt_add_of_pos_right _ (div_pos hε (by linarith)))
    have ht' := hsmall t ht (min_le_left _ _)
    apply ht'.trans
    calc
      _ ≤ K * (b + ε / (1 + K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK
      _ ≤ K * b + ε := by
        rw [mul_add, add_le_add_iff_left, ← mul_div_assoc]
        apply (div_le_iff₀ (by linarith : 0 < 1 + K)).mpr
        nlinarith

private theorem logCoords_one : ChartSpec.logCoords B.basis (1 : N.G) = 0 := by
  rw [← (ExpDerivative.exponential N).1.1]
  funext i
  change B.basis.repr (N.log (N.exp 0)) i = 0
  rw [(Bch.diffeomorphism N).1 _, map_zero, Finsupp.zero_apply]

private theorem short_chain_cost
    {K R : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hstep : ∀ x y : N.G, B.stepCost x y ≤ 1 →
      ‖ChartSpec.logCoords B.basis (y * x⁻¹)‖ ≤ K * B.stepCost x y)
    (hmult : ∀ x y : N.G, ‖ChartSpec.logCoords B.basis x‖ ≤ 1 →
      ‖ChartSpec.logCoords B.basis y‖ ≤ 1 →
      ‖ChartSpec.logCoords B.basis (x * y) - ChartSpec.logCoords B.basis y‖ ≤
        R * ‖ChartSpec.logCoords B.basis x‖)
    (x y : N.G) (v : List N.G)
    (h : ‖ChartSpec.logCoords B.basis x‖ + (R * K) * B.chainCost x v y ≤ 1) :
    ‖ChartSpec.logCoords B.basis y‖ ≤ ‖ChartSpec.logCoords B.basis x‖ +
      (R * K) * B.chainCost x v y := by
  let L := ChartSpec.logCoords B.basis
  have hR0 : 0 ≤ R := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hKR : K ≤ R * K := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) hK0]
  have step (a b : N.G) (hb : ‖L a‖ + (R * K) * B.stepCost a b ≤ 1) :
      ‖L b‖ ≤ ‖L a‖ + (R * K) * B.stepCost a b := by
    have hs0 : 0 ≤ B.stepCost a b := chainCost_nonneg B a b []
    have hsK : K * B.stepCost a b ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_right hKR hs0
      linarith [norm_nonneg (L a)]
    have hs1 : B.stepCost a b ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) hs0]
    have hx := hstep a b hs1
    have hm := hmult (b * a⁻¹) a (hx.trans hsK) (by
      linarith [mul_nonneg (mul_nonneg hR0 hK0) hs0])
    rw [inv_mul_cancel_right] at hm
    calc
      _ ≤ ‖L b - L a‖ + ‖L a‖ := norm_le_norm_sub_add _ _
      _ ≤ R * (K * B.stepCost a b) + ‖L a‖ := by
        apply add_le_add_left
        exact hm.trans (mul_le_mul_of_nonneg_left hx hR0)
      _ = _ := by ring
  induction v generalizing x with
  | nil => exact step x y h
  | cons z v ih =>
    change ‖L x‖ + (R * K) * (B.stepCost x z + B.chainCost z v y) ≤ 1 at h
    have htail := mul_nonneg (mul_nonneg hR0 hK0) (chainCost_nonneg B z y v)
    rw [mul_add, ← add_assoc] at h
    have hz := step x z (by linarith)
    refine (ih z ((add_le_add_left hz _).trans h)).trans ?_
    change ‖L z‖ + (R * K) * B.chainCost z v y ≤
      ‖L x‖ + (R * K) * (B.stepCost x z + B.chainCost z v y)
    rw [mul_add, ← add_assoc]
    exact add_le_add_left hz _

private theorem short_chain_log
    {K R : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hstep : ∀ x y : N.G, B.stepCost x y ≤ 1 →
      ‖ChartSpec.logCoords B.basis (y * x⁻¹)‖ ≤ K * B.stepCost x y)
    (hmult : ∀ x y : N.G, ‖ChartSpec.logCoords B.basis x‖ ≤ 1 →
      ‖ChartSpec.logCoords B.basis y‖ ≤ 1 →
      ‖ChartSpec.logCoords B.basis (x * y) - ChartSpec.logCoords B.basis y‖ ≤
        R * ‖ChartSpec.logCoords B.basis x‖)
    (g : N.G) {ε : ℝ} (hε : B.chainDistance 1 g < ε) (hε' : (R * K) * ε ≤ 1) :
    ‖ChartSpec.logCoords B.basis g‖ ≤ (R * K) * ε := by
  obtain ⟨v, hv⟩ := exists_lt_of_ciInf_lt hε
  have hn : 0 ≤ R * K := by positivity
  have h := mul_le_mul_of_nonneg_left hv.le hn
  have hstart : ‖ChartSpec.logCoords B.basis (1 : N.G)‖ +
      (R * K) * B.chainCost 1 v g ≤ 1 := by
    simpa only [logCoords_one B, norm_zero, zero_add] using h.trans hε'
  have hg := short_chain_cost B hK hR hstep hmult 1 g v hstart
  rw [logCoords_one B, norm_zero, zero_add] at hg
  exact hg.trans h

end Matching

private theorem coordinatePair_dist_right {d : ℕ} (x y z : Fin d → ℝ) :
    ‖coordinatePair z x - coordinatePair z y‖ ≤ ‖x - y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro ⟨i,j⟩
  by_cases hi : i = 0
  · simp [coordinatePair, hi]
  · simpa [coordinatePair, hi] using norm_le_pi_norm (x - y) j

private structure MultiplicationBounds {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (r K : ℝ) : Prop where
  size : ∀ x y : N.G, ‖ChartSpec.logCoords b x‖ ≤ r →
    ‖ChartSpec.logCoords b y‖ ≤ r → ‖ChartSpec.logCoords b (x * y)‖ ≤ K
  right : ∀ x y z : N.G, ‖ChartSpec.logCoords b x‖ ≤ r →
    ‖ChartSpec.logCoords b y‖ ≤ r → ‖ChartSpec.logCoords b z‖ ≤ r →
    ‖ChartSpec.logCoords b (x * z) - ChartSpec.logCoords b (y * z)‖ ≤
      K * ‖ChartSpec.logCoords b x - ChartSpec.logCoords b y‖
  left : ∀ x y z : N.G, ‖ChartSpec.logCoords b x‖ ≤ r →
    ‖ChartSpec.logCoords b y‖ ≤ r → ‖ChartSpec.logCoords b z‖ ≤ r →
    ‖ChartSpec.logCoords b (z * x) - ChartSpec.logCoords b (z * y)‖ ≤
      K * ‖ChartSpec.logCoords b x - ChartSpec.logCoords b y‖

private theorem multiplication_bounds (hb : GridsSpec.budgetStatement) (s k c r : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
      ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (X : FilteredNilmanifold N k)
        (B : AdaptedIntegralBasis X d),
        N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c →
        MultiplicationBounds B.basis (Q A r) (Q A C) := by
  obtain ⟨D,p,hmul⟩ := Chart.multiplication.{u,v} s
  let a := max c (max 0 r + 1)
  obtain ⟨C, hC⟩ := hb.2.2 p c a
  refine ⟨C, ?_⟩
  intro A hA N d X B hN ⟨hd, M, hM, hMA, hB⟩
  let log := ChartSpec.logCoords B.basis
  let H := max M ⌈Q A r⌉₊
  have hH : M ≤ H := le_max_left _ _
  have hR : Q A r ≤ (H : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right M ⌈Q A r⌉₊))
  have hB' : ChartSpec.RationalBasis B.basis H := fun i j l =>
    let ⟨q,hq,hMq⟩ := hB i j l
    ⟨q,hq,hMq.trans (by exact_mod_cast hH)⟩
  have hHR : (H : ℝ) ≤ Q A a := by
    dsimp only [H]
    rw [Nat.cast_max]
    apply max_le (hMA.trans (Q_mono hA (le_max_left _ _)))
    apply le_trans _ (Q_mono hA (le_max_right _ _))
    apply le_trans _ (Q_mul_bound hA 0 r)
    have hq : 0 < Q A r := Real.exp_pos _
    have h := (Nat.ceil_lt_add_one hq.le).le
    have h' := one_le_Q hA r
    have h'' := two_le_Q hA 0
    nlinarith [mul_nonneg (sub_nonneg.mpr h'') (sub_nonneg.mpr h')]
  have hbudget : (GridsSpec.budget d H p : ℝ) ≤ Q A C :=
    hC A d H hA (hM.trans hH) hd hHR
  obtain ⟨hprod, _⟩ := hmul N d H B.basis hN (hM.trans hH) hB'
  let F (z : Fin 2 × Fin d → ℝ) :=
    log (N.exp (ChartSpec.fromCoords B.basis (fun i => z (0,i))) *
      N.exp (ChartSpec.fromCoords B.basis (fun i => z (1,i))))
  have heq (x y : N.G) : F (coordinatePair (log x) (log y)) = log (x * y) := by
    have h := coord_mul_input B.basis x y
    change log (_ * _) = _
    rw [h.1, h.2]
  have hp (x y : N.G) (hx : ‖log x‖ ≤ Q A r) (hy : ‖log y‖ ≤ Q A r) :
      ‖coordinatePair (log x) (log y)‖ ≤ (H : ℝ) :=
    coordinatePair_norm _ _ (Nat.cast_nonneg _) (hx.trans hR) (hy.trans hR)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    change ‖log (x * y)‖ ≤ _
    rw [← heq]
    exact (boundedMap_norm hprod (hp x y hx hy)).trans hbudget
  · intro x y z hx hy hz
    change ‖log (x * z) - log (y * z)‖ ≤ _
    rw [← heq, ← heq]
    exact (boundedMap_dist hprod (hp x z hx hz) (hp y z hy hz)).trans
      (mul_le_mul hbudget (coordinatePair_dist_left _ _ _) (norm_nonneg _) (Real.exp_pos _).le)
  · intro x y z hx hy hz
    change ‖log (z * x) - log (z * y)‖ ≤ _
    rw [← heq, ← heq]
    exact (boundedMap_dist hprod (hp z x hz hx) (hp z y hz hy)).trans
      (mul_le_mul hbudget (coordinatePair_dist_right _ _ _) (norm_nonneg _) (Real.exp_pos _).le)

private theorem model_local_bounds (hb : GridsSpec.budgetStatement) (s k c : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
      ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (X : FilteredNilmanifold N k)
        (B : AdaptedIntegralBasis X d),
        N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c →
        (∀ x y : N.G, B.stepCost x y ≤ 1 →
          ‖ChartSpec.logCoords B.basis (y * x⁻¹)‖ ≤ Q A C * B.stepCost x y) ∧
        (∀ g : N.G, ‖ChartSpec.logCoords B.basis g‖ ≤ 1 →
          B.chainDistance 1 g ≤ Q A C * ‖ChartSpec.logCoords B.basis g‖) := by
  obtain ⟨D,p,hChart⟩ := Chart.coordinateChanges.{u,v} s k
  obtain ⟨C,hC⟩ := hb.2.2 p c c
  refine ⟨C, ?_⟩
  intro A hA N d X B hN ⟨hd,M,hM,hMA,hB⟩
  let E := orderedExponential (fun i => B.basis i)
  let log := ChartSpec.logCoords B.basis
  have hr (i : ℕ) : ∃ I : Set (Fin d), X.lieLayer i = (Submodule.span ℝ (B.basis '' I) : Set _) := by
    obtain ⟨j, _, hj⟩ := B.adapted_tail i
    exact ⟨{l | j ≤ l.val}, hj⟩
  obtain ⟨T,hT,_,hlog,hTo,hL0,hT0⟩ :=
    hChart N d M X.toFilteredLieGroup B.basis hN hM hB hr
  have hbudget : (GridsSpec.budget d M p : ℝ) ≤ Q A C := hC A d M hA hM hd hMA
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hTapply (g : N.G) : T (log g) = B.orderedChart g := by
    have hg : E (B.orderedChart g) = g := B.orderedChart.symm_apply_apply g
    have hh := hT (B.orderedChart g)
    change T (log (E (B.orderedChart g))) = B.orderedChart g at hh
    rwa [hg] at hh
  have hlogStep (g : N.G) (h : ‖B.orderedChart g‖ ≤ 1) :
      ‖log g‖ ≤ Q A C * ‖B.orderedChart g‖ := by
    have hE : E (B.orderedChart g) = g := B.orderedChart.symm_apply_apply g
    have h2 := boundedMap_dist hlog (h.trans hM') (x := B.orderedChart g) (y := 0)
      (by simpa only [norm_zero] using (Nat.cast_nonneg (α := ℝ) M))
    change ‖log (E (B.orderedChart g)) - log (E 0)‖ ≤ _ at h2
    rw [hE, show log (E 0) = 0 from hL0, sub_zero, sub_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hbudget (norm_nonneg _))
  constructor
  · intro x y hxy
    change min ‖B.orderedChart (x * y⁻¹)‖ ‖B.orderedChart (y * x⁻¹)‖ ≤ 1 at hxy
    unfold AdaptedIntegralBasis.stepCost
    rcases le_total ‖B.orderedChart (x * y⁻¹)‖ ‖B.orderedChart (y * x⁻¹)‖ with hh | hh
    · rw [min_eq_left hh] at hxy ⊢
      have heq : ‖log (y * x⁻¹)‖ = ‖log (x * y⁻¹)‖ := by
        change ‖ChartSpec.logCoords B.basis (y * x⁻¹)‖ = _
        rw [← show (x * y⁻¹)⁻¹ = y * x⁻¹ by group, logCoords_inv, norm_neg]
      rw [heq]
      exact hlogStep _ hxy
    · rw [min_eq_right hh] at hxy ⊢
      exact hlogStep _ hxy
  · intro g hg
    have h := boundedMap_dist hTo (hg.trans hM') (x := log g) (y := 0)
      (by simpa only [norm_zero] using (Nat.cast_nonneg (α := ℝ) M))
    rw [hTapply, hT0, sub_zero, sub_zero] at h
    have hcost : B.chainCost 1 [] g ≤ ‖B.orderedChart g‖ := by
      simp [AdaptedIntegralBasis.chainCost, AdaptedIntegralBasis.stepCost]
    exact (chainDistance_le_stepCost B _ _).trans (hcost.trans
      (h.trans (mul_le_mul_of_nonneg_right hbudget (norm_nonneg _))))

private theorem cosetMap_injective {N P : NilpotentLieGroup.{u,v}} {k l : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (f : P.G →* N.G) (hf : Y.lattice = X.lattice.comap f) :
    Function.Injective (cosetMap f hf.le) := by
  intro x y h
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  change QuotientGroup.mk (f a) = (QuotientGroup.mk (f b) : X.Quotient) at h
  apply QuotientGroup.eq.mpr
  rw [hf, Subgroup.mem_comap, map_mul, map_inv]
  exact QuotientGroup.eq.mp h

private theorem matrix_coordinates {V W : Type u} {d e : ℕ}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin d) ℝ V) (a : Module.Basis (Fin e) ℝ W)
    (L : V →ₗ[ℝ] W) {M : ℕ}
    (hL : ∀ i j, RationalEntryHeightAtMost (a.repr (L (b i)) j) M) :
    ∃ T : Matrix (Fin e) (Fin d) ℚ, RationalOpsSpec.MatrixBounded M T ∧
      ∀ x, T.map ((↑) : ℚ → ℝ) *ᵥ (b.equivFun x) = a.equivFun (L x) := by
  classical
  choose t ht ht' using hL
  let T : Matrix (Fin e) (Fin d) ℚ := fun j i => t i j
  refine ⟨T, fun i j => ?_, ?_⟩
  · exact_mod_cast ht' j i
  · intro x
    have hT : T.map ((↑) : ℚ → ℝ) = L.toMatrix b a := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      change (t j i : ℝ) = _
      exact ht j i
    rw [hT]
    exact L.toMatrix_mulVec_repr b a x

private theorem model_box_reps (hb : GridsSpec.budgetStatement)
    (hfund : GridsSpec.fundamentalBoxStatement.{u,v}) (s k c : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
      ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (X : FilteredNilmanifold N k)
        (B : AdaptedIntegralBasis X d),
        N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c →
        (∀ x : X.Quotient, ∃ g : N.G, QuotientGroup.mk g = x ∧
          ‖ChartSpec.logCoords B.basis g‖ ≤ Q A C) ∧
        (∀ x y : X.Quotient, B.quotientDistance x y ≤ Q A C) := by
  obtain ⟨c₀,h₀⟩ := hfund s k
  obtain ⟨C,hC⟩ := hb.2.2 c₀ c c
  refine ⟨C, ?_⟩
  intro A hA N d X B hN ⟨hd,M,hM,hMA,hB⟩
  have hm : (GridsSpec.budget d M c₀ : ℝ) ≤ Q A C := hC A d M hA hM hd hMA
  obtain ⟨hbox,hpt,hdia⟩ := h₀ N d M X B hN hM hB
  refine ⟨?_, fun x y => (hdia x y).trans hm⟩
  intro x
  obtain ⟨g, ⟨hg,hx⟩, _⟩ := hbox.2.2.2.1 x
  exact ⟨g,hx,(hpt g hg).1.trans hm⟩

private theorem model_outer_grid (hb : GridsSpec.budgetStatement)
    (hgrid : GridsSpec.ambientGridsStatement.{u,v}) (s k c : ℕ) :
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
      ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (X : FilteredNilmanifold N k)
        (B : AdaptedIntegralBasis X d),
        N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A C ∧
          ∀ g ∈ X.lattice, ChartSpec.logCoords B.basis g ∈ GridsSpec.DenominatorGrid d q := by
  obtain ⟨b,hb'⟩ := hgrid s k
  obtain ⟨C,hC⟩ := hb.2.2 b c c
  refine ⟨C, ?_⟩
  intro A hA N d X B hN ⟨hd,M,hM,hMA,hB⟩
  obtain ⟨i,q,hi,hq,hgrid,hlog⟩ := hb' N d M X B hN hM hB
  exact ⟨q,hgrid.1,(by exact_mod_cast hq : (q : ℝ) ≤ GridsSpec.budget d M b).trans
    (hC A d M hA hM hd hMA),hlog⟩

private theorem denominatorGrid_sub {d q D : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ GridsSpec.DenominatorGrid d q) (hy : y ∈ GridsSpec.DenominatorGrid d D) :
    x - y ∈ GridsSpec.DenominatorGrid d (q * D) := by
  intro i
  obtain ⟨z,hz⟩ := hx i
  obtain ⟨w,hw⟩ := hy i
  refine ⟨(D : ℤ) * z - (q : ℤ) * w, ?_⟩
  push_cast
  rw [Pi.sub_apply, ← hz, ← hw]
  ring

private theorem matrix_projection_gap (c : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ) (d e q M : ℕ), 2 ≤ A →
      (d : ℝ) ≤ A ^ c → (e : ℝ) ≤ A ^ c →
      0 < q → 1 ≤ M → (q : ℝ) ≤ Q A c → (M : ℝ) ≤ Q A c →
      ∀ (T : Matrix (Fin d) (Fin e) ℚ) (J : Matrix (Fin e) (Fin d) ℚ),
        RationalOpsSpec.MatrixBounded M T → RationalOpsSpec.MatrixBounded M J →
        ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Q A C ∧
          ∀ x ∈ GridsSpec.DenominatorGrid d q,
            let y := x - T.map ((↑) : ℚ → ℝ) *ᵥ (J.map ((↑) : ℚ → ℝ) *ᵥ x)
            y ≠ 0 → 1 / (D : ℝ) ≤ ‖y‖ := by
  obtain ⟨c₁,h₁⟩ := projectionGap c
  let e₁ := max c c₁
  obtain ⟨c₂,h₂⟩ := projectionGap e₁
  refine ⟨max c c₂ + 1, ?_⟩
  intro A d e q M hA hd he hq hM hqA hMA T J hT hJ
  obtain ⟨D₁,hD₁,hD₁A,hD₁grid⟩ := h₁ A d e M q hA hd he hM hq hMA hqA J hJ
  have hp := pow_le_pow_right₀ (by linarith : 1 ≤ A) (le_max_left c c₁)
  obtain ⟨D₂,hD₂,hD₂A,hD₂grid⟩ := h₂ A e d M D₁ hA (he.trans hp) (hd.trans hp) hM hD₁
    (hMA.trans (Q_mono hA (le_max_left _ _))) (hD₁A.trans (Q_mono hA (le_max_right _ _))) T hT
  refine ⟨q * D₂, Nat.mul_pos hq hD₂, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hqA hD₂A (Nat.cast_nonneg _) (Real.exp_pos _).le).trans
      (Q_mul_bound hA _ _)
  · intro x hx y hy
    exact denominatorGrid_gap (Nat.mul_pos hq hD₂)
      (denominatorGrid_sub hx (hD₂grid _ (hD₁grid x hx).1).1) hy

section Comparison

variable {N P : NilpotentLieGroup.{u,v}} {k l d e : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e)
    (f : P.G →* N.G) (hf : Y.lattice = X.lattice.comap f)

local notation "logN" => ChartSpec.logCoords B.basis
local notation "logP" => ChartSpec.logCoords E.basis

private theorem comparison_from_log_estimates
    (T : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (J : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ))
    (hJ : Function.LeftInverse J T) (hfLog : ∀ g, logN (f g) = T (logP g))
    (H K : ℝ) (hH : 1 ≤ H) (hK : 4 * H ^ 8 ≤ K)
    (hTbound : ∀ v, ‖T v‖ ≤ H * ‖v‖) (hJbound : ∀ v, ‖J v‖ ≤ H * ‖v‖)
    {Good : P.G → Prop}
    (hrep : ∀ q : Y.Quotient, ∃ x : P.G, QuotientGroup.mk x = q ∧ Good x)
    (hdiaN : ∀ x y, B.quotientDistance x y ≤ H)
    (hdiaP : ∀ x y, E.quotientDistance x y ≤ H)
    (hnearN : ∀ g ε, B.chainDistance 1 g < ε → H ^ 2 * ε ≤ 1 →
      ‖logN g‖ ≤ H ^ 2 * ε)
    (hnearP : ∀ g ε, E.chainDistance 1 g < ε → H ^ 2 * ε ≤ 1 →
      ‖logP g‖ ≤ H ^ 2 * ε)
    (hstepN : ∀ g, ‖logN g‖ ≤ 1 → B.chainDistance 1 g ≤ H * ‖logN g‖)
    (hstepP : ∀ g, ‖logP g‖ ≤ 1 → E.chainDistance 1 g ≤ H * ‖logP g‖)
    (hgap : ∀ γ ∈ X.lattice, logN γ - T (J (logN γ)) ≠ 0 →
      1 / H ≤ ‖logN γ - T (J (logN γ))‖)
    (hperturb : ∀ x y, Good x → Good y → ∀ w : N.G, ‖logN w‖ ≤ 1 →
      ‖logN ((f x)⁻¹ * w * f y) - logN ((f x)⁻¹ * f y)‖ ≤ H ^ 2 * ‖logN w‖) :
    embeddingComparison B E f hf.le K := by
  let r := 1 / (4 * H ^ 7)
  have hH0 : 0 < H := by linarith
  have hlarge : H ≤ K * r := by
    dsimp [r]
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 4 * H ^ 7)).mpr
    calc
      _ = 4 * H ^ 8 := by ring
      _ ≤ K := hK
  have hK4 : H ^ 4 ≤ K := by
    have h := pow_le_pow_right₀ hH (show 4 ≤ 8 by decide)
    linarith [show 0 ≤ H ^ 8 by positivity]
  have hK0 : 0 ≤ K := (by positivity : 0 ≤ H ^ 4).trans hK4
  have small {ε : ℝ} (hε : 0 ≤ ε) (hεr : ε ≤ r) :
      H ^ 2 * ε ≤ 1 ∧ H ^ 3 * ε ≤ 1 ∧ 2 * H ^ 6 * ε < 1 / H := by
    have hr' : ε * (4 * H ^ 7) ≤ 1 := (le_div_iff₀ (by positivity)).mp hεr
    have hp7 (i : ℕ) (hi : i ≤ 7) : H ^ i * ε ≤ H ^ 7 * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH hi) hε
    refine ⟨by linarith [hp7 2 (by decide)], by linarith [hp7 3 (by decide)], ?_⟩
    apply (lt_div_iff₀ hH0).mpr
    nlinarith only [hr']
  refine ⟨cosetMap_injective f hf, ?_⟩
  intro q₁ q₂
  obtain ⟨x, rfl, hx⟩ := hrep q₁
  obtain ⟨y, rfl, hy⟩ := hrep q₂
  change (B.quotientDistance (QuotientGroup.mk (f x)) (QuotientGroup.mk (f y)) ≤
    K * E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)) ∧
    (E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) ≤
    K * B.quotientDistance (QuotientGroup.mk (f x)) (QuotientGroup.mk (f y)))
  constructor
  · apply quotient_bound_from_matches hK0 hlarge (hdiaN _ _)
    intro ε hε hεr
    obtain ⟨γ,hγ⟩ := coset_small_match E x y hε
    have hε0 := (chainDistance_nonneg E _ _).trans hγ.le
    obtain ⟨hε₂,hε₃,_⟩ := small hε0 hεr
    let g : P.G := x * γ * y⁻¹
    let γ' : X.lattice := ⟨f γ, Subgroup.mem_comap.mp (hf ▸ γ.2)⟩
    have hlog := hnearP g ε hγ hε₂
    have hfg : ‖logN (f g)‖ ≤ H ^ 3 * ε := by
      rw [hfLog, show H ^ 3 * ε = H * (H ^ 2 * ε) by ring]
      exact (hTbound _).trans (mul_le_mul_of_nonneg_left hlog hH0.le)
    have hmatch : B.quotientDistance (QuotientGroup.mk (f x)) (QuotientGroup.mk (f y)) ≤
        B.chainDistance 1 (f g) := by
      simpa only [g, map_mul, map_inv, γ'] using coset_le_match B (f x) (f y) γ'
    refine hmatch.trans ((hstepN _ (hfg.trans hε₃)).trans ?_)
    calc
      _ ≤ H * (H ^ 3 * ε) := mul_le_mul_of_nonneg_left hfg hH0.le
      _ = H ^ 4 * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK4 hε0
  · apply quotient_bound_from_matches hK0 hlarge (hdiaP _ _)
    intro ε hε hεr
    obtain ⟨γ,hγ⟩ := coset_small_match B (f x) (f y) hε
    have hε0 := (chainDistance_nonneg B _ _).trans hγ.le
    obtain ⟨hε₂,hε₃,hεgap⟩ := small hε0 hεr
    let w : N.G := f x * (γ : N.G) * (f y)⁻¹
    have hlog := hnearN w ε hγ hε₂
    let U : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.id - T.comp J
    have hU (v : Fin d → ℝ) : ‖U v‖ ≤ (2 * H ^ 2) * ‖v‖ := by
      change ‖v - T (J v)‖ ≤ _
      calc
        _ ≤ ‖v‖ + ‖T (J v)‖ := norm_sub_le _ _
        _ ≤ ‖v‖ + H * (H * ‖v‖) :=
          add_le_add_right ((hTbound _).trans (mul_le_mul_of_nonneg_left (hJbound _) hH0.le)) _
        _ ≤ _ := by
          have h : 1 ≤ H ^ 2 := one_le_pow₀ hH
          nlinarith [mul_nonneg (sub_nonneg.mpr h) (norm_nonneg v)]
    have hUmap (a : P.G) : U (logN (f a)) = 0 := by
      rw [hfLog]
      change T (logP a) - T (J (T (logP a))) = 0
      rw [hJ _, sub_self]
    have hUxy : U (logN ((f x)⁻¹ * f y)) = 0 := by
      simpa only [map_mul, map_inv] using hUmap (x⁻¹ * y)
    have hγw : (f x)⁻¹ * w * f y = (γ : N.G) := by dsimp [w]; group
    have hp := hperturb x y hx hy w (hlog.trans hε₂)
    rw [hγw] at hp
    have huh : ‖U (logN γ)‖ < 1 / H := by
      have hUeq : U (logN γ - logN ((f x)⁻¹ * f y)) = U (logN γ) := by
        rw [map_sub, hUxy, sub_zero]
      rw [← hUeq]
      calc
        _ ≤ (2 * H ^ 2) * ‖logN γ - logN ((f x)⁻¹ * f y)‖ := hU _
        _ ≤ (2 * H ^ 2) * (H ^ 2 * (H ^ 2 * ε)) :=
          mul_le_mul_of_nonneg_left
            (hp.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) (by positivity)
        _ = 2 * H ^ 6 * ε := by ring
        _ < _ := hεgap
    have hu0 : U (logN γ) = 0 := by
      by_contra h
      exact not_le_of_gt huh (hgap γ γ.2 h)
    have hfix : logN γ = T (J (logN γ)) := sub_eq_zero.mp hu0
    let δ := P.exp (E.basis.equivFun.symm (J (logN γ)))
    have hδ : f δ = (γ : N.G) := by
      have hinj : Function.Injective logN :=
        B.basis.equivFun.injective.comp (Bch.diffeomorphism N).2.1.injective
      apply hinj
      rw [hfLog]
      change T (E.basis.equivFun (P.log (P.exp _))) = logN γ
      rw [(Bch.diffeomorphism P).1 _, E.basis.equivFun.apply_symm_apply, ← hfix]
    let δ' : Y.lattice := ⟨δ, hf.symm ▸ (Subgroup.mem_comap.mpr (hδ.symm ▸ γ.2))⟩
    let g := x * (δ' : P.G) * y⁻¹
    have hfg : f g = w := by
      simp only [g, map_mul, map_inv, δ', hδ, w]
    have hlogP : ‖logP g‖ ≤ H ^ 3 * ε := by
      have heq : J (logN w) = logP g := by rw [← hfg, hfLog, hJ _]
      rw [← heq, show H ^ 3 * ε = H * (H ^ 2 * ε) by ring]
      exact (hJbound _).trans (mul_le_mul_of_nonneg_left hlog hH0.le)
    refine (coset_le_match E x y δ').trans ((hstepP _ (hlogP.trans hε₃)).trans ?_)
    calc
      _ ≤ H * (H ^ 3 * ε) := mul_le_mul_of_nonneg_left hlogP hH0.le
      _ = H ^ 4 * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK4 hε0

end Comparison

private theorem ceil_Q_bound {A : ℝ} (hA : 2 ≤ A) (c : ℕ) :
    (⌈Q A c⌉₊ : ℝ) ≤ Q A (max 0 c + 1) := by
  have h : (⌈Q A c⌉₊ : ℝ) ≤ Q A c + 1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos (power A c)).le).le
  have h' := one_le_Q hA c
  have h'' := two_le_Q hA 0
  apply le_trans _ (Q_mul_bound hA 0 c)
  nlinarith [mul_nonneg (sub_nonneg.mpr h'') (sub_nonneg.mpr h')]

private theorem power_le_Q {A : ℝ} (_hA : 2 ≤ A) (c : ℕ) : A ^ c ≤ Q A c := by
  have h := Real.add_one_le_exp (A ^ c)
  dsimp [Q, power]
  linarith

private theorem four_le_Q_two {A : ℝ} (hA : 2 ≤ A) : 4 ≤ Q A 2 := by
  have hAp : 4 ≤ A ^ 2 := by nlinarith
  have h := Real.add_one_le_exp (A ^ 2)
  dsimp [Q, power]
  linarith

private theorem injectionFromGrids (hb : GridsSpec.budgetStatement)
    (hfund : GridsSpec.fundamentalBoxStatement.{u,v})
    (houter : GridsSpec.ambientGridsStatement.{u,v}) : injectionStatement.{u,v} := by
  classical
  intro s t k l c
  let mBound := max 0 c + 1
  let opBound := max c mBound + 1
  obtain ⟨repN,hrepN⟩ := model_box_reps.{u,v} hb hfund s k c
  obtain ⟨repP,hrepP⟩ := model_box_reps.{u,v} hb hfund t l c
  obtain ⟨cutN,hcutN⟩ := model_local_bounds.{u,v} hb s k c
  obtain ⟨cutP,hcutP⟩ := model_local_bounds.{u,v} hb t l c
  obtain ⟨oBound,ho⟩ := model_outer_grid.{u,v} hb houter s k c
  let gridInput := c + mBound + oBound
  obtain ⟨gBound,hg⟩ := matrix_projection_gap gridInput
  let r₁ := max repP opBound + 1
  obtain ⟨b₁,hb₁⟩ := multiplication_bounds.{u,v} hb s k c r₁
  let r₂ := max r₁ b₁
  obtain ⟨b₂,hb₂⟩ := multiplication_bounds.{u,v} hb s k c r₂
  obtain ⟨b₃,hb₃⟩ := multiplication_bounds.{u,v} hb t l c 0
  let expo := repN + repP + cutN + cutP + gBound + opBound + b₁ + b₂ + b₃
  refine ⟨max 2 (3 + expo) + 1, ?_⟩
  intro A hA N P d e X Y B E hN hP hB hE f L _ hfExp hL ⟨Linv,hLinv,hLinvH⟩ hf
  let M := ⌈Q A c⌉₊
  have hM : 1 ≤ M := by
    exact_mod_cast ((one_le_Q hA c).trans (Nat.le_ceil (Q A c)))
  have hMA : (M : ℝ) ≤ Q A mBound := ceil_Q_bound hA c
  obtain ⟨T, hT, hT'⟩ := matrix_coordinates E.basis B.basis L.toLinearMap (M := M) (fun i j =>
    let ⟨q, hq, h⟩ := hL i j
    ⟨q, hq, h.trans (Nat.le_ceil _)⟩)
  obtain ⟨J, hJ, hJ'⟩ := matrix_coordinates B.basis E.basis Linv (M := M) (fun i j =>
    let ⟨q, hq, h⟩ := hLinvH i j
    ⟨q, hq, h.trans (Nat.le_ceil _)⟩)
  let Tℝ := (T.map ((↑) : ℚ → ℝ)).mulVecLin
  let Jℝ := (J.map ((↑) : ℚ → ℝ)).mulVecLin
  let logN := ChartSpec.logCoords B.basis
  let logP := ChartSpec.logCoords E.basis
  have hleft : Function.LeftInverse Jℝ Tℝ := by
    intro x
    have h := hT' (E.basis.equivFun.symm x)
    rw [E.basis.equivFun.apply_symm_apply] at h
    change Tℝ x = _ at h
    rw [h]
    change J.map ((↑) : ℚ → ℝ) *ᵥ (B.basis.equivFun (L (E.basis.equivFun.symm x))) = _
    rw [hJ', hLinv _, E.basis.equivFun.apply_symm_apply]
  have hfLog (x : P.G) : logN (f x) = Tℝ (logP x) := by
    have hlog := (Bch.diffeomorphism P).2.1 x
    calc
      logN (f x) = logN (N.exp (L (P.log x))) := by
        conv_lhs => rw [← hlog]
        rw [hfExp]
      _ = Tℝ (logP x) := by
        change B.basis.equivFun (N.log (N.exp (L (P.log x)))) = _
        rw [(Bch.diffeomorphism N).1 _]
        exact (hT' (P.log x)).symm
  have hTnorm (v : Fin e → ℝ) : ‖Tℝ v‖ ≤ Q A opBound * ‖v‖ := by
    have h := RationalOps.realSize T M hT v
    rw [Fintype.card_fin] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (mul_le_mul ((hE.1).trans (power_le_Q hA c)) hMA (Nat.cast_nonneg _)
      (Real.exp_pos _).le).trans (Q_mul_bound hA c mBound)
  have hJnorm (v : Fin d → ℝ) : ‖Jℝ v‖ ≤ Q A opBound * ‖v‖ := by
    have h := RationalOps.realSize J M hJ v
    rw [Fintype.card_fin] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (mul_le_mul ((hB.1).trans (power_le_Q hA c)) hMA (Nat.cast_nonneg _)
      (Real.exp_pos _).le).trans (Q_mul_bound hA c mBound)
  let H := Q A expo
  have hH : 1 ≤ H := one_le_Q hA _
  have hH0 : 0 < H := Real.exp_pos _
  have widen (b : ℕ) (h : b ≤ expo) : Q A b ≤ H := Q_mono hA h
  have hK : 4 * H ^ 8 ≤ Q A (max 2 (3 + expo) + 1) := by
    have h8 : (8 : ℝ) ≤ A ^ 3 := by
      exact (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hA _)
    exact (mul_le_mul (four_le_Q_two hA) (Q_pow_card_bound hA hH0.le (le_refl H) h8)
      (by positivity) (Real.exp_pos _).le).trans (Q_mul_bound hA _ _)
  obtain ⟨q,hq,hqA,hqGrid⟩ := ho A hA N d X B hN hB
  have hpc : A ^ c ≤ A ^ gridInput := pow_le_pow_right₀ (by linarith) (by dsimp [gridInput]; omega)
  obtain ⟨D,hD,hDA,hGap⟩ := hg A d e q M hA (hB.1.trans hpc) (hE.1.trans hpc) hq hM
    (hqA.trans (Q_mono hA (by dsimp [gridInput]; omega)))
    (hMA.trans (Q_mono hA (by dsimp [gridInput]; omega))) T J hT hJ
  have hgapsep (γ : N.G) (hγ : γ ∈ X.lattice)
      (hneq : logN γ - Tℝ (Jℝ (logN γ)) ≠ 0) :
      1 / H ≤ ‖logN γ - Tℝ (Jℝ (logN γ))‖ := by
    have hdH : (D : ℝ) ≤ H := hDA.trans (widen _ (by dsimp [expo]; omega))
    exact (one_div_le_one_div_of_le (by positivity) hdH).trans
      (hGap (logN γ) (hqGrid γ hγ) hneq)
  obtain ⟨_,hdN⟩ := hrepN A hA N d X B hN hB
  obtain ⟨hrP,hdP⟩ := hrepP A hA P e Y E hP hE
  obtain ⟨hcN,hsN⟩ := hcutN A hA N d X B hN hB
  obtain ⟨hcP,hsP⟩ := hcutP A hA P e Y E hP hE
  have hW₁ := hb₁ A hA N d X B hN hB
  have hW₂ := hb₂ A hA N d X B hN hB
  have hW₃ := hb₃ A hA P e Y E hP hE
  have ht₁ : (1 : ℝ) ≤ Q A r₁ := one_le_Q hA _
  have ht₃ : (1 : ℝ) ≤ Q A 0 := one_le_Q hA _
  have hmN (x y : N.G) (hx : ‖logN x‖ ≤ 1) (hy : ‖logN y‖ ≤ 1) :
      ‖logN (x * y) - logN y‖ ≤ H * ‖logN x‖ := by
    have hz : ‖logN (1 : N.G)‖ ≤ Q A r₁ := by
      change ‖ChartSpec.logCoords B.basis (1 : N.G)‖ ≤ _
      rw [logCoords_one, norm_zero]
      exact (Real.exp_pos _).le
    have hh := hW₁.right x 1 y (hx.trans ht₁) hz (hy.trans ht₁)
    rw [one_mul, logCoords_one, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (widen _ (by dsimp [expo]; omega)) (norm_nonneg _))
  have hmP (x y : P.G) (hx : ‖logP x‖ ≤ 1) (hy : ‖logP y‖ ≤ 1) :
      ‖logP (x * y) - logP y‖ ≤ H * ‖logP x‖ := by
    have hz : ‖logP (1 : P.G)‖ ≤ Q A 0 := by
      change ‖ChartSpec.logCoords E.basis (1 : P.G)‖ ≤ _
      rw [logCoords_one, norm_zero]
      exact (Real.exp_pos _).le
    have hh := hW₃.right x 1 y (hx.trans ht₃) hz (hy.trans ht₃)
    rw [one_mul, logCoords_one, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (widen _ (by dsimp [expo]; omega)) (norm_nonneg _))
  have hrep (a : Y.Quotient) : ∃ x : P.G, QuotientGroup.mk x = a ∧ ‖logP x‖ ≤ Q A repP :=
    hrP a
  refine comparison_from_log_estimates B E f hf Tℝ Jℝ hleft hfLog H _ hH hK
    (fun v => (hTnorm v).trans (mul_le_mul_of_nonneg_right (widen _ (by dsimp [expo]; omega))
      (norm_nonneg _)))
    (fun v => (hJnorm v).trans (mul_le_mul_of_nonneg_right (widen _ (by dsimp [expo]; omega))
      (norm_nonneg _))) hrep
    (fun x y => (hdN x y).trans (widen _ (by dsimp [expo]; omega)))
    (fun x y => (hdP x y).trans (widen _ (by dsimp [expo]; omega)))
    ?_ ?_ ?_ ?_ hgapsep ?_
  · intro g ε hε hε'
    rw [pow_two] at hε' ⊢
    apply short_chain_log B hH hH _ hmN g hε hε'
    intro x y hs
    exact (hcN x y hs).trans (mul_le_mul_of_nonneg_right
      (widen _ (by dsimp [expo]; omega)) (chainCost_nonneg B x y []))
  · intro g ε hε hε'
    rw [pow_two] at hε' ⊢
    apply short_chain_log E hH hH _ hmP g hε hε'
    intro x y hs
    exact (hcP x y hs).trans (mul_le_mul_of_nonneg_right
      (widen _ (by dsimp [expo]; omega)) (chainCost_nonneg E x y []))
  · intro g h
    exact (hsN g h).trans (mul_le_mul_of_nonneg_right
      (widen _ (by dsimp [expo]; omega)) (norm_nonneg _))
  · intro g h
    exact (hsP g h).trans (mul_le_mul_of_nonneg_right
      (widen _ (by dsimp [expo]; omega)) (norm_nonneg _))
  · intro x y hx hy w hw
    have hfsize (x : P.G) (hx : ‖logP x‖ ≤ Q A repP) :
        ‖logN (f x)‖ ≤ Q A r₁ := by
      rw [hfLog]
      exact (hTnorm _).trans ((mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans
        (by rw [mul_comm]; exact Q_mul_bound hA repP opBound))
    have hfx : ‖logN (f x)⁻¹‖ ≤ Q A r₁ := by
      change ‖ChartSpec.logCoords B.basis (f x)⁻¹‖ ≤ _
      rw [logCoords_inv, norm_neg]
      exact hfsize x hx
    have hfy := hfsize y hy
    have hwr := hw.trans ht₁
    have hc₁ (g : N.G) (hg : ‖logN g‖ ≤ Q A r₁) :
        ‖logN ((f x)⁻¹ * g)‖ ≤ Q A r₂ :=
      (hW₁.size _ _ hfx hg).trans (Q_mono hA (le_max_right _ _))
    have hright (g : N.G) (hg : ‖logN g‖ ≤ Q A r₁) :
        ‖logN ((f x)⁻¹ * g * f y) - logN ((f x)⁻¹ * f y)‖ ≤
        Q A b₂ * ‖logN ((f x)⁻¹ * g) - logN (f x)⁻¹‖ :=
      hW₂.right _ _ _ (hc₁ g hg) (hfx.trans (Q_mono hA (le_max_left _ _)))
        (hfy.trans (Q_mono hA (le_max_left _ _)))
    have hz : ‖logN (1 : N.G)‖ ≤ Q A r₁ := by
      change ‖ChartSpec.logCoords B.basis (1 : N.G)‖ ≤ _
      rw [logCoords_one, norm_zero]
      exact (Real.exp_pos _).le
    have hleft := hW₁.left w 1 (f x)⁻¹ hwr hz hfx
    rw [mul_one, logCoords_one, sub_zero] at hleft
    calc
      _ ≤ Q A b₂ * ‖logN ((f x)⁻¹ * w) - logN (f x)⁻¹‖ := hright w hwr
      _ ≤ Q A b₂ * (Q A b₁ * ‖logN w‖) := mul_le_mul_of_nonneg_left hleft (Real.exp_pos _).le
      _ ≤ H * (H * ‖logN w‖) := by
        apply mul_le_mul (widen _ (by dsimp [expo]; omega)) _
          (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hH0.le
        exact mul_le_mul_of_nonneg_right (widen _ (by dsimp [expo]; omega)) (norm_nonneg _)
      _ = _ := by ring

private theorem cast_matrix_mul {a b c : ℕ} (T : Matrix (Fin a) (Fin b) ℚ)
    (U : Matrix (Fin b) (Fin c) ℚ) :
    (T * U).map ((↑) : ℚ → ℝ) = T.map ((↑) : ℚ → ℝ) * U.map ((↑) : ℚ → ℝ) :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem matrix_entry_height {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {a b : ℕ}
    (ba : Module.Basis (Fin a) ℝ V) (bb : Module.Basis (Fin b) ℝ W)
    (F : V →ₗ[ℝ] W) (T : Matrix (Fin b) (Fin a) ℚ) {M : ℕ}
    (hT : RationalOpsSpec.MatrixBounded M T)
    (heq : ∀ x, T.map ((↑) : ℚ → ℝ) *ᵥ (ba.equivFun x) = bb.equivFun (F x)) :
    ∀ i j, RationalEntryHeightAtMost (bb.repr (F (ba i)) j) M := by
  classical
  intro i j
  refine ⟨T j i, ?_, by exact_mod_cast hT j i⟩
  specialize heq (ba i)
  have hcoord : ba.equivFun (ba i) = Pi.single i 1 := by
    ext l
    by_cases h : i = l
    · subst l
      simp
    · simp [Module.Basis.equivFun_self, h, Ne.symm h]
  rw [hcoord, Matrix.mulVec_single_one] at heq
  exact congrFun heq j

private theorem budget_positive (d M c : ℕ) (hM : 1 ≤ M) :
    1 ≤ GridsSpec.budget d M c := by
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  exact Nat.succ_le_iff.mpr (by positivity)

private theorem budget_ge_height (d M c : ℕ) (hM : 1 ≤ M) :
    M ≤ GridsSpec.budget d M c := by
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  have hp : 1 ≤ (d + 2) ^ (3 * c) := Nat.succ_le_iff.mpr (by positivity)
  calc
    M ≤ (d + 2) * M := Nat.le_mul_of_pos_left M (by omega)
    _ = ((d + 2) * M) ^ 1 := by rw [pow_one]
    _ ≤ _ := pow_le_pow_right₀ (Nat.succ_le_iff.mpr (by positivity)) hp

private theorem matrix_comp_bound {a b c d M : ℕ} (hb : b ≤ d) (hM : 1 ≤ M)
    {T : Matrix (Fin a) (Fin b) ℚ} {U : Matrix (Fin b) (Fin c) ℚ}
    (hT : RationalOpsSpec.MatrixBounded M T) (hU : RationalOpsSpec.MatrixBounded M U) :
    RationalOpsSpec.MatrixBounded (GridsSpec.budget d M 1) (T * U) := by
  let H := GridsSpec.budget d M 0
  have hH := budget_positive d M 0 hM
  have hMH := budget_ge_height d M 0 hM
  have h := RationalOps.matrixProduct T U H H hH hH
    (fun i j => (hT i j).trans hMH) (fun i j => (hU i j).trans hMH)
  rw [Fintype.card_fin] at h
  intro i j
  exact (h i j).trans (RationalOps.iteratedGrowth d M 0 b hM hb).1.2.2.1

private theorem matrix_section_controlled {d e M : ℕ} (he : e ≤ d) (hM : 1 ≤ M)
    (T : Matrix (Fin d) (Fin e) ℚ) (hT : RationalOpsSpec.MatrixBounded M T)
    (hInjective : Function.Injective ((T.map ((↑) : ℚ → ℝ)).mulVecLin)) :
    ∃ J : Matrix (Fin e) (Fin d) ℚ, RationalOpsSpec.MatrixBounded (GridsSpec.budget d M 1) J ∧
      Function.LeftInverse (J.map ((↑) : ℚ → ℝ)).mulVecLin (T.map ((↑) : ℚ → ℝ)).mulVecLin := by
  let H := GridsSpec.budget d M 0
  have hH := budget_positive d M 0 hM
  have hMH := budget_ge_height d M 0 hM
  obtain ⟨J,hJ,hTJ,_⟩ := RationalOps.section T H hH (fun i j => (hT i j).trans hMH)
  rw [Fintype.card_fin] at hJ
  refine ⟨J, (fun i j => (hJ i j).trans (RationalOps.iteratedGrowth d M 0 e hM he).1.2.2.2.2.1), ?_⟩
  intro x
  apply hInjective
  change T.map ((↑) : ℚ → ℝ) *ᵥ (J.map ((↑) : ℚ → ℝ) *ᵥ (T.map ((↑) : ℚ → ℝ) *ᵥ x)) =
    T.map ((↑) : ℚ → ℝ) *ᵥ x
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← cast_matrix_mul, ← cast_matrix_mul, hTJ]

private theorem controlledModel_mono {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d)
    {A : ℝ} (hA : 2 ≤ A) {c C : ℕ} (hc : c ≤ C) (h : ControlledModel B A c) :
    ControlledModel B A C := by
  obtain ⟨hd,M,hM,hMA,hB⟩ := h
  exact ⟨hd.trans (pow_le_pow_right₀ (by linarith) hc), M, hM, hMA.trans (Q_mono hA hc), hB⟩

private theorem subgroup_coordinate_matrices
    {N P : NilpotentLieGroup.{u,v}} {k d e : ℕ} {X : FilteredNilmanifold N k}
    {Y : FilteredNilmanifold P k}
    (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e)
    (S : LieSubalgebra ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ S)
    (b : Module.Basis (Fin e) ℝ P.Algebra) (L : P.Algebra ≃ₗ⁅ℝ⁆ S)
    {M : ℕ} (hM : 1 ≤ M) (he : e ≤ d)
    (ha : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) M)
    (hab : GridsSpec.BoundedChange a (b.map L.toLinearEquiv) M)
    (hbE : GridsSpec.BoundedChange b E.basis M) :
    let L' := S.incl.comp L.toLieHom
    let H₁ := GridsSpec.budget d M 1
    let H₂ := GridsSpec.budget d H₁ 1
    let H₃ := GridsSpec.budget d H₂ 1
    (∀ i j, RationalEntryHeightAtMost (B.basis.repr (L' (E.basis i)) j) H₂) ∧
    ∃ J : N.Algebra →ₗ[ℝ] P.Algebra, Function.LeftInverse J L' ∧
      ∀ j i, RationalEntryHeightAtMost (E.basis.repr (J (B.basis j)) i) H₃ := by
  intro L' H₁ H₂ H₃
  obtain ⟨T₀,hT₀,heq₀⟩ := matrix_coordinates a B.basis S.incl.toLinearMap ha
  obtain ⟨T₁,hT₁,heq₁⟩ := matrix_coordinates b a L.toLinearEquiv.toLinearMap (fun i j => by
    have h := hab.1 i j
    rw [Module.Basis.map_apply] at h
    exact h)
  obtain ⟨T₂,hT₂,heq₂⟩ := matrix_coordinates E.basis b (LinearMap.id (R := ℝ)) hbE.1
  let T := (T₀ * T₁) * T₂
  have hT₀₁ : RationalOpsSpec.MatrixBounded H₁ (T₀ * T₁) :=
    matrix_comp_bound he hM hT₀ hT₁
  have hMH₁ : M ≤ H₁ := budget_ge_height d M 1 hM
  have hH₁ := hM.trans hMH₁
  have hT : RationalOpsSpec.MatrixBounded H₂ T :=
    matrix_comp_bound he hH₁ hT₀₁ (fun i j => (hT₂ i j).trans hMH₁)
  have heq (x : P.Algebra) :
      T.map ((↑) : ℚ → ℝ) *ᵥ (E.basis.equivFun x) = B.basis.equivFun (L' x) := by
    dsimp only [T]
    rw [cast_matrix_mul, cast_matrix_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      heq₂, LinearMap.id_apply, heq₁, heq₀]
    rfl
  have hLin : Function.Injective L' := Subtype.coe_injective.comp L.injective
  have hTinj : Function.Injective (T.map ((↑) : ℚ → ℝ)).mulVecLin := by
    intro x y hxy
    have hx := heq (E.basis.equivFun.symm x)
    have hy := heq (E.basis.equivFun.symm y)
    rw [E.basis.equivFun.apply_symm_apply] at hx hy
    change T.map ((↑) : ℚ → ℝ) *ᵥ x = T.map ((↑) : ℚ → ℝ) *ᵥ y at hxy
    rw [hx, hy] at hxy
    exact E.basis.equivFun.symm.injective (hLin (B.basis.equivFun.injective hxy))
  obtain ⟨J,hJ,hJInv⟩ := matrix_section_controlled he (budget_positive d H₁ 1 hH₁) T hT hTinj
  let LInv := E.basis.equivFun.symm.toLinearMap.comp
    ((J.map ((↑) : ℚ → ℝ)).mulVecLin.comp B.basis.equivFun.toLinearMap)
  refine ⟨matrix_entry_height E.basis B.basis L'.toLinearMap T hT heq,
    LInv, ?_, matrix_entry_height B.basis E.basis LInv J hJ ?_⟩
  · intro x
    apply E.basis.equivFun.injective
    change E.basis.equivFun (E.basis.equivFun.symm
      (J.map ((↑) : ℚ → ℝ) *ᵥ (B.basis.equivFun (L' x)))) = E.basis.equivFun x
    rw [E.basis.equivFun.apply_symm_apply, ← heq]
    exact hJInv _
  · intro x
    change _ = E.basis.equivFun (E.basis.equivFun.symm _)
    rw [E.basis.equivFun.apply_symm_apply]
    rfl

private theorem subgroupFromGrids (hb : GridsSpec.budgetStatement)
    (hfund : GridsSpec.fundamentalBoxStatement.{u,v})
    (houter : GridsSpec.ambientGridsStatement.{u,v})
    (hsub : GridsSpec.subgroupGridsStatement.{u,v}) : subgroupStatement.{u,v} := by
  classical
  intro s k c
  obtain ⟨cg,hcg⟩ := hsub s k
  let c₀ := max c (max 0 c + 1)
  obtain ⟨c₁,h₁⟩ := hb.2.2 cg c c₀
  obtain ⟨c₂,h₂⟩ := hb.2.2 1 c c₁
  obtain ⟨c₃,h₃⟩ := hb.2.2 1 c c₂
  obtain ⟨c₄,h₄⟩ := hb.2.2 1 c c₃
  let e₀ := c + c₁ + c₃ + c₄
  obtain ⟨C,hC⟩ := injectionFromGrids.{u,v} hb hfund houter s s k k e₀
  refine ⟨max C e₀, ?_⟩
  intro A hA N d e X B S a hN hB ha
  obtain ⟨hd,M₀,hM₀,hM₀A,hB₀⟩ := hB
  let M := max M₀ ⌈Q A c⌉₊
  have hM₀M : M₀ ≤ M := le_max_left _ _
  have hM := hM₀.trans hM₀M
  have hcM : Q A c ≤ (M : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right M₀ ⌈Q A c⌉₊))
  have hMA : (M : ℝ) ≤ Q A c₀ := by
    dsimp only [M]
    rw [Nat.cast_max]
    exact max_le (hM₀A.trans (Q_mono hA (le_max_left _ _)))
      ((ceil_Q_bound hA c).trans (Q_mono hA (le_max_right _ _)))
  have hB' : ChartSpec.RationalBasis B.basis M := fun i j l =>
    let ⟨q,hq,h⟩ := hB₀ i j l
    ⟨q,hq,h.trans (by exact_mod_cast hM₀M)⟩
  have ha' (i j) : RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) M :=
    let ⟨q,hq,h⟩ := ha i j
    ⟨q,hq,h.trans hcM⟩
  have he : e ≤ d := by
    have h := LinearMap.finrank_le_finrank_of_injective (f := S.incl.toLinearMap) Subtype.coe_injective
    simpa only [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis B.basis,
      Fintype.card_fin] using h
  let H := GridsSpec.budget d M cg
  have hHp := budget_positive d M cg hM
  have hMH := budget_ge_height d M cg hM
  have hHA : (H : ℝ) ≤ Q A c₁ := h₁ A d M hA hM hd hMA
  let H₁ := GridsSpec.budget d H 1
  let H₂ := GridsSpec.budget d H₁ 1
  let H₃ := GridsSpec.budget d H₂ 1
  have hH₁p := budget_positive d H 1 hHp
  have hH₂p := budget_positive d H₁ 1 hH₁p
  have hH₁A : (H₁ : ℝ) ≤ Q A c₂ := h₂ A d H hA hHp hd hHA
  have hH₂A : (H₂ : ℝ) ≤ Q A c₃ := h₃ A d H₁ hA hH₁p hd hH₁A
  have hH₃A : (H₃ : ℝ) ≤ Q A c₄ := h₄ A d H₂ hA hH₂p hd hH₂A
  obtain ⟨U,hU,hRat,_,_,P,Y,f,L,b,hf,hf',hP,hexp,hΓ,hfil,hab,hY⟩ :=
    hcg N d M X B S e a hN hM hB' ha'
  obtain ⟨_,_,_,E,hbE,hE⟩ := hY
  let g := U.subtype.comp f.toMonoidHom
  let L' := S.incl.comp L.toLieHom
  have haH (i j) : RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) H :=
    let ⟨q,hq,h⟩ := ha' i j
    ⟨q,hq,h.trans (by exact_mod_cast hMH)⟩
  obtain ⟨hL,J,hJ,hJH⟩ := subgroup_coordinate_matrices B E S a b L hHp he haH hab hbE
  have hΓ' : Y.lattice = X.lattice.comap g := by
    ext x
    have he : f x ∈ Y.lattice.map f.toMonoidHom ↔ x ∈ Y.lattice :=
      Subgroup.mem_map_iff_mem (f := f.toMonoidHom) f.injective
    rw [hΓ] at he
    exact he.symm
  have hY'' : ControlledModel E A e₀ := by
    refine ⟨?_, H, hHp, hHA.trans (Q_mono hA (by dsimp [e₀]; omega)), hE⟩
    exact ((by exact_mod_cast he : (e : ℝ) ≤ d).trans hd).trans
      (pow_le_pow_right₀ (by linarith) (by dsimp [e₀]; omega))
  have hg : Function.Injective g := Subtype.coe_injective.comp f.injective
  have hgExp (z : P.Algebra) : g (P.exp z) = N.exp (L' z) := hexp z
  have hgL (i j) : RationalEntryHeightAtMost (B.basis.repr (L' (E.basis i)) j) (Q A e₀) :=
    let ⟨q,hq,h⟩ := hL i j
    ⟨q,hq,h.trans (hH₂A.trans (Q_mono hA (by dsimp [e₀]; omega)))⟩
  have hgJ (i j) : RationalEntryHeightAtMost (E.basis.repr (J (B.basis i)) j) (Q A e₀) :=
    let ⟨q,hq,h⟩ := hJH i j
    ⟨q,hq,h.trans (hH₃A.trans (Q_mono hA (by dsimp [e₀]; omega)))⟩
  have hemb := hC A hA N P d e X Y B E hN hP
    (controlledModel_mono B hA (by dsimp [e₀]; omega) ⟨hd,M₀,hM₀,hM₀A,hB₀⟩) hY''
    g L' hg hgExp hgL ⟨J,hJ,hgJ⟩ hΓ'
  refine ⟨U,P,Y,E,f,L,hU,hRat,hf,hf',hexp,hfil,
    controlledModel_mono E hA (le_max_right _ _) hY'', hΓ', ?_⟩
  obtain ⟨hinj,hcompare⟩ := hemb
  refine ⟨hinj, fun x y => ?_⟩
  have hm := Q_mono hA (le_max_left C e₀)
  have hx := hcompare x y
  exact ⟨hx.1.trans (mul_le_mul_of_nonneg_right hm
    (@dist_nonneg _ (quotientPseudoMetric E) _ _)),
    hx.2.trans (mul_le_mul_of_nonneg_right hm
      (@dist_nonneg _ (quotientPseudoMetric B) _ _))⟩

theorem latticeProjectionGap : latticeProjectionGapStatement.{u,v} := by
  intro s k c
  obtain ⟨cGrid, hGrid⟩ := model_outer_grid Grids.budget Grids.ambientGrids.{u,v} s k c
  let cInput := max (max 0 c + 1) cGrid
  obtain ⟨C, hGap⟩ := projectionGap cInput
  refine ⟨C, ?_⟩
  intro A hA N d e X B hN hB he T hT
  obtain ⟨q, hq, hqA, hOuter⟩ := hGrid A hA N d X B hN hB
  have hc : c ≤ cInput := by dsimp [cInput]; omega
  have hcount {n : ℕ} (hn : ControlledCount A c n) : ControlledCount A cInput n :=
    hn.trans (pow_le_pow_right₀ (by linarith) hc)
  let M := ⌈Q A c⌉₊
  have hM : 1 ≤ M := by
    have h : (1 : ℝ) ≤ M := (one_le_Q hA c).trans (Nat.le_ceil _)
    exact_mod_cast h
  have hMA : (M : ℝ) ≤ Q A cInput :=
    (ceil_Q_bound hA c).trans (Q_mono hA (le_max_left _ _))
  have hT' : RationalOpsSpec.MatrixBounded M T := by
    intro i j
    have h : (InvSizeSpec.rationalHeight (T i j) : ℝ) ≤ (M : ℝ) :=
      (hT i j).trans (Nat.le_ceil _)
    exact_mod_cast h
  obtain ⟨D, hD, hDA, hg⟩ := hGap A d e M q hA (hcount hB.1) (hcount he)
    hM hq hMA (hqA.trans (Q_mono hA (le_max_right _ _))) T hT'
  exact ⟨D, hD, hDA, fun g hgΓ => hg _ (hOuter g hgΓ)⟩

theorem injection : injectionStatement.{u,v} :=
  injectionFromGrids Grids.budget Grids.fundamentalBox Grids.ambientGrids

theorem subgroup : subgroupStatement.{u,v} :=
  subgroupFromGrids Grids.budget Grids.fundamentalBox Grids.ambientGrids Grids.subgroupGrids

theorem product : productStatement.{u,v} :=
  productFromGrids Grids.budget Grids.fundamentalBox

end LocalUniformity.InvExtension
