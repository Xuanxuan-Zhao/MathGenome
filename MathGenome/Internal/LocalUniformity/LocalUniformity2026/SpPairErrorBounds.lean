import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpPairErrorBounds
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
import Mathlib.LinearAlgebra.Vandermonde
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Matrix

namespace LocalUniformity.SpPairErrorBounds

noncomputable section

open NewtonGridSpec
universe u v

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}

open private lowerCentral_trivial exp_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private mem_integerLattice from MathGenome.Internal.LocalUniformity.LocalUniformity2026.NewtonGrids

private theorem log_exp_inv (x : N.Algebra) :
    N.exp (-x) = (N.exp x)⁻¹ :=
  exp_neg Bch.diffeomorphism Bch.integerPower x

private theorem map_adapted
    (φ : N.G ≃* N.G) (L : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra)
    (hφ : ∀ x, φ (N.exp x) = N.exp (L x))
    (hlayer : ∀ i x, x ∈ M.layer i → φ x ∈ M.layer i)
    {g : ℝ → N.G} (hg : M.IsAdapted g) :
    M.IsAdapted (fun t => (φ (g t))⁻¹) := by
  obtain ⟨p, rfl⟩ := hg
  let p' : M.AdaptedPolynomial :=
    ⟨fun i => L (p.coefficient i), fun i => by
      change N.exp (L (p.coefficient i)) ∈ M.layer i
      rw [← hφ]
      exact hlayer _ _ (p.mem_layer i)⟩
  apply (Word.adaptedGroup N k M.toFilteredLieGroup).2.2
  refine ⟨p', funext fun t => ?_⟩
  change N.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • L (p.coefficient i)) =
    φ (N.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • p.coefficient i))
  rw [hφ, map_sum]
  simp only [map_smul]

private theorem log_map_inv
    (φ : N.G ≃* N.G) (L : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra)
    (hφ : ∀ x, φ (N.exp x) = N.exp (L x)) (g : N.G) :
    N.log ((φ g)⁻¹) = -L (N.log g) := by
  conv_lhs => rw [← (Bch.diffeomorphism N).2.1 g, hφ, ← log_exp_inv,
    (Bch.diffeomorphism N).1]

private theorem repr_sum (B : AdaptedIntegralBasis M d) (X : Fin (k + 1) → N.Algebra)
    (t : ℝ) (l : Fin d) :
    B.basis.repr (∑ j : Fin (k+1), t ^ (j : ℕ) • X j) l =
      ∑ j : Fin (k+1), t ^ (j : ℕ) * B.basis.repr (X j) l := by
  simp [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem repr_map (B : AdaptedIntegralBasis M d)
    (L : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra) (x : N.Algebra) (j : Fin d) :
    B.basis.repr (L x) j = ∑ i, B.basis.repr x i * B.basis.repr (L (B.basis i)) j := by
  conv_lhs => rw [← B.basis.sum_repr x, map_sum]
  simp [map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem height_abs {x U : ℝ} (h : RationalEntryHeightAtMost x U) :
    |x| ≤ U := by
  obtain ⟨a, rfl, ha⟩ := h
  have hnum : (a.num.natAbs : ℝ) ≤ (rationalHeight a : ℝ) := by
    exact_mod_cast le_max_left a.num.natAbs a.den
  have hn := hnum.trans ha
  have hden : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  rw [← Rat.num_div_den a, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div, abs_of_pos hden]
  refine (div_le_iff₀ hden).2 ?_
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  calc
    (a.num.natAbs : ℝ) ≤ U := hn
    _ ≤ U * (a.den : ℝ) := le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hn) (by exact_mod_cast a.den_pos)

private theorem smooth_map_inv (B : AdaptedIntegralBasis M d)
    (φ : N.G ≃* N.G) (L : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra)
    (hφ : ∀ x, φ (N.exp x) = N.exp (L x))
    (hlayer : ∀ i x, x ∈ M.layer i → φ x ∈ M.layer i)
    {g : ℝ → N.G} {J : ShortInterval} {U : ℝ} (hU : 0 ≤ U)
    (hL : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (L (B.basis i)) j) U)
    (hg : B.smoothOn g J U) :
    B.smoothOn (fun t => (φ (g t))⁻¹) J ((d : ℝ) * U ^ 2) := by
  obtain ⟨ha, hJ, X, hX, he⟩ := hg
  refine ⟨map_adapted φ L hφ hlayer ha, hJ, fun i => - L (X i), ?_, ?_⟩
  · intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    change ‖B.basis.repr (-L (X i)) j‖ ≤ _
    rw [map_neg, Finsupp.neg_apply, norm_neg, repr_map]
    calc
      _ ≤ ∑ l : Fin d, ‖B.basis.repr (X i) l * B.basis.repr (L (B.basis l)) j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, U * U := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (fun m => B.basis.repr (X i) m) l).trans (hX i))
          (by simpa [Real.norm_eq_abs] using height_abs (hL l j)) (norm_nonneg _) hU
      _ = _ := by simp [pow_two]
  · intro t
    rw [log_map_inv φ L hφ, he, map_sum, ← Finset.sum_neg_distrib]
    simp [map_smul]

private theorem interpolation (k : ℕ) :
    ∃ A : ℕ, ∀ (c : Fin (k + 1) → ℝ) (H : ℝ), 0 ≤ H →
      (∀ i : Fin (k + 1), ‖∑ j : Fin (k + 1), (i.val : ℝ) ^ j.val * c j‖ ≤ H) →
      ∀ j, ‖c j‖ ≤ (A : ℝ) * H := by
  let V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.vandermonde fun i => (i.val : ℝ)
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr <|
    Matrix.det_vandermonde_ne_zero_iff.mpr (fun i j h => Fin.ext (Nat.cast_injective h))
  obtain ⟨A, hA⟩ := exists_nat_ge (∑ i : Fin (k + 1), ∑ j, ‖V⁻¹ i j‖)
  refine ⟨A, fun c H hH h j => ?_⟩
  have hrec : V⁻¹ *ᵥ (V *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec]
  calc
    ‖c j‖ = ‖∑ i, V⁻¹ j i * (V *ᵥ c) i‖ := by
      conv_lhs => rw [← hrec]
      rfl
    _ ≤ ∑ i, ‖V⁻¹ j i * (V *ᵥ c) i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖V⁻¹ j i‖ * H := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hH
      exact (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun i _ => norm_nonneg _))
        (Finset.mem_univ j)).trans hA

private theorem log_normalized (J : ShortInterval) (hJ : 0 < J.length)
    {g : ℝ → N.G} (hg : M.IsAdapted g) :
    ∃ X : Fin (k + 1) → N.Algebra, ∀ t, N.log (g t) =
      ∑ i : Fin (k + 1), ((t - J.v) / J.length) ^ (i : ℕ) • X i := by
  obtain ⟨p, hp⟩ :=
    Word.affine N k M.toFilteredLieGroup J.length J.v g hg
  refine ⟨p.coefficient, fun t => ?_⟩
  have h := congrFun hp ((t - J.v) / J.length)
  have ht : J.length * ((t - J.v) / J.length) + J.v = t := by
    field_simp
    ring
  change N.exp _ = g _ at h
  rw [ht] at h
  rw [← h, (Bch.diffeomorphism N).1]

private theorem int_mem_iff (x : ℝ) : x ∈ integerLattice ↔ ∃ z : ℤ, x = (z : ℝ) := by
  rw [mem_integerLattice]
  exact exists_congr fun _ => eq_comm

private theorem integer_mul_mem {x y : ℝ} (hx : x ∈ integerLattice) (hy : y ∈ integerLattice) :
    x * y ∈ integerLattice := by
  obtain ⟨a, rfl⟩ := (mem_integerLattice _).1 hx
  obtain ⟨b, rfl⟩ := (mem_integerLattice _).1 hy
  exact (mem_integerLattice _).2 ⟨a * b, by push_cast; rfl⟩

private theorem integer_nat_mem (n : ℕ) : (n : ℝ) ∈ integerLattice :=
  (mem_integerLattice _).2 ⟨n, by simp⟩

private theorem integer_pow_mem {x : ℝ} (hx : x ∈ integerLattice) (n : ℕ) :
    x ^ n ∈ integerLattice := by
  obtain ⟨a, rfl⟩ := (mem_integerLattice _).1 hx
  exact (mem_integerLattice _).2 ⟨a ^ n, by push_cast; rfl⟩

private theorem clear_multiple {a b : ℕ} (hab : a ∣ b) {x : ℝ}
    (hx : (a : ℝ) * x ∈ integerLattice) : (b : ℝ) * x ∈ integerLattice := by
  obtain ⟨m, rfl⟩ := hab
  rw [Nat.cast_mul, mul_comm (a : ℝ), mul_assoc]
  exact integer_mul_mem (integer_nat_mem m) hx

private theorem rational_map_inv (B : AdaptedIntegralBasis M d)
    (φ : N.G ≃* N.G) (L : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra)
    (hφ : ∀ x, φ (N.exp x) = N.exp (L x))
    (hlayer : ∀ i x, x ∈ M.layer i → φ x ∈ M.layer i)
    {g : ℝ → N.G} {U : ℕ}
    (hL : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (L (B.basis i)) j) U)
    (hg : B.denominatorAtMost g U) :
    B.denominatorAtMost (fun t => (φ (g t))⁻¹) ((U : ℝ) ^ (d * d + 1)) := by
  classical
  obtain ⟨ha, q, hq, hqU, X, hX, he⟩ := hg
  choose a heq hh using hL
  let Q := ∏ p : Fin d × Fin d, (a p.1 p.2).den
  have hQ : 0 < Q := Finset.prod_pos (fun p _ => Rat.den_pos _)
  have hQU : Q ≤ U ^ (d * d) := by
    calc
      Q ≤ ∏ _ : Fin d × Fin d, U := by
        apply Finset.prod_le_prod
        intro p _
        have hden : (((a p.1 p.2).den : ℕ) : ℝ) ≤ (rationalHeight (a p.1 p.2) : ℝ) := by
          exact_mod_cast le_max_right (a p.1 p.2).num.natAbs (a p.1 p.2).den
        exact_mod_cast hden.trans (hh p.1 p.2)
      _ = _ := by simp
  have hentry (i j : Fin d) :
      (Q : ℝ) * B.basis.repr (L (B.basis i)) j ∈ integerLattice := by
    apply clear_multiple (a := (a i j).den)
      (Finset.dvd_prod_of_mem (f := fun p : Fin d × Fin d => (a p.1 p.2).den)
        (Finset.mem_univ (i,j)))
    rw [← heq i j]
    apply (mem_integerLattice _).2
    refine ⟨(a i j).num, ?_⟩
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den (a i j))
    push_cast at h
    exact ((div_eq_iff (by exact_mod_cast (a i j).den_ne_zero)).mp h).trans (mul_comm _ _)
  refine ⟨map_adapted φ L hφ hlayer ha, q * Q, Nat.mul_pos hq hQ, ?_,
    fun i => - L (X i), ?_, ?_⟩
  · rw [Nat.cast_mul, pow_succ, mul_comm]
    gcongr
    exact_mod_cast hQU
  · intro i j
    apply (int_mem_iff _).1
    rw [map_neg, Finsupp.neg_apply, mul_neg]
    apply integerLattice.neg_mem
    rw [repr_map, Finset.mul_sum]
    apply integerLattice.sum_mem
    intro l _
    rw [Nat.cast_mul, show (q : ℝ) * (Q : ℝ) *
      (B.basis.repr (X i) l * B.basis.repr (L (B.basis l)) j) =
      ((q : ℝ) * B.basis.repr (X i) l) * ((Q : ℝ) * B.basis.repr (L (B.basis l)) j) by ring]
    exact integer_mul_mem ((int_mem_iff _).2 (hX i l)) (hentry l j)
  · intro t
    rw [log_map_inv φ L hφ, he, map_sum, ← Finset.sum_neg_distrib]
    simp [map_smul]

private theorem eval_integral {ι : Type} (p : MvPolynomial ι ℚ) (x : ι → ℝ)
    (D b q : ℕ) (hdeg : p.totalDegree ≤ D)
    (hc : ∀ m, (b : ℝ) * (p.coeff m : ℝ) ∈ integerLattice)
    (hx : ∀ i, (q : ℝ) * x i ∈ integerLattice) :
    ((b * q ^ D : ℕ) : ℝ) * ChartSpec.eval p x ∈ integerLattice := by
  classical
  rw [ChartSpec.eval, MvPolynomial.eval₂_eq, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
  apply integerLattice.sum_mem
  intro m hm
  let n := ∑ i ∈ m.support, m i
  have hn : n ≤ D := (MvPolynomial.le_totalDegree hm).trans hdeg
  have hh : (∏ i ∈ m.support, ((q : ℝ) * x i) ^ m i) ∈ integerLattice := by
    apply Finset.prod_induction _ (fun y => y ∈ integerLattice)
      (fun _ _ => integer_mul_mem) (by simpa using integer_nat_mem 1)
    intro i _
    exact integer_pow_mem (hx i) _
  rw [show D = n + (D-n) by omega, pow_add]
  have hp : (∏ i ∈ m.support, ((q : ℝ) * x i) ^ m i) =
      (q : ℝ) ^ n * ∏ i ∈ m.support, x i ^ m i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, n]
  rw [hp] at hh
  change (b : ℝ) * ((q : ℝ) ^ n * (q : ℝ) ^ (D-n)) *
      ((p.coeff m : ℝ) * ∏ i ∈ m.support, x i ^ m i) ∈ integerLattice
  convert integer_mul_mem (integer_mul_mem (hc m) hh) (integer_pow_mem (integer_nat_mem q) (D-n))
    using 1
  ring

private theorem coord_input (B : AdaptedIntegralBasis M d) (a b : N.G) :
    ∃ x : Fin 2 × Fin d → ℝ,
      (∀ i, x (0,i) = ChartSpec.logCoords B.basis a i) ∧
      (∀ i, x (1,i) = ChartSpec.logCoords B.basis b i) := by
  exact ⟨fun p => if p.1 = 0 then ChartSpec.logCoords B.basis a p.2
    else ChartSpec.logCoords B.basis b p.2, fun _ => by simp, fun _ => by simp⟩

private theorem law_at (B : AdaptedIntegralBasis M d) {m D C : ℕ}
    (h : ChartSpec.BoundedMap d m D C (fun (x : Fin 2 × Fin d → ℝ) =>
      ChartSpec.logCoords B.basis
        (N.exp (ChartSpec.fromCoords B.basis (fun i => x (0,i))) *
         N.exp (ChartSpec.fromCoords B.basis (fun i => x (1,i))))) ) :
    ∃ p : Fin d → MvPolynomial (Fin 2 × Fin d) ℚ,
      (∀ j, (p j).totalDegree ≤ D) ∧
      (∃ b : ℕ, 0 < b ∧ b ≤ RationalOpsSpec.iteratedBudget d m C ∧
        ∀ j l, (b : ℝ) * ((p j).coeff l : ℝ) ∈ integerLattice) ∧
      (∀ (a b : N.G) x,
        (∀ i, x (0,i) = ChartSpec.logCoords B.basis a i) →
        (∀ i, x (1,i) = ChartSpec.logCoords B.basis b i) →
        (∀ j, ChartSpec.logCoords B.basis (a * b) j = ChartSpec.eval (p j) x) ∧
        (‖x‖ ≤ (m : ℝ) → ‖ChartSpec.logCoords B.basis (a * b)‖ ≤
          (RationalOpsSpec.iteratedBudget d m C : ℝ))) := by
  obtain ⟨p, hD, _, ⟨q, hq, hqM, hcoeff⟩, he, hnorm⟩ := h
  refine ⟨p, hD, ⟨q, hq, hqM, ?_⟩, ?_⟩
  · intro j l
    obtain ⟨z, hz⟩ := hcoeff j l
    refine (mem_integerLattice _).2 ⟨z, ?_⟩
    rw [hz]
    push_cast
    field_simp
  · intro a b x ha hb
    have hx₁ : ChartSpec.fromCoords B.basis (fun i => x (0,i)) = N.log a := by
      unfold ChartSpec.fromCoords
      simp_rw [ha]
      exact B.basis.sum_repr _
    have hx₂ : ChartSpec.fromCoords B.basis (fun i => x (1,i)) = N.log b := by
      unfold ChartSpec.fromCoords
      simp_rw [hb]
      exact B.basis.sum_repr _
    have hprod :
        N.exp (ChartSpec.fromCoords B.basis (fun i => x (0,i))) *
          N.exp (ChartSpec.fromCoords B.basis (fun i => x (1,i))) = a * b := by
      rw [hx₁, hx₂, (Bch.diffeomorphism N).2.1 a, (Bch.diffeomorphism N).2.1 b]
    refine ⟨fun j => ?_, fun hx => ?_⟩
    · have h := he x j
      change ChartSpec.logCoords B.basis _ j = _ at h
      rw [hprod] at h
      exact h
    · have h := (hnorm x hx).1
      change ‖ChartSpec.logCoords B.basis _‖ ≤ _ at h
      rw [hprod] at h
      exact h

private theorem sample_bound (B : AdaptedIntegralBasis M d) (J : ShortInterval)
    {g : ℝ → N.G} {V : ℝ} (hg : B.smoothOn g J V)
    (i : Fin (k + 1)) (l : Fin d) :
    ‖ChartSpec.logCoords B.basis (g (J.v + J.length * (i.val : ℝ))) l‖ ≤
      ((k + 1) * (k + 1) ^ k : ℕ) * V := by
  obtain ⟨_, hJ, X, hX, he⟩ := hg
  have ht : (J.v + J.length * (i.val : ℝ) - J.v) / J.length = (i.val : ℝ) := by
    rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ hJ.ne']
  unfold ChartSpec.logCoords
  rw [he, ht, repr_sum]
  push_cast
  calc
    _ ≤ ∑ j : Fin (k + 1), ‖(i.val : ℝ) ^ j.val * B.basis.repr (X j) l‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin (k + 1), ((k : ℝ) + 1) ^ k * V := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hi : (i.val : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast i.isLt.le
      refine mul_le_mul ((pow_le_pow_left₀ (by positivity) hi _).trans
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (Nat.le_of_lt_succ j.isLt)))
        ((norm_le_pi_norm (fun l => B.basis.repr (X j) l) l).trans (hX j))
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

private theorem product_smooth (B : AdaptedIntegralBasis M d)
    (A : ℕ)
    (hA : ∀ (c : Fin (k+1) → ℝ) (H : ℝ), 0 ≤ H →
      (∀ i : Fin (k+1), ‖∑ j : Fin (k+1), (i.val : ℝ) ^ j.val * c j‖ ≤ H) →
      ∀ j, ‖c j‖ ≤ (A : ℝ) * H)
    {a b : ℝ → N.G} {J : ShortInterval} {V H : ℝ}
    (hV : 0 ≤ V) (hH : 0 ≤ H)
    (ha : B.smoothOn a J V) (hb : B.smoothOn b J V)
    (hlaw : ∀ (a b : N.G) (x : Fin 2 × Fin d → ℝ),
      (∀ i, x (0,i) = ChartSpec.logCoords B.basis a i) →
      (∀ i, x (1,i) = ChartSpec.logCoords B.basis b i) →
      ‖x‖ ≤ ((k + 1) * (k + 1) ^ k : ℕ) * V →
      ‖ChartSpec.logCoords B.basis (a * b)‖ ≤ H) :
    B.smoothOn (fun t => a t * b t) J ((A : ℝ) * H) := by
  have hg := (Word.adaptedGroup N k M.toFilteredLieGroup).2.1 a b ha.1 hb.1
  obtain ⟨X, hX⟩ := log_normalized J ha.2.1 hg
  refine ⟨hg, ha.2.1, X, fun j => ?_, hX⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro l
  apply hA (fun j => B.basis.repr (X j) l) H hH _ j
  intro i
  let t := J.v + J.length * (i.val : ℝ)
  have ht : (t - J.v) / J.length = (i.val : ℝ) := by
    simp only [t, add_sub_cancel_left, mul_comm J.length, mul_div_cancel_right₀ _ ha.2.1.ne']
  have heq : ChartSpec.logCoords B.basis (a t * b t) l =
      ∑ j : Fin (k + 1), (i.val : ℝ) ^ j.val * B.basis.repr (X j) l := by
    unfold ChartSpec.logCoords
    change B.basis.repr (N.log ((a * b) t)) l = _
    rw [hX t, ht, repr_sum]
  rw [← heq]
  obtain ⟨x, hx₀, hx₁⟩ := coord_input B (a t) (b t)
  refine (norm_le_pi_norm _ l).trans (hlaw _ _ x hx₀ hx₁ ?_)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  rintro ⟨p, l⟩
  fin_cases p
  · change ‖x (0,l)‖ ≤ _
    rw [hx₀]
    exact sample_bound B J ha i l
  · change ‖x (1,l)‖ ≤ _
    rw [hx₁]
    exact sample_bound B J hb i l

private theorem denominator_sample (B : AdaptedIntegralBasis M d)
    {g : ℝ → N.G} (q : ℕ) (X : Fin (k + 1) → N.Algebra)
    (hX : ∀ i l, ∃ z : ℤ, (q : ℝ) * B.basis.repr (X i) l = (z : ℝ))
    (he : ∀ t : ℝ, N.log (g t) = ∑ i : Fin (k + 1), t ^ (i : ℕ) • X i)
    (z : ℤ) (l : Fin d) :
    (q : ℝ) * ChartSpec.logCoords B.basis (g z) l ∈ integerLattice := by
  unfold ChartSpec.logCoords
  rw [he, repr_sum, Finset.mul_sum]
  apply integerLattice.sum_mem
  intro i _
  rw [mul_left_comm]
  exact integer_mul_mem (integer_pow_mem ((mem_integerLattice _).2 ⟨z, rfl⟩) _)
    ((int_mem_iff _).2 (hX i l))

private theorem product_denominator (B : AdaptedIntegralBasis M d)
    {a b : ℝ → N.G} {V H : ℝ} (hV : 0 ≤ V)
    (ha : B.denominatorAtMost a V) (hb : B.denominatorAtMost b V)
    (p : Fin d → MvPolynomial (Fin 2 × Fin d) ℚ)
    (D q : ℕ) (hq : 0 < q) (hqH : (q : ℝ) ≤ H)
    (hD : ∀ j, (p j).totalDegree ≤ D)
    (hc : ∀ j m, (q : ℝ) * ((p j).coeff m : ℝ) ∈ integerLattice)
    (hlaw : ∀ (a b : N.G) (x : Fin 2 × Fin d → ℝ),
      (∀ i, x (0,i) = ChartSpec.logCoords B.basis a i) →
      (∀ i, x (1,i) = ChartSpec.logCoords B.basis b i) →
      ∀ j, ChartSpec.logCoords B.basis (a * b) j = ChartSpec.eval (p j) x) :
    B.denominatorAtMost (fun t => a t * b t) (H * V ^ (2 * D) * (k.factorial : ℝ)) := by
  obtain ⟨ha, A, hAp, hAV, X, hX, heX⟩ := ha
  obtain ⟨hb, B', hBp, hBV, Y, hY, heY⟩ := hb
  have hg := (Word.adaptedGroup N k M.toFilteredLieGroup).2.1 a b ha hb
  obtain ⟨w, hw⟩ := hg
  let c : ℕ → Fin d → ℝ := fun j l => if hj : j < k + 1 then B.basis.repr (w.coefficient ⟨j,hj⟩) l else 0
  have he (t : ℝ) (l : Fin d) :
      evalCoefficients k c t l = ChartSpec.logCoords B.basis (a t * b t) l := by
    have h := congrFun hw t
    change N.exp _ = a t * b t at h
    rw [← h]
    unfold ChartSpec.logCoords
    rw [(Bch.diffeomorphism N).1, repr_sum, evalCoefficients, ← Fin.sum_univ_eq_sum_range]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, Fin.isLt, dite_eq_left]
  let Q := q * (A * B') ^ D
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQa (z : ℤ) (j : Fin d) :
      (Q : ℝ) * evalCoefficients k c ((1 : ℝ) * z) j ∈ integerLattice := by
    rw [one_mul, he]
    obtain ⟨x, hx₀, hx₁⟩ := coord_input B (a z) (b z)
    rw [hlaw _ _ x hx₀ hx₁ j]
    apply eval_integral (p j) x D q (A * B') (hD j) (hc j)
    rintro ⟨v,l⟩
    fin_cases v
    · change ((A * B' : ℕ) : ℝ) * x (0,l) ∈ integerLattice
      rw [hx₀]
      exact clear_multiple (dvd_mul_right A B') (denominator_sample B A X hX heX z l)
    · change ((A * B' : ℕ) : ℝ) * x (1,l) ∈ integerLattice
      rw [hx₁]
      exact clear_multiple (dvd_mul_left B' A) (denominator_sample B B' Y hY heY z l)
  have hcoeff := NewtonGrids.coefficientDenominators k d Q 1 c hQ Nat.one_pos (by simpa using hQa)
  refine ⟨⟨w, hw⟩, Q * k.factorial, Nat.mul_pos hQ (Nat.factorial_pos _), ?_,
    w.coefficient, ?_, ?_⟩
  · have hp : ((A : ℝ) * (B' : ℝ)) ^ D ≤ V ^ (2 * D) := by
      rw [pow_mul, pow_two]
      gcongr
    have hH : 0 ≤ H := (Nat.cast_nonneg q).trans hqH
    simp only [Q, Nat.cast_mul, Nat.cast_pow]
    gcongr
  · intro i l
    apply (int_mem_iff _).1
    simpa [c, Nat.le_of_lt_succ i.isLt] using hcoeff i.val (Nat.le_of_lt_succ i.isLt) l
  · intro t
    change N.log ((a * b) t) = _
    rw [← congrFun hw t]
    exact (Bch.diffeomorphism N).1 _

private theorem smooth_mono (B : AdaptedIntegralBasis M d) {g : ℝ → N.G}
    {J : ShortInterval} {Q R : ℝ} (h : B.smoothOn g J Q) (hle : Q ≤ R) :
    B.smoothOn g J R := by
  obtain ⟨ha, hJ, X, hX, he⟩ := h
  exact ⟨ha, hJ, X, fun j => (hX j).trans hle, he⟩

private theorem denominator_mono (B : AdaptedIntegralBasis M d) {g : ℝ → N.G}
    {Q R : ℝ} (h : B.denominatorAtMost g Q) (hle : Q ≤ R) :
    B.denominatorAtMost g R := by
  obtain ⟨ha, q, hq, hqQ, X, hX, he⟩ := h
  exact ⟨ha, q, hq, hqQ.trans hle, X, hX, he⟩

theorem recombine : SpPairErrorBoundsSpec.recombineStatement.{u,v} := by
  intro d k
  obtain ⟨D, C, hchart⟩ := Chart.multiplication.{u,v} k
  obtain ⟨I, hI⟩ := interpolation k
  let E := d * d + 2
  let S := (k + 1) * (k + 1) ^ k
  let Z := d + 1
  let W := (d + 2) ^ (3 * C)
  let P := ((d + 2) * S * Z) ^ W
  let A := (1 + I + k.factorial * Z ^ (2*D)) * P
  let F := E * W + E * (2*D)
  have hP : 0 < P := by dsimp [P, Z, S]; positivity
  refine ⟨A, F, show 0 < A by dsimp [A]; positivity, ?_⟩
  intro N M B J φ L e₁ e₂ r₁ r₂ U hU hB hL hφ hLayer he₁ he₂ hr₁ hr₂
  let V := Z * U ^ E
  let m := S * V
  let H := RationalOpsSpec.iteratedBudget d m C
  have hUr : (1 : ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have hZU : (1 : ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by dsimp [Z]; omega)
  have hVpow (j : ℕ) (hj : j ≤ E) : (U : ℝ) ^ j ≤ V := by
    rw [show (V : ℝ) = (Z : ℝ) * (U : ℝ) ^ E by norm_cast]
    exact (pow_le_pow_right₀ hUr hj).trans (le_mul_of_one_le_left (by positivity) hZU)
  have hUV : (U : ℝ) ≤ V := by simpa using hVpow 1 (by dsimp [E]; omega)
  have hUV' : U ≤ m := by
    have h : U ≤ V := by exact_mod_cast hUV
    exact h.trans (Nat.le_mul_of_pos_left _ (by dsimp [S]; positivity))
  have hm : 1 ≤ m := (by omega : 1 ≤ U).trans hUV'
  have hB' : ChartSpec.RationalBasis B.basis m := by
    intro i j l
    obtain ⟨a, ha, hh⟩ := hB i j l
    exact ⟨a, ha, hh.trans (by exact_mod_cast hUV')⟩
  obtain ⟨L₀, hL₀⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  obtain ⟨p, hp, ⟨q, hq, hqH, hcoeff⟩, hlaw⟩ :=
    law_at B (hchart N d m B.basis (lowerCentral_trivial L₀) hm hB').1
  have he₂' := smooth_map_inv B φ L hφ hLayer (le_trans zero_le_one hUr) hL he₂
  have hr₂' := rational_map_inv B φ L hφ hLayer hL hr₂
  have hsmall : (d : ℝ) * (U : ℝ)^2 ≤ V := by
    have hpow : (U : ℝ) ^ 2 ≤ (U : ℝ) ^ E :=
      pow_le_pow_right₀ hUr (by dsimp [E]; omega)
    change _ ≤ ((Z * U ^ E : ℕ) : ℝ)
    push_cast
    exact mul_le_mul (by exact_mod_cast (show d ≤ Z by dsimp [Z]; omega)) hpow
      (by positivity) (by positivity)
  have hsmooth := product_smooth B I hI (Nat.cast_nonneg V) (Nat.cast_nonneg H)
    (smooth_mono B he₁ hUV) (smooth_mono B he₂' hsmall)
    (fun a b x hx₀ hx₁ hx =>
      (hlaw a b x hx₀ hx₁).2 (by simpa only [m, S, Nat.cast_mul] using hx))
  have hdenom := product_denominator B (Nat.cast_nonneg V)
    (denominator_mono B hr₂' (hVpow _ (by dsimp [E]; omega)))
    (denominator_mono B hr₁ hUV) p D q hq (show (q : ℝ) ≤ (H : ℝ) by exact_mod_cast hqH) hp hcoeff
    (fun a b x hx₀ hx₁ => (hlaw a b x hx₀ hx₁).1)
  have hH : (H : ℝ) = (P : ℝ) * (U : ℝ) ^ (E * W) := by
    have hnat : H = P * U ^ (E * W) := by
      change ((d + 2) * (S * (Z * U ^ E))) ^ W = _
      rw [show (d + 2) * (S * (Z * U ^ E)) = ((d + 2) * S * Z) * U ^ E by ring,
        mul_pow, pow_mul]
    exact_mod_cast hnat
  have hAV : (A : ℝ) = (1 + (I : ℝ) + (k.factorial : ℝ) * (Z : ℝ) ^ (2 * D)) * (P : ℝ) := by
    dsimp only [A]
    push_cast
    rfl
  refine ⟨smooth_mono B hsmooth ?_, denominator_mono B hdenom ?_⟩
  · change _ ≤ (A : ℝ) * (U : ℝ) ^ (E * W + E * (2 * D))
    rw [hH, hAV]
    calc
      _ = ((I : ℝ) * (P : ℝ)) * (U : ℝ) ^ (E * W) := by ring
      _ ≤ _ := by
        gcongr
        · linarith [show (0 : ℝ) ≤ (k.factorial : ℝ) * (Z : ℝ) ^ (2*D) by positivity]
        · omega
  · change _ ≤ (A : ℝ) * (U : ℝ) ^ (E * W + E * (2 * D))
    rw [hH, hAV, pow_add, show (V : ℝ) = (Z : ℝ) * (U : ℝ)^E by norm_cast,
      mul_pow, ← pow_mul]
    calc
      _ = (((k.factorial : ℝ) * (Z : ℝ) ^ (2 * D)) * (P : ℝ)) *
          ((U : ℝ) ^ (E * W) * (U : ℝ) ^ (E * (2 * D))) := by ring
      _ ≤ _ := by
        gcongr
        linarith [show (0 : ℝ) ≤ (I : ℝ) by positivity]

end

end LocalUniformity.SpPairErrorBounds
