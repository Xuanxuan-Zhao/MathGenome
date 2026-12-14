import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvGrid
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvBCH
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace LocalUniformity.InvGrid

open InvGridSpec InvSizeSpec GridsSpec

universe u v w x

private theorem power_mono {A : ℝ} (hA : 2 ≤ A) {i j : ℕ} (h : i ≤ j) :
    A ^ i ≤ A ^ j :=
  pow_le_pow_right₀ (by linarith) h

private theorem Q_mono {A : ℝ} (hA : 2 ≤ A) {i j : ℕ} (h : i ≤ j) :
    Q A i ≤ Q A j :=
  Real.exp_le_exp.mpr (power_mono hA h)

private theorem Q_mul_le {A : ℝ} (hA : 2 ≤ A) (i j : ℕ) :
    Q A i * Q A j ≤ Q A (max i j + 1) := by
  unfold Q power
  rw [← Real.exp_add, Real.exp_le_exp, pow_succ]
  have h₁ := power_mono hA (le_max_left i j)
  have h₂ := power_mono hA (le_max_right i j)
  have hp : 0 ≤ A ^ max i j := by positivity
  nlinarith

private theorem Q_prod_le {ι : Type*} [Fintype ι] {A : ℝ} {C E : ℕ}
    (hA : 2 ≤ A) (f : ι → ℕ) (h : ∀ i, (f i : ℝ) ≤ Q A C)
    (hn : (Fintype.card ι : ℝ) ≤ A ^ E) :
    ((∏ i, f i : ℕ) : ℝ) ≤ Q A (C + E) := by
  rw [Nat.cast_prod]
  have hb := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => Nat.cast_nonneg (α := ℝ) (f i)) (fun i _ => h i)
  rw [Finset.prod_const] at hb
  refine hb.trans ?_
  rw [Finset.card_univ]
  unfold Q power
  rw [← Real.exp_nat_mul, Real.exp_le_exp, pow_add, mul_comm (A ^ C)]
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg (by linarith) _)

private theorem cast_rat_mul_of_dvd (a : ℚ) {D : ℕ} (h : a.den ∣ D) :
    ∃ n : ℤ, (D : ℝ) * (a : ℝ) = (n : ℝ) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(k : ℤ) * a.num, ?_⟩
  have ha : (a.num : ℝ) / (a.den : ℝ) = (a : ℝ) := by
    exact_mod_cast a.num_div_den
  have hd : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
  rw [← ha]
  push_cast
  field_simp

private theorem denominatorGrid_of_dvd {d q r : ℕ} {z : Fin d → ℝ}
    (hz : z ∈ DenominatorGrid d q) (h : q ∣ r) : z ∈ DenominatorGrid d r := by
  obtain ⟨k, rfl⟩ := h
  intro j
  obtain ⟨n, hn⟩ := hz j
  refine ⟨(k : ℤ) * n, ?_⟩
  push_cast
  rw [mul_comm (q : ℝ), mul_assoc, hn]

private theorem gap_of_denominatorGrid {A : ℝ} {D d r : ℕ}
    (hr : 0 < r) (hrQ : (r : ℝ) ≤ Q A D) {z : Fin d → ℝ}
    (hz : z ∈ DenominatorGrid d r) (hne : z ≠ 0) : precision A D ≤ ‖z‖ := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨a, ha⟩ := hz i
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at ha
    exact (mul_ne_zero hr'.ne' hi) ha
  have h₁ : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha₀
  rw [← ha, abs_mul, abs_of_pos hr'] at h₁
  unfold precision
  apply (div_le_iff₀ (Real.exp_pos _)).2
  calc
    1 ≤ (r : ℝ) * |z i| := h₁
    _ ≤ Q A D * ‖z‖ := mul_le_mul hrQ (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i)
      (abs_nonneg _) (Real.exp_nonneg _)
    _ = ‖z‖ * Q A D := mul_comm _ _

private theorem projectedGapWithMultiple (C : ℕ) :
    ∀ A : ℝ, 2 ≤ A →
    ∀ (d e q : ℕ) (P : Matrix (Fin e) (Fin d) ℚ),
      ControlledCount A C d → ControlledCount A C e →
      0 < q → (q : ℝ) ≤ Q A C →
      (∀ i j, (InvSizeSpec.rationalHeight (P i j) : ℝ) ≤ Q A C) →
      ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ Q A (3 * C + 1) ∧ q ∣ r ∧
        ∀ z ∈ DenominatorGrid d q,
          let y := (P.map (fun a : ℚ => (a : ℝ))).mulVecLin z
          y ∈ DenominatorGrid e r ∧ (y ≠ 0 → precision A (3 * C + 1) ≤ ‖y‖) := by
  intro A hA d e q P hd he hq hqQ hP
  classical
  let den := fun i : Fin e × Fin d => (P i.1 i.2).den
  let R := ∏ i, den i
  have hR : 0 < R := Finset.prod_pos (fun i _ => (P i.1 i.2).pos)
  have hn : (Fintype.card (Fin e × Fin d) : ℝ) ≤ A ^ (C + C) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_add]
    exact mul_le_mul he hd (by positivity) (by positivity)
  have hRQ : (R : ℝ) ≤ Q A (C + (C + C)) :=
    Q_prod_le hA den (fun i => (Nat.cast_le.mpr (le_max_right _ _)).trans (hP i.1 i.2)) hn
  have hr : 0 < q * R := Nat.mul_pos hq hR
  have hrQ : ((q * R : ℕ) : ℝ) ≤ Q A (3 * C + 1) := by
    have h := (mul_le_mul hqQ hRQ (by positivity) (Real.exp_nonneg _)).trans
      (Q_mul_le hA C (C + (C + C)))
    rw [max_eq_right (by omega : C ≤ C + (C + C))] at h
    simpa only [Nat.cast_mul, show 3 * C + 1 = C + (C + C) + 1 by omega] using h
  refine ⟨q * R, hr, hrQ, dvd_mul_right q R, ?_⟩
  intro z hz y
  have hy : y ∈ DenominatorGrid e (q * R) := by
    intro i
    choose a ha using hz
    have hex (j : Fin d) : ∃ n : ℤ, (R : ℝ) * (P i j : ℝ) = (n : ℝ) :=
      cast_rat_mul_of_dvd _ (Finset.dvd_prod_of_mem den (Finset.mem_univ (i, j)))
    choose n hn using hex
    refine ⟨∑ j, n j * a j, ?_⟩
    simp only [y, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Nat.cast_mul, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hn j, ← ha j]
    ring
  exact ⟨hy, gap_of_denominatorGrid hr hrQ hy⟩

theorem projectedGap : projectedGapStatement := by
  intro C
  refine ⟨3 * C + 1, ?_⟩
  intro A hA d e q P hd he hq hqQ hP
  obtain ⟨r, hr, hrQ, _, h⟩ := projectedGapWithMultiple C A hA d e q P hd he hq hqQ hP
  exact ⟨r, hr, hrQ, h⟩

private theorem ceil_Q {A : ℝ} (hA : 2 ≤ A) (C : ℕ) :
    let M := ⌈Q A C⌉₊
    1 ≤ M ∧ Q A C ≤ M ∧ (M : ℝ) ≤ Q A (C + 1) := by
  let M := ⌈Q A C⌉₊
  have hM : Q A C ≤ (M : ℝ) := Nat.le_ceil _
  have hQC : 2 ≤ Q A C := by
    have hP : (1 : ℝ) ≤ A ^ C := by
      simpa using power_mono hA (Nat.zero_le C)
    have hE := Real.add_one_le_exp (power A C)
    unfold power at hE
    unfold Q power
    linarith
  have hM₁ : 1 ≤ M := by
    exact_mod_cast (show (1 : ℝ) ≤ M by linarith)
  refine ⟨hM₁, hM, ?_⟩
  have hLt : (M : ℝ) < Q A C + 1 := Nat.ceil_lt_add_one (Real.exp_nonneg _)
  refine hLt.le.trans ((show Q A C + 1 ≤ Q A C * Q A C by nlinarith).trans ?_)
  simpa using Q_mul_le hA C C

theorem latticeGap_conditional (hb : budgetStatement)
    (hg : ambientGridsStatement.{u,v}) : latticeGapStatement.{u,v} := by
  intro s k C
  obtain ⟨E, hE⟩ := hg s k
  obtain ⟨D, hD⟩ := hb.2.2 E C (C + 1)
  let L := max C D
  refine ⟨3 * L + 1, ?_⟩
  intro A hA N d e Y B P hs hd he hB hP
  obtain ⟨hM, hQM, hMQ⟩ := ceil_Q hA C
  let M := ⌈Q A C⌉₊
  have hB' : ChartSpec.RationalBasis B.basis M := by
    intro i j l
    obtain ⟨a, ha, hh⟩ := hB i j l
    exact ⟨a, ha, hh.trans hQM⟩
  obtain ⟨_, q, _, hqB, hgr, hlog⟩ := hE N d M Y B hs hM hB'
  have hqQ : (q : ℝ) ≤ Q A L :=
    (Nat.cast_le.mpr hqB).trans ((hD A d M hA hM hd hMQ).trans (Q_mono hA (le_max_right _ _)))
  have hc : C ≤ L := le_max_left _ _
  obtain ⟨r, hr, hrQ, hdiv, hproj⟩ :=
    projectedGapWithMultiple L A hA d e q P (hd.trans (power_mono hA hc))
      (he.trans (power_mono hA hc)) hgr.1 hqQ (fun i j => (hP i j).trans (Q_mono hA hc))
  refine ⟨r, hr, hrQ, ?_⟩
  intro g hg'
  have hz := hlog g hg'
  have hz' := denominatorGrid_of_dvd hz hdiv
  exact ⟨hz', gap_of_denominatorGrid hr hrQ hz', hproj _ hz⟩


private theorem eval_sub_dvd {ι : Type*} (p : MvPolynomial ι ℤ) (q : ℤ)
    (a b : ι → ℤ) :
    q ∣ p.eval (fun i => q * a i) - p.eval (fun i => q * b i) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr =>
    simp only [map_add]
    convert dvd_add hp hr using 1
    ring
  | mul_X p i _ =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine ⟨p.eval (fun j => q * a j) * a i - p.eval (fun j => q * b j) * b i, ?_⟩
    ring

private theorem mixed_eval_dvd {ι : Type*} (p : MvPolynomial ι ℤ) (q : ℤ)
    (a b : ι → ℤ) (hab : ∀ i, a i = 0 ∨ b i = 0) :
    q * q ∣ p.eval (fun i => q * (a i + b i)) -
      p.eval (fun i => q * a i) - p.eval (fun i => q * b i) + p.eval 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr =>
    simp only [map_add]
    convert dvd_add hp hr using 1
    ring
  | mul_X p i _ =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, add_zero]
    rcases hab i with hi | hi
    · simp only [hi, zero_add, mul_zero, sub_zero]
      obtain ⟨m, hm⟩ := eval_sub_dvd p q (fun j => a j + b j) b
      refine ⟨m * b i, ?_⟩
      linear_combination q * b i * hm
    · simp only [hi, add_zero, mul_zero, sub_zero]
      obtain ⟨m, hm⟩ := eval_sub_dvd p q (fun j => a j + b j) a
      refine ⟨m * a i, ?_⟩
      linear_combination q * a i * hm

private theorem integer_polynomial_of_commonDenominator {ι : Type}
    (p : MvPolynomial ι ℚ) (D : ℕ)
    (h : ∀ a, ∃ z : ℤ, (D : ℝ) * (p.coeff a : ℝ) = (z : ℝ)) :
    ∃ P : MvPolynomial ι ℤ, ∀ x : ι → ℤ,
      (P.eval x : ℝ) = (D : ℝ) * ChartSpec.eval p (fun i => (x i : ℝ)) := by
  classical
  choose z hz using h
  refine ⟨∑ a ∈ p.support, MvPolynomial.monomial a (z a), ?_⟩
  intro x
  conv_rhs => rw [p.as_sum]
  simp only [ChartSpec.eval, map_sum, MvPolynomial.eval₂_sum, Finset.mul_sum, Int.cast_sum,
    MvPolynomial.eval_monomial, MvPolynomial.eval₂_monomial, Int.cast_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← hz a, mul_assoc]
  congr 1
  unfold Finsupp.prod
  push_cast
  rfl

private theorem mixed_eval_in_grid {ι : Type} {p : MvPolynomial ι ℚ} {D q : ℕ}
    (hD : 0 < D) (hDq : D ∣ q)
    (h : ∀ a, ∃ z : ℤ, p.coeff a = (z : ℚ) / D)
    (a b : ι → ℤ) (hab : ∀ i, a i = 0 ∨ b i = 0) :
    ∃ m : ℤ, ChartSpec.eval p (fun i => (q : ℝ) * ((a i : ℝ) + (b i : ℝ))) -
      ChartSpec.eval p (fun i => (q : ℝ) * (a i : ℝ)) -
      ChartSpec.eval p (fun i => (q : ℝ) * (b i : ℝ)) +
      ChartSpec.eval p 0 = (q : ℝ) * (m : ℝ) := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨P, hP⟩ := integer_polynomial_of_commonDenominator p D (fun j => by
    obtain ⟨z, hz⟩ := h j
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    field_simp)
  obtain ⟨n, hn⟩ := mixed_eval_dvd P q a b hab
  obtain ⟨k, hk⟩ := hDq
  refine ⟨(k : ℤ) * n, ?_⟩
  have hnr := congrArg (fun t : ℤ => (t : ℝ)) hn
  push_cast at hnr
  rw [hP, hP, hP, hP] at hnr
  push_cast at hnr
  simp only [Pi.zero_apply, Int.cast_zero, Int.cast_natCast, Int.cast_mul] at hnr ⊢
  have hqr : (q : ℝ) = (D : ℝ) * (k : ℝ) := by exact_mod_cast hk
  apply mul_left_cancel₀ hD'
  linear_combination hnr + (q : ℝ) * (n : ℝ) * hqr

private theorem expCoords_eq_exp_fromCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (z : Fin d → ℝ) :
    expCoords b z = N.exp (ChartSpec.fromCoords b z) := by
  rw [expCoords, ChartSpec.fromCoords, Module.Basis.equivFun_symm_apply]

private theorem logCoords_expCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (z : Fin d → ℝ) :
    ChartSpec.logCoords b (expCoords b z) = z := by
  funext i
  change b.repr (N.log (N.exp (b.equivFun.symm z))) i = _
  rw [(Bch.diffeomorphism N).1 _]
  exact congrFun (b.equivFun.apply_symm_apply z) i

private theorem expCoords_logCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (g : N.G) :
    expCoords b (ChartSpec.logCoords b g) = g := by
  exact (congrArg N.exp (b.equivFun.symm_apply_apply (N.log g))).trans
    ((Bch.diffeomorphism N).2.1 g)

private theorem expCoords_zero {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) : expCoords b 0 = 1 := by
  rw [expCoords, map_zero, (ExpDerivative.exponential N).1.1]

private theorem expCoords_neg {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (z : Fin d → ℝ) :
    expCoords b (-z) = (expCoords b z)⁻¹ := by
  have h := Bch.integerPower N (expCoords b z) (-1)
  unfold NilpotentLieGroup.realPower expCoords at h
  rw [(Bch.diffeomorphism N).1] at h
  push_cast at h
  rw [neg_one_smul, zpow_neg_one] at h
  simpa only [expCoords, map_neg] using h

private theorem subgroup_of_polynomial {N : NilpotentLieGroup.{u,v}} {d q D : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (hD : 0 < D) (hDq : D ∣ q)
    (p : Fin d → MvPolynomial (Fin 2 × Fin d) ℚ)
    (hc : ∀ j a, ∃ z : ℤ, (p j).coeff a = (z : ℚ) / D)
    (he : ∀ (z : Fin 2 × Fin d → ℝ) j,
      ChartSpec.logCoords b (expCoords b (fun i => z (0,i)) * expCoords b (fun i => z (1,i))) j =
        ChartSpec.eval (p j) z) :
    ∃ Γ : Subgroup N.G, (Γ : Set N.G) = expCoords b '' Grid d q := by
  classical
  let Γ : Subgroup N.G := {
    carrier := expCoords b '' Grid d q
    one_mem' := by
      exact ⟨0, ⟨0, by ext i; simp⟩, expCoords_zero b⟩
    mul_mem' := by
      rintro _ _ ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨_, ⟨c, rfl⟩, rfl⟩
      let LA : Fin 2 × Fin d → ℤ := fun i => if i.1 = 0 then a i.2 else 0
      let RC : Fin 2 × Fin d → ℤ := fun i => if i.1 = 0 then 0 else c i.2
      have hd i : LA i = 0 ∨ RC i = 0 := by
        by_cases h : i.1 = 0 <;> simp [LA, RC, h]
      let U := expCoords b (fun i => (q : ℝ) * (a i : ℝ))
      let V := expCoords b (fun i => (q : ℝ) * (c i : ℝ))
      have hlaw j := he (fun i => (q : ℝ) * ((LA i : ℝ) + (RC i : ℝ))) j
      have hleft j := he (fun i => (q : ℝ) * (LA i : ℝ)) j
      have hright j := he (fun i => (q : ℝ) * (RC i : ℝ)) j
      have hzero j := he 0 j
      have h₀ : (1 : Fin 2) ≠ 0 := by decide
      simp only [LA, RC, ite_eq_left rfl, ite_eq_right h₀, Int.cast_zero, add_zero, zero_add] at hlaw
      have hEZ : expCoords b (fun _ => 0) = 1 := expCoords_zero b
      have hLZ j : ChartSpec.logCoords b 1 j = 0 := by
        rw [← expCoords_zero b, logCoords_expCoords]
        rfl
      simp only [LA, ite_eq_left rfl, ite_eq_right h₀, Int.cast_zero, mul_zero, hEZ,
        mul_one, logCoords_expCoords] at hleft
      simp only [RC, ite_eq_left rfl, ite_eq_right h₀, Int.cast_zero, mul_zero, hEZ,
        one_mul, logCoords_expCoords] at hright
      simp only [Pi.zero_apply, hEZ, mul_one, hLZ] at hzero
      have hcoords j : ∃ n : ℤ, ChartSpec.logCoords b (U * V) j = (q : ℝ) * n := by
        obtain ⟨m, hm⟩ := mixed_eval_in_grid hD hDq (hc j) LA RC hd
        rw [← hlaw j, ← hleft j, ← hright j, ← hzero j] at hm
        refine ⟨m + a j + c j, ?_⟩
        push_cast
        linear_combination hm
      choose n hn using hcoords
      exact ⟨ChartSpec.logCoords b (U * V), ⟨n, funext fun i => (hn i).symm⟩,
        expCoords_logCoords b (U * V)⟩
    inv_mem' := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨-(fun i => (q : ℝ) * (a i : ℝ)), ⟨-a, ?_⟩, expCoords_neg b _⟩
      ext i
      simp
  }
  exact ⟨Γ, rfl⟩

private theorem target_of_multiple {N : NilpotentLieGroup.{u,v}} {d k q K inner : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra)
    (T : LatticeTarget.{u,v,w,x} (N := N) k)
    (hinner : Grid T.dim inner ⊆ expCoords T.basis.basis ⁻¹' (T.space.lattice : Set T.group.G))
    (hKq : inner * K ∣ q)
    (c : Fin d → Fin T.dim → ℚ)
    (hc : ∀ i j, (c i j : ℝ) = T.basis.basis.repr (T.map (b i)) j)
    (hK : ∀ i j, (c i j).den ∣ K) :
    ∀ z, z ∈ Grid d q → T.group.exp (T.map (b.equivFun.symm z)) ∈ T.space.lattice := by
  classical
  rintro _ ⟨a, rfl⟩
  obtain ⟨m, hm⟩ := hKq
  have hex i j := cast_rat_mul_of_dvd (c i j) (hK i j)
  choose v hv using hex
  let z : Fin d → ℝ := fun i => (q : ℝ) * (a i : ℝ)
  let y := T.basis.basis.equivFun (T.map (b.equivFun.symm z))
  have hy : expCoords T.basis.basis y = T.group.exp (T.map (b.equivFun.symm z)) :=
    congrArg T.group.exp (T.basis.basis.equivFun.symm_apply_apply _)
  rw [← hy]
  apply hinner
  refine ⟨fun j => ∑ i, (m : ℤ) * a i * v i j, ?_⟩
  funext j
  change (inner : ℝ) * ((∑ i, (m : ℤ) * a i * v i j : ℤ) : ℝ) =
    T.basis.basis.repr (T.map (b.equivFun.symm z)) j
  simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← hv i j, ← hc i j]
  simp only [z, hm, Nat.cast_mul]
  ring

theorem divisibility_conditional (hb : budgetStatement)
    (hg : ambientGridsStatement.{w,x}) : divisibilityStatement.{u,v,w,x} := by
  intro s k C
  obtain ⟨_, E, hm⟩ := Chart.multiplication.{u,v} s
  obtain ⟨E', hE'⟩ := hg s k
  obtain ⟨D₁, hD₁⟩ := hb.2.2 E C (C + 1)
  obtain ⟨D₂, hD₂⟩ := hb.2.2 E' C (C + 1)
  let L := max D₂ (C + (C + C))
  refine ⟨max D₁ (L + 1 + C) + 1, ?_⟩
  intro A hA N d n b T hs hd hn hB hT
  obtain ⟨hM, hQM, hMQ⟩ := ceil_Q hA C
  let M := ⌈Q A C⌉₊
  have hB' : ChartSpec.RationalBasis b M := by
    intro i j l
    obtain ⟨a, ha, hh⟩ := hB i j l
    exact ⟨a, ha, hh.trans hQM⟩
  obtain ⟨⟨p, _, _, ⟨D, hD, hDB, hp⟩, he, _⟩, _⟩ := hm N d M b hs hM hB'
  have hDQ : (D : ℝ) ≤ Q A D₁ := (Nat.cast_le.mpr hDB).trans (hD₁ A d M hA hM hd hMQ)
  have ht (t : Fin n) : ∃ inner : ℕ, 0 < inner ∧ (inner : ℝ) ≤ Q A D₂ ∧
      Grid (T t).dim inner ⊆ expCoords (T t).basis.basis ⁻¹' ((T t).space.lattice : Set (T t).group.G) := by
    have ht' := hT t
    have hBₜ : ChartSpec.RationalBasis (T t).basis.basis M := by
      intro i j l
      obtain ⟨a, ha, hh⟩ := ht'.2.2.1 i j l
      exact ⟨a, ha, hh.trans hQM⟩
    obtain ⟨r, _, hr, _, h, _⟩ :=
      hE' (T t).group (T t).dim M (T t).space (T t).basis ht'.1 hM hBₜ
    refine ⟨r, h.2.1, (Nat.cast_le.mpr hr).trans (hD₂ A _ M hA hM ht'.2.1 hMQ), ?_⟩
    rintro _ ⟨z, rfl⟩
    change expCoords (T t).basis.basis _ ∈ (T t).space.lattice
    rw [expCoords_eq_exp_fromCoords]
    exact h.2.2.1 z
  classical
  choose inner hi hiQ him using ht
  choose c hc hh using fun t i j => (hT t).2.2.2 i j
  let den (t : Fin n) (ij : Fin d × Fin (T t).dim) := (c t ij.1 ij.2).den
  let K (t : Fin n) := ∏ ij, den t ij
  have hK t : 0 < K t := Finset.prod_pos (fun ij _ => (c t ij.1 ij.2).pos)
  have hKQ t : (K t : ℝ) ≤ Q A (C + (C + C)) := by
    apply Q_prod_le hA
    · exact fun i => (Nat.cast_le.mpr (le_max_right _ _)).trans (hh t i.1 i.2)
    · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_add]
      exact mul_le_mul hd (hT t).2.1 (by positivity) (by positivity)
  let R := ∏ t, inner t * K t
  have hR : 0 < R := Finset.prod_pos (fun t _ => Nat.mul_pos (hi t) (hK t))
  have hRQ : (R : ℝ) ≤ Q A (L + 1 + C) := by
    apply Q_prod_le hA
    · intro t
      rw [Nat.cast_mul]
      exact (mul_le_mul (hiQ t) (hKQ t) (by positivity) (Real.exp_nonneg _)).trans
        (Q_mul_le hA _ _)
    · simpa only [Fintype.card_fin] using (show (n : ℝ) ≤ A ^ C from hn)
  have hqQ : ((D * R : ℕ) : ℝ) ≤ Q A (max D₁ (L + 1 + C) + 1) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hDQ hRQ (by positivity) (Real.exp_nonneg _)).trans (Q_mul_le hA _ _)
  refine ⟨D * R, Nat.mul_pos hD hR, hqQ, ?_⟩
  intro q _ hdiv
  obtain ⟨Γ, hΓ⟩ := subgroup_of_polynomial b hD ((dvd_mul_right D R).trans hdiv) p hp
    (fun z j => by simpa only [expCoords_eq_exp_fromCoords] using he z j)
  refine ⟨Γ, hΓ, ?_⟩
  intro t
  refine target_of_multiple (K := K t) b (T t) (him t) ?_ (c t) (hc t) ?_
  · exact (Finset.dvd_prod_of_mem (fun t => inner t * K t) (Finset.mem_univ t)).trans
      ((dvd_mul_left R D).trans hdiv)
  · exact fun i j => Finset.dvd_prod_of_mem (den t) (Finset.mem_univ (i, j))


private theorem nested_spanning_sets {V : Type u} [AddCommGroup V] [Module ℝ V]
    (s : ℕ → Set V) (P : V → Prop) (hP : ∀ i v, v ∈ s i → P v)
    (hmono : Monotone (fun i => Submodule.span ℝ (s i))) (n : ℕ) :
    ∃ U : ℕ → Set V, Monotone U ∧ ∀ i ≤ n, LinearIndepOn ℝ id (U i) ∧
      (∀ v ∈ U i, P v) ∧ Submodule.span ℝ (U i) = Submodule.span ℝ (s i) := by
  induction n with
  | zero =>
    obtain ⟨S, hS, hs, hi⟩ := exists_linearIndependent ℝ (s 0)
    refine ⟨fun _ => S, fun _ _ _ => le_rfl, ?_⟩
    intro i hi'
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi'
    exact ⟨hi, fun v hv => hP 0 v (hS hv), hs⟩
  | succ n ih =>
    obtain ⟨U, hU, hu⟩ := ih
    obtain ⟨S, hS, hUS, hspan, hSli⟩ :=
      exists_linearIndepOn_id_extension (hu n le_rfl).1
        (Set.subset_union_left : U n ⊆ U n ∪ s (n+1))
    have hUn : U n ⊆ Submodule.span ℝ (s (n+1)) := by
      intro v hv
      apply hmono (Nat.le_succ n)
      change v ∈ Submodule.span ℝ (s n)
      rw [← (hu n le_rfl).2.2]
      exact Submodule.subset_span hv
    refine ⟨fun j => if j ≤ n then U j else S, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j ≤ n
      · simpa [hj, hij.trans hj] using hU hij
      · by_cases hi : i ≤ n
        · simpa [hi, hj] using (hU hi).trans hUS
        · simp [hi, hj]
    · intro j hj
      by_cases hj' : j ≤ n
      · simpa [hj'] using hu j hj'
      · obtain rfl : j = n+1 := by omega
        simp only [Nat.not_succ_le_self]
        refine ⟨hSli, ?_, le_antisymm ?_ ?_⟩
        · intro v hv
          rcases hS hv with h | h
          · exact (hu n le_rfl).2.1 v h
          · exact hP (n+1) v h
        · exact Submodule.span_le.mpr (hS.trans (Set.union_subset hUn Submodule.subset_span))
        · exact Submodule.span_le.mpr (Set.subset_union_right.trans hspan)

private theorem rationalFlag {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (F : FilteredLieGroup N k) {H : ℝ}
    (hF : RationalFiltration b F H) :
    ∃ a : Module.Basis (Fin d) ℝ N.Algebra, IsAdaptedFlag F a ∧
      ∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) H := by
  classical
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  choose m a _ hspan hheight using hF
  let s (j : ℕ) := Set.range (a (k-j) (Nat.sub_le k j))
  let P (v : N.Algebra) := ∀ l, RationalEntryHeightAtMost (b.repr v l) H
  have hS j : Submodule.span ℝ (s j) = (L.layer (k-j)).toSubmodule :=
    SetLike.coe_injective ((hspan (k-j) (Nat.sub_le k j)).trans (hL _).1.symm)
  have hsMono : Monotone (fun j => Submodule.span ℝ (s j)) := by
    intro i j hij
    change Submodule.span ℝ (s i) ≤ Submodule.span ℝ (s j)
    rw [hS, hS]
    exact L.decreasing (by omega : k-j ≤ k-i)
  obtain ⟨U, hU, hu⟩ := nested_spanning_sets s P (fun i v hv => by
    obtain ⟨j, rfl⟩ := hv
    exact hheight _ _ j) hsMono k
  have htop : Submodule.span ℝ (U k) = ⊤ := by
    rw [(hu k le_rfl).2.2, hS, Nat.sub_self, L.layer_zero]
    rfl
  let a' : Module.Basis (U k) ℝ N.Algebra :=
    Module.Basis.mk (hu k le_rfl).1 (by
      change ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : U k → N.Algebra))
      rw [Subtype.range_coe, htop])
  have : Finite (U k) := Module.Finite.finite_basis a'
  let : Fintype (U k) := Fintype.ofFinite _
  have hcard : Fintype.card (U k) = d := by
    rw [← Module.finrank_eq_card_basis a', Module.finrank_eq_card_basis b, Fintype.card_fin]
  let depthSet (z : U k) :=
    (Finset.range (k+1)).filter (fun i => (z : N.Algebra) ∈ L.layer i)
  have hmem₀ (z : U k) : 0 ∈ depthSet z := by simp [depthSet, L.layer_zero]
  let depth (z : U k) := (depthSet z).max' ⟨0, hmem₀ z⟩
  have hd (z : U k) : depth z ≤ k ∧ (z : N.Algebra) ∈ L.layer (depth z) := by
    have hh := Finset.mem_filter.mp ((depthSet z).max'_mem ⟨0, hmem₀ z⟩)
    exact ⟨by simpa only [depth, Nat.lt_succ_iff] using Finset.mem_range.mp hh.1, hh.2⟩
  have hd_iff (z : U k) (i : ℕ) : i ≤ depth z ↔ (z : N.Algebra) ∈ L.layer i := by
    refine ⟨fun h => L.decreasing h (hd z).2, fun h => ?_⟩
    have hik : i ≤ k := by
      by_contra! hh
      have hz : (z : N.Algebra) = 0 := by simpa [L.trivial i hh] using h
      exact (a'.ne_zero z) (by simpa [a'] using hz)
    exact (depthSet z).le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
  let code := Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin d).symm)
  let : LinearOrder (U k) := LinearOrder.lift'
    (fun z => toLex (depth z, (code z : Fin d))) (fun z z' h => by
      apply code.injective
      exact congrArg (fun a : ℕ ×ₗ Fin d => (ofLex a).2) h)
  let e := Fintype.orderIsoFinOfCardEq (U k) hcard
  let A := a'.reindex e.toEquiv.symm
  have hA (j : Fin d) : A j = (e j : U k).val := by simp [A, a']
  have hdep : Monotone (fun j => depth (e j)) := by
    intro i j hij
    have hh := e.monotone hij
    change toLex (depth (e i), (code (e i) : Fin d)) ≤ toLex (depth (e j), (code (e j) : Fin d)) at hh
    exact (Prod.Lex.monotone_fst _ _ hh)
  have hly (i : ℕ) : (L.layer i).toSubmodule =
      Submodule.span ℝ (A '' {j | i ≤ depth (e j)}) := by
    apply le_antisymm
    · by_cases hik : i ≤ k
      · have hEq := (hu (k-i) (Nat.sub_le k i)).2.2
        rw [hS, show k-(k-i) = i by omega] at hEq
        rw [← hEq]
        apply Submodule.span_le.mpr
        intro z hz
        let z' : U k := ⟨z, hU (Nat.sub_le k i) hz⟩
        let j := e.symm z'
        have hj : e j = z' := e.apply_symm_apply z'
        apply Submodule.subset_span
        refine ⟨j, ?_, by rw [hA, hj]⟩
        change i ≤ depth (e j)
        rw [hj, hd_iff]
        change z ∈ (L.layer i).toSubmodule
        rw [← hEq]
        exact Submodule.subset_span hz
      · rw [L.trivial i (Nat.lt_of_not_ge hik)]
        exact bot_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      rw [hA]
      exact (hd_iff _ _).mp hj
  refine ⟨A, ⟨?_, ?_⟩, fun i j => ?_⟩
  · intro n y z hz
    apply Submodule.span_induction (p := fun z _ => ⁅y, z⁆ ∈ basisTail (fun i => A i) (n+1))
      _ _ _ _ hz
    · rintro _ ⟨j, hj, rfl⟩ _
      have hz' : A j ∈ L.layer (depth (e j)) := by simpa only [hA] using (hd (e j)).2
      have hbr := L.bracket_mem 1 (depth (e j)) (x := y) (y := A j)
        (by rw [L.layer_one]; trivial) hz'
      rw [Nat.add_comm] at hbr
      change ⁅y, A j⁆ ∈ (L.layer (depth (e j)+1)).toSubmodule at hbr
      rw [hly] at hbr
      apply Submodule.span_mono _ hbr
      apply Set.image_mono
      intro l hl
      change depth (e j) + 1 ≤ depth (e l) at hl
      have hlt : j < l := lt_of_not_ge (fun h => by have hh : depth (e l) ≤ depth (e j) := hdep h; omega)
      change n ≤ (j : ℕ) at hj
      change n+1 ≤ (l : ℕ)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hj hlt)
    · simp
    · intro x y _ _ hx hy
      rw [lie_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [lie_smul]
      exact Submodule.smul_mem _ r hx
  · intro i
    by_cases hnon : ( {n : ℕ | ∃ j : Fin d, n = j.val ∧ i ≤ depth (e j)} : Set ℕ).Nonempty
    · obtain ⟨n, hn, hnmin⟩ := Nat.find_spec (p := fun n => ∃ j : Fin d, n = j.val ∧ i ≤ depth (e j))
        hnon
      let t := Nat.find (p := fun n => ∃ j : Fin d, n = j.val ∧ i ≤ depth (e j)) hnon
      have hset : {j : Fin d | i ≤ depth (e j)} = {j : Fin d | t ≤ j.val} := by
        ext j
        constructor
        · exact fun h => Nat.find_min' hnon ⟨j, rfl, h⟩
        · intro h
          exact hnmin.trans (hdep (by simpa [t, hn] using h : n ≤ (j : ℕ)))
      refine ⟨t, by simpa only [t, hn] using n.isLt.le, ?_⟩
      rw [← (hL i).1]
      exact congrArg (fun S : Submodule ℝ N.Algebra => (S : Set N.Algebra))
        (by rw [hly, hset, basisTail])
    · refine ⟨d, le_rfl, ?_⟩
      have hset : {j : Fin d | i ≤ depth (e j)} = {j : Fin d | d ≤ j.val} := by
        ext j
        constructor
        · intro hj
          exact (hnon ⟨j.val, j, rfl, hj⟩).elim
        · intro hj
          exact (Nat.not_le_of_lt j.isLt hj).elim
      rw [← (hL i).1]
      exact congrArg (fun S : Submodule ℝ N.Algebra => (S : Set N.Algebra))
        (by rw [hly, hset, basisTail])
  · rw [hA]
    exact (hu k le_rfl).2.1 _ (e i).property j

private theorem input_le_budget (d M : ℕ) : M ≤ budget d M 0 := by
  simp only [RationalOpsSpec.iteratedBudget, mul_zero, pow_zero, pow_one]
  exact Nat.le_mul_of_pos_left _ (by omega)

private theorem height_mono {x H K : ℝ} (h : RationalEntryHeightAtMost x H)
    (hle : H ≤ K) : RationalEntryHeightAtMost x K := by
  obtain ⟨a, ha, hh⟩ := h
  exact ⟨a, ha, hh.trans hle⟩

private noncomputable def basisMatrix {V : Type u} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (a b : Module.Basis (Fin d) ℝ V) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix a b LinearMap.id

private theorem basisMatrix_apply {V : Type u} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (a b : Module.Basis (Fin d) ℝ V) (i j : Fin d) : basisMatrix a b i j = b.repr (a j) i :=
  LinearMap.toMatrix_apply a b LinearMap.id i j

private theorem basisMatrix_mul {V : Type u} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (a b c : Module.Basis (Fin d) ℝ V) :
    basisMatrix b c * basisMatrix a b = basisMatrix a c := by
  simp only [basisMatrix, ← LinearMap.toMatrix_comp a b c, LinearMap.id_comp]

private theorem basisMatrix_mulVec {V : Type u} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (a b : Module.Basis (Fin d) ℝ V) (z : Fin d → ℝ) :
    (basisMatrix a b).mulVecLin z = b.equivFun (a.equivFun.symm z) := by
  have h := LinearMap.toMatrix_mulVec_repr a b LinearMap.id (a.equivFun.symm z)
  change (basisMatrix a b).mulVecLin (a.equivFun (a.equivFun.symm z)) =
    b.equivFun (a.equivFun.symm z) at h
  rwa [a.equivFun.apply_symm_apply] at h

private theorem rationalMatrix {V : Type u} [AddCommGroup V] [Module ℝ V] {d M : ℕ}
    {a b : Module.Basis (Fin d) ℝ V}
    (h : ∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) M) :
    ∃ P : Matrix (Fin d) (Fin d) ℚ,
      RationalOpsSpec.MatrixBounded M P ∧ P.map (Rat.castHom ℝ) = basisMatrix a b := by
  classical
  choose p hp hh using h
  refine ⟨fun i j => p j i, fun i j => ?_, ?_⟩
  · exact_mod_cast hh j i
  · ext i j
    exact (hp j i).trans (basisMatrix_apply a b i j).symm

private theorem rationalMatrix_inverse {V : Type u} [AddCommGroup V] [Module ℝ V] {d M : ℕ}
    {a b : Module.Basis (Fin d) ℝ V} (hM : 1 ≤ M)
    (P : Matrix (Fin d) (Fin d) ℚ)
    (hP : RationalOpsSpec.MatrixBounded M P) (hPmap : P.map (Rat.castHom ℝ) = basisMatrix a b) :
    RationalOpsSpec.MatrixBounded (RationalOpsSpec.inverseBound d M) P⁻¹ ∧
      P⁻¹.map (Rat.castHom ℝ) = basisMatrix b a := by
  classical
  have hI : basisMatrix b a * basisMatrix a b = 1 := by
    rw [basisMatrix_mul, basisMatrix, LinearMap.toMatrix_id]
  have hdet : P.det ≠ 0 := by
    intro h0
    have h := (Rat.castHom ℝ).map_det P
    change ((Rat.castHom ℝ) P.det) = (P.map (Rat.castHom ℝ)).det at h
    rw [h0, map_zero, hPmap] at h
    exact Matrix.det_ne_zero_of_left_inverse hI h.symm
  refine ⟨by simpa using RationalOps.inverse P M hM hP hdet, ?_⟩
  have H := congrArg (fun P : Matrix (Fin d) (Fin d) ℚ => P.map (Rat.castHom ℝ))
    (P.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hdet))
  simp only [Matrix.map_mul, hPmap] at H
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at H
  calc
    P⁻¹.map (Rat.castHom ℝ) = (basisMatrix b a * basisMatrix a b) * P⁻¹.map (Rat.castHom ℝ) := by
      rw [hI, Matrix.one_mul]
    _ = basisMatrix b a := by rw [Matrix.mul_assoc, H, Matrix.mul_one]

private theorem rationalMatrix_height {V : Type u} [AddCommGroup V] [Module ℝ V] {d M : ℕ}
    {a b : Module.Basis (Fin d) ℝ V} {P : Matrix (Fin d) (Fin d) ℚ}
    (hP : RationalOpsSpec.MatrixBounded M P) (hPmap : P.map (Rat.castHom ℝ) = basisMatrix a b) :
    ∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) M := by
  intro i j
  refine ⟨P j i, ?_, Nat.cast_le.mpr (hP j i)⟩
  rw [← basisMatrix_apply a b j i, ← hPmap]
  rfl

private theorem compose_heights {V : Type u} [AddCommGroup V] [Module ℝ V] {d M : ℕ}
    (a b c : Module.Basis (Fin d) ℝ V) (hM : 1 ≤ M)
    (hab : ∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) M)
    (hbc : ∀ i j, RationalEntryHeightAtMost (c.repr (b i) j) M) :
    ∀ i j, RationalEntryHeightAtMost (c.repr (a i) j) (budget d M 1) := by
  classical
  obtain ⟨P, hP, hPe⟩ := rationalMatrix hab
  obtain ⟨R, hR, hRe⟩ := rationalMatrix hbc
  let H := budget d M 0
  have hMH := input_le_budget d M
  have hg := (RationalOps.iteratedGrowth d M 0 d hM le_rfl).1.2.2.1
  have hr : RationalOpsSpec.MatrixBounded (budget d M 1) (R * P) := by
    intro i j
    have h := RationalOps.matrixProduct R P H H (hM.trans hMH) (hM.trans hMH)
      (fun i j => (hR i j).trans hMH) (fun i j => (hP i j).trans hMH) i j
    exact (by simpa only [Fintype.card_fin] using h : _ ≤ RationalOpsSpec.sumBound d (H*H)).trans hg
  apply rationalMatrix_height hr
  rw [Matrix.map_mul, hRe, hPe, basisMatrix_mul]

private theorem matrix_grid {d e q K r : ℕ} (P : Matrix (Fin e) (Fin d) ℚ)
    (hK : ∀ i j, (P i j).den ∣ K) (hdiv : r * K ∣ q) :
    ∀ z ∈ Grid d q, (P.map (Rat.castHom ℝ)).mulVecLin z ∈ Grid e r := by
  classical
  rintro _ ⟨a, rfl⟩
  obtain ⟨m, hm⟩ := hdiv
  choose v hv using fun i j => cast_rat_mul_of_dvd (P i j) (hK i j)
  refine ⟨fun j => ∑ i, (m : ℤ) * a i * v j i, ?_⟩
  funext j
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum,
    Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (r : ℝ) * ((m : ℝ) * (a i : ℝ) * (v j i : ℝ)) =
    (P j i : ℝ) * ((q : ℝ) * (a i : ℝ))
  rw [← hv, hm]
  push_cast
  ring

private theorem grid_has_grids {d : ℕ} {N : NilpotentLieGroup.{u,v}}
    {A : ℝ} {C q : ℕ} (hA : 2 ≤ A) (hd : ControlledCount A C d)
    (a b : Module.Basis (Fin d) ℝ N.Algebra) (Γ : Subgroup N.G)
    (hΓ : (Γ : Set N.G) = expCoords b '' Grid d q) (hq : 0 < q) (hqQ : (q : ℝ) ≤ Q A C)
    (P R : Matrix (Fin d) (Fin d) ℚ)
    (hP : P.map (Rat.castHom ℝ) = basisMatrix a b)
    (hR : R.map (Rat.castHom ℝ) = basisMatrix b a)
    (hp : ∀ i j, (InvSizeSpec.rationalHeight (P i j) : ℝ) ≤ Q A C)
    (hr : ∀ i j, (InvSizeSpec.rationalHeight (R i j) : ℝ) ≤ Q A C) :
    ∃ inner outer : ℕ, (inner : ℝ) ≤ Q A (3*C+1) ∧ (outer : ℝ) ≤ Q A (3*C+1) ∧
      HasLogarithmicGrids a Γ outer inner := by
  classical
  let den (i : Fin d × Fin d) := (P i.1 i.2).den
  let K := ∏ i, den i
  have hK : 0 < K := Finset.prod_pos (fun i _ => (P i.1 i.2).pos)
  have hd' : (Fintype.card (Fin d × Fin d) : ℝ) ≤ A ^ (C + C) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_add]
    exact mul_le_mul hd hd (by positivity) (by positivity)
  have hKQ := Q_prod_le hA den (fun i => (Nat.cast_le.mpr (le_max_right _ _)).trans (hp i.1 i.2)) hd'
  have hqK : ((q * K : ℕ) : ℝ) ≤ Q A (3*C+1) := by
    rw [Nat.cast_mul]
    have h := (mul_le_mul hqQ hKQ (by positivity) (Real.exp_nonneg _)).trans
      (Q_mul_le hA C (C+(C+C)))
    rw [max_eq_right (by omega : C ≤ C+(C+C))] at h
    simpa only [show 3*C+1 = C+(C+C)+1 by omega] using h
  have h₁ : (1 : ℝ) ≤ Q A C := (Real.add_one_le_exp (power A C)).trans' (by
    have : 0 ≤ power A C := pow_nonneg (by linarith) _
    linarith)
  obtain ⟨outer, ho, hoQ, _, houter⟩ := projectedGapWithMultiple C A hA d d 1 R hd hd
    (by decide) (by exact_mod_cast h₁) hr
  refine ⟨q*K, outer, hqK, hoQ, ho, Nat.mul_pos hq hK, ?_, ?_⟩
  · intro v
    let z : Fin d → ℝ := fun i => ((q * K : ℕ) : ℝ) * (v i : ℝ)
    have hz : z ∈ Grid d (q * K) := ⟨v, rfl⟩
    change N.exp (ChartSpec.fromCoords a z) ∈ (Γ : Set N.G)
    rw [← expCoords_eq_exp_fromCoords, hΓ]
    have h := matrix_grid P (fun i j => Finset.dvd_prod_of_mem den (Finset.mem_univ (i,j)))
      (r := q) (K := K) (dvd_refl _) z hz
    rw [hP, basisMatrix_mulVec] at h
    refine ⟨b.equivFun (a.equivFun.symm z), h, ?_⟩
    simp only [expCoords, b.equivFun.symm_apply_apply]
  · intro g hg
    change g ∈ (Γ : Set N.G) at hg
    rw [hΓ] at hg
    obtain ⟨t, ⟨v, rfl⟩, rfl⟩ := hg
    have h := (houter (fun i => (q : ℝ) * (v i : ℝ)) (fun i =>
      ⟨(q : ℤ) * v i, by simp⟩)).1
    change (R.map (Rat.castHom ℝ)).mulVecLin _ ∈ DenominatorGrid d outer at h
    rw [hR, basisMatrix_mulVec] at h
    have H : ChartSpec.logCoords a (expCoords b (fun i => (q : ℝ) * (v i : ℝ))) =
        a.equivFun (b.equivFun.symm (fun i => (q : ℝ) * (v i : ℝ))) := by
      funext i
      change a.repr (N.log (N.exp (b.equivFun.symm _))) i = _
      rw [(Bch.diffeomorphism N).1 _]
      rfl
    rw [← H] at h
    choose z hz using h
    exact ⟨z, fun i => (eq_div_iff (Nat.cast_ne_zero.mpr ho.ne')).mpr
      ((mul_comm _ _).trans (hz i))⟩

theorem adaptedGrid_conditional (hb : budgetStatement)
    (ha : adaptedBasisFromGridsStatement.{u,v}) : adaptedGridStatement.{u,v} := by
  intro s k C
  obtain ⟨E, hE⟩ := ha s k
  obtain ⟨D₁, hD₁⟩ := hb.2.2 1 C (C + 1)
  obtain ⟨D₂, hD₂⟩ := hb.2.2 11 C D₁
  let L := max C D₁
  let D₃ := max D₁ (max D₂ (3 * L + 1))
  obtain ⟨D₄, hD₄⟩ := hb.2.2 E C (D₃ + 1)
  let D₅ := max D₃ D₄
  obtain ⟨D₆, hD₆⟩ := hb.2.2 1 C (D₅ + 1)
  let D := max D₆ D₄
  refine ⟨D, ?_⟩
  intro A hA N d b F q Γ hs hd hq hqQ hB hF hΓ
  obtain ⟨a, hflag, hab⟩ := rationalFlag b F hF
  let M := ⌈Q A C⌉₊
  obtain ⟨hM, hCM, hMQ⟩ := ceil_Q hA C
  have hbM : ChartSpec.RationalBasis b M := fun i j l => height_mono (hB i j l) hCM
  let H₀ := budget d M 0
  let H₁ := budget d M 1
  have hMH₀ : M ≤ H₀ := input_le_budget _ _
  have hgrow := (RationalOps.iteratedGrowth d M 0 d hM le_rfl).1
  have hH₁ : 1 ≤ H₁ := (hM.trans hMH₀).trans hgrow.1
  have hH₁Q : (H₁ : ℝ) ≤ Q A D₁ := hD₁ A d M hA hM hd hMQ
  obtain ⟨P, hP, hPe⟩ := rationalMatrix
    (fun i j => height_mono (hab i j) (hCM.trans (Nat.cast_le.mpr hMH₀)))
  obtain ⟨hR, hRe⟩ := rationalMatrix_inverse (hM.trans hMH₀) P hP hPe
  have hP₁ : RationalOpsSpec.MatrixBounded H₁ P := fun i j => (hP i j).trans hgrow.1
  have hR₁ : RationalOpsSpec.MatrixBounded H₁ P⁻¹ := fun i j => (hR i j).trans hgrow.2.2.2.2.1
  have hab₁ := rationalMatrix_height hP₁ hPe
  have hba₁ := rationalMatrix_height hR₁ hRe
  have hM₁ : M ≤ H₁ := hMH₀.trans hgrow.1
  have haB := Chart.transport N N d d H₁ b a LinearMap.id LinearMap.id hH₁
    (fun i j l => height_mono (hbM i j l) (Nat.cast_le.mpr hM₁)) hab₁ hba₁ (fun _ _ => rfl)
  have haBQ : (budget d H₁ 11 : ℝ) ≤ Q A D₂ := hD₂ A d H₁ hA hH₁ hd hH₁Q
  have hCL : C ≤ L := le_max_left _ _
  have hqL : (q : ℝ) ≤ Q A L := hqQ.trans (Q_mono hA hCL)
  classical
  obtain ⟨inner, outer, hi, ho, hgr⟩ :=
    grid_has_grids hA (hd.trans (power_mono hA hCL)) a b Γ hΓ hq hqL P P⁻¹ hPe hRe
      (fun i j => (Nat.cast_le.mpr (hP₁ i j)).trans (hH₁Q.trans (Q_mono hA (le_max_right _ _))))
      (fun i j => (Nat.cast_le.mpr (hR₁ i j)).trans (hH₁Q.trans (Q_mono hA (le_max_right _ _))))
  let M₂ := ⌈Q A D₃⌉₊
  obtain ⟨hM₂, hQM₂, hM₂Q⟩ := ceil_Q hA D₃
  have hi₂ : inner ≤ M₂ := Nat.cast_le.mp
    (hi.trans ((Q_mono hA ((le_max_right D₂ (3*L+1)).trans (le_max_right D₁ _))).trans hQM₂))
  have ho₂ : outer ≤ M₂ := Nat.cast_le.mp
    (ho.trans ((Q_mono hA ((le_max_right D₂ (3*L+1)).trans (le_max_right D₁ _))).trans hQM₂))
  have haB₂ : ChartSpec.RationalBasis a M₂ := fun i j l =>
    height_mono (haB i j l)
      (haBQ.trans ((Q_mono hA ((le_max_left D₂ (3*L+1)).trans (le_max_right D₁ _))).trans hQM₂))
  obtain ⟨Y, B, hY, hYF, _, hAB, hB'⟩ := hE N d M₂ F Γ a hs hM₂ haB₂ hflag inner outer hi₂ ho₂ hgr
  have hBQ : (budget d M₂ E : ℝ) ≤ Q A D₄ := hD₄ A d M₂ hA hM₂ hd hM₂Q
  let M₃ := ⌈Q A D₅⌉₊
  obtain ⟨hM₃, hQM₃, hM₃Q⟩ := ceil_Q hA D₅
  have hHQ : (H₁ : ℝ) ≤ (M₃ : ℝ) :=
    hH₁Q.trans ((Q_mono hA ((le_max_left D₁ _).trans (le_max_left D₃ D₄))).trans hQM₃)
  have hABQ : (budget d M₂ E : ℝ) ≤ (M₃ : ℝ) :=
    hBQ.trans ((Q_mono hA (le_max_right D₃ D₄)).trans hQM₃)
  have hcompQ : (budget d M₃ 1 : ℝ) ≤ Q A D :=
    (hD₆ A d M₃ hA hM₃ hd hM₃Q).trans (Q_mono hA (le_max_left _ _))
  have hforward := compose_heights B.basis a b hM₃
    (fun i j => height_mono (hAB.1 i j) hABQ) (fun i j => height_mono (hab₁ i j) hHQ)
  have hreverse := compose_heights b a B.basis hM₃
    (fun i j => height_mono (hba₁ i j) hHQ) (fun i j => height_mono (hAB.2 i j) hABQ)
  exact ⟨Y, B, hY, hYF,
    (fun i j l => height_mono (hB' i j l) (hBQ.trans (Q_mono hA (le_max_right _ _)))),
    (fun i j => height_mono (hforward i j) hcompQ),
    fun i j => height_mono (hreverse i j) hcompQ⟩

theorem lattice_conditional (hb : budgetStatement) (hg : ambientGridsStatement.{w,x})
    (ha : adaptedBasisFromGridsStatement.{u,v}) : latticeStatement.{u,v,w,x} := by
  intro s k C
  obtain ⟨Dq, hDiv⟩ := divisibility_conditional hb hg s k C
  let C' := max C Dq
  obtain ⟨Da, hAdapt⟩ := adaptedGrid_conditional hb ha s k C'
  let D := max Dq Da
  refine ⟨D, ?_⟩
  intro A hA N d n b F T hs hd hn hB hF hT
  obtain ⟨q, hq, hqQ, hqMult⟩ := hDiv A hA N d n b T hs hd hn hB hT
  obtain ⟨Γ, hΓ, hmaps⟩ := hqMult q hq (dvd_refl _)
  have hm : Q A C ≤ Q A C' := Q_mono hA (le_max_left _ _)
  have hF' : RationalFiltration b F (Q A C') := by
    intro i hi
    obtain ⟨m, a, hli, hra, ha⟩ := hF i hi
    exact ⟨m, a, hli, hra, fun j l => height_mono (ha j l) hm⟩
  obtain ⟨Y, B, hY, hYF, hBr, hfw, hrev⟩ := hAdapt A hA N d b F q Γ hs
    (hd.trans (power_mono hA (le_max_left _ _))) hq (hqQ.trans (Q_mono hA (le_max_right _ _)))
    (fun i j l => height_mono (hB i j l) hm) hF' hΓ
  have hDA : Q A Da ≤ Q A D := Q_mono hA (le_max_right _ _)
  exact ⟨q, Y, B, hq, hqQ.trans (Q_mono hA (le_max_left _ _)),
    (by rw [hY, hΓ]), hYF, (fun i j l => height_mono (hBr i j l) hDA),
    (fun i j => height_mono (hfw i j) hDA), (fun i j => height_mono (hrev i j) hDA), hmaps⟩

private theorem coordinate_bound {ι : Type} [Fintype ι] {d M degree E : ℕ}
    {A : ℝ} {C D : ℕ} {f : (ι → ℝ) → Fin d → ℝ}
    (hin : Q A C ≤ (M : ℝ)) (hout : (budget d M E : ℝ) ≤ Q A D)
    (hf : ChartSpec.BoundedMap d M degree E f) : ControlledCoordinateMap A C D degree f := by
  obtain ⟨p, hp, hh, ⟨q, hq, hqH, hqp⟩, he, hn⟩ := hf
  refine ⟨p, hp, fun i j => (Nat.cast_le.mpr (hh i j)).trans hout,
    ⟨q, hq, (Nat.cast_le.mpr hqH).trans hout, hqp⟩, he, ?_⟩
  intro x hx
  obtain ⟨hv, L, hL, hnL⟩ := hn x (hx.trans hin)
  exact ⟨hv.trans hout, L, hL, hnL.trans hout⟩

theorem coordinateLaws_conditional (hb : budgetStatement) : coordinateLawsStatement.{u,v} := by
  intro s k C
  obtain ⟨mulDegree, E₁, hm⟩ := Chart.multiplication.{u,v} s
  obtain ⟨adjDegree, E₂, had⟩ := Chart.adjoint.{u,v} s
  obtain ⟨invDegree, E₃, hi⟩ := Chart.inversion.{u,v}
  obtain ⟨changeDegree, E₄, hc⟩ := Chart.coordinateChanges.{u,v} s k
  obtain ⟨D₁, hD₁⟩ := hb.2.2 E₁ C (C + 1)
  obtain ⟨D₂, hD₂⟩ := hb.2.2 E₂ C (C + 1)
  obtain ⟨D₃, hD₃⟩ := hb.2.2 E₃ C (C + 1)
  obtain ⟨D₄, hD₄⟩ := hb.2.2 E₄ C (C + 1)
  let D := max (max D₁ D₂) (max D₃ D₄)
  refine ⟨D, mulDegree, adjDegree, invDegree, changeDegree, ?_⟩
  intro A hA N d b hs hd hbr
  let M := ⌈Q A C⌉₊
  obtain ⟨hM, hQM, hMQ⟩ := ceil_Q hA C
  have hbM : ChartSpec.RationalBasis b M := fun i j l => height_mono (hbr i j l) hQM
  have h₁ : (budget d M E₁ : ℝ) ≤ Q A D := (hD₁ A d M hA hM hd hMQ).trans
    (Q_mono hA ((le_max_left D₁ D₂).trans (le_max_left _ _)))
  have h₂ : (budget d M E₂ : ℝ) ≤ Q A D := (hD₂ A d M hA hM hd hMQ).trans
    (Q_mono hA ((le_max_right D₁ D₂).trans (le_max_left _ _)))
  have h₃ : (budget d M E₃ : ℝ) ≤ Q A D := (hD₃ A d M hA hM hd hMQ).trans
    (Q_mono hA ((le_max_left D₃ D₄).trans (le_max_right _ _)))
  have h₄ : (budget d M E₄ : ℝ) ≤ Q A D := (hD₄ A d M hA hM hd hMQ).trans
    (Q_mono hA ((le_max_right D₃ D₄).trans (le_max_right _ _)))
  refine ⟨⟨coordinate_bound hQM h₁ (hm N d M b hs hM hbM).1,
    coordinate_bound hQM h₂ (had N d M b hs hM hbM)⟩,
    coordinate_bound hQM h₃ (hi N d M b hM), ?_⟩
  intro F hF
  obtain ⟨g, hg₁, hg₂, hf, hg, _⟩ := hc N d M F b hs hM hbM hF
  exact ⟨g, hg₁, hg₂, coordinate_bound hQM h₄ hf, coordinate_bound hQM h₄ hg⟩

theorem divisibility : divisibilityStatement.{u,v,w,x} :=
  divisibility_conditional Grids.budget Grids.ambientGrids.{w,x}

theorem adaptedGrid : adaptedGridStatement.{u,v} :=
  adaptedGrid_conditional Grids.budget Grids.adaptedBasisFromGrids.{u,v}

theorem lattice : latticeStatement.{u,v,w,x} :=
  lattice_conditional Grids.budget Grids.ambientGrids.{w,x} Grids.adaptedBasisFromGrids.{u,v}

theorem coordinateLaws : coordinateLawsStatement.{u,v} :=
  coordinateLaws_conditional Grids.budget

theorem latticeGap : latticeGapStatement.{u,v} :=
  latticeGap_conditional Grids.budget Grids.ambientGrids.{u,v}

/-- Realization preserves the input basis coordinates and every layer of a Lie filtration. -/
theorem realizeRationalFiltration {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [InvBCHSpec.RealLieBracket E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (s k : ℕ)
    (hs : LieModule.lowerCentralSeries ℝ E E s = ⊥)
    (S : ℕ → LieSubalgebra ℝ E) (h₀ : S 0 = ⊤) (h₁ : S 1 = ⊤)
    (hdec : Antitone S) (htriv : ∀ i, k < i → S i = ⊥)
    (hbr : ∀ i j ⦃z t : E⦄, z ∈ S i → t ∈ S j → ⁅z,t⁆ ∈ S (i+j)) :
    ∃ (N : NilpotentLieGroup.{u,u}) (e : E ≃ N.G) (a : E ≃ₗ⁅ℝ⁆ N.Algebra)
      (F : FilteredLieGroup N k),
      N.lowerCentral (s+1) = ⊥ ∧
      (∀ z, N.exp (a z) = e z) ∧
      (∀ i z, a z ∈ F.lieLayer i ↔ z ∈ S i) ∧
      (∀ z j, (b.map a.toLinearEquiv).repr (a z) j = b.repr z j) ∧
      (∀ z t, e (BchPolynomialSpec.lawValue s z t) = e z * e t) := by
  obtain ⟨N, e, a, _, _, hmul, _, _, _, he, _⟩ := InvBCH.realization s hs
  have htop : (⊤ : LieSubalgebra ℝ E).map a.toLieHom = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨t, rfl⟩ := a.surjective z
    exact ⟨t, by trivial, rfl⟩
  let L : BchSpec.LieFiltration N k := {
    layer := fun i => (S i).map a.toLieHom
    layer_zero := (congrArg (fun U : LieSubalgebra ℝ E => U.map a.toLieHom) h₀).trans htop
    layer_one := (congrArg (fun U : LieSubalgebra ℝ E => U.map a.toLieHom) h₁).trans htop
    decreasing := by
      rintro i j hij _ ⟨z, hz, rfl⟩
      exact ⟨z, hdec hij hz, rfl⟩
    trivial := by
      intro i hi
      rw [htriv i hi]
      apply le_bot_iff.mp
      rintro _ ⟨z, hz, rfl⟩
      have hz₀ : z = 0 := hz
      simp [hz₀]
    bracket_mem := by
      rintro i j _ _ ⟨z, hz, rfl⟩ ⟨t, ht, rfl⟩
      exact ⟨⁅z,t⁆, hbr i j hz ht, a.map_lie z t⟩
  }
  obtain ⟨F, hF⟩ := Bch.exponentiateFiltration N k L
  refine ⟨N, e, a, F, ?_, he, ?_, ?_, hmul⟩
  · change LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra ((s+1)-1) = ⊥
    rw [Nat.add_sub_cancel, ← LieIdeal.lowerCentralSeries_map_eq s
      (f := a.toLieHom) a.surjective, hs]
    exact LieIdeal.map_eq_bot_iff.mpr bot_le
  · intro i z
    rw [(hF i).2]
    change a z ∈ (S i).map a.toLieHom ↔ _
    constructor
    · rintro ⟨t, ht, h⟩
      exact (a.injective h) ▸ ht
    · intro hz
      exact ⟨z, hz, rfl⟩
  · intro z j
    change b.repr (a.toLinearEquiv.symm (a.toLinearEquiv z)) j = _
    rw [LinearEquiv.symm_apply_apply]

/-- Apply the grid construction to a Lie algebra given without a group.
The original Lie maps and grid are read through the BCH realization. -/
theorem latticeOfLieAlgebra (s k C : ℕ) :
    ∃ D : ℕ, ∀ (A : ℝ), 2 ≤ A →
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [InvBCHSpec.RealLieBracket E] {d n : ℕ}
        (b : Module.Basis (Fin d) ℝ E) (S : ℕ → LieSubalgebra ℝ E)
        (G : Fin n → NilpotentLieGroup.{w,x}) (e : Fin n → ℕ)
        (X : ∀ t, FilteredNilmanifold (G t) k) (B : ∀ t, AdaptedIntegralBasis (X t) (e t))
        (f : ∀ t, E →ₗ⁅ℝ⁆ (G t).Algebra),
        LieModule.lowerCentralSeries ℝ E E s = ⊥ →
        S 0 = ⊤ → S 1 = ⊤ → Antitone S → (∀ i, k < i → S i = ⊥) →
        (∀ i j ⦃z t : E⦄, z ∈ S i → t ∈ S j → ⁅z,t⁆ ∈ S (i+j)) →
        ControlledCount A C d → ControlledCount A C n →
        (∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) (Q A C)) →
        (∀ i ≤ k, ∃ (m : ℕ) (a : Fin m → E), LinearIndependent ℝ a ∧
          Submodule.span ℝ (Set.range a) = (S i).toSubmodule ∧
          ∀ j l, RationalEntryHeightAtMost (b.repr (a j) l) (Q A C)) →
        (∀ t, (G t).lowerCentral (s+1) = ⊥ ∧ ControlledCount A C (e t) ∧
          (B t).structureConstantsHeightAtMost (Q A C) ∧
          ∀ i j, RationalEntryHeightAtMost ((B t).basis.repr (f t (b i)) j) (Q A C)) →
        ∃ (N : NilpotentLieGroup.{u,u}) (φ : E ≃ N.G) (a : E ≃ₗ⁅ℝ⁆ N.Algebra)
          (q : ℕ) (Y : FilteredNilmanifold N k) (L : AdaptedIntegralBasis Y d),
          (∀ z t, φ (BchPolynomialSpec.lawValue s z t) = φ z * φ t) ∧
          (∀ z, N.exp (a z) = φ z) ∧
          0 < q ∧ (q : ℝ) ≤ Q A D ∧
          (Y.lattice : Set N.G) = (fun z => φ (b.equivFun.symm z)) '' Grid d q ∧
          (∀ i z, a z ∈ Y.lieLayer i ↔ z ∈ S i) ∧
          L.structureConstantsHeightAtMost (Q A D) ∧
          (∀ i j, RationalEntryHeightAtMost (b.repr (a.symm (L.basis i)) j) (Q A D)) ∧
          (∀ i j, RationalEntryHeightAtMost (L.basis.repr (a (b i)) j) (Q A D)) ∧
          ∀ t z, z ∈ Grid d q → (G t).exp (f t (b.equivFun.symm z)) ∈ (X t).lattice := by
  obtain ⟨D, hD⟩ := lattice.{u,u,w,x} s k C
  refine ⟨D, ?_⟩
  intro A hA E _ _ _ _ d n b S G e X B f hs h₀ h₁ hdec htriv hbr hd hn hb hS hf
  obtain ⟨N, φ, a, F, hs', hφ, hF, hc, hmul⟩ :=
    realizeRationalFiltration b s k hs S h₀ h₁ hdec htriv hbr
  let b' := b.map a.toLinearEquiv
  let T (t : Fin n) : LatticeTarget.{u,u,w,x} (N := N) k :=
    ⟨G t, e t, X t, B t, (f t).comp a.symm.toLieHom⟩
  have hb' : ∀ i j l, RationalEntryHeightAtMost (b'.repr ⁅b' i, b' j⁆ l) (Q A C) := by
    intro i j l
    change RationalEntryHeightAtMost (b'.repr ⁅a (b i), a (b j)⁆ l) (Q A C)
    rw [← a.map_lie, hc]
    exact hb i j l
  have hF' : RationalFiltration b' F (Q A C) := by
    intro i hi
    obtain ⟨m, v, hv, hspan, hh⟩ := hS i hi
    have ha : Function.Injective a.toLinearEquiv.toLinearMap := a.injective
    refine ⟨m, a ∘ v, hv.map' _ (LinearMap.ker_eq_bot.mpr ha), ?_, ?_⟩
    · rw [Set.range_comp]
      change (↑(Submodule.span ℝ (a.toLinearEquiv.toLinearMap '' Set.range v)) :
        Set N.Algebra) = F.lieLayer i
      rw [← Submodule.map_span, hspan]
      ext y
      obtain ⟨z, rfl⟩ := a.surjective y
      change a z ∈ Submodule.map a.toLinearEquiv.toLinearMap (S i).toSubmodule ↔ _
      rw [Submodule.mem_map_equiv]
      change a.symm (a z) ∈ S i ↔ _
      rw [a.symm_apply_apply]
      exact (hF i z).symm
    · intro j l
      exact (hc (v j) l).symm ▸ hh j l
  have hT : ∀ t, TargetBound b' s A C (T t) := by
    intro t
    obtain ⟨hclass, hcount, hconstants, hmap⟩ := hf t
    refine ⟨hclass, hcount, hconstants, fun i j => ?_⟩
    change RationalEntryHeightAtMost ((B t).basis.repr
      (f t (a.symm (a (b i)))) j) (Q A C)
    rw [a.symm_apply_apply]
    exact hmap i j
  obtain ⟨q, Y, L, hq, hqD, hgrid, hYF, hL, hforward, hreverse, hmaps⟩ :=
    hD A hA N d n b' F T hs' hd hn hb' hF' hT
  have hcoords (z : Fin d → ℝ) : b'.equivFun.symm z = a (b.equivFun.symm z) := by
    apply b'.equivFun.injective
    ext j
    change b'.equivFun (b'.equivFun.symm z) j = b'.repr (a (b.equivFun.symm z)) j
    rw [b'.equivFun.apply_symm_apply, hc]
    exact congrFun (b.equivFun.apply_symm_apply z).symm j
  refine ⟨N, φ, a, q, Y, L, hmul, hφ, hq, hqD, ?_, ?_, hL, ?_, hreverse, ?_⟩
  · rw [hgrid]
    congr 1
    funext z
    exact (congrArg N.exp (hcoords z)).trans (hφ _)
  · intro i z
    change N.exp (a z) ∈ Y.layer i ↔ z ∈ S i
    rw [hYF]
    exact hF i z
  · intro i j
    have h := hc (a.symm (L.basis i)) j
    rw [a.apply_symm_apply] at h
    exact h ▸ hforward i j
  · intro t z hz
    have h := hmaps t z hz
    change (G t).exp (f t (a.symm (b'.equivFun.symm z))) ∈ (X t).lattice at h
    rwa [hcoords, a.symm_apply_apply] at h

end LocalUniformity.InvGrid
