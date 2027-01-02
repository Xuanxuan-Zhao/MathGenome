import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Roots
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

noncomputable section
namespace IndexGeometry.GEO12.Roots
open Characteristic Polynomial Matrix
open scoped Matrix

theorem evaluation : Specs.IndexGeometry.GEO12.Roots.evaluation := by
  intro M r F k P Q S h hF
  funext x
  unfold evaluate
  simp only [(h x).2 k _ (fun i => hF x _ _)]

theorem unitaryRestriction : Specs.IndexGeometry.GEO12.Roots.unitaryRestriction := by
  intro r P Q hP hQ h
  have eq (A : Mat r) (ha : Aᴴ = -A) : P A = Q A := by
    have hh : (Complex.I • A).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, ha]
      simp
    let U := hh.eigenvectorUnitary
    have e : A = (U : Mat r) * diagonal (fun i => -Complex.I * hh.eigenvalues i) *
        (U : Mat r)ᴴ := by
      have he := congrArg (fun B : Mat r => -Complex.I • B) hh.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at he
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] at he
      exact he
    rw [e, hP U hh.eigenvalues, hQ U hh.eigenvalues, h]
  refine ⟨eq, ?_⟩
  intro k A hA
  have hs (s : Finset (Fin k)) : (∑ i ∈ s, A i)ᴴ = -(∑ i ∈ s, A i) := by
    rw [conjTranspose_sum]
    simp only [hA, Finset.sum_neg_distrib]
  unfold polarize
  simp_rw [fun s => eq _ (hs s)]

private theorem formal_diag {r : ℕ} (a : Fin r → ℂ) :
    formalMatrix (diagonal a) = diagonal (fun i => z (normFactor * a i)) := by
  ext i j : 2
  by_cases e : i = j <;> simp [formalMatrix, z, e]

private theorem reciprocal_diag {r : ℕ} (k : ℕ) (x : Fin r → Polynomial ℂ) :
    reciprocal k (diagonal x) = diagonal (fun i => invSeries k (x i)) := by
  let D := diagonalRingHom (Fin r) (Polynomial ℂ)
  change (∑ j ∈ Finset.range (k+1), (1-D x)^j) = D _
  rw [show (fun i => invSeries k (x i)) = ∑ j ∈ Finset.range (k+1), (1-x)^j by
    funext i
    simp [invSeries, Finset.sum_apply]]
  simp only [map_sum, map_pow, map_sub, map_one]

theorem complexRoots : Specs.IndexGeometry.GEO12.Roots.complexRoots := by
  intro r k a
  let x := fun i => z (normFactor * a i)
  have ht : (∑ j ∈ Finset.range (k+1),
      C ((Nat.factorial (j+1) : ℂ)⁻¹) • ((-diagonal x)^j)) =
      diagonal (fun i => ∑ j ∈ Finset.range (k+1),
        C ((Nat.factorial (j+1) : ℂ)⁻¹) * (-x i)^j) := by
    let D := diagonalRingHom (Fin r) (Polynomial ℂ)
    rw [show (fun i => ∑ j ∈ Finset.range (k+1),
        C ((Nat.factorial (j+1) : ℂ)⁻¹) * (-x i)^j) =
        ∑ j ∈ Finset.range (k+1), C ((Nat.factorial (j+1) : ℂ)⁻¹) • ((-x)^j) by
          funext i
          simp [Finset.sum_apply]]
    change _ = D _
    rw [map_sum]
    simp only [diagonal_neg, diagonal_pow, ← diagonal_smul]
    rfl
  dsimp only [chernPoly, characterPoly, toddPoly]
  rw [formal_diag]
  refine ⟨?_, ?_, ?_⟩
  · rw [← diagonal_one, diagonal_add, det_diagonal]
  · rw [diagonal_pow, trace_diagonal]
    rfl
  · rw [ht, reciprocal_diag, det_diagonal]
    rfl

private lemma mulFour (p q : Polynomial ℂ) :
    (p*q).coeff 4 = p.coeff 0*q.coeff 4 + p.coeff 1*q.coeff 3 +
      p.coeff 2*q.coeff 2 + p.coeff 3*q.coeff 1 + p.coeff 4*q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

private lemma mulTwo (p q : Polynomial ℂ) :
    (p*q).coeff 2 = p.coeff 0*q.coeff 2 + p.coeff 1*q.coeff 1 +
      p.coeff 2*q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

private lemma mulOne (p q : Polynomial ℂ) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1 + p.coeff 1*q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

private lemma mulThree (p q : Polynomial ℂ) :
    (p*q).coeff 3 = p.coeff 0*q.coeff 3 + p.coeff 1*q.coeff 2 +
      p.coeff 2*q.coeff 1 + p.coeff 3*q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

private def jet (p : Polynomial ℂ) (b d : ℂ) : Prop :=
  p.coeff 0 = 1 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = b ∧ p.coeff 3 = 0 ∧ p.coeff 4 = d

private lemma jet.mul {p q : Polynomial ℂ} {b d c e : ℂ} (hp : jet p b d) (hq : jet q c e) :
    jet (p*q) (b+c) (d+b*c+e) := by
  obtain ⟨p0,p1,p2,p3,p4⟩ := hp
  obtain ⟨q0,q1,q2,q3,q4⟩ := hq
  simp [jet, mulOne, mulTwo, mulThree, mulFour, p0,p1,p2,p3,p4,q0,q1,q2,q3,q4]
  all_goals constructor <;> ring

private lemma invJet {p : Polynomial ℂ} {b d : ℂ} (hp : jet p b d) :
    jet (invSeries 4 p) (-b) (b^2-d) := by
  obtain ⟨p0,p1,p2,p3,p4⟩ := hp
  have h (q : Polynomial ℂ) : q^3 = q*q*q := by ring
  have h' (q : Polynomial ℂ) : q^4 = q*q*q*q := by ring
  norm_num [jet, coeff_one, invSeries, Finset.sum_range_succ, h, h', sq,
    mulOne, mulTwo, mulThree, mulFour, p0,p1,p2,p3,p4]
  ring

private lemma shJet (a : ℂ) : jet (sh 4 (z a)) (a^2/6) (a^4/120) := by
  simp only [jet, sh, z, finsetSum_coeff, coeff_C_mul, mul_pow, ← map_pow]
  norm_num [Finset.sum_range_succ,
    coeff_C_mul, coeff_X_pow, Nat.factorial]
  constructor <;> ring

private lemma chJet (a : ℂ) : jet (ch 4 (z a)) (a^2/2) (a^4/24) := by
  simp only [jet, ch, z, finsetSum_coeff, coeff_C_mul, mul_pow, ← map_pow]
  norm_num [Finset.sum_range_succ,
    coeff_C_mul, coeff_X_pow, Nat.factorial]
  constructor <;> ring

private lemma ellJet (a : ℂ) : jet (ell 4 (z a)) (a^2/3) (-(a^4)/45) := by
  have h := (chJet a).mul (invJet (shJet a))
  unfold ell
  convert h using 1 <;> ring

private lemma pJet (a : ℂ) : jet (1 + z a^2) (a^2) 0 := by
  simp [jet, z, mul_pow, ← map_pow, coeff_one]

theorem degreeEight : Specs.IndexGeometry.GEO12.Roots.degreeEight := by
  intro m a
  have H (s : Finset (Fin m)) : ∃ b d : ℂ,
      jet (∏ i ∈ s, (1 + z (a i)^2)) b d ∧
      jet (∏ i ∈ s, ell 4 (z (a i))) (b/3) ((7*d-b^2)/45) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,0, by simp [jet, coeff_one]⟩
    | @insert i s hi ih =>
      obtain ⟨b,d,hp,hl⟩ := ih
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      refine ⟨_,_,(pJet (a i)).mul hp, ?_⟩
      convert (ellJet (a i)).mul hl using 1 <;> ring
  obtain ⟨b,d,hp,hl⟩ := H Finset.univ
  dsimp only
  rw [hp.2.2.1, hp.2.2.2.2, hl.2.2.2.2]

open Equiv Finset
section Pf
variable {r : ℕ}
private abbrev I (r : ℕ) := Fin (r/2)
private abbrev J (r : ℕ) := I r × Fin 2

private def pair (h : r%2 = 0) : J r ≃ Fin r where
  toFun p := ⟨2*p.1.val+p.2.val, by omega⟩
  invFun i := (⟨i.val/2, by omega⟩, ⟨i.val%2, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv i := by ext; dsimp; omega

private def flipPair (b : Fin 2) : Perm (Fin 2) :=
  if b = 0 then 1 else Equiv.swap 0 1

private def eps {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) : ℂ :=
  ((Perm.sign σ : ℤ) : ℂ)

private lemma rotEntry (h : r%2 = 0) (a : I r → ℝ) (p : J r) (j : Fin r) :
    rotation r a (pair h p) j =
      if pair h (p.1, flipPair p.2 1) = j then eps (flipPair p.2) * a p.1 else 0 := by
  rcases p with ⟨i,b⟩
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl|rfl
  · simp [rotation, pair, flipPair, eps, Fin.ext_iff, i.isLt,
      show 2*i.val/2 = i.val by omega, eq_comm]
  · simp [rotation, pair, flipPair, eps, Fin.ext_iff,
      show (2*i.val+1)/2 = i.val by omega, i.isLt,
      show (2*i.val+1)%2 = 1 by omega]

private lemma expandEntry (h : r%2 = 0) (a : I r → ℝ) (U : Mat r) (i j : Fin r) :
    (U * rotation r a * Uᵀ) i j / (2 * Real.pi) =
      ∑ p : J r, eps (flipPair p.2) * root (a p.1) *
        ∏ b : Fin 2, U (if b = 0 then i else j) (pair h (p.1, flipPair p.2 b)) := by
  simp only [Matrix.mul_apply, transpose_apply, sum_mul]
  rw [sum_comm, ← (pair h).sum_comp, sum_div]
  refine sum_congr rfl fun p _ => ?_
  have hf : flipPair p.2 0 = p.2 := by
    rcases show p.2 = 0 ∨ p.2 = 1 by omega with hp|hp <;> simp [hp, flipPair]
  simp [rotEntry, Fin.prod_univ_two, hf, root]
  ring

private def cols (h : r%2 = 0) (f : I r → J r) (i : Fin r) : Fin r :=
  let p := (pair h).symm i
  pair h ((f p.1).1, flipPair (f p.1).2 p.2)

private lemma detExpand (h : r%2 = 0) (a : I r → ℝ) (U : Mat r) (f : I r → J r) :
    (∑ σ : Perm (Fin r), eps σ *
      ∏ i, (eps (flipPair (f i).2) * root (a (f i).1) *
        ∏ b : Fin 2, U (if b = 0 then σ (pair h (i,0)) else σ (pair h (i,1)))
          (pair h ((f i).1, flipPair (f i).2 b)))) =
    (∏ i, eps (flipPair (f i).2) * root (a (f i).1)) * (U.submatrix id (cols h f)).det := by
  rw [det_apply', mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [prod_mul_distrib, ← (pair h).prod_comp (fun i => U.submatrix id (cols h f) (σ i) i),
    Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, cols, Equiv.symm_apply_apply, submatrix_apply, id_eq,
    ite_true, one_ne_zero, ite_false, eps]
  ring

private lemma detTerm (h : r%2 = 0) (a : I r → ℝ) (U : Mat r)
    (g : I r → I r) (b : I r → Fin 2) :
    (∏ i, eps (flipPair (b i)) * root (a (g i))) *
      (U.submatrix id (cols h (fun i => (g i,b i)))).det =
    if Function.Bijective g then U.det * ∏ i, root (a i) else 0 := by
  split
  next hg =>
    let τ := Equiv.ofBijective g hg
    let σ := (pair h).permCongr
      (prodCongrLeft (fun _ : Fin 2 => τ) * prodCongrRight (fun i => flipPair (b i)))
    have hc : cols h (fun i => (g i,b i)) = ⇑σ := rfl
    have hs : Perm.sign σ = ∏ i, Perm.sign (flipPair (b i)) := by
      unfold σ
      rw [Perm.sign_permCongr, Perm.sign_mul, Perm.sign_prodCongrLeft,
        Perm.sign_prodCongrRight, Fin.prod_univ_two, Int.units_mul_self, one_mul]
    have he : ∏ i, eps (flipPair (b i)) = eps σ := by
      simp only [eps, hs, Units.coe_prod, Int.cast_prod]
    have he2 : eps σ * eps σ = 1 := by
      unfold eps
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    rw [hc, det_permute', prod_mul_distrib, he, show (∏ i, root (a (g i))) =
      ∏ i, root (a i) from τ.prod_comp (fun i => root (a i))]
    change eps σ * _ * (eps σ * _) = _
    rw [mul_mul_mul_comm, he2, one_mul, mul_comm]
  next hg =>
    rw [← Finite.injective_iff_bijective, Function.Injective] at hg
    push Not at hg
    obtain ⟨i,j,hij,ne⟩ := hg
    let c := fun i => pair h (i,(flipPair (b i)).symm 0)
    have hn : c i ≠ c j := fun e => ne (congrArg Prod.fst ((pair h).injective e))
    rw [det_zero_of_column_eq hn, mul_zero]
    intro k
    simp [cols, c, hij]

private lemma sumDet (h : r%2 = 0) (a : I r → ℝ) (U : Mat r) :
    (∑ f : I r → J r, (∏ i, eps (flipPair (f i).2) * root (a (f i).1)) *
      (U.submatrix id (cols h f)).det) =
    (2^(r/2) * (Nat.factorial (r/2) : ℂ)) * (U.det * ∏ i, root (a i)) := by
  classical
  let E := arrowProdEquivProdArrow (I r) (fun _ => I r) (fun _ => Fin 2)
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  change (∑ g : I r → I r, ∑ b : I r → Fin 2,
    (∏ i, eps (flipPair (b i)) * root (a (g i))) *
      (U.submatrix id (cols h (fun i => (g i,b i)))).det) = _
  simp_rw [detTerm]
  rw [Finset.sum_comm]
  have H (v : ℂ) : (∑ g : I r → I r, if Function.Bijective g then v else 0) =
      ∑ _ : Perm (I r), v := by
    rw [← sum_filter]
    exact sum_bij (fun p hp => Equiv.ofBijective p (mem_filter.mp hp).2)
      (fun _ _ => mem_univ _) (fun _ _ _ _ he => by injection he)
      (fun t _ => ⟨t, mem_filter.mpr ⟨mem_univ _, t.bijective⟩, coe_fn_injective rfl⟩)
      (fun _ _ => rfl)
  simp_rw [H]
  simp [Fintype.card_perm, I, mul_assoc]

theorem eulerRoots : Specs.IndexGeometry.GEO12.Roots.eulerRoots := by
  intro r a U
  unfold pfaffian
  split
  next h =>
    change (∑ σ : Perm (Fin r), eps σ *
      ∏ i : I r, (U * rotation r a * Uᵀ) (σ (pair h (i,0))) (σ (pair h (i,1))) /
        (2 * Real.pi)) / _ = _
    simp_rw [expandEntry h, Fintype.prod_sum, Finset.mul_sum]
    rw [sum_comm]
    simp_rw [detExpand, sumDet]
    rw [mul_comm, mul_div_cancel_right₀]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  next h => rfl

end Pf

section Series
private abbrev truncIdeal (k : ℕ) := Ideal.span ({(X : Polynomial ℂ)^(k+1)} : Set (Polynomial ℂ))
private abbrev q (k : ℕ) := Ideal.Quotient.mk (truncIdeal k)

private lemma qeq {k : ℕ} {p t : Polynomial ℂ} :
    q k p = q k t ↔ ∀ n ≤ k, p.coeff n = t.coeff n := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero, Nat.lt_succ_iff]

private lemma qinv {k : ℕ} (p : Polynomial ℂ) (hp : p.coeff 0 = 1) :
    q k (invSeries k p) * q k p = 1 := by
  have h : q k ((1-p)^(k+1)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd (by simp [X_dvd_iff, hp]) _
  have he := geom_sum_mul (1-p) (k+1)
  rw [sub_right_comm, sub_self, zero_sub, mul_neg] at he
  unfold invSeries
  rw [← map_mul, ← neg_neg ((∑ i ∈ range (k+1), (1-p)^i) * p), he, map_neg, map_sub, h]
  simp

private lemma expCoeff (a : ℂ) {k n : ℕ} (hn : n ≤ k) :
    (expSeries k (z a)).coeff n = (Nat.factorial n : ℂ)⁻¹ * a^n := by
  simp only [expSeries, z, finsetSum_coeff, coeff_C_mul, mul_pow, ← map_pow, coeff_X_pow]
  simp [mul_ite, hn]

private lemma qexpAdd (k : ℕ) (a b : ℂ) :
    q k (expSeries k (z a)) * q k (expSeries k (z b)) = q k (expSeries k (z (a+b))) := by
  rw [← map_mul, qeq]
  intro n hn
  have e := congrArg (PowerSeries.coeff n) (PowerSeries.exp_mul_exp_eq_exp_add a b)
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at e
  rw [coeff_mul, expCoeff _ hn]
  convert e using 1
  · refine sum_congr rfl fun ij hij => ?_
    have h := Finset.mem_antidiagonal.mp hij
    rw [expCoeff _ (by omega), expCoeff _ (by omega)]
    simp [mul_comm, mul_left_comm, mul_assoc]
  · simp [mul_comm]

private lemma shCoeff (a : ℂ) (k n : ℕ) (hn : n ≤ k) :
    (sh k (z a)).coeff n =
      if n%2 = 0 then (Nat.factorial (n+1) : ℂ)⁻¹ * a^n else 0 := by
  simp only [sh, z, finsetSum_coeff, coeff_C_mul, mul_pow, ← map_pow, coeff_X_pow]
  rw [sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega))]
  · split
    next h => simp [show 2*(n/2) = n by omega, show n%2 = 0 by omega]
    next h => simp [show n%2 = 1 by omega]
  · intro j _ hj
    simp [show n ≠ 2*j by omega]

private lemma chCoeff (a : ℂ) (k n : ℕ) (hn : n ≤ k) :
    (ch k (z a)).coeff n =
      if n%2 = 0 then (Nat.factorial n : ℂ)⁻¹ * a^n else 0 := by
  simp only [ch, z, finsetSum_coeff, coeff_C_mul, mul_pow, ← map_pow, coeff_X_pow]
  rw [sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega))]
  · split
    next h => simp [show 2*(n/2) = n by omega, show n%2 = 0 by omega]
    next h => simp [show n%2 = 1 by omega]
  · intro j _ hj
    simp [show n ≠ 2*j by omega]

private lemma zHalf (a : ℂ) : C ((2 : ℂ)⁻¹) * z a = z (a/2) := by
  rw [z,z,← mul_assoc, ← map_mul, div_eq_inv_mul]

private lemma zNeg (a : ℂ) : -z a = z (-a) := by simp [z]

private lemma qOdd (k : ℕ) (a : ℂ) :
    q k (expSeries k (z a)) - q k (expSeries k (z (-a))) =
      q k (z (2*a)) * q k (sh k (z a)) := by
  rw [← map_sub, ← map_mul, qeq]
  intro n hn
  rw [coeff_sub, expCoeff _ hn, expCoeff _ hn, show z (2*a) = C (2*a) * X by rfl, mul_assoc, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_X_mul, shCoeff _ _ _ (by omega)]
    split
    next h =>
      rw [pow_succ, pow_succ, (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h)).neg_pow]
      ring
    next h =>
      rw [(Nat.even_iff.mpr (show (n+1)%2 = 0 by omega)).neg_pow]
      ring

private lemma qEven (k : ℕ) (a : ℂ) :
    q k (expSeries k (z a)) + q k (expSeries k (z (-a))) =
      2 * q k (ch k (z a)) := by
  rw [← map_add, ← map_ofNat (q k) 2, ← map_mul, qeq]
  intro n hn
  rw [coeff_add, expCoeff _ hn, expCoeff _ hn, coeff_ofNat_mul, chCoeff _ _ _ hn]
  split
  next h => rw [(Nat.even_iff.mpr h).neg_pow]; ring
  next h => rw [(Nat.odd_iff.mpr (show n%2 = 1 by omega)).neg_pow]; ring

private def den (k : ℕ) (a : ℂ) :=
  ∑ j ∈ range (k+1), C ((Nat.factorial (j+1) : ℂ)⁻¹) * (-z a)^j

private lemma denCoeff (a : ℂ) {k n : ℕ} (hn : n ≤ k) :
    (den k a).coeff n = (Nat.factorial (n+1) : ℂ)⁻¹ * (-a)^n := by
  simp only [den, zNeg]
  simp only [z, finsetSum_coeff, coeff_C_mul, mul_pow, ← map_pow, coeff_X_pow]
  simp [mul_ite, hn]

private lemma qDen (k : ℕ) (a : ℂ) :
    q k (z a) * q k (den k a) = 1 - q k (expSeries k (z (-a))) := by
  rw [← map_mul, ← map_one (q k), ← map_sub, qeq]
  intro n hn
  rw [coeff_sub, expCoeff _ hn, show z a = C a * X by rfl, mul_assoc, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_X_mul, denCoeff _ (by omega), pow_succ]
    simp [coeff_one]
    ring

private lemma qdenSh (k : ℕ) (a : ℂ) :
    q k (den k a) * q k (expSeries k (z (a/2))) = q k (sh k (z (a/2))) := by
  by_cases ha : a = 0
  · subst a
    rw [← map_mul, qeq]
    intro n hn
    rw [coeff_mul, shCoeff _ _ _ hn]
    simp only [zero_div]
    rw [sum_eq_single_of_mem (0,n) (by simp)]
    · rw [denCoeff _ (by omega), expCoeff _ hn]
      cases n <;> simp
    · intro ij hij hne
      have h := mem_antidiagonal.mp hij
      have h0 : ij.1 ≠ 0 := fun e => hne (Prod.ext e (by omega))
      rw [denCoeff _ (by omega)]
      simp [h0]
  have H : q (k+1) (z a * (den (k+1) a * expSeries (k+1) (z (a/2)))) =
      q (k+1) (z a * sh (k+1) (z (a/2))) := by
    rw [map_mul, map_mul, ← mul_assoc, qDen, sub_mul, one_mul, qexpAdd,
      show -a+a/2 = -(a/2) by ring, qOdd, show 2*(a/2) = a by ring, map_mul]
  rw [← map_mul, qeq]
  intro n hn
  have he := qeq.mp H (n+1) (by omega)
  rw [show z a = C a * X by rfl, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
      coeff_X_mul, coeff_X_mul] at he
  have h := mul_left_cancel₀ ha he
  rw [coeff_mul, shCoeff _ _ _ (by omega)] at h
  rw [coeff_mul, shCoeff _ _ _ hn, ← h]
  refine sum_congr rfl fun ij hij => ?_
  have hs := mem_antidiagonal.mp hij
  rw [denCoeff _ (by omega), denCoeff _ (by omega), expCoeff _ (by omega), expCoeff _ (by omega)]

private lemma qAh (k : ℕ) (a : ℂ) :
    q k (ah k (z a)) * q k (sh k (z (a/2))) = 1 := by
  rw [ah, zHalf]
  exact qinv _ (by rw [shCoeff _ _ _ (by omega)]; simp)

private lemma qTodd (k : ℕ) (a : ℂ) :
    q k (ah k (z a)) * q k (expSeries k (z (a/2))) = q k (td k (z a)) := by
  have h : q k (td k (z a)) * q k (den k a) = 1 :=
    qinv (den k a) (by rw [denCoeff _ (by omega)]; simp)
  calc
    _ = q k (td k (z a)) * q k (den k a) *
        (q k (ah k (z a)) * q k (expSeries k (z (a/2)))) := by rw [h, one_mul]
    _ = q k (td k (z a)) * (q k (ah k (z a)) *
        (q k (den k a) * q k (expSeries k (z (a/2))))) := by ring
    _ = _ := by rw [qdenSh, qAh, mul_one]

private lemma qSpinNeg (k : ℕ) (a : ℂ) :
    q k (ah k (z a)) * q k (spin k (-1) (z a)) = q k (z a) := by
  rw [spin, zHalf, zNeg, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, map_sub, qOdd,
    show 2*(a/2) = a by ring, mul_left_comm, qAh, mul_one]

private lemma qSpinPos (k : ℕ) (a : ℂ) :
    q k (ah k (z a)) * q k (spin k 1 (z a)) = 2 * q k (ell k (z (a/2))) := by
  rw [spin, zHalf, zNeg, map_one, one_mul, map_add, qEven, ah, zHalf, ell, map_mul]
  ring

private lemma expSum {m : ℕ} (k : ℕ) (a : Fin m → ℂ) (s : Finset (Fin m)) :
    q k (expSeries k (z ((∑ i ∈ s, a i)/2))) =
      ∏ i ∈ s, q k (expSeries k (z (a i/2))) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, zero_div, prod_empty, ← map_one (q k), qeq]
    intro n hn
    rw [expCoeff _ hn]
    cases n <;> simp [coeff_one]
  | @insert i s hi ih =>
    rw [sum_insert hi, add_div, prod_insert hi, ← ih, qexpAdd]

private lemma scaleCoeff (c : ℂ) (p : Polynomial ℂ) (k : ℕ) :
    (compRingHom (z (c)) p).coeff k = c ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p t hp ht => rw [map_add, coeff_add, hp, ht, coeff_add, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rw [show compRingHom (z (c)) (C a) = C a from C_comp, show compRingHom (z (c)) X = z (c) from X_comp]
    simp only [z, mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow]
    split
    next h => subst k; ring
    next => ring

private lemma scaleEll (k : ℕ) (a : ℂ) :
    compRingHom (z (2⁻¹)) (ell k (z a)) = ell k (z (a/2)) := by
  have hc (x : ℂ) : compRingHom (z (2⁻¹)) (C x) = C x := C_comp
  have hz : compRingHom (z (2⁻¹)) (z a) = z (a/2) := by
    rw [show z a = C a * X by rfl, map_mul, hc, show compRingHom (z (2⁻¹)) X = z (2⁻¹) from X_comp, z, ← mul_assoc, ← map_mul, z, div_eq_mul_inv]
  simp only [ell, ch, invSeries, sh, map_mul, map_sum, map_pow, map_sub, map_one, hz, hc]

private lemma topScale {m : ℕ} (a : Fin m → ℂ) :
    (2:ℂ)^m * (∏ i, ell m (z (a i/2))).coeff m = (∏ i, ell m (z (a i))).coeff m := by
  have h := scaleCoeff (2⁻¹) (∏ i, ell m (z (a i))) m
  rw [map_prod] at h
  simp_rw [scaleEll] at h
  rw [h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]

theorem spinProducts : Specs.IndexGeometry.GEO12.Roots.spinProducts := by
  intro m k a
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine (qeq (k := k)).mp ?_ k le_rfl
    rw [map_mul, map_prod, map_prod, map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => qSpinNeg k (a i)
  · refine (qeq (k := k)).mp ?_ k le_rfl
    rw [map_mul, map_prod, expSum, map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => qTodd k (a i)
  · rintro rfl
    rw [← topScale a, ← coeff_C_mul]
    refine (qeq (k := k)).mp ?_ k le_rfl
    rw [map_mul, map_prod, map_prod, ← prod_mul_distrib]
    simp_rw [qSpinPos]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, map_mul, map_prod,
      map_pow, map_ofNat, map_pow, map_ofNat]

end Series

section RealBlock
variable {r : ℕ}
private abbrev K (r : ℕ) := (Fin 2 × I r) ⊕ Fin (r%2)
private def idx (r : ℕ) : K r ≃ Fin r where
  toFun
    | .inl (b,i) => ⟨2*i.val+b.val, by omega⟩
    | .inr j => ⟨2*(r/2)+j.val, by omega⟩
  invFun i := if h : i.val/2 < r/2 then .inl (⟨i.val%2,by omega⟩,⟨_,h⟩)
    else .inr ⟨i.val-2*(r/2),by omega⟩
  left_inv := by
    rintro (⟨b,i⟩|j) <;> dsimp <;> split
    · congr 2 <;> ext <;> dsimp <;> omega
    · omega
    · omega
    · congr 1; ext; omega
  right_inv i := by by_cases h : i.val/2 < r/2 <;> simp [h, Fin.ext_iff] <;> omega

private def plane (x : Polynomial ℂ) : PMat 2 := !![0, C Complex.I*x; -(C Complex.I*x), 0]

private lemma blockForm (a : I r → ℝ) :
    (formalMatrix (rotation r a)).submatrix (idx r) (idx r) =
      fromBlocks (blockDiagonal fun i => plane (z (root (a i)))) 0 0
        (0 : Matrix (Fin (r%2)) (Fin (r%2)) (Polynomial ℂ)) := by
  ext i j : 2
  rcases i with ⟨b,i⟩|i
  · have h : (2*i.val+b.val)/2 = i.val := by omega
    rcases j with ⟨c,j⟩|j
    · simp only [submatrix_apply, formalMatrix, of_apply, rotation, idx, coe_fn_mk, h,
        dite_eq_left i.isLt, fromBlocks_apply₁₁, blockDiagonal_apply']
      by_cases e : i = j
      · subst j
        have hb : b = 0 ∨ b = 1 := by omega
        have hc : c = 0 ∨ c = 1 := by omega
        rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
          simp [plane, z, root, normFactor, ← mul_assoc, ← map_mul, div_eq_mul_inv,
            show (2*i.val+1)%2 = 1 by omega] <;> ring_nf <;> simp
      · have en : i.val ≠ j.val := fun e2 => e (Fin.ext e2)
        simp [e]; split_ifs <;> first | omega | simp
    · simp [formalMatrix, rotation, idx, h, i.isLt]
      split_ifs <;> first | omega | simp
  · have h : ¬ (2*(r/2)+i.val)/2 < r/2 := by omega
    cases j <;> simp [formalMatrix, rotation, idx, h]

private lemma planeSq (x : Polynomial ℂ) :
    (plane x)^2 = diagonal (fun _ => x^2) := by
  have hi : C Complex.I * C Complex.I = (-1 : Polynomial ℂ) := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  apply Matrix.ext
  intro i j
  have h : i = 0 ∨ i = 1 := by omega
  have h' : j = 0 ∨ j = 1 := by omega
  rcases h with rfl|rfl <;> rcases h' with rfl|rfl <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, plane, mul_mul_mul_comm (C Complex.I) x (C Complex.I) x, hi]

private lemma planeDet (x : Polynomial ℂ) :
    (1 + plane x).det = 1 - x^2 := by
  have hi : C Complex.I * C Complex.I = (-1 : Polynomial ℂ) := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  simp [Matrix.det_fin_two, plane, mul_mul_mul_comm (C Complex.I) x (C Complex.I) x, hi, sq, sub_eq_add_neg]

private lemma detChern (a : I r → ℝ) :
    (1 + formalMatrix (rotation r a)).det = ∏ i, (1 - z (root (a i))^2) := by
  rw [← det_submatrix_equiv_self (idx r), submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_one_equiv, blockForm,
    ← fromBlocks_one, fromBlocks_add, zero_add, zero_add, add_zero,
    det_fromBlocks_zero₂₁, det_one, mul_one, ← blockDiagonal_one, ← blockDiagonal_add, det_blockDiagonal]
  exact prod_congr rfl fun i _ => planeDet _

private lemma pRoots (a : I r → ℝ) (k : ℕ) :
    (-1)^k * chernPoly (2*k) (rotation r a) =
      (∏ i, (1 + z (root (a i))^2)).coeff (2*k) := by
  rw [chernPoly, detChern, ← Complex.I_sq, ← pow_mul, ← scaleCoeff, map_prod]
  have hx (x : ℂ) : compRingHom (z Complex.I) (1 - z x^2) = 1 + z x^2 := by
    rw [map_sub, map_one, map_pow, show z x = C x * X by rfl, map_mul,
      show compRingHom (z Complex.I) (C x) = C x from C_comp,
      show compRingHom (z Complex.I) X = z Complex.I from X_comp, z,
      mul_pow, mul_pow, ← map_pow C Complex.I, Complex.I_sq, map_neg, map_one]
    ring
  simp_rw [hx]

private def twice (x : I r → Polynomial ℂ) (i : Fin r) :=
  Sum.elim (fun p : Fin 2 × I r => x p.2) (fun _ => 0) ((idx r).symm i)

private lemma formalSq (a : I r → ℝ) :
    formalMatrix (rotation r a)^2 = diagonal (fun i => twice (fun j => z (root (a j))) i ^ 2) := by
  let x := fun j => z (root (a j))
  suffices H : (formalMatrix (rotation r a)^2).submatrix (idx r) (idx r) =
      (diagonal (fun i => twice x i ^ 2)).submatrix (idx r) (idx r) by
    apply Matrix.ext
    intro i j
    simpa only [submatrix_apply, Equiv.apply_symm_apply] using
      congrArg (fun B => B ((idx r).symm i) ((idx r).symm j)) H
  rw [sq, ← submatrix_mul_equiv _ _ _ (idx r), blockForm, ← sq, fromBlocks_diagonal_pow,
    ← blockDiagonal_pow, submatrix_diagonal _ _ (idx r).injective]
  have he : ((fun i => plane (x i)) ^ 2) =
      fun i => diagonal (fun _ : Fin 2 => (x i)^2) := by
    funext i
    exact planeSq _
  rw [he, blockDiagonal_diagonal (fun i (_ : Fin 2) => (x i)^2), zero_pow (by decide : 2 ≠ 0),
    ← diagonal_zero, fromBlocks_diagonal]
  congr 1
  funext p
  cases p <;> simp [twice]

private lemma evenDiag (B : PMat r) (x : Fin r → Polynomial ℂ)
    (h : B^2 = diagonal (fun i => x i ^ 2)) (k : ℕ) (c : ℕ → Polynomial ℂ) :
    (∑ j ∈ range (k+1), c j • B^(2*j)) =
      diagonal (fun i => ∑ j ∈ range (k+1), c j * x i^(2*j)) := by
  let D := diagonalRingHom (Fin r) (Polynomial ℂ)
  rw [show (fun i => ∑ j ∈ range (k+1), c j * x i^(2*j)) =
      ∑ j ∈ range (k+1), c j • ((fun i => x i^2)^j) by
        funext i; simp [Finset.sum_apply, pow_mul]]
  change _ = D _
  rw [map_sum]
  simp only [pow_mul, h, diagonal_pow, ← diagonal_smul]
  rfl

private lemma twiceProd (x : I r → Polynomial ℂ) (f : Polynomial ℂ → Polynomial ℂ)
    (h : f 0 = 1) :
    (∏ i, f (twice x i)) = (∏ i, f (x i))^2 := by
  rw [← (idx r).prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_two]
  simp [twice,h,sq]

private lemma scaledSq (B : PMat r) (x : Fin r → Polynomial ℂ)
    (h : B^2 = diagonal (fun i => x i ^ 2)) (c : Polynomial ℂ) :
    (c • B)^2 = diagonal (fun i => (c*x i)^2) := by
  rw [smul_pow, h, ← diagonal_smul]
  simp [Pi.smul_def, mul_pow]

private lemma detAh (a : I r → ℝ) (k : ℕ) :
    (reciprocal k (sinhRatio k (C ((2:ℂ)⁻¹) • formalMatrix (rotation r a)))).det =
      (∏ i, ah k (z (root (a i))))^2 := by
  rw [sinhRatio, evenDiag _ _ (scaledSq _ _ (formalSq a) _), reciprocal_diag, det_diagonal]
  refine twiceProd _ (ah k) ?_
  simp [ah, invSeries, sh, zero_pow_eq, mul_ite]

private lemma detL (a : I r → ℝ) (k : ℕ) :
    ((∑ j ∈ range (k+1), C ((Nat.factorial (2*j) : ℂ)⁻¹) • (formalMatrix (rotation r a)^(2*j))) *
      reciprocal k (sinhRatio k (formalMatrix (rotation r a)))).det =
      (∏ i, ell k (z (root (a i))))^2 := by
  rw [sinhRatio, evenDiag _ _ (formalSq a), evenDiag _ _ (formalSq a), reciprocal_diag,
    diagonal_mul_diagonal, det_diagonal]
  refine twiceProd _ (ell k) ?_
  simp [ell, invSeries, sh, ch, zero_pow_eq, mul_ite]

private lemma sqrtSq (p : Polynomial ℂ) (hp : constantCoeff p = 1) (k : ℕ) :
    (sqrtUnit k (p^2)).coeff k = p.coeff k := by
  let F := fun y : Polynomial ℂ => C ((2:ℂ)⁻¹) * (p^2 - 1 - y^2)
  have ht : C ((2:ℂ)⁻¹) * 2 = (1 : Polynomial ℂ) := by
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have H (n : ℕ) : X^(n+1) ∣ (1 + F^[n] 0 - p) := by
    induction n with
    | zero =>
      rw [pow_one, X_dvd_iff, ← constantCoeff_apply]
      simp [-constantCoeff_apply, hp]
    | succ n ih =>
      let y := F^[n] 0
      have hy : constantCoeff y = 0 := by
        have h := (X_pow_dvd_iff.mp ih 0 (by omega))
        rw [← constantCoeff_apply, map_sub, map_add, hp, map_one] at h
        simpa [y] using h
      have hd : X ∣ -(C ((2:ℂ)⁻¹) * (y + p - 1)) := by
        rw [X_dvd_iff, ← constantCoeff_apply]
        simp [-constantCoeff_apply, hy, hp]
      rw [Function.iterate_succ_apply', pow_succ X (n+1)]
      convert mul_dvd_mul ih hd using 1
      change 1 + C ((2:ℂ)⁻¹) * (p^2 - 1 - y^2) - p =
        (1 + y - p) * -(C ((2:ℂ)⁻¹) * (y + p - 1))
      linear_combination (p - 1) * ht
  have h := X_pow_dvd_iff.mp (H k) k (by omega)
  rw [coeff_sub, sub_eq_zero] at h
  exact h

theorem realRoots : Specs.IndexGeometry.GEO12.Roots.realRoots := by
  intro r k a
  dsimp only [aHatPoly, lPoly]
  rw [detAh, detL]
  refine ⟨sqrtSq _ ?_ k, sqrtSq _ ?_ k, pRoots a k⟩
  all_goals
    simp only [ah,ell,invSeries,sh,ch,z,map_prod,map_sum,map_pow,map_mul,map_sub,map_one]
    simp [zero_pow_eq,mul_ite]
end RealBlock

section Normal
private abbrev RM (r : ℕ) := Matrix (Fin r) (Fin r) ℝ
private abbrev V (r : ℕ) := Fin r → ℝ
variable {r : ℕ}

private lemma skewPair (A : RM r) (h : Aᵀ = -A) (hn : A ≠ 0) :
    ∃ (u v : V r) (s : ℝ), u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧
      A *ᵥ u = (-s) • v ∧ A *ᵥ v = s • u := by
  have hh := Matrix.isHermitian_conjTranspose_mul_self A
  have he : hh.eigenvalues ≠ 0 := fun e => hn (Matrix.conjTranspose_mul_self_eq_zero.mp
    (hh.eigenvalues_eq_zero_iff.mp e))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  let u : V r := (hh.eigenvectorBasis i).ofLp
  let w := A *ᵥ u
  let t := hh.eigenvalues i
  have hu : u ⬝ᵥ u = 1 := by
    simpa only [ite_true, eq_self, star_trivial, EuclideanSpace.inner_eq_star_dotProduct, u] using
      (orthonormal_iff_ite.mp hh.eigenvectorBasis.orthonormal i i)
  have ht : Aᵀ *ᵥ w = t • u := by
    rw [show w = A *ᵥ u by rfl, mulVec_mulVec]
    simpa [u,t] using hh.mulVec_eigenvectorBasis i
  have hw : w ⬝ᵥ w = t := by
    calc
      _ = u ⬝ᵥ Aᵀ *ᵥ w := by rw [dotProduct_mulVec u, vecMul_transpose]
      _ = _ := by rw [ht,dotProduct_smul,hu,smul_eq_mul,mul_one]
  have hz : u ⬝ᵥ w = 0 := by
    have hh' : u ⬝ᵥ w = -(u ⬝ᵥ w) := by
      calc
        _ = u ⬝ᵥ (-Aᵀ) *ᵥ u := by rw [h,neg_neg]
        _ = _ := by rw [neg_mulVec,dotProduct_neg,dotProduct_mulVec,vecMul_transpose,
          dotProduct_comm]
    exact neg_eq_self.mp hh'.symm
  have hp : 0 < t := lt_of_le_of_ne (by rw [← hw]; exact sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm hi)
  let s := Real.sqrt t
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hs2 : s*s = t := Real.mul_self_sqrt hp.le
  refine ⟨u,s⁻¹ • w,-s,hu,?_,?_,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,hw,← hs2,smul_eq_mul,smul_eq_mul]
    field_simp
  · rw [dotProduct_smul,hz,smul_zero]
  · rw [neg_neg,smul_inv_smul₀ hs]
  · rw [h,neg_mulVec] at ht
    rw [mulVec_smul,neg_eq_iff_eq_neg.mp ht,← neg_smul,smul_smul,← hs2,
      mul_neg, inv_mul_cancel_left₀ hs]

private abbrev S (n : ℕ) := Fin 2 ⊕ Fin n
private abbrev Frame (n : ℕ) := Matrix (Fin (n+2)) (S n) ℝ
variable {n : ℕ}
private lemma extendPair (u v : V (n+2)) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) :
    ∃ B : Frame n, Bᵀ * B = 1 ∧ B.col (.inl 0) = u ∧ B.col (.inl 1) = v := by
  let f : S n → EuclideanSpace ℝ (Fin (n+2)) :=
    Sum.elim ![WithLp.toLp 2 u, WithLp.toLp 2 v] (fun _ => 0)
  let s : Set (S n) := Set.range Sum.inl
  have h : Orthonormal ℝ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    have h1 : i = 0 ∨ i = 1 := by omega
    have h2 : j = 0 ∨ j = 1 := by omega
    have hvu := (dotProduct_comm v u).trans huv
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;>
      simp [Set.domRestrict,f,hu,hv,huv,hvu,Subtype.ext_iff]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [S, add_comm]) h
  let B : Frame n := Matrix.of (fun i j => (b j) i)
  refine ⟨B,?_,?_,?_⟩
  · apply Matrix.ext
    intro i j
    have hij := orthonormal_iff_ite.mp b.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hij
    simp only [one_apply, eq_comm (a := i)]
    exact hij
  · change (b (.inl 0)).ofLp = u
    rw [hb _ ⟨0,rfl⟩]
    rfl
  · change (b (.inl 1)).ofLp = v
    rw [hb _ ⟨1,rfl⟩]
    rfl

private def rot2 (t : ℝ) : RM 2 := !![0,t;-t,0]

private lemma firstPlane (A : RM (n+2)) (h : Aᵀ = -A) (hn : A ≠ 0) :
    ∃ (B : Frame n) (t : ℝ) (D : RM n), Bᵀ * B = 1 ∧ Dᵀ = -D ∧
      Bᵀ * A * B = fromBlocks (rot2 t) 0 0 D := by
  obtain ⟨u,v,t,hu,hv,huv,ha,hb⟩ := skewPair A h hn
  obtain ⟨B,hB,h0,h1⟩ := extendPair u v hu hv huv
  let M := Bᵀ * A * B
  have hm : Mᵀ = -M := by
    simp [M, transpose_mul, h, Matrix.mul_assoc]
  have hc (i j : S n) : M i j = B.col i ⬝ᵥ (A *ᵥ B.col j) := by
    unfold M
    rw [Matrix.mul_assoc]
    rfl
  have ho (i j : S n) : B.col i ⬝ᵥ B.col j = if i = j then 1 else 0 := by
    rw [← one_apply, ← hB]
    rfl
  rw [← h0, ← h1] at ha hb
  have hc0 (i : S n) : M i (.inl 0) = -t * (if i = .inl 1 then 1 else 0) := by
    rw [hc, ha, dotProduct_smul, ho, smul_eq_mul]
  have hc1 (i : S n) : M i (.inl 1) = t * (if i = .inl 0 then 1 else 0) := by
    rw [hc, hb, dotProduct_smul, ho, smul_eq_mul]
  have hs (i j : S n) : M j i = -M i j := congrArg (fun N => N i j) hm
  refine ⟨B,t,M.submatrix Sum.inr Sum.inr,hB,?_,?_⟩
  · exact Matrix.ext fun i j => hs (.inr i) (.inr j)
  · change M = _
    apply Matrix.ext
    rintro (i|i) (j|j)
    · rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
        rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;> simp [hc0,hc1,rot2]
    · rw [hs]
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp [hc0,hc1]
    · rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;> simp [hc0,hc1]
    · rfl

private def splitIdx (n : ℕ) : S n ≃ Fin (n+2) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr i => ⟨i.val+2, by omega⟩
  invFun i := if h : i.val < 2 then .inl ⟨_,h⟩ else .inr ⟨i.val-2,by omega⟩
  left_inv := by rintro (i|i) <;> simp [i.isLt]
  right_inv i := by by_cases h : i.val < 2 <;> simp [h,Fin.ext_iff]; omega

private def rot (r : ℕ) (a : I r → ℝ) : RM r :=
  (rotation r a).map Complex.re

private def prepend (t : ℝ) (a : I n → ℝ) (i : I (n+2)) : ℝ :=
  if h : i.val = 0 then t else a ⟨i.val-1,by omega⟩

private lemma prependRot (a : I n → ℝ) (t : ℝ) :
    (rot (n+2) (prepend t a)).submatrix (splitIdx n) (splitIdx n) =
      fromBlocks (rot2 t) 0 0 (rot n a) := by
  apply Matrix.ext
  rintro (i|i) (j|j)
  ·
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
      rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;>
      simp [rot, rotation, prepend, splitIdx, rot2]
  · simp [rot,rotation,splitIdx]
    split_ifs <;> first | omega | simp
  · simp [rot,rotation,splitIdx]
    split_ifs <;> first | omega | simp
  · have hd : (i.val+2)/2 = i.val/2 + 1 := by omega
    have he : (n+2)/2 = n/2 + 1 := by omega
    simp [rot,rotation,splitIdx,hd,he,prepend,show (i.val+2)%2 = i.val%2 by omega,
      show i.val+2+1 = i.val+1+2 by omega, show j.val+2+1 = j.val+1+2 by omega]

private def squareFrame (B : Frame n) : RM (n+2) :=
  B.submatrix id (splitIdx n).symm

private lemma sqOrth (B : Frame n) (hb : Bᵀ * B = 1) :
    (squareFrame B)ᵀ * squareFrame B = 1 := by
  unfold squareFrame
  rw [transpose_submatrix]
  change Bᵀ.submatrix (splitIdx n).symm (Equiv.refl _) *
    B.submatrix (Equiv.refl _) (splitIdx n).symm = _
  rw [submatrix_mul_equiv, hb, submatrix_one_equiv]

private lemma sqA (B : Frame n) (A : RM (n+2)) (t : ℝ) (a : I n → ℝ)
    (hb : Bᵀ * A * B = fromBlocks (rot2 t) 0 0 (rot n a)) :
    (squareFrame B)ᵀ * A * squareFrame B = rot (n+2) (prepend t a) := by
  unfold squareFrame
  rw [transpose_submatrix]
  have h1 : Bᵀ.submatrix (splitIdx n).symm id * A =
      (Bᵀ * A).submatrix (splitIdx n).symm id :=
    submatrix_mul_equiv Bᵀ A _ (Equiv.refl _) id
  rw [h1, show (Bᵀ * A).submatrix (splitIdx n).symm id * B.submatrix id (splitIdx n).symm =
      (Bᵀ * A * B).submatrix (splitIdx n).symm (splitIdx n).symm from
        submatrix_mul_equiv _ _ _ (Equiv.refl _) _,hb,← prependRot]
  apply Matrix.ext
  intro i j
  simp

private def reflBlock (n : ℕ) : Matrix (S n) (S n) ℝ :=
  fromBlocks (!![0,1;1,0] : RM 2) 0 0 1

private lemma flipOrth (n : ℕ) : (reflBlock n)ᵀ * reflBlock n = 1 := by
  have h : (!![0,1;1,0] : RM 2)ᵀ * !![0,1;1,0] = 1 := by
    apply Matrix.ext; intro i j
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp [reflBlock, fromBlocks_transpose, fromBlocks_multiply, h]

private lemma flipA (D : RM n) (t : ℝ) :
    (reflBlock n)ᵀ * fromBlocks (rot2 t) 0 0 D * reflBlock n =
      fromBlocks (rot2 (-t)) 0 0 D := by
  have h : (!![0,1;1,0] : RM 2)ᵀ * rot2 t * !![0,1;1,0] = rot2 (-t) := by
    apply Matrix.ext; intro i j
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;> simp [rot2,Matrix.mul_apply, Fin.sum_univ_two]
  simp [reflBlock, fromBlocks_transpose, fromBlocks_multiply, h]

private def Normal (A : RM r) : Prop :=
  ∃ (U : RM r) (a : I r → ℝ), Uᵀ * U = 1 ∧ U.det = 1 ∧ Uᵀ * A * U = rot r a

private lemma orient (A : RM (n+2)) (B : Frame n) (t : ℝ) (a : I n → ℝ)
    (ho : Bᵀ * B = 1) (hb : Bᵀ * A * B = fromBlocks (rot2 t) 0 0 (rot n a)) :
    Normal A := by
  have h := sqOrth B ho
  have hd : (squareFrame B).det ^ 2 = 1 := by
    simpa [sq] using congrArg Matrix.det h
  rcases sq_eq_one_iff.mp hd with h1|h1
  · exact ⟨_,_,h,h1,sqA _ _ _ _ hb⟩
  · have ho' : (B * reflBlock n)ᵀ * (B * reflBlock n) = 1 := by
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Bᵀ, ho, mul_one, flipOrth]
    have hb' : (B * reflBlock n)ᵀ * A * (B * reflBlock n) =
        fromBlocks (rot2 (-t)) 0 0 (rot n a) := by
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Bᵀ,
        Matrix.mul_assoc _ (Bᵀ * A), hb, flipA]
    refine ⟨_,_,sqOrth _ ho',?_,sqA _ _ _ _ hb'⟩
    have hm : squareFrame (B * reflBlock n) = squareFrame B *
        (reflBlock n).submatrix (splitIdx n).symm (splitIdx n).symm :=
      (submatrix_mul_equiv B _ id (splitIdx n).symm _).symm
    rw [hm, det_mul, h1, det_submatrix_equiv_self, reflBlock, det_fromBlocks_zero₂₁]
    simp [det_fin_two]

private lemma normalForm (r : ℕ) (A : RM r) (h : Aᵀ = -A) : Normal A := by
  by_cases hn : A = 0
  · subst A
    refine ⟨1,0,by simp,by simp,?_⟩
    simp only [mul_zero, zero_mul]
    apply Matrix.ext
    intro i j
    simp [rot,rotation]
  match r with
  | 0 | 1 =>
    exfalso
    apply hn
    apply Matrix.ext
    intro i j
    have he : i = j := by omega
    subst j
    exact neg_eq_self.mp (show -A i i = A i i from congrArg (fun M => M i i) h.symm)
  | n+2 =>
    obtain ⟨B,t,D,ho,hd,hb⟩ := firstPlane A h hn
    obtain ⟨V,a,hv,_,ha⟩ := normalForm n D hd
    let W : Matrix (S n) (S n) ℝ := fromBlocks (1 : RM 2) 0 0 V
    apply orient A (B * W) t a
    · rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Bᵀ, ho, mul_one]
      simp [W, fromBlocks_transpose, fromBlocks_multiply, hv]
    · rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Bᵀ,
        Matrix.mul_assoc _ (Bᵀ * A), hb]
      simp [W, fromBlocks_transpose, fromBlocks_multiply, ha]
termination_by r

theorem orientedNormalForm (A : Mat r) (h : realSkew A) :
    ∃ (U : Mat r) (a : I r → ℝ), special U ∧ A = U * rotation r a * Uᵀ := by
  let R := A.map Complex.re
  have hr : Rᵀ = -R := by
    apply Matrix.ext
    intro i j
    have hs : A j i = -A i j := congrArg (fun M => M i j) h.1
    simp [R,hs]
  obtain ⟨U,a,hu,hd,ha⟩ := normalForm r R hr
  let F : RM r →+* Mat r := Complex.ofRealHom.mapMatrix
  have hA : F R = A := by
    apply Matrix.ext
    intro i j
    change ((A i j).re : ℂ) = A i j
    exact Complex.ext rfl (h.2 i j).symm
  have hrot : F (rot r a) = rotation r a := by
    apply Matrix.ext
    intro i j
    change ((rotation r a i j).re : ℂ) = rotation r a i j
    simp only [rotation,of_apply]
    split_ifs <;> simp
  have ht : (F U)ᵀ = F Uᵀ := rfl
  refine ⟨F U,a,⟨?_,?_,fun i j => rfl⟩,?_⟩
  · rw [ht, ← map_mul, hu, map_one]
  · change (Complex.ofRealHom.mapMatrix U).det = _
    rw [← RingHom.map_det,hd,map_one]
  · have hu' : U * Uᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hu
    rw [← hA, ← hrot, ht, ← map_mul, ← map_mul, ← ha, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hu', one_mul, Matrix.mul_assoc, hu', mul_one]

theorem orthogonalRestriction : Specs.IndexGeometry.GEO12.Roots.orthogonalRestriction := by
  intro r P Q hP hQ h
  have eq (A : Mat r) (ha : realSkew A) : P A = Q A := by
    obtain ⟨U,a,hu,e⟩ := orientedNormalForm A ha
    rw [e, hP U hu, hQ U hu, h]
  refine ⟨eq, ?_⟩
  intro k A hA
  have hs (s : Finset (Fin k)) : realSkew (∑ i ∈ s, A i) := by
    constructor
    · rw [transpose_sum]
      simp only [fun i => (hA i).1, Finset.sum_neg_distrib]
    · intro i j
      rw [Matrix.sum_apply, Complex.im_sum]
      exact sum_eq_zero fun t _ => (hA t).2 i j
  unfold polarize
  simp_rw [fun s => eq _ (hs s)]

end Normal

theorem chernExpansion : Specs.IndexGeometry.GEO12.Roots.chernExpansion := by
  intro r k a
  constructor
  · rw [(complexRoots r 1 a).1]
    have H (s : Finset (Fin r)) :
        (∏ i ∈ s, (1 + z (normFactor * a i))).coeff 0 = 1 ∧
        (∏ i ∈ s, (1 + z (normFactor * a i))).coeff 1 = ∑ i ∈ s, normFactor * a i := by
      induction s using Finset.induction_on with
      | empty => simp [coeff_one]
      | @insert i s hi ih =>
        rw [prod_insert hi, sum_insert hi, mulOne, mul_coeff_zero, ih.1, ih.2]
        simp [z,coeff_one,add_comm]
    exact (H univ).2
  · rw [(complexRoots r k a).2.1, finsetSum_coeff, finsetSum_coeff, Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [expCoeff _ le_rfl]
    simp only [z, mul_pow, ← map_pow, coeff_C_mul_X_pow, div_eq_mul_inv]
    simp [mul_comm]

end IndexGeometry.GEO12.Roots
