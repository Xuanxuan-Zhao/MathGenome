import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_04_Restriction
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace JointGeometry.GEO13

open MvPolynomial

noncomputable section

abbrev CubePolynomial := Specs.JointGeometry.GEO13.CubePolynomial
abbrev cubeGenerator := @Specs.JointGeometry.GEO13.cubeGenerator
abbrev cubePolynomial := Specs.JointGeometry.GEO13.cubePolynomial
abbrev restrictToSquare := Specs.JointGeometry.GEO13.restrictToSquare

private theorem sos_zero (A : Type*) [CommRing A] : (0 : A) ∈ sumOfSquares A :=
  ⟨0, Fin.elim0, by simp⟩

private theorem sos_one (A : Type*) [CommRing A] : (1 : A) ∈ sumOfSquares A :=
  ⟨1, fun _ => 1, by simp⟩

private theorem sos_add {A : Type*} [CommRing A] {a b : A}
    (ha : a ∈ sumOfSquares A) (hb : b ∈ sumOfSquares A) :
    a + b ∈ sumOfSquares A := by
  obtain ⟨m, p, rfl⟩ := ha
  obtain ⟨k, q, rfl⟩ := hb
  exact ⟨m + k, Fin.addCases p q, by rw [Fin.sum_univ_add]; simp⟩

private theorem sos_sum {A ι : Type*} [CommRing A] (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, f i ∈ sumOfSquares A) : (∑ i ∈ s, f i) ∈ sumOfSquares A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sos_zero A
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact sos_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem sos_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {a : A} (h : a ∈ sumOfSquares A) : φ a ∈ sumOfSquares B := by
  obtain ⟨m, p, rfl⟩ := h
  exact ⟨m, fun i => φ (p i), by simp⟩

@[simp] private theorem restrict_generator_first (n : ℕ) (i : Fin 2) :
    restrictToSquare n (cubeGenerator (Fin.castAdd n i)) = cubeGenerator i := by
  simp [Specs.JointGeometry.GEO13.cubeGenerator, Specs.JointGeometry.GEO13.restrictToSquare]

@[simp] private theorem restrict_generator_last (n : ℕ) (i : Fin n) :
    restrictToSquare n (cubeGenerator (Fin.natAdd 2 i)) = 1 := by
  simp [Specs.JointGeometry.GEO13.cubeGenerator, Specs.JointGeometry.GEO13.restrictToSquare]

@[simp] private theorem restrict_cubePolynomial (n : ℕ) (ε : ℝ) :
    restrictToSquare n (cubePolynomial n ε) =
      cubeGenerator (0 : Fin 2) * cubeGenerator (1 : Fin 2) + C ε := by
  simp only [Specs.JointGeometry.GEO13.cubePolynomial, map_add, map_mul,
    restrict_generator_first]
  exact congrArg (fun p => cubeGenerator (0 : Fin 2) * cubeGenerator (1 : Fin 2) + p)
    (eval₂Hom_C C _ ε)

private theorem restrict_degree (n : ℕ) (p : CubePolynomial (2 + n)) :
    (restrictToSquare n p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  change (eval₂Hom C (Fin.addCases X (fun _ : Fin n => 0)) (monomial d (p.coeff d))).totalDegree ≤
    p.totalDegree
  rw [eval₂Hom_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => by
    refine (totalDegree_pow _ _).trans ?_
    conv_rhs => rw [← Nat.mul_one (d i)]
    apply Nat.mul_le_mul_left
    let v : Fin (2 + n) → CubePolynomial 2 := Fin.addCases X (fun _ => 0)
    change (v i).totalDegree ≤ 1
    exact Fin.addCases (motive := fun j => (v j).totalDegree ≤ 1)
      (fun j => by simp [v]) (fun j => by simp [v]) i).trans (le_totalDegree hd)

private theorem restrict_identity (n : ℕ) (ε : ℝ) (σ₀ : CubePolynomial (2 + n))
    (σ : Fin (2 + n) → CubePolynomial (2 + n))
    (h : cubePolynomial n ε = σ₀ + ∑ i, σ i * cubeGenerator i) :
    cubeGenerator (0 : Fin 2) * cubeGenerator (1 : Fin 2) + C ε =
      (restrictToSquare n σ₀ + ∑ j : Fin n, restrictToSquare n (σ (Fin.natAdd 2 j))) +
      restrictToSquare n (σ (Fin.castAdd n (0 : Fin 2))) * cubeGenerator (0 : Fin 2) +
      restrictToSquare n (σ (Fin.castAdd n (1 : Fin 2))) * cubeGenerator (1 : Fin 2) := by
  have hh := congrArg (restrictToSquare n) h
  simp only [restrict_cubePolynomial, map_add, map_sum, map_mul] at hh
  rw [Fin.sum_univ_add, Fin.sum_univ_two] at hh
  simpa only [restrict_generator_last, restrict_generator_first, mul_one,
    add_assoc, add_comm, add_left_comm] using hh

private theorem cubeGenerator_degree {n : ℕ} (i : Fin n) :
    (cubeGenerator i).totalDegree = 2 := by
  change (1 - X i ^ 2 : CubePolynomial n).totalDegree = 2
  rw [sub_eq_add_neg,
    totalDegree_add_eq_right_of_totalDegree_lt]
  · simp
  · simp

private theorem square_polynomial_degree (ε : ℝ) :
    (cubeGenerator (0 : Fin 2) * cubeGenerator (1 : Fin 2) + C ε).totalDegree = 4 := by
  have hn (i : Fin 2) : cubeGenerator i ≠ 0 := by
    intro h
    simpa [h] using cubeGenerator_degree i
  have hd : (cubeGenerator (0 : Fin 2) * cubeGenerator (1 : Fin 2)).totalDegree = 4 := by
    rw [totalDegree_mul_of_isDomain (hn _) (hn _), cubeGenerator_degree, cubeGenerator_degree]
  rw [totalDegree_add_eq_left_of_totalDegree_lt, hd]
  simp [hd]

theorem restrictCubeCertificate : Specs.JointGeometry.GEO13.restrictCubeCertificate := by
  intro n r ε σ₀ σ h₀ hσ h hd₀ hdσ
  dsimp only
  have hIdentity := restrict_identity n ε σ₀ σ h
  have hLast (j : Fin n) : (restrictToSquare n (σ (Fin.natAdd 2 j))).totalDegree ≤ r := by
    simpa only [map_mul, restrict_generator_last, mul_one] using
      (restrict_degree n (σ (Fin.natAdd 2 j) * cubeGenerator (Fin.natAdd 2 j))).trans (hdσ _)
  have hFree : (restrictToSquare n σ₀ +
      ∑ j : Fin n, restrictToSquare n (σ (Fin.natAdd 2 j))).totalDegree ≤ r :=
    (totalDegree_add _ _).trans (max_le
      ((restrict_degree n σ₀).trans hd₀) (totalDegree_finsetSum_le fun j _ => hLast j))
  have hTerm (i : Fin 2) :
      (restrictToSquare n (σ (Fin.castAdd n i)) * cubeGenerator i).totalDegree ≤ r := by
    simpa only [map_mul, restrict_generator_first] using
      (restrict_degree n (σ (Fin.castAdd n i) * cubeGenerator (Fin.castAdd n i))).trans (hdσ _)
  refine ⟨sos_add (sos_map _ h₀) (sos_sum _ _ fun j _ => sos_map _ (hσ _)),
    sos_map _ (hσ _), sos_map _ (hσ _), hIdentity, hFree, hTerm 0, hTerm 1, ?_⟩
  rw [← square_polynomial_degree ε, hIdentity]
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le hFree (hTerm 0))) (hTerm 1))

theorem cubePolynomial_zero_mem_preordering :
    Specs.JointGeometry.GEO13.cubePolynomial_zero_mem_preordering := by
  intro n
  classical
  let i := Fin.castAdd n (0 : Fin 2)
  let j := Fin.castAdd n (1 : Fin 2)
  have hij : i ≠ j := by
    intro e
    have he := congrArg Fin.val e
    simp [i, j] at he
  let s : Finset (Fin (2 + n)) := {i, j}
  refine ⟨fun t => if t = s then 1 else 0, ?_, ?_⟩
  · intro t
    dsimp only
    split_ifs
    · exact sos_one _
    · exact sos_zero _
  · change cubePolynomial n 0 = ∑ t : Finset (Fin (2 + n)),
        (if t = s then 1 else 0) * ∏ a ∈ t, cubeGenerator a
    classical
    simp [ite_mul, Finset.sum_ite_eq', s, Finset.prod_insert, hij,
      Specs.JointGeometry.GEO13.cubePolynomial, i, j]

private theorem eval_sos_nonneg {n : ℕ} (a : Fin n → ℝ) {s : CubePolynomial n}
    (hs : s ∈ sumOfSquares _) : 0 ≤ eval a s := by
  obtain ⟨m, q, rfl⟩ := hs
  simpa only [map_sum, map_pow] using
    (Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) =>
      sq_nonneg (eval a (q i)))

/-- At any zero of a sum of squares, its partial derivatives also vanish. -/
private theorem eval_pderiv_sos_of_eval_zero {n : ℕ} (i : Fin n) (a : Fin n → ℝ)
    {s : CubePolynomial n} (hs : s ∈ sumOfSquares _) (h : eval a s = 0) :
    eval a (pderiv i s) = 0 := by
  obtain ⟨m, q, rfl⟩ := hs
  simp only [map_sum, map_pow] at h
  have hz (j : Fin m) : eval a (q j) = 0 := by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => sq_nonneg (eval a (q k)))).mp h j (Finset.mem_univ j)
    exact (mul_eq_zero.mp (by simpa only [pow_two] using hsq)).elim id id
  simp [map_sum, hz]

private def edgePoint (y : ℝ) : Fin 2 → ℝ := Fin.cases 1 (fun _ => y)

private def edgeVariables : Fin 2 → Polynomial ℝ := Fin.cases 1 (fun _ => Polynomial.X)

private theorem eval_edge (p : CubePolynomial 2) (y : ℝ) :
    (eval₂Hom Polynomial.C edgeVariables p).eval y = eval (edgePoint y) p := by
  change ((Polynomial.evalRingHom y).comp (eval₂Hom Polynomial.C edgeVariables)) p = _
  rw [comp_eval₂Hom]
  change eval₂Hom _ _ p = eval₂Hom (RingHom.id ℝ) (edgePoint y) p
  have hc : (Polynomial.evalRingHom y).comp Polynomial.C = RingHom.id ℝ := by
    ext c
    simp
  have hv : (fun i => Polynomial.evalRingHom y (edgeVariables i)) = edgePoint y := by
    funext i
    fin_cases i
    · change Polynomial.evalRingHom y (1 : Polynomial ℝ) = 1
      exact map_one _
    · change Polynomial.eval y Polynomial.X = y
      exact Polynomial.eval_X
  rw [hc, hv]

private theorem no_square_identity (s₀ s₁ s₂ : CubePolynomial 2)
    (h₀ : s₀ ∈ sumOfSquares _) (h₁ : s₁ ∈ sumOfSquares _) (h₂ : s₂ ∈ sumOfSquares _)
    (h : cubeGenerator (0 : Fin 2) * cubeGenerator (1 : Fin 2) =
        s₀ + s₁ * cubeGenerator (0 : Fin 2) + s₂ * cubeGenerator (1 : Fin 2)) : False := by
  let g₀ := cubeGenerator (0 : Fin 2)
  let g₁ := cubeGenerator (1 : Fin 2)
  have hEdge₀ (y : ℝ) : eval (edgePoint y) g₀ = 0 := by
    norm_num [g₀, Specs.JointGeometry.GEO13.cubeGenerator, edgePoint]
  have hEdge₁ (y : ℝ) : eval (edgePoint y) g₁ = 1 - y ^ 2 := by
    simp only [g₁, Specs.JointGeometry.GEO13.cubeGenerator, map_sub, map_one, map_pow, eval_X]
    rfl
  have hDer₀ (y : ℝ) : eval (edgePoint y) (pderiv (0 : Fin 2) g₀) = -2 := by
    norm_num [g₀, Specs.JointGeometry.GEO13.cubeGenerator, pderiv_pow, pderiv_one, edgePoint]
  have hDer₁ (y : ℝ) : eval (edgePoint y) (pderiv (0 : Fin 2) g₁) = 0 := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp [g₁, Specs.JointGeometry.GEO13.cubeGenerator, pderiv_X_of_ne hne]
  change g₀ * g₁ = s₀ + s₁ * g₀ + s₂ * g₁ at h
  have hs₁ (y : ℝ) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
      eval (edgePoint y) s₁ = 1 - y ^ 2 := by
    have hpos : 0 < 1 - y ^ 2 := by
      have hprod := mul_pos (sub_pos.mpr hy.2) (show 0 < 1 + y by linarith [hy.1])
      nlinarith
    have hv := congrArg (eval (edgePoint y)) h
    simp only [map_add, map_mul, hEdge₀, hEdge₁, zero_mul, mul_zero, add_zero] at hv
    have h2nonneg := eval_sos_nonneg (edgePoint y) h₂
    have h0nonneg := eval_sos_nonneg (edgePoint y) h₀
    have hmul : 0 ≤ eval (edgePoint y) s₂ * (1 - y ^ 2) := mul_nonneg h2nonneg hpos.le
    have z₀ : eval (edgePoint y) s₀ = 0 := by linarith
    have z₂ : eval (edgePoint y) s₂ = 0 := by
      have hz : eval (edgePoint y) s₂ * (1 - y ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp hz).resolve_right hpos.ne'
    have hd := congrArg (fun p => eval (edgePoint y) (pderiv (0 : Fin 2) p)) h
    simp only [map_add, pderiv_mul, map_mul, hEdge₀, hEdge₁, hDer₀, hDer₁,
      eval_pderiv_sos_of_eval_zero _ _ h₀ z₀, eval_pderiv_sos_of_eval_zero _ _ h₂ z₂,
      mul_zero, zero_mul, zero_add, add_zero] at hd
    linarith
  let q := eval₂Hom Polynomial.C edgeVariables s₁ - (1 - Polynomial.X ^ 2)
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).mono
    intro y hy
    change q.eval y = 0
    simp only [q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, eval_edge, hs₁ y hy, sub_self]
  have hbad : q.eval 2 = (0 : Polynomial ℝ).eval 2 := congrArg (Polynomial.eval 2) hq
  have hn := eval_sos_nonneg (edgePoint 2) h₁
  simp only [q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, eval_edge, Polynomial.eval_zero] at hbad
  norm_num at hbad
  linarith

theorem cubePolynomial_zero_not_mem_quadraticModule :
    Specs.JointGeometry.GEO13.cubePolynomial_zero_not_mem_quadraticModule := by
  intro n h
  obtain ⟨σ₀, h₀, σ, hσ, hIdentity⟩ := h
  have he := restrict_identity n 0 σ₀ σ hIdentity
  rw [map_zero, add_zero] at he
  exact no_square_identity _ _ _
    (sos_add (sos_map _ h₀) (sos_sum _ _ fun j _ => sos_map _ (hσ (Fin.natAdd 2 j))))
    (sos_map _ (hσ _)) (sos_map _ (hσ _)) he

end

end JointGeometry.GEO13
