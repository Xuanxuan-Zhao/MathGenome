import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AlgebraEquations
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Bilinear

open scoped BigOperators

namespace ArithmeticShiftLaws

open AlgebraEquationsSpec (Coordinate MultiplicationVariable AlgebraEquationIndex ObservationVariable)

noncomputable section

abbrev algebraEquation := AlgebraEquationsSpec.algebraEquation
abbrev basisMultiplication := @AlgebraEquationsSpec.basisMultiplication
abbrev observationAssignment := @AlgebraEquationsSpec.observationAssignment
abbrev observationPolynomial := AlgebraEquationsSpec.observationPolynomial

theorem exists_unitBasis (d : ℕ) {A : Type} [CommRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] (hd : Module.finrank ℂ A = d + 1) :
    ∃ b : Module.Basis (Coordinate d) ℂ A, b 0 = 1 := by
  classical
  let := Module.nontrivial_of_finrank_eq_succ hd
  have hi : LinearIndepOn ℂ id ({1} : Set A) :=
    (linearIndepOn_singleton_iff ℂ).mpr one_ne_zero
  let b := Module.Basis.extend hi
  let u : hi.extend (Set.subset_univ _) :=
    ⟨1, hi.subset_extend _ (Set.mem_singleton 1)⟩
  let := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ A)
  let e := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans hd)
  refine ⟨b.reindex (e.trans (Equiv.swap (e u) 0)), ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_trans_apply]
  change b (e.symm (Equiv.swap (e u) 0 0)) = 1
  rw [Equiv.swap_apply_right, Equiv.symm_apply_apply]
  exact Module.Basis.extend_apply_self hi u

private theorem apply_eq_sum_basis {ι M N : Type*} [Fintype ι]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (b : Module.Basis ι ℂ M) (f : M →ₗ[ℂ] N) (x : M) :
    f x = ∑ i, b.repr x i • f (b i) := by
  simpa only [map_sum, map_smul] using congrArg (fun y => f y) (b.sum_repr x).symm

private theorem product_coordinates {d : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (b : Module.Basis (Coordinate d) ℂ A) (x y : A) (k : Coordinate d) :
    b.repr (x * y) k =
      ∑ i, ∑ j, b.repr x i * b.repr y j * basisMultiplication b (i, j, k) := by
  have hx := apply_eq_sum_basis b ((LinearMap.mul ℂ A).flip y) x
  have hy (i : Coordinate d) := apply_eq_sum_basis b (LinearMap.mul ℂ A (b i)) y
  change x * y = _ at hx
  simp only [LinearMap.flip_apply, LinearMap.mul_apply'] at hx hy
  simp only [hx, hy, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, basisMultiplication,
    AlgebraEquationsSpec.basisMultiplication]

theorem basisMultiplication_satisfies {d : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (b : Module.Basis (Coordinate d) ℂ A) (hb : b 0 = 1) :
    ∀ e, MvPolynomial.aeval (basisMultiplication b) (algebraEquation d e) = 0 := by
  intro e
  rcases e with ⟨i, j, k⟩ | ⟨i, j, k, l⟩ | ⟨i, k⟩
  · simp [algebraEquation, AlgebraEquationsSpec.algebraEquation, basisMultiplication,
      AlgebraEquationsSpec.basisMultiplication, mul_comm]
  · have hleft := congrArg (fun x : A => b.repr x l)
      (apply_eq_sum_basis b ((LinearMap.mul ℂ A).flip (b k)) (b i * b j))
    have hright := congrArg (fun x : A => b.repr x l)
      (apply_eq_sum_basis b (LinearMap.mul ℂ A (b i)) (b j * b k))
    simp only [LinearMap.flip_apply, LinearMap.mul_apply', map_sum, map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hleft hright
    simp only [algebraEquation, AlgebraEquationsSpec.algebraEquation,
      basisMultiplication, AlgebraEquationsSpec.basisMultiplication,
      map_sub, map_sum, map_mul, MvPolynomial.aeval_X, sub_eq_zero]
    rw [← hleft, ← hright, mul_assoc]
  · simp only [algebraEquation, AlgebraEquationsSpec.algebraEquation,
      basisMultiplication, AlgebraEquationsSpec.basisMultiplication,
      map_sub, MvPolynomial.aeval_X, hb, one_mul, b.repr_self_apply]
    split <;> simp

@[instance_reducible]
private def ringOfBilinear {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : W →ₗ[ℂ] W →ₗ[ℂ] W) (u : W)
    (comm : ∀ x y, m x y = m y x)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (unit : ∀ x, m u x = x) : CommRing W :=
  let natCast (n : ℕ) : W := Nat.rec 0 (fun _ x => x + u) n
  { (inferInstance : AddCommGroup W) with
    mul := fun x y => m x y
    one := u
    npow n x := Nat.rec u (fun _ y => m y x) n
    natCast := natCast
    intCast
      | .ofNat n => natCast n
      | .negSucc n => -natCast (n + 1)
    mul_assoc := assoc
    mul_comm := comm
    one_mul := unit
    mul_one := fun x => (comm x u).trans (unit x)
    zero_mul := fun x => (m.flip x).map_zero
    mul_zero := fun x => (m x).map_zero
    left_distrib := fun x => (m x).map_add
    right_distrib := fun x y z => (m.flip z).map_add x y }

@[instance_reducible]
private def algebraOfBilinear {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : W →ₗ[ℂ] W →ₗ[ℂ] W) (u : W)
    (comm : ∀ x y, m x y = m y x)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (unit : ∀ x, m u x = x) :
    @Algebra ℂ W _ (ringOfBilinear m u comm assoc unit).toCommSemiring.toSemiring :=
  @Algebra.ofModule ℂ W _ (ringOfBilinear m u comm assoc unit).toCommSemiring.toSemiring
    ‹Module ℂ W› (fun r x y => by
      change m (r • x) y = r • m x y
      exact (m.flip y).map_smul r x)
    (fun r x y => (m x).map_smul r y)

theorem realize_algebraEquations {d : ℕ} (c : MultiplicationVariable d → ℂ)
    (hc : ∀ e, MvPolynomial.aeval c (algebraEquation d e) = 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
      (b : Module.Basis (Coordinate d) ℂ A), b 0 = 1 ∧ basisMultiplication b = c := by
  let W := Coordinate d → ℂ
  let b := Pi.basisFun ℂ (Coordinate d)
  let m : W →ₗ[ℂ] W →ₗ[ℂ] W :=
    b.constr ℂ (fun i => b.constr ℂ (fun j k => c (i, j, k)))
  have hm (i j : Coordinate d) : m (b i) (b j) = fun k => c (i, j, k) := by
    simp [m]
  have hcomm (i j : Coordinate d) : m (b i) (b j) = m (b j) (b i) := by
    funext k
    simpa only [hm, algebraEquation, AlgebraEquationsSpec.algebraEquation,
      map_sub, MvPolynomial.aeval_X, sub_eq_zero] using hc (.inl (i, j, k))
  have hcoord (f : (Coordinate d → ℂ) →ₗ[ℂ] (Coordinate d → ℂ))
      (x : Coordinate d → ℂ) (l : Coordinate d) :
      f x l = ∑ i, x i * f (b i) l := by
    simpa only [b, Pi.basisFun_repr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using congrFun (apply_eq_sum_basis b f x) l
  have hassoc (i j k : Coordinate d) :
      m (m (b i) (b j)) (b k) = m (b i) (m (b j) (b k)) := by
    funext l
    have hl := hcoord (m.flip (b k)) (m (b i) (b j)) l
    have hr := hcoord (m (b i)) (m (b j) (b k)) l
    simp only [LinearMap.flip_apply] at hl
    rw [hl, hr]
    simp only [hm]
    simpa only [algebraEquation, AlgebraEquationsSpec.algebraEquation, map_sub,
      map_sum, map_mul, MvPolynomial.aeval_X, sub_eq_zero] using hc (.inr (.inl (i, j, k, l)))
  have hunit (i : Coordinate d) : m (b 0) (b i) = b i := by
    funext k
    have h := hc (.inr (.inr (i, k)))
    simp only [algebraEquation, AlgebraEquationsSpec.algebraEquation,
      map_sub, MvPolynomial.aeval_X, sub_eq_zero] at h
    rw [hm, Pi.basisFun_apply, Pi.single_apply]
    dsimp only
    by_cases hik : i = k <;> simpa [hik, Ne.symm] using h
  have comm (x y : W) : m x y = m y x :=
    DFunLike.congr_fun (DFunLike.congr_fun (LinearMap.ext_basis b b (B := m) (B' := m.flip) hcomm) x) y
  have assoc_right (i j : Coordinate d) (z : W) :
      m (m (b i) (b j)) z = m (b i) (m (b j) z) :=
    DFunLike.congr_fun
      (b.ext (f₁ := m (m (b i) (b j))) (f₂ := (m (b i)).comp (m (b j)))
        (hassoc i j)) z
  have assoc_middle (i : Coordinate d) (y z : W) :
      m (m (b i) y) z = m (b i) (m y z) :=
    DFunLike.congr_fun
      (b.ext (f₁ := (m.flip z).comp (m (b i))) (f₂ := (m (b i)).comp (m.flip z))
        (fun j => assoc_right i j z)) y
  have assoc (x y z : W) : m (m x y) z = m x (m y z) :=
    DFunLike.congr_fun
      (b.ext (f₁ := (m.flip z).comp (m.flip y)) (f₂ := m.flip (m y z))
        (fun i => assoc_middle i y z)) x
  have unit (x : W) : m (b 0) x = x :=
    DFunLike.congr_fun (b.ext (f₁ := m (b 0)) (f₂ := LinearMap.id) hunit) x
  let cr := ringOfBilinear m (b 0) comm assoc unit
  let a := algebraOfBilinear m (b 0) comm assoc unit
  refine ⟨W, cr, a, b, rfl, ?_⟩
  funext t
  rcases t with ⟨i, j, k⟩
  change b.repr (m (b i) (b j)) k = c (i, j, k)
  rw [Pi.basisFun_repr, hm]

theorem observationPolynomial_eval {d : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (b : Module.Basis (Coordinate d) ℂ A) (hb : b 0 = 1)
    (L : A →ₗ[ℂ] ℂ) (label : ℕ → ℕ → A) (n : ℕ) :
    MvPolynomial.aeval
      (observationAssignment (basisMultiplication b) (fun i => L (b i))
        (fun p k i => b.repr (label p k) i)) (observationPolynomial d n) =
      L (primePowerProduct ∅ label n) := by
  let ev : MvPolynomial (ObservationVariable d) ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval
    (observationAssignment (basisMultiplication b) (fun i => L (b i))
      (fun p k i => b.repr (label p k) i))
  have he (v : ObservationVariable d) : ev (MvPolynomial.X v) =
      observationAssignment (basisMultiplication b) (fun i => L (b i))
        (fun p k i => b.repr (label p k) i) v := MvPolynomial.aeval_X _ _
  let step (p : ℕ) (w : Coordinate d → MvPolynomial (ObservationVariable d) ℚ)
      (k : Coordinate d) :=
    ∑ i : Coordinate d, ∑ j : Coordinate d,
      MvPolynomial.X (.inr (.inr (p, primeExponent p n, i))) * w j *
        MvPolynomial.X (.inl (i, j, k))
  let init (k : Coordinate d) : MvPolynomial (ObservationVariable d) ℚ :=
    if k = 0 then 1 else 0
  let value (p : ℕ) := label p (primeExponent p n)
  have hfold (ps : List ℕ) (k : Coordinate d) :
      ev (ps.foldr step init k) = b.repr (ps.map value).prod k := by
    induction ps generalizing k with
    | nil =>
      simp only [List.foldr_nil, List.map_nil, List.prod_nil, ← hb, b.repr_self_apply]
      change ev (if k = 0 then 1 else 0) = if 0 = k then 1 else 0
      by_cases h : k = 0
      · simp [h]
      · simp [h, Ne.symm h]
    | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      rw [product_coordinates]
      simp only [step, map_sum, map_mul, he, ih, value,
        observationAssignment, AlgebraEquationsSpec.observationAssignment]
  let primes := n.primeFactors.sort (· ≤ ·)
  have hp : (primes.map value).prod = primePowerProduct ∅ label n := by
    rw [← List.prod_toFinset value (Finset.sort_nodup _ _), Finset.sort_toFinset]
    simp [primePowerProduct, PrimePartsSpec.primePowerProduct, value]
  simp only [observationPolynomial, AlgebraEquationsSpec.observationPolynomial]
  rw [map_sum]
  calc
    _ = ∑ k : Coordinate d, L (b k) * b.repr (primePowerProduct ∅ label n) k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul]
      congr 1
      · exact he _
      · exact (hfold primes k).trans (congrArg (fun x => b.repr x k) hp)
    _ = _ := by
      rw [apply_eq_sum_basis b L (primePowerProduct ∅ label n)]
      simp only [smul_eq_mul, mul_comm]

theorem representationOn_iff_algebraEquations (d : ℕ) (S : Set ℕ) (F : ℕ → ℂ) :
    (∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : FiniteDimensional ℂ A),
      Module.finrank ℂ A = d + 1 ∧
      ∃ (V : ℕ → A) (L : A →ₗ[ℂ] ℂ), IsMultiplicative V ∧
        ∀ n ∈ S, 0 < n → F n = L (V n)) ↔
    (∃ (c : MultiplicationVariable d → ℂ) (l : Coordinate d → ℂ)
      (v : ℕ → ℕ → Coordinate d → ℂ),
      (∀ e, MvPolynomial.aeval c (algebraEquation d e) = 0) ∧
      ∀ n ∈ S, 0 < n →
        MvPolynomial.aeval (observationAssignment c l v) (observationPolynomial d n) = F n) := by
  constructor
  · rintro ⟨A, r, a, fd, hd, V, L, hm, hF⟩
    obtain ⟨b, hb⟩ := exists_unitBasis d hd
    let label (p k : ℕ) := V (p ^ k)
    refine ⟨basisMultiplication b, fun i => L (b i), fun p k i => b.repr (label p k) i,
      basisMultiplication_satisfies b hb, ?_⟩
    intro n hn hnpos
    rw [observationPolynomial_eval b hb]
    have hv := primePowerProduct_unique ∅ label V hm.1
      (fun m k hmpos hkpos _ _ hcop => hm.2 m k hmpos hkpos hcop)
      (fun _ _ _ _ _ => rfl) n hnpos (by simp [Avoids, CoreSpec.Avoids])
    rw [← hv, ← hF n hn hnpos]
  · rintro ⟨c, l, v, hc, hF⟩
    obtain ⟨A, r, a, b, hb, hmul⟩ := realize_algebraEquations c hc
    let := Module.Finite.of_basis b
    let L : A →ₗ[ℂ] ℂ := b.constr ℂ l
    let label (p k : ℕ) : A := b.equivFun.symm (v p k)
    refine ⟨A, r, a, inferInstance, by simpa using Module.finrank_eq_card_basis b,
      primePowerProduct ∅ label, L, (primePowerProduct_spec ∅ label).1, ?_⟩
    intro n hn hnpos
    rw [← observationPolynomial_eval b hb]
    have hL (i : Coordinate d) : L (b i) = l i := Module.Basis.constr_basis b ℂ l i
    have hlab (p k : ℕ) (i : Coordinate d) : b.repr (label p k) i = v p k i :=
      congrFun (b.equivFun.apply_symm_apply (v p k)) i
    simpa only [hmul, hL, hlab] using (hF n hn hnpos).symm

end

end ArithmeticShiftLaws
