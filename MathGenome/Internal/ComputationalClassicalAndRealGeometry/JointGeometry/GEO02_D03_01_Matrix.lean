import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_01_Matrix
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_MonomialCount
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

namespace JointGeometry.BoundedIdeal

open MonomialCount MvPolynomial
open scoped Matrix

variable {k : Type*} [Field k] {n s B : ℕ}

@[simp] private theorem exponent_apply (a : Fin n → ℕ) (i : Fin n) : exponent a i = a i :=
  rfl

private theorem exponent_injective : Function.Injective (@exponent n) :=
  fun _ _ h => funext fun i => congrArg (fun d : Fin n →₀ ℕ => d i) h

private theorem exponent_coe (a : Fin n →₀ ℕ) : exponent (fun j => a j) = a := by
  ext j
  rfl

private theorem degree_eq_sum (a : Fin n →₀ ℕ) :
    a.sum (fun _ e => e) = exponentDegree (fun j => a j) := by
  exact Finsupp.sum_fintype _ _ (fun _ => rfl)

private theorem column_mem (f : Poly k n) (a : Fin n → ℕ) :
    a ∈ columnExponents B f ↔ exponentDegree a + f.totalDegree ≤ B := by
  unfold columnExponents
  split
  · rw [memExponentsUpTo]
    omega
  · simp only [Finset.notMem_empty, false_iff]
    omega

theorem rowCount : Specs.rowCount := by
  intro n B
  rw [Fintype.card_coe, cardExponentsUpTo]

theorem columnCount : Specs.columnCount := by
  intro k _ n B f
  unfold columnExponents
  split <;> simp [cardExponentsUpTo]

theorem matrixEntry : Specs.matrixEntry := by
  intro k _ n s B f r c
  rw [MvPolynomial.coeff_monomial_mul']
  have hsub : exponent r.val - exponent c.2.val = exponent (fun j => r.val j - c.2.val j) := by
    ext j
    simp
  have hle : exponent c.2.val ≤ exponent r.val ↔ ∀ j, c.2.val j ≤ r.val j := Iff.rfl
  simp only [coefficientMatrix, Matrix.of_apply, hsub, hle, one_mul]

private theorem summandDegree (f : Poly k n) (a : ↥(columnExponents B f)) (x : k) :
    (MvPolynomial.monomial (exponent a.val) x * f).totalDegree ≤ B := by
  apply (MvPolynomial.totalDegree_mul ..).trans
  have ha := (column_mem f a.val).mp a.property
  have hm := MvPolynomial.totalDegree_monomial_le (exponent a.val) x
  change _ ≤ (exponent a.val).sum (fun _ e => e) at hm
  rw [degree_eq_sum] at hm
  exact (Nat.add_le_add_right hm _).trans ha

private theorem multipliers_degree (f : Fin s → Poly k n) (x : Col B f → k) (i : Fin s) :
    (multipliers x i * f i).totalDegree ≤ B := by
  unfold multipliers
  rw [Finset.sum_mul]
  exact MvPolynomial.totalDegree_finsetSum_le fun a _ => summandDegree (f i) a (x ⟨i, a⟩)

private theorem coeff_mulVec (f : Fin s → Poly k n) (x : Col B f → k) (r : Row n B) :
    (coefficientMatrix B f *ᵥ x) r = (∑ i, multipliers x i * f i).coeff (exponent r.val) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, multipliers, Finset.sum_mul,
    MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [matrixEntry B f r ⟨i, a⟩, mul_comm]
  have hm : MvPolynomial.monomial (exponent a.val) (x ⟨i, a⟩) =
      x ⟨i, a⟩ • (MvPolynomial.monomial (exponent a.val) 1 : Poly k n) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul]

private theorem boundedCoeff (p : Poly k n) (hp : p.totalDegree ≤ B)
    (d : Fin n →₀ ℕ) (hd : ¬ exponentDegree (fun j => d j) ≤ B) : p.coeff d = 0 := by
  by_contra h
  have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)).trans hp
  rw [degree_eq_sum] at hle
  exact hd hle

theorem reconstruct : Specs.reconstruct := by
  intro k _ n s B f h x hh
  constructor
  · intro hx
    refine ⟨MvPolynomial.ext _ _ fun d => ?_, fun i _ => multipliers_degree f x i⟩
    by_cases hd : exponentDegree (fun j => d j) ≤ B
    · let r : Row n B := ⟨fun j => d j, (memExponentsUpTo n B _).mpr hd⟩
      have he : exponent r.val = d := exponent_coe d
      have hr := congrFun hx r
      rw [coeff_mulVec, targetVector, he] at hr
      exact hr.symm
    · have hs : (∑ i, multipliers x i * f i).totalDegree ≤ B :=
        MvPolynomial.totalDegree_finsetSum_le fun i _ => multipliers_degree f x i
      rw [boundedCoeff h hh d hd, boundedCoeff _ hs d hd]
  · intro hx
    funext r
    rw [coeff_mulVec, ← hx.1]
    rfl

private theorem product_degree (f v : Poly k n)
    (h : v * f ≠ 0 → (v * f).totalDegree ≤ B) : (v * f).totalDegree ≤ B := by
  by_cases hz : v * f = 0
  · simp [hz]
  · exact h hz

private theorem allowed_coeff (f v : Poly k n) (hf : f ≠ 0)
    (hv : (v * f).totalDegree ≤ B) (a : Fin n →₀ ℕ) (ha : v.coeff a ≠ 0) :
    (fun j => a j) ∈ columnExponents B f := by
  have hv0 : v ≠ 0 := fun hz => ha (by simp [hz])
  have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ha)
  rw [MvPolynomial.totalDegree_mul_of_isDomain hv0 hf] at hv
  rw [column_mem, ← degree_eq_sum]
  exact (Nat.add_le_add_right hd _).trans hv

private theorem multipliers_of_witness (f : Fin s → Poly k n) (h : Poly k n)
    (v : Fin s → Poly k n) (hf : ∀ i, f i ≠ 0) (hv : IsWitness B f h v) :
    multipliers (fun a : Col B f => (v a.1).coeff (exponent a.2.val)) = v := by
  funext i
  apply MvPolynomial.ext
  intro d
  simp only [multipliers, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : (fun j => d j) ∈ columnExponents B (f i)
  · let a : ↥(columnExponents B (f i)) := ⟨fun j => d j, hd⟩
    have he : exponent a.val = d := exponent_coe d
    rw [Fintype.sum_eq_single a]
    · simp [he]
    · intro b hb
      have hne : exponent b.val ≠ d := by
        intro he'
        exact hb (Subtype.ext (exponent_injective (he'.trans he.symm)))
      exact ite_eq_right hne
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne
      exact hd (allowed_coeff (f i) (v i) (hf i)
        (product_degree (f i) (v i) (hv.2 i)) d hne)
    · intro a _
      refine ite_eq_right fun he => hd ?_
      have hh := exponent_injective (he.trans (exponent_coe d).symm)
      exact hh ▸ a.property

theorem witnessIff : Specs.witnessIff := by
  intro k _ n s B f h hf
  rw [← Matrix.range_mulVecLin, LinearMap.mem_range]
  constructor
  · rintro ⟨v, hv⟩
    have hh : h.totalDegree ≤ B := by
      rw [hv.1]
      exact MvPolynomial.totalDegree_finsetSum_le fun i _ => product_degree _ _ (hv.2 i)
    let x : Col B f → k := fun a => (v a.1).coeff (exponent a.2.val)
    refine ⟨hh, x, (reconstruct B f h x hh).mpr ?_⟩
    rw [show multipliers x = v from multipliers_of_witness f h v hf hv]
    exact hv
  · rintro ⟨hh, x, hx⟩
    exact ⟨multipliers x, (reconstruct B f h x hh).mp hx⟩

theorem checkWitness : Specs.checkWitness := by
  intro k _ n s B f h v
  constructor
  · intro hv
    exact ⟨fun a => by rw [hv.1, MvPolynomial.coeff_sum],
      fun i => product_degree _ _ (hv.2 i)⟩
  · intro hv
    exact ⟨MvPolynomial.ext _ _ fun a => by rw [MvPolynomial.coeff_sum]; exact hv.1 a,
      fun i _ => hv.2 i⟩


/-- Check proposed multipliers by comparing only the bounded coefficients once the
target and each product pass the degree test. -/
theorem checkWitnessOnRows (f : Fin s → Poly k n) (h : Poly k n) (v : Fin s → Poly k n) :
    IsWitness B f h v ↔
      h.totalDegree ≤ B ∧ (∀ i, (v i * f i).totalDegree ≤ B) ∧
        ∀ r : Row n B, targetVector h r = ∑ i, (v i * f i).coeff (exponent r.val) := by
  rw [checkWitness]
  constructor
  · intro ⟨he, hd⟩
    have hh : h = ∑ i, v i * f i :=
      MvPolynomial.ext _ _ fun a => by rw [MvPolynomial.coeff_sum]; exact he a
    exact ⟨by rw [hh]; exact MvPolynomial.totalDegree_finsetSum_le (fun i _ => hd i),
      hd, fun r => he (exponent r.val)⟩
  · intro ⟨hh, hd, he⟩
    refine ⟨fun a => ?_, hd⟩
    by_cases ha : exponentDegree (fun j => a j) ≤ B
    · let r : Row n B := ⟨fun j => a j, (memExponentsUpTo n B _).mpr ha⟩
      simpa only [targetVector, show exponent r.val = a from exponent_coe a] using he r
    · rw [boundedCoeff h hh a ha]
      exact (Finset.sum_eq_zero fun i _ => boundedCoeff _ (hd i) a ha).symm

private theorem solve_spec {k : Type*} [Field k] [DecidableEq k] {c : ℕ} :
    ∀ (r : ℕ) (A : Matrix (Fin r) (Fin c) k) (b : Fin r → k),
      (∀ x, solve r A b = some x → A *ᵥ x = b) ∧
      (solve r A b = none ↔ ¬ ∃ x, A *ᵥ x = b) := by
  intro r
  induction r with
  | zero =>
    intro A b
    constructor
    · intro x _
      exact Subsingleton.elim _ _
    · constructor
      · intro h
        cases h
      · intro h
        exact (h ⟨0, Subsingleton.elim _ _⟩).elim
  | succ r ih =>
    intro A b
    rw [solve]
    let pivots := Finset.univ.filter fun j => A 0 j ≠ 0
    change (∀ x, (if hp : pivots.Nonempty then _ else _) = some x → _) ∧
      ((if hp : pivots.Nonempty then _ else _) = none ↔ _)
    by_cases hp : pivots.Nonempty
    · simp only [dite_eq_left hp]
      let j := pivots.min' hp
      let q : Fin r → k := fun i => A i.succ j / A 0 j
      let D : Matrix (Fin r) (Fin c) k := Matrix.of fun i l => A i.succ l - q i * A 0 l
      let e : Fin r → k := fun i => b i.succ - q i * b 0
      let lift (x : Fin c → k) := x + Pi.single j ((b 0 - (A *ᵥ x) 0) / A 0 j)
      change (∀ x, (solve r D e).map lift = some x → _) ∧
        ((solve r D e).map lift = none ↔ _)
      have hj : A 0 j ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem pivots hp)).2
      have hD (i : Fin r) (x : Fin c → k) :
          (D *ᵥ x) i = (A *ᵥ x) i.succ - q i * (A *ᵥ x) 0 := by
        change (A i.succ - q i • A 0) ⬝ᵥ x = _
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        rfl
      have hlift (x : Fin c → k) (hx : D *ᵥ x = e) : A *ᵥ lift x = b := by
        have hrow (i : Fin (r + 1)) :
            (A *ᵥ lift x) i = (A *ᵥ x) i + A i j * ((b 0 - (A *ᵥ x) 0) / A 0 j) := by
          simp only [lift, Matrix.mulVec, dotProduct_add, dotProduct_single]
        funext i
        rw [hrow]
        refine Fin.cases ?_ (fun l => ?_) i
        · calc
            (A *ᵥ x) 0 + A 0 j * ((b 0 - (A *ᵥ x) 0) / A 0 j) =
                (A *ᵥ x) 0 + (b 0 - (A *ᵥ x) 0) := by
                  rw [mul_comm (A 0 j), div_mul_cancel₀ _ hj]
            _ = b 0 := by ring
        · have hr := congrFun hx l
          rw [hD] at hr
          change _ = b l.succ - q l * b 0 at hr
          have heq : A l.succ j * ((b 0 - (A *ᵥ x) 0) / A 0 j) =
              q l * (b 0 - (A *ᵥ x) 0) := by
            simp only [q, div_eq_mul_inv]
            ring
          rw [heq]
          rw [sub_eq_iff_eq_add] at hr
          rw [hr]
          ring
      have hrestrict (x : Fin c → k) (hx : A *ᵥ x = b) : D *ᵥ x = e := by
        funext i
        rw [hD, hx]
      constructor
      · intro x hx
        cases hy : solve r D e with
        | none => simp [hy] at hx
        | some y =>
          simp only [hy, Option.map_some, Option.some.injEq] at hx
          exact hx ▸ hlift y ((ih D e).1 y hy)
      · rw [Option.map_eq_none_iff, (ih D e).2]
        exact not_congr ⟨fun ⟨x, hx⟩ => ⟨lift x, hlift x hx⟩,
          fun ⟨x, hx⟩ => ⟨x, hrestrict x hx⟩⟩
    · simp only [dite_eq_right hp]
      have hzero (x : Fin c → k) : (A *ᵥ x) 0 = 0 := by
        have hz (j : Fin c) : A 0 j = 0 := by
          by_contra hj
          exact hp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        simp [Matrix.mulVec, dotProduct, hz]
      by_cases hb : b 0 = 0
      · rw [ite_eq_left hb]
        let D : Matrix (Fin r) (Fin c) k := Matrix.of fun i j => A i.succ j
        let e : Fin r → k := fun i => b i.succ
        have heq (x : Fin c → k) : D *ᵥ x = e ↔ A *ᵥ x = b := by
          constructor
          · intro hx
            funext i
            exact Fin.cases ((hzero x).trans hb.symm) (fun i => congrFun hx i) i
          · intro hx
            funext i
            exact congrFun hx i.succ
        change (∀ x, solve r D e = some x → _) ∧ (solve r D e = none ↔ _)
        exact ⟨fun x hx => (heq x).mp ((ih D e).1 x hx),
          (ih D e).2.trans (not_congr (exists_congr heq))⟩
      · rw [ite_eq_right hb]
        constructor
        · intro x hx
          cases hx
        · constructor
          · rintro _ ⟨x, hx⟩
            exact hb ((congrFun hx 0).symm.trans (hzero x))
          · intro _
            rfl

theorem solveCorrect : Specs.solveCorrect :=
  fun A b => solve_spec _ A b


private theorem totalDegree_map_field {K : Type*} [Field K] (φ : k →+* K) (p : Poly k n) :
    (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective p φ.injective]

private def mapColumns {K : Type*} [Field K] (φ : k →+* K) (f : Fin s → Poly k n) :
    Col B f ≃ Col B (fun i => MvPolynomial.map φ (f i)) :=
  Equiv.sigmaCongrRight fun i => Equiv.subtypeEquivRight fun a => by
    simp only [column_mem, totalDegree_map_field]

private theorem mapMatrix {K : Type*} [Field K] (φ : k →+* K) (f : Fin s → Poly k n)
    (r : Row n B) (a : Col B f) :
    coefficientMatrix B (fun i => MvPolynomial.map φ (f i)) r (mapColumns φ f a) =
      φ (coefficientMatrix B f r a) := by
  simp only [coefficientMatrix, Matrix.of_apply, mapColumns, Equiv.sigmaCongrRight_apply,
    Equiv.subtypeEquivRight_apply, MvPolynomial.coeff_map]
  split <;> simp [*]

/-- A scalar projection fixing the base field transfers a solution of the extended
coefficient system to one over the base field. -/
theorem descends : Specs.descends := by
  intro k K _ _ φ n s B f h hf hv
  have hf' (i : Fin s) : MvPolynomial.map φ (f i) ≠ 0 :=
    fun hz => hf i ((MvPolynomial.map_injective φ φ.injective) (hz.trans (map_zero _).symm))
  obtain ⟨hh, hx⟩ := (witnessIff B _ _ hf').mp hv
  rw [totalDegree_map_field] at hh
  rw [← Matrix.range_mulVecLin, LinearMap.mem_range] at hx
  obtain ⟨x, hx⟩ := hx
  let _ : Algebra k K := φ.toAlgebra
  have hj : LinearMap.ker (Algebra.linearMap k K) = ⊥ :=
    LinearMap.ker_eq_bot.mpr φ.injective
  obtain ⟨p, hp⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective hj
  have hpφ (a : k) : p (φ a) = a := LinearMap.congr_fun hp a
  have hpmul (a : k) (z : K) : p (φ a * z) = a * p z := by
    change p (algebraMap k K a * z) = a * p z
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  let e := mapColumns (B := B) φ f
  let y : Col B f → k := fun a => p (x (e a))
  refine ⟨multipliers y, (reconstruct B f h y hh).mp ?_⟩
  funext r
  have hr := congrFun hx r
  change (coefficientMatrix B (fun i => MvPolynomial.map φ (f i)) *ᵥ x) r =
    targetVector (MvPolynomial.map φ h) r at hr
  have hsum :
      (∑ a : Col B f, φ (coefficientMatrix B f r a) * x (e a)) =
        φ (targetVector h r) := by
    have hb : targetVector (B := B) (MvPolynomial.map φ h) r = φ (targetVector h r) :=
      MvPolynomial.coeff_map φ h _
    rw [← hb, ← hr]
    exact Fintype.sum_equiv e _ _ fun a =>
      congrArg (fun z => z * x (e a)) (mapMatrix φ f r a).symm
  have hpSum := congrArg p hsum
  simp only [map_sum, hpmul, hpφ] at hpSum
  exact hpSum


private theorem reindex_mulVec {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ']
    (A : Matrix ι κ k) (er : ι' ≃ ι) (ec : κ ≃ κ') (x : κ' → k) (r : ι') :
    (A.submatrix er ec.symm *ᵥ x) r = (A *ᵥ (x ∘ ec)) (er r) :=
  Fintype.sum_equiv ec.symm _ _ fun j => by simp

/-- Construct the multiplier coefficients, or certify that no bounded witness exists.
The finite index order is supplied by computable enumeration. -/
def findCoefficients {k : Type*} [Field k] [DecidableEq k] {n s : ℕ} (B : ℕ)
    (f : Fin s → Poly k n) (h : Poly k n) (hf : ∀ i, f i ≠ 0) :
    Trunc ({x : Col B f → k // h.totalDegree ≤ B ∧
      coefficientMatrix B f *ᵥ x = targetVector h} ⊕ PLift (¬ ∃ v, IsWitness B f h v)) := by
  if hh : h.totalDegree ≤ B then
    let A := coefficientMatrix B f
    let b := targetVector (B := B) h
    refine (Fintype.truncEquivFin (Row n B)).bind fun rows => ?_
    refine (Fintype.truncEquivFin (Col B f)).map fun cols => ?_
    let D := A.submatrix rows.symm cols.symm
    let e := b ∘ rows.symm
    have heq (x : Fin (Fintype.card (Col B f)) → k) :
        D *ᵥ x = e ↔ A *ᵥ (x ∘ cols) = b := by
      constructor
      · intro hx
        funext r
        obtain ⟨r', rfl⟩ := rows.symm.surjective r
        exact (reindex_mulVec A rows.symm cols x r').symm.trans (congrFun hx r')
      · intro hx
        funext r
        exact (reindex_mulVec A rows.symm cols x r).trans (congrFun hx (rows.symm r))
    match hd : solve _ D e with
    | some x =>
      exact Sum.inl ⟨x ∘ cols, hh, (heq x).mp ((solveCorrect D e).1 x hd)⟩
    | none =>
      refine Sum.inr ⟨fun hv => (solveCorrect D e).2.mp hd ?_⟩
      have hmem := ((witnessIff B f h hf).mp hv).2
      rw [← Matrix.range_mulVecLin, LinearMap.mem_range] at hmem
      obtain ⟨x, hx⟩ := hmem
      refine ⟨x ∘ cols.symm, (heq _).mpr ?_⟩
      simpa [Function.comp_def] using hx
  else
    exact Trunc.mk (Sum.inr ⟨fun hv => hh ((witnessIff B f h hf).mp hv).1⟩)

/-- Exact finite decision over a field with executable equality and field operations. -/
def decideWitness {k : Type*} [Field k] [DecidableEq k] {n s : ℕ} (B : ℕ)
    (f : Fin s → Poly k n) (h : Poly k n) (hf : ∀ i, f i ≠ 0) :
    Decidable (∃ v, IsWitness B f h v) :=
  Trunc.recOnSubsingleton (findCoefficients B f h hf) fun
    | .inl ⟨x, hh, hx⟩ => isTrue ⟨multipliers x, (reconstruct B f h x hh).mp hx⟩
    | .inr ⟨hn⟩ => isFalse hn

end JointGeometry.BoundedIdeal
