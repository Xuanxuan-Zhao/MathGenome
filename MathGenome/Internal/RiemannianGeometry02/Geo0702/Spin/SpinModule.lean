import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinModule
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Clifford
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ExteriorOperators
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.List.OfFn

noncomputable section

open scoped InnerProductSpace

namespace Geo0702.Spin

open SpinModuleSpec (Spinors End evenGenerator volume oddGenerator basisAction)

abbrev spinorAction := SpinModuleSpec.action

theorem spinorDimension : SpinModuleSpec.Dimension := by
  intro m
  simp [Spinors, ExteriorSpecs.Space, ExteriorSpecs.Monomial, finrank_euclideanSpace]

private def exteriorIndex {m : ℕ} (i : Fin (2 * m)) : Fin m ⊕ Fin m :=
  let j := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) i)
  if j.2 = 0 then Sum.inl j.1 else Sum.inr j.1

private theorem exteriorIndex_injective {m : ℕ} :
    Function.Injective (@exteriorIndex m) := by
  let e : Fin (2 * m) ≃ Fin m × Fin 2 :=
    (finCongr (Nat.mul_comm 2 m)).trans finProdFinEquiv.symm
  intro i j h
  apply e.injective
  change (if (e i).2 = 0 then Sum.inl (e i).1 else Sum.inr (e i).1) =
    (if (e j).2 = 0 then Sum.inl (e j).1 else Sum.inr (e j).1) at h
  by_cases hi : (e i).2 = 0 <;> by_cases hj : (e j).2 = 0
  · exact Prod.ext (by simpa [hi, hj] using h) (hi.trans hj.symm)
  · simp [hi, hj] at h
  · simp [hi, hj] at h
  · refine Prod.ext (by simpa [hi, hj] using h) ?_
    have one_of_ne_zero (k : Fin 2) (hk : k ≠ 0) : k = 1 := by
      apply Fin.ext
      have hn : k.val ≠ 0 := fun hz => hk (Fin.ext hz)
      have hb := k.isLt
      omega
    exact (one_of_ne_zero _ hi).trans (one_of_ne_zero _ hj).symm

private theorem evenGenerator_skew (m : ℕ) (i : Fin (2 * m)) :
    star (evenGenerator m i) = -evenGenerator m i :=
  Exterior.generatorSkewAdjoint m (exteriorIndex i)

private theorem evenGenerator_square (m : ℕ) (i : Fin (2 * m)) :
    evenGenerator m i * evenGenerator m i = -1 :=
  Exterior.generatorSquare m (exteriorIndex i)

private theorem evenGenerator_anticommute (m : ℕ) {i j : Fin (2 * m)} (h : i ≠ j) :
    evenGenerator m i * evenGenerator m j + evenGenerator m j * evenGenerator m i = 0 :=
  Exterior.generatorAnticommutator m (exteriorIndex i) (exteriorIndex j)
    (fun he => h (exteriorIndex_injective he))

section OrderedProduct

variable {A ι : Type*} [Ring A] [Algebra ℂ A]
variable (g : ι → A)
variable (anti : ∀ {i j}, i ≠ j → g i * g j = -(g j * g i))

include anti in
private theorem mul_prod_of_notMem (i : ι) (l : List ι) (hi : i ∉ l) :
    g i * (l.map g).prod = (-1 : ℂ) ^ l.length • ((l.map g).prod * g i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hj : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have ht : i ∉ l := fun h => hi (List.mem_cons.mpr (Or.inr h))
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, anti hj, neg_mul, mul_assoc, ih ht, mul_smul_comm, pow_succ,
      mul_neg_one, neg_smul, mul_assoc]

include anti in
private theorem mul_prod_of_mem (i : ι) (l : List ι) (hl : l.Nodup) (hi : i ∈ l) :
    g i * (l.map g).prod = (-1 : ℂ) ^ (l.length - 1) • ((l.map g).prod * g i) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    rcases List.mem_cons.mp hi with rfl | hi
    · calc
        g i * (g i * (l.map g).prod) =
            g i * ((-1 : ℂ) ^ l.length • ((l.map g).prod * g i)) :=
          congrArg (g i * ·) (mul_prod_of_notMem g anti i l hj)
        _ = _ := by rw [mul_smul_comm, mul_assoc]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      have hlen : l.length = (l.length - 1) + 1 := by
        have := List.length_pos_of_mem hi
        omega
      rw [← mul_assoc, anti hij, neg_mul, mul_assoc, ih ht hi, mul_smul_comm,
        ← mul_assoc]
      have hsign : (-1 : ℂ) ^ l.length = -((-1 : ℂ) ^ (l.length - 1)) := by
        conv_lhs => rw [hlen, pow_succ, mul_neg_one]
      rw [hsign, neg_smul]

include anti in
private theorem prod_square (sq : ∀ i, g i * g i = -1) (l : List ι) (hl : l.Nodup) :
    (l.map g).prod * (l.map g).prod = (-1 : ℂ) ^ ((l.length + 1) / 2) • (1 : A) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hl
    let P := (l.map g).prod
    change (g j * P) * (g j * P) = (-1 : ℂ) ^ ((l.length + 1 + 1) / 2) • (1 : A)
    calc
      (g j * P) * (g j * P) =
          (-1 : ℂ) ^ l.length • (g j * ((P * P) * g j)) := by
        calc
          (g j * P) * (g j * P) = (g j * P) * ((-1 : ℂ) ^ l.length • (P * g j)) :=
            congrArg ((g j * P) * ·) (mul_prod_of_notMem g anti j l hj)
          _ = _ := by simp only [mul_smul_comm, mul_assoc]
      _ = (-1 : ℂ) ^ (l.length + ((l.length + 1) / 2) + 1) • (1 : A) := by
        change (-1 : ℂ) ^ l.length •
          (g j * (((l.map g).prod * (l.map g).prod) * g j)) = _
        rw [ih ht, smul_mul_assoc, mul_smul_comm, one_mul, sq, ← mul_smul,
          pow_succ, pow_add, mul_neg_one, neg_smul, smul_neg]
      _ = _ := by
        congr 1
        rw [neg_one_pow_eq_pow_mod_two (l.length + ((l.length + 1) / 2) + 1),
          neg_one_pow_eq_pow_mod_two ((l.length + 1 + 1) / 2)]
        congr 1
        by_cases hp : l.length % 2 = 0 <;> omega

end OrderedProduct

private theorem evenGenerator_mul_swap (m : ℕ) {i j : Fin (2 * m)} (h : i ≠ j) :
    evenGenerator m i * evenGenerator m j = -(evenGenerator m j * evenGenerator m i) :=
  eq_neg_of_add_eq_zero_left (evenGenerator_anticommute m h)

private theorem volume_square (m : ℕ) :
    volume m * volume m = (-1 : ℂ) ^ m • (1 : End m) := by
  have h := prod_square (evenGenerator m) (evenGenerator_mul_swap m)
    (evenGenerator_square m) (List.ofFn (fun i : Fin (2 * m) => i)) (by
      exact List.pairwise_ofFn.mpr fun {_ _} hlt => ne_of_lt hlt)
  have hlen : (2 * m + 1) / 2 = m := by omega
  simpa [volume, List.map_ofFn, Function.comp_def, hlen] using h

private theorem volume_mul_generator (m : ℕ) (i : Fin (2 * m)) :
    evenGenerator m i * volume m = -(volume m * evenGenerator m i) := by
  have h := mul_prod_of_mem (evenGenerator m) (evenGenerator_mul_swap m) i
    (List.ofFn (fun i : Fin (2 * m) => i))
    (List.pairwise_ofFn.mpr fun {_ _} hlt => ne_of_lt hlt) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hm : (2 * m - 1) % 2 = 1 := by have := i.isLt; omega
  simpa [volume, List.map_ofFn, Function.comp_def, neg_one_pow_eq_pow_mod_two (2 * m - 1), hm] using h

private theorem star_prod_mul_self (m : ℕ) (l : List (Fin (2 * m))) :
    star (l.map (evenGenerator m)).prod * (l.map (evenGenerator m)).prod = 1 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, star_mul, evenGenerator_skew]
    rw [mul_assoc, ← mul_assoc (-evenGenerator m j), neg_mul, evenGenerator_square,
      neg_neg, one_mul, ih]

private theorem star_volume_mul_self (m : ℕ) : star (volume m) * volume m = 1 := by
  simpa [volume, List.map_ofFn, Function.comp_def] using
    star_prod_mul_self m (List.ofFn (fun i : Fin (2 * m) => i))

theorem oddGeneratorRelations : SpinModuleSpec.OddGeneratorRelations := by
  intro m
  have hsq : oddGenerator m * oddGenerator m = -1 := by
    rw [oddGenerator, smul_mul_smul_comm, volume_square, smul_smul, ← mul_pow,
      Complex.I_mul_I, ← pow_add]
    have h : m + 1 + m = 2 * m + 1 := by omega
    rw [h, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul]
  have hinv : star (oddGenerator m) * oddGenerator m = 1 := by
    rw [oddGenerator, star_smul, smul_mul_smul_comm, star_volume_mul_self,
      star_pow, ← mul_pow]
    simp [Complex.I_mul_I]
  refine ⟨?_, hsq, ?_⟩
  · change star (oddGenerator m) = -oddGenerator m
    calc
      _ = star (oddGenerator m) * (oddGenerator m * (-oddGenerator m)) := by
        rw [mul_neg, hsq, neg_neg, mul_one]
      _ = _ := by rw [← mul_assoc, hinv, one_mul]
  · intro i
    rw [oddGenerator, smul_mul_assoc, mul_smul_comm, ← smul_add,
      volume_mul_generator, add_neg_cancel, smul_zero]

private theorem basisAction_skew (n m : ℕ) (i : Fin n) :
    star (basisAction n m i) = -basisAction n m i := by
  unfold basisAction
  split
  · exact evenGenerator_skew m _
  · exact (oddGeneratorRelations m).1

private theorem basisAction_square (n m : ℕ) (i : Fin n) :
    basisAction n m i * basisAction n m i = -1 := by
  unfold basisAction
  split
  · exact evenGenerator_square m _
  · exact (oddGeneratorRelations m).2.1

private theorem basisAction_anticommute (n m : ℕ) (hn : n = 2 * m ∨ n = 2 * m + 1)
    {i j : Fin n} (hij : i ≠ j) :
    basisAction n m i * basisAction n m j + basisAction n m j * basisAction n m i = 0 := by
  unfold basisAction
  split <;> rename_i hi <;> split <;> rename_i hj
  · exact evenGenerator_anticommute m (fun h => hij (Fin.ext (congrArg (fun k : Fin (2 * m) => k.val) h)))
  · rw [add_comm]
    exact (oddGeneratorRelations m).2.2 _
  · exact (oddGeneratorRelations m).2.2 _
  · exfalso
    apply hij
    apply Fin.ext
    have hib := i.isLt
    have hjb := j.isLt
    omega

private theorem spinorAction_skew (n m : ℕ) (v : V n) :
    (spinorAction n m v).adjoint = -spinorAction n m v := by
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  change star (B.constr ℝ (basisAction n m) v) = -B.constr ℝ (basisAction n m) v
  rw [Module.Basis.constr_apply_fintype, star_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_smul, basisAction_skew, star_trivial, smul_neg]

private theorem spinorAction_clifford (n m : ℕ) (hn : n = 2 * m ∨ n = 2 * m + 1)
    (v w : V n) :
    spinorAction n m v * spinorAction n m w + spinorAction n m w * spinorAction n m v =
      (-2 * ⟪v, w⟫_ℝ) • (1 : End m) := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  let c := spinorAction n m
  let p : V n →ₗ[ℝ] V n →ₗ[ℝ] End m := ((LinearMap.mul ℝ (End m)).compl₂ c).comp c
  let q : V n →ₗ[ℝ] V n →ₗ[ℝ] End m :=
    (-2 : ℝ) • (innerₗ (V n)).compr₂ ((LinearMap.lsmul ℝ (End m)).flip 1)
  rw [← smul_smul]
  change (p + p.flip) v w = q v w
  suffices h : p + p.flip = q by rw [h]
  apply B.toBasis.ext
  intro i
  apply B.toBasis.ext
  intro j
  change c (B i) * c (B j) + c (B j) * c (B i) =
    (-2 : ℝ) • (⟪B i, B j⟫_ℝ • (1 : End m))
  have hc (i : Fin n) : c (B i) = basisAction n m i :=
    B.toBasis.constr_basis ℝ (basisAction n m) i
  rw [hc, hc, orthonormal_iff_ite.mp B.orthonormal i j]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, one_smul, basisAction_square, neg_smul, two_smul, neg_add]
  · rw [ite_eq_right h, zero_smul, smul_zero, basisAction_anticommute n m hn h]

theorem spinModuleConstruction : SpinModuleSpec.Construction := by
  intro n m _ hn
  let spin : CliffordModule n (Spinors m) :=
    ⟨spinorAction n m, spinorAction_clifford n m hn, spinorAction_skew n m⟩
  have sq (v : V n) : spin.c v * spin.c v = algebraMap ℝ (End m) (quadraticForm n v) := by
    apply smul_right_injective (M := End m) (two_ne_zero : (2 : ℝ) ≠ 0)
    change (2 : ℝ) • (spin.c v * spin.c v) = (2 : ℝ) • algebraMap ℝ (End m) (quadraticForm n v)
    rw [two_smul ℝ (spin.c v * spin.c v), spin.clifford, quadraticForm_apply, Algebra.algebraMap_eq_smul_one,
      smul_smul, mul_neg, neg_mul]
  exact ⟨spin, rfl, CliffordAlgebra.lift (quadraticForm n) ⟨spin.c, sq⟩,
    CliffordAlgebra.lift_ι_apply spin.c sq⟩

end Geo0702.Spin
