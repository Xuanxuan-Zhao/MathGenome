import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RationalOps
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix
open LocalUniformity.RationalOpsSpec

namespace LocalUniformity.RationalOps

private theorem one_le_height (q : ℚ) : 1 ≤ height q :=
  q.pos.trans_le (le_max_right _ _)

private theorem num_le_height (q : ℚ) : q.num.natAbs ≤ height q := le_max_left _ _
private theorem den_le_height (q : ℚ) : q.den ≤ height q := le_max_right _ _

private theorem height_divInt_le {a b : ℤ} (hb : b ≠ 0) :
    height (Rat.divInt a b) ≤ max a.natAbs b.natAbs := by
  obtain ⟨c, hc, hd⟩ := Rat.num_den_mk hb (rfl : Rat.divInt a b = _)
  have hcn : 1 ≤ c.natAbs := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    exact hb (by simpa [Int.natAbs_eq_zero.mp h] using hd)
  have hn := congrArg Int.natAbs hc
  have he := congrArg Int.natAbs hd
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hn he
  exact max_le
    ((Nat.le_mul_of_pos_left _ hcn).trans (hn.symm.le.trans (le_max_left _ _)))
    ((Nat.le_mul_of_pos_left _ hcn).trans (he.symm.le.trans (le_max_right _ _)))

private theorem height_mul (a b : ℚ) : height (a*b) ≤ height a * height b := by
  have h : a*b = Rat.divInt (a.num*b.num) ((a.den : ℤ)*b.den) := by
    rw [← Rat.divInt_mul_divInt, Rat.num_divInt_den, Rat.num_divInt_den]
  rw [h]
  refine (height_divInt_le (mul_ne_zero (by exact_mod_cast a.den_ne_zero)
    (by exact_mod_cast b.den_ne_zero))).trans (max_le ?_ ?_)
  · simpa only [Int.natAbs_mul] using Nat.mul_le_mul (num_le_height a) (num_le_height b)
  · simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      Nat.mul_le_mul (den_le_height a) (den_le_height b)

private theorem height_add (a b : ℚ) : height (a+b) ≤ 2 * (height a * height b) := by
  rw [Rat.add_num_den]
  refine (height_divInt_le (mul_ne_zero (by exact_mod_cast a.den_ne_zero)
    (by exact_mod_cast b.den_ne_zero))).trans (max_le ?_ ?_)
  · refine (Int.natAbs_add_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast, two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (num_le_height a) (den_le_height b))
      (Nat.mul_le_mul (den_le_height a) (num_le_height b))
  · simp only [Int.natAbs_mul, Int.natAbs_natCast]
    calc
      a.den * b.den ≤ height a * height b :=
        Nat.mul_le_mul (den_le_height a) (den_le_height b)
      _ ≤ 2 * (height a * height b) := by omega

private theorem height_neg (a : ℚ) : height (-a) = height a := by
  simp [height]

private theorem height_inv (a : ℚ) : height a⁻¹ ≤ height a := by
  unfold height
  rw [Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_natCast]
  apply max_le
  · calc
      a.num.sign.natAbs * a.den ≤ 1 * a.den := by
        gcongr
        unfold Int.sign
        split <;> simp
      _ ≤ max a.num.natAbs a.den := by simp
  · split
    · exact a.pos.trans_le (le_max_right _ _)
    · exact le_max_left _ _

theorem arithmetic_conditional : arithmeticStatement := by
  intro a b
  refine ⟨height_mul a b, height_add a b, ?_, height_inv a⟩
  simpa [sub_eq_add_neg, height_neg] using height_add a (-b)

private theorem clear_of_dvd {D : ℕ} (a : ℚ) (hD : 0 < D) (h : a.den ∣ D) :
    ∃ z : ℤ, a = (z : ℚ) / (D : ℚ) := by
  obtain ⟨k, rfl⟩ := h
  have hk : k ≠ 0 := by
    intro hz
    simp [hz] at hD
  refine ⟨a.num * k, ?_⟩
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [mul_div_mul_right _ _ (by exact_mod_cast hk), Rat.num_div_den]

theorem commonDenominator_conditional : commonDenominatorStatement := by
  classical
  intro ι _ f M _ hf
  let D := ∏ i, (f i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (f i).pos
  refine ⟨D, Finset.prod_le_pow_card _ _ _ (fun i _ => hf i), hD, fun i => ?_⟩
  exact clear_of_dvd (f i) hD (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

private theorem height_prod_le {ι : Type} (s : Finset ι) (f : ι → ℚ)
    {M : ℕ} (hf : ∀ i ∈ s, height (f i) ≤ M) :
    height (∏ i ∈ s, f i) ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact (height_mul _ _).trans (Nat.mul_le_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem sum_fraction {ι : Type} (s : Finset ι) (f : ι → ℚ)
    {M : ℕ} (hf : ∀ i ∈ s, height (f i) ≤ M) :
    ∃ a b : ℤ, b ≠ 0 ∧ (∑ i ∈ s, f i) = Rat.divInt a b ∧
      a.natAbs ≤ s.card * M ^ s.card ∧ b.natAbs ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp [Rat.divInt_eq_div]⟩
  | @insert i s hi ih =>
    obtain ⟨a, b, hb, hab, ha, hbound⟩ :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hd : (f i).den ≤ M := (den_le_height _).trans (hf i (Finset.mem_insert_self _ _))
    have hn : (f i).num.natAbs ≤ M := (num_le_height _).trans (hf i (Finset.mem_insert_self _ _))
    have hd0 : ((f i).den : ℤ) ≠ 0 := by exact_mod_cast (f i).den_ne_zero
    refine ⟨(f i).num * b + a * (f i).den, (f i).den * b, mul_ne_zero hd0 hb, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert hi, hab, ← Rat.divInt_add_divInt _ _ hd0 hb, Rat.num_divInt_den]
    · refine (Int.natAbs_add_le _ _).trans ?_
      simp only [Int.natAbs_mul, Int.natAbs_natCast, Finset.card_insert_of_notMem hi, pow_succ']
      calc
        _ ≤ M * M ^ s.card + (s.card * M ^ s.card) * M :=
          Nat.add_le_add (Nat.mul_le_mul hn hbound) (Nat.mul_le_mul ha hd)
        _ = (s.card + 1) * (M * M ^ s.card) := by ring
    · simpa only [Int.natAbs_mul, Int.natAbs_natCast, Finset.card_insert_of_notMem hi, pow_succ']
        using Nat.mul_le_mul hd hbound

theorem sumProduct_conditional : sumProductStatement := by
  intro ι _ f M _ hf
  refine ⟨?_, height_prod_le Finset.univ f (fun i _ => hf i)⟩
  obtain ⟨a, b, hb, he, ha, hd⟩ := sum_fraction Finset.univ f (fun i _ => hf i)
  rw [he]
  refine (height_divInt_le hb).trans (max_le ?_ ?_)
  · exact ha.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  · exact hd.trans (by
      simpa [sumBound] using Nat.mul_le_mul_right (M ^ Fintype.card ι)
        (le_max_left 1 (Fintype.card ι)))

theorem matrixProduct_conditional : matrixProductStatement := by
  intro ι κ η _ A B M N hM hN hA hB i j
  rw [Matrix.mul_apply]
  exact (sumProduct_conditional (fun k => A i k * B k j) (M * N)
    (Nat.mul_pos hM hN) (fun k => (height_mul _ _).trans (Nat.mul_le_mul (hA i k) (hB k j)))).1

private theorem clear_matrix {ι κ : Type} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℚ) {M : ℕ} (_hM : 1 ≤ M) (hB : MatrixBounded M B) :
    ∃ (D : ℕ) (C : Matrix ι κ ℤ),
      0 < D ∧ D ≤ M ^ (Fintype.card ι * Fintype.card κ) ∧
      C.map ((↑) : ℤ → ℚ) = (D : ℚ) • B ∧
      ∀ i j, (C i j).natAbs ≤ M ^ (Fintype.card ι * Fintype.card κ + 1) := by
  classical
  let D := ∏ ij : ι × κ, (B ij.1 ij.2).den
  have hD : 0 < D := Finset.prod_pos fun ij _ => (B ij.1 ij.2).pos
  have hDM : D ≤ M ^ (Fintype.card ι * Fintype.card κ) := by
    simpa using Finset.prod_le_pow_card Finset.univ (fun ij : ι × κ => (B ij.1 ij.2).den) M
      (fun ij _ => (den_le_height _).trans (hB ij.1 ij.2))
  have hdvd (i : ι) (j : κ) : (B i j).den ∣ D :=
    Finset.dvd_prod_of_mem (fun ij : ι × κ => (B ij.1 ij.2).den) (Finset.mem_univ (i,j))
  choose k hk using hdvd
  let C : Matrix ι κ ℤ := Matrix.of fun i j => (B i j).num * k i j
  refine ⟨D, C, hD, hDM, ?_, ?_⟩
  · ext i j
    change (((B i j).num * (k i j : ℤ) : ℤ) : ℚ) = (D : ℚ) * B i j
    have hq : B i j * ((B i j).den : ℚ) = (B i j).num :=
      (eq_div_iff (by positivity)).mp (Rat.num_div_den _).symm
    have hkq : (D : ℚ) = (B i j).den * (k i j : ℚ) := by exact_mod_cast hk i j
    rw [Int.cast_mul, Int.cast_natCast, hkq, ← hq]
    ring
  · intro i j
    change ((B i j).num * (k i j : ℤ)).natAbs ≤ _
    rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ']
    have hkD : k i j ≤ D := by
      rw [hk i j]
      exact Nat.le_mul_of_pos_left _ (B i j).pos
    exact Nat.mul_le_mul ((num_le_height _).trans (hB i j)) (hkD.trans hDM)

private theorem int_det_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (U : ℕ) (hC : ∀ i j, (C i j).natAbs ≤ U) :
    C.det.natAbs ≤ (Fintype.card ι).factorial * U ^ Fintype.card ι := by
  classical
  have h : |C.det| ≤ ((Fintype.card ι).factorial : ℤ) * (U : ℤ) ^ Fintype.card ι := by
    rw [Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _p : Equiv.Perm ι, (U : ℤ) ^ Fintype.card ι := by
        apply Finset.sum_le_sum
        intro p _
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
        simp_rw [← Int.natCast_natAbs]
        exact_mod_cast (Finset.prod_le_pow_card Finset.univ (fun i => (C (p i) i).natAbs) U
          (fun i _ => hC (p i) i))
      _ = _ := by simp [Fintype.card_perm]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem determinant_conditional : determinantStatement := by
  intro ι _ _ B M hM hB
  obtain ⟨D, C, hD, hDM, hCB, hC⟩ := clear_matrix B hM hB
  have he : (C.det : ℚ) = (D : ℚ) ^ Fintype.card ι * B.det := by
    change (Int.castRingHom ℚ) C.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    change (C.map ((↑) : ℤ → ℚ)).det = _
    rw [hCB, Matrix.det_smul]
  have hb : B.det = Rat.divInt C.det ((D : ℤ) ^ Fintype.card ι) := by
    rw [Rat.divInt_eq_div, Int.cast_pow, Int.cast_natCast, eq_div_iff (by positivity)]
    simpa [mul_comm] using he.symm
  rw [hb]
  apply (height_divInt_le (by positivity)).trans
  refine max_le (int_det_bound C _ hC) ?_
  simp only [Int.natAbs_pow, Int.natAbs_natCast, detBound]
  calc
    _ ≤ (M ^ (Fintype.card ι * Fintype.card ι + 1)) ^ Fintype.card ι := by
      gcongr
      exact hDM.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

theorem inverse_conditional : inverseStatement := by
  intro ι _ _ B M hM hB hdet i j
  obtain ⟨D, C, hD, hDM, hCB, hC⟩ := clear_matrix B hM hB
  let Cq := C.map ((↑) : ℤ → ℚ)
  have hd : (C.det : ℚ) = Cq.det := RingHom.map_det (Int.castRingHom ℚ) C
  have hCdet : C.det ≠ 0 := by
    have hc : Cq.det ≠ 0 := by
      change (C.map ((↑) : ℤ → ℚ)).det ≠ 0
      rw [hCB, Matrix.det_smul]
      exact mul_ne_zero (by positivity) hdet
    exact_mod_cast (hd ▸ hc)
  have hentry : B⁻¹ i j =
      Rat.divInt ((D : ℤ) * (C.updateRow j (Pi.single i 1)).det) C.det := by
    let : Invertible (D : ℚ) := invertibleOfNonzero (by positivity)
    have hInv : B⁻¹ = (D : ℚ) • Cq⁻¹ := by
      change B⁻¹ = (D : ℚ) • (C.map ((↑) : ℤ → ℚ))⁻¹
      rw [hCB, Matrix.inv_smul B (D : ℚ) (isUnit_iff_ne_zero.mpr hdet), smul_smul,
        mul_invOf_self, one_smul]
    rw [hInv, Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr (hd ▸ (by exact_mod_cast hCdet))),
      Matrix.smul_apply, Matrix.smul_apply, Matrix.adjugate_apply, Rat.divInt_eq_div]
    have hu : (Cq.updateRow j (Pi.single i 1)) =
        (Int.castRingHom ℚ).mapMatrix (C.updateRow j (Pi.single i 1)) := by
      ext x y
      by_cases hx : x = j <;> by_cases hy : y = i <;>
        simp [Cq, Matrix.updateRow_apply, hx, hy]
    rw [hu, ← RingHom.map_det]
    simp [Units.val_inv_eq_inv_val, smul_eq_mul, div_eq_mul_inv, ← hd]
    ring
  rw [hentry]
  apply (height_divInt_le hCdet).trans
  have hU : 1 ≤ M ^ (Fintype.card ι * Fintype.card ι + 1) :=
    Nat.one_le_pow _ _ (by omega)
  refine max_le ?_ ?_
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine Nat.mul_le_mul hDM (int_det_bound _ _ (fun x y => ?_))
    by_cases hx : x = j
    · subst x
      by_cases hy : y = i <;> simp [Matrix.updateRow_apply, hy, hU]
    · simpa [Matrix.updateRow_apply, hx] using hC x y
  · exact (int_det_bound _ _ hC).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem select_columns {ι κ : Type} [Fintype κ] (A : Matrix ι κ ℚ) :
    ∃ (r : ℕ) (j : Fin r ↪ κ), r ≤ Fintype.card κ ∧
      LinearIndependent ℚ (A.col ∘ j) ∧
      LinearMap.range (A.submatrix id j).mulVecLin = LinearMap.range A.mulVecLin := by
  obtain ⟨σ, f, hf, hs, hi⟩ := exists_linearIndependent' ℚ A.col
  let : Finite σ := Finite.of_injective f hf
  classical
  let : Fintype σ := Fintype.ofFinite σ
  let e := (Fintype.equivFin σ).symm
  let j : Fin (Fintype.card σ) ↪ κ := e.toEmbedding.trans ⟨f, hf⟩
  refine ⟨Fintype.card σ, j, Fintype.card_le_of_injective f hf, ?_, ?_⟩
  · exact hi.comp e e.injective
  · rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    change Submodule.span ℚ (Set.range ((A.col ∘ f) ∘ e)) = _
    rwa [Set.range_comp, e.surjective.range_eq, Set.image_univ]

theorem imageBasis_conditional : imageBasisStatement := by
  intro ι κ _ A M hA
  obtain ⟨r, j, hr, hj, hs⟩ := select_columns A
  refine ⟨r, j, hr, hj, ?_, fun i k => hA i (j k)⟩
  change Submodule.span ℚ (Set.range (A.submatrix id j).col) = _
  rwa [← Matrix.range_mulVecLin]

private theorem inverseBound_mono_size {a b M : ℕ} (hab : a ≤ b) (hM : 1 ≤ M) :
    inverseBound a M ≤ inverseBound b M := by
  have h0 : 0 < M := by omega
  have hab2 : a * a ≤ b * b := Nat.mul_le_mul hab hab
  have hpow : M ^ (a * a + 1) ≤ M ^ (b * b + 1) :=
    Nat.pow_le_pow_right h0 (Nat.add_le_add_right hab2 1)
  unfold inverseBound detBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_right h0 hab2)
    (Nat.mul_le_mul (Nat.factorial_le hab)
      ((Nat.pow_le_pow_left hpow _).trans (Nat.pow_le_pow_right (by positivity) hab)))

private theorem leftInverse_of_columns {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℚ) {M : ℕ} (hM : 1 ≤ M) (hA : MatrixBounded M A)
    (hli : LinearIndependent ℚ A.col) :
    ∃ W : Matrix κ ι ℚ, W * A = 1 ∧ MatrixBounded (inverseBound (Fintype.card κ) M) W := by
  classical
  obtain ⟨r, j, _, hj, hs⟩ := select_columns Aᵀ
  let B : Matrix (Fin r) κ ℚ := A.submatrix j id
  have h1 : B.rank = r := by
    simpa [B, Matrix.row, Matrix.col, Function.comp_def] using
      (show LinearIndependent ℚ B.row from hj).rank_matrix
  have h2 : B.rank = A.rank := by
    rw [← Matrix.rank_transpose B, ← Matrix.rank_transpose A]
    exact congrArg (fun s : Submodule ℚ (κ → ℚ) => Module.finrank ℚ s) hs
  have h3 : A.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_cols, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  have he : Fintype.card (Fin r) = Fintype.card κ := by simp [← h3, ← h2, h1]
  let e : κ ≃ Fin r := Fintype.equivOfCardEq he.symm
  let j' : κ ↪ ι := e.toEmbedding.trans j
  let C : Matrix κ κ ℚ := A.submatrix j' id
  have hC : C.det ≠ 0 := by
    have hi : LinearIndependent ℚ C.row := (show LinearIndependent ℚ B.row from hj).comp e e.injective
    exact isUnit_iff_ne_zero.mp (C.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_row_iff_isUnit.mp hi))
  let R : Matrix κ ι ℚ := (1 : Matrix ι ι ℚ).submatrix j' id
  let W := C⁻¹ * R
  have hCA : R * A = C := by
    simpa [R, C] using Matrix.one_submatrix_mul j' (Equiv.refl ι) A
  refine ⟨W, ?_, ?_⟩
  · change (C⁻¹ * R) * A = 1
    rw [Matrix.mul_assoc, hCA, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC)]
  · intro i j₀
    by_cases hj₀ : j₀ ∈ Set.range j'
    · obtain ⟨k, rfl⟩ := hj₀
      have h : W i (j' k) = C⁻¹ i k := by
        simp [W, R, Matrix.mul_apply, Matrix.one_apply, j'.injective.eq_iff]
      rw [h]
      exact inverse_conditional C M hM (fun x y => hA (j' x) y) hC i k
    · have hz (k : κ) : j' k ≠ j₀ := fun hk => hj₀ ⟨k, hk⟩
      simp [W, R, Matrix.mul_apply, hz, height]
      exact (Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.factorial_pos _) (by positivity)))

theorem section_conditional : sectionStatement := by
  classical
  intro ι κ _ _ A M hM hA
  obtain ⟨r, j, hr, hj, hs⟩ := select_columns A
  let C := A.submatrix id j
  obtain ⟨W, hW, hheight⟩ := leftInverse_of_columns C hM (fun i k => hA i (j k)) hj
  let E : Matrix κ (Fin r) ℚ := (1 : Matrix κ κ ℚ).submatrix id j
  have hE : A * E = C := by
    simpa [E, C] using Matrix.mul_submatrix_one (Equiv.refl κ) j A
  let S := E * W
  have hfix : C * W * A = A := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hmem : A *ᵥ x ∈ LinearMap.range C.mulVecLin := by rw [hs]; exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hmem
    change C *ᵥ y = A *ᵥ x at hy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy,
      Matrix.mulVec_mulVec y W C, hW, Matrix.one_mulVec]
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i k
    have hb := inverseBound_mono_size hr hM
    simp only [Fintype.card_fin] at hheight
    by_cases hi : i ∈ Set.range j
    · obtain ⟨a, rfl⟩ := hi
      have he : S (j a) k = W a k := by
        simp [S, E, Matrix.mul_apply, Matrix.one_apply, j.injective.eq_iff]
      exact he ▸ (hheight a k).trans hb
    · have hz (a : Fin r) : i ≠ j a := fun h => hi ⟨a, h.symm⟩
      simp [S, E, Matrix.mul_apply, hz, height]
      exact Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.factorial_pos _) (by positivity))
  · change A * (E * W) * A = A
    rw [← Matrix.mul_assoc A E W, hE, hfix]
  · change (E * W) * A * (E * W) = E * W
    calc
      _ = E * ((W * (A * E)) * W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE, hW, Matrix.one_mul]

private theorem one_le_inverseBound (n : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ inverseBound n M := by
  unfold inverseBound detBound
  have : 0 < M := by omega
  exact Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.factorial_pos _) (by positivity))

private theorem one_le_sumBound (n : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ sumBound n M :=
  Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (Nat.pow_pos hM)

private theorem projection_bound {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (B : Matrix κ ι ℚ) (C : Matrix ι κ ℚ) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hB : MatrixBounded M B) (hC : MatrixBounded N C) :
    MatrixBounded (projectionBound (Fintype.card ι) M N) (1 - B * C) := by
  intro i j
  have h : height ((1 : Matrix κ κ ℚ) i j) ≤ 1 := by
    by_cases he : i = j <;> simp [Matrix.one_apply, he, height]
  exact (arithmetic_conditional _ _).2.2.1.trans (by
    simpa [projectionBound] using Nat.mul_le_mul_left 2
      (Nat.mul_le_mul h (matrixProduct_conditional B C M N hM hN hB hC i j)))

theorem kernelBasis_conditional : kernelBasisStatement := by
  classical
  intro ι κ _ _ A M hM hA
  obtain ⟨S, hS, hAS, _⟩ := section_conditional A M hM hA
  let P : Matrix κ κ ℚ := 1 - S * A
  obtain ⟨r, j, hr, hj, hrange⟩ := select_columns P
  have hN := one_le_inverseBound (Fintype.card κ) hM
  have hP := projection_bound S A hN hM hS hA
  simp only [projectionBound, mul_comm (inverseBound (Fintype.card κ) M) M] at hP
  refine ⟨r, P.submatrix id j, hr, hj, hrange.trans ?_, fun i k => hP i (j k)⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change A *ᵥ (P *ᵥ y) = 0
    rw [Matrix.mulVec_mulVec, show A * P = 0 by
      rw [show P = 1 - S * A from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAS,
        sub_self], Matrix.zero_mulVec]
  · intro hx
    change A *ᵥ x = 0 at hx
    refine ⟨x, ?_⟩
    change P *ᵥ x = x
    rw [show P = 1 - S * A from rfl, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, sub_zero]

theorem intersection_conditional : intersectionStatement := by
  classical
  intro ι κ η _ _ _ A M hM hA
  let T : Matrix (η × ι) κ ℚ := Matrix.of fun a j => A a.1 a.2 j
  obtain ⟨r, K, hr, hk, hkr, hb⟩ := kernelBasis_conditional T M hM (fun a j => hA a.1 a.2 j)
  refine ⟨r, K, hr, hk, hkr.trans ?_, hb⟩
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h a
    funext i
    exact congrFun h (a,i)
  · intro h
    funext a
    exact congrFun (h a.1) a.2

theorem quotient_conditional : quotientStatement := by
  classical
  intro ι κ _ _ A M hM hA
  obtain ⟨S, hS, hAS, _⟩ := section_conditional A M hM hA
  let P : Matrix ι ι ℚ := 1 - A * S
  let N := projectionBound (Fintype.card κ) M (inverseBound (Fintype.card κ) M)
  have hIN := one_le_inverseBound (Fintype.card κ) hM
  have hN : 1 ≤ N := Nat.mul_pos (by decide) (one_le_sumBound _ (Nat.mul_pos hM hIN))
  have hP : MatrixBounded N P := projection_bound A S hM hIN hA hS
  obtain ⟨r, j, hr, hj, hrange⟩ := select_columns P
  let L := P.submatrix id j
  have hL : MatrixBounded N L := fun i k => hP i (j k)
  obtain ⟨W, hW, hBW⟩ := leftInverse_of_columns L hN hL hj
  have hAW : P * A = 0 := by
    change (1 - A * S) * A = 0
    rw [Matrix.sub_mul, Matrix.one_mul, hAS, sub_self]
  have hPP : P * P = P := by
    change P * (1 - A * S) = P
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAW, Matrix.zero_mul, sub_zero]
  have hPL : P * L = L := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hx : L *ᵥ x ∈ LinearMap.range P.mulVecLin := by rw [← hrange]; exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    change P *ᵥ y = L *ᵥ x at hy
    rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, hPP]
  refine ⟨r, W * P, L, hr, by rw [Matrix.mul_assoc, hPL, hW], ?_, ?_, hL⟩
  · ext x
    constructor
    · intro hx
      change (W * P) *ᵥ x = 0 at hx
      have hx' : P *ᵥ x ∈ LinearMap.range L.mulVecLin := by rw [hrange]; exact ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hx'
      change L *ᵥ y = P *ᵥ x at hy
      rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec] at hx
      have hz : P *ᵥ x = 0 := by rw [← hy, hx, Matrix.mulVec_zero]
      change (1 - A * S) *ᵥ x = 0 at hz
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at hz
      exact ⟨S *ᵥ x, hz.symm⟩
    · rintro ⟨y, rfl⟩
      change (W * P) *ᵥ (A *ᵥ y) = 0
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hAW, Matrix.mul_zero, Matrix.zero_mulVec]
  · rw [mul_comm N]
    exact matrixProduct_conditional W P _ _ (one_le_inverseBound _ hN) hN
      (by simpa only [Fintype.card_fin] using hBW) hP

theorem realSize_conditional : realSizeStatement := by
  classical
  intro ι κ _ _ A M hA x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, (A i j : ℝ) * x j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖(A i j : ℝ) * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : κ, (M : ℝ) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      apply mul_le_mul _ (norm_le_pi_norm x j) (norm_nonneg _) (by positivity)
      have hn : ((A i j).num.natAbs : ℝ) ≤ M := by
        exact_mod_cast (num_le_height _).trans (hA i j)
      have hd : (1 : ℝ) ≤ (A i j).den := by exact_mod_cast (A i j).pos
      have he := congrArg ((↑) : ℚ → ℝ) (Rat.num_div_den (A i j))
      push_cast at he
      rw [← he, Real.norm_eq_abs, abs_div, ← Int.cast_abs, ← Int.natCast_natAbs,
        Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((A i j).den : ℝ))]
      exact (div_le_self (by positivity) hd).trans hn
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem count_conditional : countStatement := by
  intro ι _ M
  let enc (f : {f : ι → ℚ // Bounded M f}) (i : ι) : Fin (2 * M + 1) × Fin M :=
    have hn := (num_le_height (f.val i)).trans (f.property i)
    have hd := (den_le_height (f.val i)).trans (f.property i)
    ⟨⟨((f.val i).num + M).toNat, by omega⟩, ⟨(f.val i).den - 1, by
      have := (f.val i).pos
      omega⟩⟩
  refine ⟨⟨enc, ?_⟩⟩
  intro f g he
  apply Subtype.ext
  funext i
  have hn := (num_le_height (f.val i)).trans (f.property i)
  have hm := (num_le_height (g.val i)).trans (g.property i)
  have hfp := (f.val i).pos
  have hgp := (g.val i).pos
  have h₁ : ((f.val i).num + M).toNat = ((g.val i).num + M).toNat :=
    congrArg (fun z => (z i).1.val) he
  have h₂ : (f.val i).den - 1 = (g.val i).den - 1 :=
    congrArg (fun z => (z i).2.val) he
  have hn' : (f.val i).num = (g.val i).num := by omega
  have hd' : (f.val i).den = (g.val i).den := by omega
  exact Rat.ext hn' hd'

private theorem extend_independent {V : Type} [AddCommGroup V] [Module ℚ V]
    {s t : Set V} (hs : LinearIndepOn ℚ id s) (hst : s ⊆ Submodule.span ℚ t) :
    ∃ u : Set V, s ⊆ u ∧ u ⊆ s ∪ t ∧
      Submodule.span ℚ u = Submodule.span ℚ t ∧ LinearIndepOn ℚ id u := by
  obtain ⟨u, hu, hsu, hspan, hi⟩ :=
    exists_linearIndepOn_id_extension hs (Set.subset_union_left : s ⊆ s ∪ t)
  exact ⟨u, hsu, hu, le_antisymm
    (Submodule.span_le.mpr (hu.trans (Set.union_subset hst Submodule.subset_span)))
    (Submodule.span_le.mpr (Set.subset_union_right.trans hspan)), hi⟩

private theorem bounded_flag {ι : Type} (l M : ℕ) (s : ℕ → Set (ι → ℚ))
    (hb : ∀ k ≤ l, ∀ v ∈ s k, Bounded M v)
    (hs : Monotone (fun k => Submodule.span ℚ (s k))) :
    ∃ u : ℕ → Set (ι → ℚ), Monotone u ∧
      ∀ k ≤ l, (∀ v ∈ u k, Bounded M v) ∧
        Submodule.span ℚ (u k) = Submodule.span ℚ (s k) ∧ LinearIndepOn ℚ id (u k) := by
  induction l with
  | zero =>
    obtain ⟨t, ht, hspan, hi⟩ := exists_linearIndependent ℚ (s 0)
    exact ⟨fun _ => t, fun _ _ _ => le_rfl, fun k hk => by
      have : k = 0 := by omega
      subst k
      exact ⟨fun v hv => hb 0 le_rfl v (ht hv), hspan, hi⟩⟩
  | succ l ih =>
    obtain ⟨u, hmono, hu⟩ := ih (fun k hk => hb k (by omega))
    obtain ⟨t, hut, ht, hspan, hi⟩ := extend_independent (hu l le_rfl).2.2 (by
      intro x hx
      apply hs (Nat.le_succ l)
      change x ∈ Submodule.span ℚ (s l)
      rw [← (hu l le_rfl).2.1]
      exact Submodule.subset_span hx)
    refine ⟨fun k => if k ≤ l then u k else t, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j ≤ l
      · simpa [hj, hij.trans hj] using hmono hij
      · by_cases hi' : i ≤ l
        · simpa [hi', hj] using (hmono hi').trans hut
        · simp [hj, hi']
    · intro k hk
      by_cases hk' : k ≤ l
      · simpa [hk'] using hu k hk'
      · have he : k = l + 1 := by omega
        subst k
        simp only [Nat.not_succ_le_self, ite_false]
        refine ⟨fun v hv => ?_, hspan, hi⟩
        rcases ht hv with hv' | hv'
        · exact (hu l le_rfl).1 v hv'
        · exact hb (l + 1) le_rfl v hv'

theorem adaptedBasis_conditional : adaptedBasisStatement := by
  classical
  intro ι _ l M s hM hb hs
  obtain ⟨u, hmono, hu⟩ := bounded_flag l M s hb hs
  let std := Pi.basisFun ℚ ι
  obtain ⟨t, hut, ht, hspan, hi⟩ := extend_independent (hu l le_rfl).2.2
    (t := Set.range std) (by rw [std.span_eq]; exact Set.subset_univ _)
  let b' : Module.Basis t ℚ (ι → ℚ) := Module.Basis.mk hi (by
    change ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : t → ι → ℚ))
    rw [Subtype.range_coe, hspan, std.span_eq])
  have : Finite t := Module.Finite.finite_basis b'
  let : Fintype t := Fintype.ofFinite t
  have he : Fintype.card ι = Fintype.card t :=
    (Module.finrank_eq_card_basis std).symm.trans (Module.finrank_eq_card_basis b')
  let e : ι ≃ t := Fintype.equivOfCardEq he
  let b := b'.reindex e.symm
  have hbe (j : ι) : b j = (e j).val := by simp [b, b']
  let I (k : ℕ) := {j | b j ∈ u k}
  refine ⟨b, I, ?_, fun _ _ hij _ hj => hmono hij hj, ?_⟩
  · intro j
    rw [hbe]
    rcases ht (e j).property with hj | hj
    · exact (hu l le_rfl).1 _ hj
    · obtain ⟨a, ha⟩ := hj
      rw [← ha, Pi.basisFun_apply]
      intro i
      by_cases hi' : i = a <;> simpa [Pi.single_apply, hi', height] using hM
  · intro k hk
    have hI : b '' (I k) = u k := by
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hx
        have hxt : x ∈ t := hut (hmono hk hx)
        refine ⟨e.symm ⟨x, hxt⟩, ?_, ?_⟩
        · change b (e.symm ⟨x, hxt⟩) ∈ u k
          simpa [hbe] using hx
        · simp [hbe]
    rw [hI, (hu k hk).2.1]

theorem intersectionOfImages_conditional : intersectionOfImagesStatement := by
  classical
  intro ι κ η _ _ _ A M hM hA
  choose S hS hAS using fun a => section_conditional (A a) M hM (hA a)
  let P (a : η) : Matrix ι ι ℚ := 1 - A a * S a
  let N := projectionBound (Fintype.card κ) M (inverseBound (Fintype.card κ) M)
  have hInv := one_le_inverseBound (Fintype.card κ) hM
  have hN : 1 ≤ N := Nat.mul_pos (by decide) (one_le_sumBound _ (Nat.mul_pos hM hInv))
  have hp (a : η) : MatrixBounded N (P a) := projection_bound _ _ hM hInv (hA a) (hS a)
  have hk (a : η) : LinearMap.ker (P a).mulVecLin = LinearMap.range (A a).mulVecLin := by
    ext x
    constructor
    · intro hx
      change (1 - A a * S a) *ᵥ x = 0 at hx
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at hx
      exact ⟨S a *ᵥ x, hx.symm⟩
    · rintro ⟨y, rfl⟩
      change (1 - A a * S a) *ᵥ (A a *ᵥ y) = 0
      rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, (hAS a).1, sub_self, Matrix.zero_mulVec]
  obtain ⟨r, K, hr, hi, hspan, hheight⟩ := intersection_conditional P N hN hp
  simp_rw [hk] at hspan
  exact ⟨r, K, hr, hi, hspan, hheight⟩

theorem growth_conditional : growthStatement := by
  intro d B e n he hB hd hn
  unfold BoundsAt
  have hB0 : 0 < B := by omega
  have hM : 1 ≤ B ^ e := Nat.one_le_pow _ _ hB0
  have hmax : max 1 n ≤ B := max_le (by omega) (hn.trans hd)
  have hnn : n * n ≤ d * d := Nat.mul_le_mul hn hn
  have hfact : n.factorial ≤ B ^ d := calc
    _ ≤ n ^ n := Nat.factorial_le_pow _
    _ ≤ B ^ n := Nat.pow_le_pow_left (hn.trans hd) _
    _ ≤ _ := Nat.pow_le_pow_right hB0 hn
  have hsum : sumBound n (B ^ e * B ^ e) ≤ B ^ (1 + 2 * e * d) := by
    unfold sumBound
    rw [← pow_add, ← pow_mul, two_mul, pow_add B 1, pow_one]
    exact Nat.mul_le_mul hmax (Nat.pow_le_pow_right hB0 (Nat.mul_le_mul_left _ hn))
  have hdet : detBound n (B ^ e) ≤ B ^ detExponent d e := by
    rw [detBound, detExponent, pow_add B d]
    refine Nat.mul_le_mul hfact ?_
    simp only [← pow_mul]
    apply Nat.pow_le_pow_right hB0
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right hnn 1) hn)
  have hinv : inverseBound n (B ^ e) ≤ B ^ (d * d * e + detExponent d e) := by
    rw [inverseBound, pow_add, ← pow_mul, mul_comm (d*d) e]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hB0 (Nat.mul_le_mul_left _ hnn)) hdet
  have hproj : projectionBound n (B ^ e) (B ^ e) ≤ B ^ (2 + 2 * e * d) := by
    unfold projectionBound
    rw [show 2 + 2 * e * d = 1 + (1 + 2 * e * d) by omega, pow_add, pow_one]
    exact Nat.mul_le_mul hB hsum
  have hcount : ((2 * B ^ e + 1) * B ^ e) ^ n ≤ B ^ ((2 + 2 * e) * d) := by
    have h4 : 3 ≤ B ^ 2 := by nlinarith
    have hsize : 2 * B ^ e + 1 ≤ B ^ 2 * B ^ e := calc
      _ ≤ 3 * B ^ e := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ h4
    calc
      _ ≤ ((B ^ 2 * B ^ e) * B ^ e) ^ n := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hsize) _
      _ = B ^ ((2 + 2 * e) * n) := by simp only [← pow_add, ← pow_mul]; congr 2; omega
      _ ≤ _ := Nat.pow_le_pow_right hB0 (Nat.mul_le_mul_left _ hn)
  refine ⟨Nat.pow_le_pow_right hB0 ?_, ?_, hsum.trans (Nat.pow_le_pow_right hB0 ?_),
    hdet.trans (Nat.pow_le_pow_right hB0 ?_), hinv.trans (Nat.pow_le_pow_right hB0 ?_),
    hproj.trans (Nat.pow_le_pow_right hB0 ?_), hcount.trans (Nat.pow_le_pow_right hB0 ?_)⟩
  · unfold operationExponent
    omega
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right hB0
    have h := Nat.mul_le_mul_left e hnn
    rw [mul_comm e (d * d)] at h
    unfold operationExponent
    omega
  all_goals unfold operationExponent; omega

theorem exponentialBudget_conditional : exponentialBudgetStatement := by
  intro d M e hM
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hd : 0 < (d : ℝ) + 2 := by positivity
  apply Real.le_exp_of_log_le
  push_cast
  rw [Real.log_pow, Real.log_mul hd.ne' (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ := Real.log_le_sub_one_of_pos hd
  have h₂ : Real.log (M : ℝ) ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

private theorem operationExponent_le (d e : ℕ) (he : 1 ≤ e) :
    operationExponent d e ≤ e * (d + 2) ^ 3 := by
  calc
    _ = e * (d ^ 3 + 2 * d ^ 2 + 7 * d + 1) + (3 * d + 3) := by
      unfold operationExponent detExponent
      ring
    _ ≤ e * (d ^ 3 + 2 * d ^ 2 + 7 * d + 1) + e * (3 * d + 3) := by
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ he) _
    _ = e * (d ^ 3 + 6 * d ^ 2 + 12 * d + 8) - e * (4 * d ^ 2 + 2 * d + 4) := by
      apply Nat.eq_sub_of_add_eq
      ring
    _ ≤ e * (d + 2) ^ 3 := by
      have h : e * (d ^ 3 + 6 * d ^ 2 + 12 * d + 8) = e * (d + 2) ^ 3 := by ring
      rw [h]
      exact Nat.sub_le _ _

theorem iteratedGrowth_conditional : iteratedGrowthStatement := by
  intro d M k n hM hn
  let B := (d + 2) * M
  let e := (d + 2) ^ (3 * k)
  have hb : d + 2 ≤ B := Nat.le_mul_of_pos_right _ hM
  have hB : 2 ≤ B := by omega
  have he : 1 ≤ e := by change 0 < (d+2) ^ (3*k); positivity
  have H : B ^ operationExponent d e ≤ iteratedBudget d M (k+1) := by
    change B ^ operationExponent d e ≤ B ^ ((d+2) ^ (3*(k+1)))
    rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add]
    exact Nat.pow_le_pow_right (by omega) (operationExponent_le d e he)
  obtain ⟨ha, hb', hc, hd, hf, hg, hh⟩ := growth_conditional d B e n he hB (by omega) hn
  refine ⟨⟨ha.trans H, hb'.trans H, hc.trans H, hd.trans H, hf.trans H, hg.trans H,
      hh.trans H⟩, ?_⟩
  refine (exponentialBudget_conditional d M e hM).trans (Real.exp_le_exp.mpr ?_)
  let T := (d : ℝ) + 2 + Real.log (2 * (M : ℝ))
  have hlog : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith)
  have hT : (d : ℝ) + 2 ≤ T := le_add_of_nonneg_right hlog
  have heT : (e : ℝ) ≤ T ^ (3*k) := by
    dsimp [e]
    push_cast
    gcongr
  exact (mul_le_mul heT (by dsimp [T]; linarith)
    (by positivity) (by positivity)).trans_eq (pow_succ T (3*k)).symm

theorem unboundedNumerators_conditional : unboundedNumeratorsStatement := by
  intro M
  exact ⟨((M + 1 : ℕ) : ℚ), by simp only [Rat.den_natCast, Rat.num_natCast, Int.natAbs_natCast,
    Nat.lt_succ_self, and_self]⟩

end LocalUniformity.RationalOps

theorem _root_.«LocalUniformity».«RationalOps».«adaptedBasis» : _root_.«LocalUniformity».«RationalOpsSpec».«adaptedBasisStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«adaptedBasis_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«arithmetic» : _root_.«LocalUniformity».«RationalOpsSpec».«arithmeticStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«arithmetic_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«commonDenominator» : _root_.«LocalUniformity».«RationalOpsSpec».«commonDenominatorStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«commonDenominator_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«count» : _root_.«LocalUniformity».«RationalOpsSpec».«countStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«count_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«determinant» : _root_.«LocalUniformity».«RationalOpsSpec».«determinantStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«determinant_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«exponentialBudget» : _root_.«LocalUniformity».«RationalOpsSpec».«exponentialBudgetStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«exponentialBudget_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«growth» : _root_.«LocalUniformity».«RationalOpsSpec».«growthStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«growth_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«imageBasis» : _root_.«LocalUniformity».«RationalOpsSpec».«imageBasisStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«imageBasis_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«intersection» : _root_.«LocalUniformity».«RationalOpsSpec».«intersectionStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«intersection_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«intersectionOfImages» : _root_.«LocalUniformity».«RationalOpsSpec».«intersectionOfImagesStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«intersectionOfImages_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«inverse» : _root_.«LocalUniformity».«RationalOpsSpec».«inverseStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«inverse_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«iteratedGrowth» : _root_.«LocalUniformity».«RationalOpsSpec».«iteratedGrowthStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«iteratedGrowth_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«kernelBasis» : _root_.«LocalUniformity».«RationalOpsSpec».«kernelBasisStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«kernelBasis_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«matrixProduct» : _root_.«LocalUniformity».«RationalOpsSpec».«matrixProductStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«matrixProduct_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«quotient» : _root_.«LocalUniformity».«RationalOpsSpec».«quotientStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«quotient_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«realSize» : _root_.«LocalUniformity».«RationalOpsSpec».«realSizeStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«realSize_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«section» : _root_.«LocalUniformity».«RationalOpsSpec».«sectionStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«section_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«sumProduct» : _root_.«LocalUniformity».«RationalOpsSpec».«sumProductStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«sumProduct_conditional»
theorem _root_.«LocalUniformity».«RationalOps».«unboundedNumerators» : _root_.«LocalUniformity».«RationalOpsSpec».«unboundedNumeratorsStatement» :=
  @_root_.«LocalUniformity».«RationalOps».«unboundedNumerators_conditional»
