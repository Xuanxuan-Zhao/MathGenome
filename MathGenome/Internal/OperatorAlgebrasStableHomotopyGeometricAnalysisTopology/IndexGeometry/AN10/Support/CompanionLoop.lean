import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CompanionLoop

noncomputable section
namespace IndexGeometry.AN10.CompanionLoop
open Specs.IndexGeometry.AN10.CompanionLoop Specs.IndexGeometry.AN10.BasedLoop Matrix
open scoped Matrix.Norms.Operator
universe u
variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] {n d : ℕ}

private def B (A : Type u) [NormedRing A] (n d : ℕ) (z : ℂ) [NormedAlgebra ℂ A] :
    Blocks A n d :=
  Matrix.of fun i j => Fin.cases ((1 : Blocks A n d) 0 j)
    (fun k => (1 : Blocks A n d) k.succ j - z • (1 : Blocks A n d) k.castSucc j) i

private def R (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n d : ℕ) (z : ℂ) :
    Blocks A n d :=
  Matrix.of fun i j => if j.val ≤ i.val then (z ^ (i.val-j.val)) • (1 : Mat A n) else 0

private lemma Bmul (X : Blocks A n d) (z : ℂ) (i : Fin d) (j : Fin (d+1)) :
    (B A n d z * X) i.succ j = X i.succ j - z • X i.castSucc j := by
  rw [Matrix.mul_apply]
  simp only [B, of_apply, Fin.cases_succ, sub_mul, smul_mul_assoc,
    Finset.sum_sub_distrib, ← Finset.smul_sum, ← Matrix.mul_apply, one_mul]

private lemma Bzero (X : Blocks A n d) (z : ℂ) (j : Fin (d+1)) :
    (B A n d z * X) 0 j = X 0 j := by
  rw [Matrix.mul_apply]
  simp only [B, of_apply, Fin.cases_zero, ← Matrix.mul_apply, one_mul]

private lemma BR (z : ℂ) : B A n d z * R A n d z = 1 := by
  apply Matrix.ext
  intro i j
  cases i using Fin.cases with
  | zero =>
    rw [Bzero]
    simp [R, Matrix.one_apply, eq_comm]
  | succ i =>
    rw [Bmul]
    simp only [R, of_apply, Fin.val_succ, Fin.val_castSucc, Matrix.one_apply]
    have hv := Fin.val_succ i
    by_cases h : j.val ≤ i.val
    · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right (by omega), show i.val + 1 - j.val =
        i.val - j.val + 1 by omega, pow_succ', mul_smul, sub_self]
    · by_cases he : i.succ = j
      · subst j
        simp
      · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right he, smul_zero, sub_zero]

private lemma RB (z : ℂ) : R A n d z * B A n d z = 1 := by
  have h : B A n d z * (R A n d z * B A n d z) = B A n d z * 1 := by
    rw [← mul_assoc, BR, one_mul, mul_one]
  apply Matrix.ext
  intro i j
  induction i using Fin.induction with
  | zero => simpa only [Bzero] using Matrix.ext_iff.mpr h 0 j
  | succ i ih =>
    have e := Matrix.ext_iff.mpr h i.succ j
    rw [Bmul, Bmul, ih] at e
    simpa only [sub_add_cancel] using congrArg (fun x => x + z • (1 : Blocks A n d) i.castSucc j) e

private def U (x : Mat A n) (f : Fin d → Mat A n) : Blocks A n d :=
  Matrix.of fun i j => Fin.cases (Fin.cases x f j)
    (fun k => (1 : Blocks A n d) k.succ j) i

omit [NormedAlgebra ℂ A] in
private lemma Umul (x y : Mat A n) (f g : Fin d → Mat A n)
    (h : x*y = 1) (e : ∀ i, x*g i + f i = 0) : U x f * U y g = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  cases i using Fin.cases with
  | succ i =>
    change (∑ k, (1 : Blocks A n d) i.succ k * U y g k j) = _
    rw [← Matrix.mul_apply, one_mul]
    rfl
  | zero =>
    rw [Fin.sum_univ_succ]
    cases j using Fin.cases with
    | zero => simp [U, Matrix.one_apply, h]
    | succ j => simp [U, Matrix.one_apply, e, Ne.symm (Fin.succ_ne_zero j)]

omit [NormedAlgebra ℂ A] in
private lemma unitU (x : Mat A n) (f : Fin d → Mat A n) (h : IsUnit x) :
    IsUnit (U x f) := by
  obtain ⟨y,hy,hx⟩ := isUnit_iff_exists.mp h
  exact isUnit_iff_exists.mpr ⟨U y (fun i => -(y * f i)),
    Umul _ _ _ _ hy (by intro i; simp [← mul_assoc, hy]),
    Umul _ _ _ _ hx (by intro i; simp)⟩

private def tailRow (d : ℕ) (a : ℕ → Mat A n) (z : Circle) (i : Fin d) :=
  (blocks d a z * R A n d z) 0 i.succ

private lemma elim (d : ℕ) (a : ℕ → Mat A n) (z : Circle) :
    U (polynomialValue A n d a z) (tailRow d a z) = blocks d a z * R A n d z := by
  apply Matrix.ext
  intro i j
  cases i using Fin.cases with
  | succ i =>
    change (1 : Blocks A n d) i.succ j = _
    rw [Matrix.mul_apply]
    change _ = ∑ k, B A n d z i.succ k * R A n d z k j
    rw [← Matrix.mul_apply, BR]
  | zero =>
    cases j using Fin.cases with
    | succ j => rfl
    | zero =>
      change polynomialValue A n d a z = _
      unfold polynomialValue
      rw [← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
      simp [blocks, R]

private def raw (d : ℕ) (a : ℕ → Mat A n) (t : unitInterval) (z : Circle) :=
  flatten A n d (U (polynomialValue A n d a z) (fun i => (t.val : ℂ) • tailRow d a z i) *
    B A n d ((t.val : ℂ) * z))

private lemma rawUnit (a : Good A n d) (t : unitInterval) (z : Circle) :
    IsUnit (raw d a.val t z) :=
  ((unitU _ _ (a.property.2.2 z)).mul
    (isUnit_iff_exists.mpr ⟨_, BR _, RB _⟩)).map (flatten A n d)

private lemma rawOne (d : ℕ) (a : ℕ → Mat A n) (z : Circle) :
    raw d a 1 z = companion d a z := by
  simp only [raw, show (1 : unitInterval).val = 1 from rfl, Complex.ofReal_one, one_smul, one_mul,
    elim, mul_assoc, RB, mul_one, companion]

private lemma flat_entry (X : Blocks A n d) (i j : Fin n ⊕ Fin (d*n)) :
    flatten A n d X (finSumFinEquiv i) (finSumFinEquiv j) =
      X ((splitIndex d n).symm i).1 ((splitIndex d n).symm j).1
        ((splitIndex d n).symm i).2 ((splitIndex d n).symm j).2 := by
  let e := (splitIndex d n).trans finSumFinEquiv
  change X (e.symm (finSumFinEquiv i)).1 (e.symm (finSumFinEquiv j)).1
    (e.symm (finSumFinEquiv i)).2 (e.symm (finSumFinEquiv j)).2 = _
  simp only [e, Equiv.symm_trans_apply, Equiv.symm_apply_apply]

private lemma rawZero (d : ℕ) (a : ℕ → Mat A n) (z : Circle) :
    raw d a 0 z = stabilize A n (d*n) (polynomialValue A n d a) z := by
  have h : B A n d 0 = 1 := by
    apply Matrix.ext
    intro i j
    cases i using Fin.cases <;> simp [B]
  simp only [raw, show (0 : unitInterval).val = 0 from rfl, Complex.ofReal_zero,
    zero_smul, zero_mul, h, mul_one]
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [flat_entry]
  simp only [stabilize, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  cases i <;> cases j <;> simp [splitIndex, U, Matrix.one_apply, apply_ite]

  rename_i i j
  have he : i.divNat = j.divNat → i.modNat = j.modNat → i = j := by
    intro h k
    exact finProdFinEquiv.symm.injective (Prod.ext h k)
  split_ifs <;> simp_all [Matrix.one_apply]

variable {X : Type*} [TopologicalSpace X]

private lemma contFlat {f : X → Blocks A n d} (hf : Continuous f) :
    Continuous (fun x => flatten A n d (f x)) := by
  apply continuous_matrix
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  simp only [flat_entry]
  exact (hf.matrix_elem _ _).matrix_elem _ _

private lemma contBlocks {a : X → ℕ → Mat A n} {z : X → ℂ}
    (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun x => blocks d (a x) (z x)) := by
  apply continuous_matrix
  intro i j
  cases i using Fin.cases with
  | zero => exact (continuous_apply j.val).comp ha
  | succ i => exact continuous_const.sub (hz.smul continuous_const)

private lemma contRaw {a : X → ℕ → Mat A n} {t : X → unitInterval} {z : X → Circle}
    (ha : Continuous a) (ht : Continuous t) (hz : Continuous z) :
    Continuous (fun x => raw d (a x) (t x) (z x)) := by
  have hc : Continuous (fun x => (z x : ℂ)) := by fun_prop
  have hr : Continuous (fun x => R A n d (z x)) := by
    apply continuous_matrix
    intro i j
    simp only [R, of_apply]
    split <;> fun_prop
  have hm := (contBlocks (d := d) ha hc).matrix_mul hr
  have ht' : Continuous (fun x => ((t x).val : ℂ)) := by fun_prop
  apply contFlat
  apply Continuous.matrix_mul
  · apply continuous_matrix
    intro i j
    cases i using Fin.cases with
    | succ i => exact continuous_const
    | zero =>
      cases j using Fin.cases with
      | succ j => exact ht'.smul (hm.matrix_elem 0 j.succ)
      | zero =>
        simp only [U, of_apply, Fin.cases_zero, polynomialValue]
        exact continuous_finsetSum _ fun i _ =>
          (hc.pow i).smul ((continuous_apply i).comp ha)
  · apply continuous_matrix
    intro i j
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact continuous_const.sub ((ht'.mul hc).smul continuous_const)

private lemma invAt (D : Type u) [NormedRing D] (h : CompleteSpace D) (x : Dˣ) :
    ContinuousAt Ring.inverse (x : D) := by exact NormedRing.inverse_continuousAt x

omit [NormedAlgebra ℂ A] in
private lemma contInv [CompleteSpace A] {f : X → Mat A n} (hf : Continuous f)
    (h : ∀ x, IsUnit (f x)) : Continuous (fun x => Ring.inverse (f x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hi : ContinuousAt Ring.inverse (f x) := by
    obtain ⟨u,hu⟩ := h x
    rw [← hu]
    exact invAt (Mat A n) (by exact inferInstanceAs (CompleteSpace (Fin n → Fin n → A))) u
  exact hi.comp hf.continuousAt

private lemma affine (d : ℕ) (a : ℕ → Mat A n) (z : ℂ) :
    companion d a z = companion d a 1 + (z-1) • (companion d a 1 - companion d a 0) := by
  have h : blocks d a z = blocks d a 1 + (z-1) • (blocks d a 1 - blocks d a 0) := by
    apply Matrix.ext
    intro i j
    cases i using Fin.cases <;> simp [blocks, sub_smul]
    abel
  unfold companion
  rw [h, map_add, map_smul, map_sub]

private lemma stabId (g : Circle → Mat A n) (z : Circle) :
    Matrix.reindex (finCongr (show n + 0 = n from rfl)) (finCongr (show n + 0 = n from rfl))
      (stabilize A n 0 g z) = g z := by
  apply Matrix.ext
  intro i j
  have he (i : Fin n) : (finSumFinEquiv (n := 0)).symm
      ((finCongr (show n + 0 = n from rfl)).symm i) = Sum.inl i := by
    apply (finSumFinEquiv (n := 0)).injective
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [stabilize, Matrix.reindex_apply, Matrix.submatrix_apply, he,
    Matrix.fromBlocks_apply₁₁]

private lemma stabOne : stabilize A n (d*n) (fun _ => 1) 1 = 1 := by
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Mat A n) 0 0 (1 : Mat A (d*n))) = _
  rw [Matrix.fromBlocks_one]
  exact map_one (Matrix.reindexAlgEquiv ℂ A finSumFinEquiv)

private def path (a : Good A n d) (t : unitInterval) (z : Circle) :=
  raw d a.val t z * Ring.inverse (raw d a.val t 1)

private lemma contPath [CompleteSpace A] {a : X → Good A n d} {t : X → unitInterval}
    {z : X → Circle} (ha : Continuous a) (ht : Continuous t) (hz : Continuous z) :
    Continuous (fun x => path (a x) (t x) (z x)) :=
  (contRaw ha.subtype_val ht hz).matrix_mul
    (contInv (contRaw ha.subtype_val ht continuous_const) (fun x => rawUnit (a x) (t x) 1))

private lemma pathHom [CompleteSpace A] (a : Good A n d) :
    IsHomotopy A (n+d*n) (stabilize A n (d*n) (polynomialValue A n d a.val))
      (linearLoop d a.val) (path a) := by
  refine ⟨contPath continuous_const continuous_fst continuous_snd, ?_, ?_, ?_⟩
  · funext z
    have h : raw d a.val 0 1 = 1 := by
      rw [rawZero]
      unfold stabilize
      rw [a.property.2.1]
      exact stabOne (A := A) (n := n) (d := d)
    simp [path, h, rawZero d a.val z]
  · funext z
    simp only [path, rawOne, Circle.coe_one, linearLoop]
  · intro t
    exact ⟨contPath continuous_const continuous_const continuous_id,
      Ring.mul_inverse_cancel _ (rawUnit a t 1),
      fun z => (rawUnit a t z).mul (rawUnit a t 1).ringInverse⟩

theorem linearization : Specs.IndexGeometry.AN10.CompanionLoop.linearization.{u} := by
  intro A _ _ hA n d
  let : CompleteSpace A := hA.1
  have hu (a : Good A n d) (z : Circle) : IsUnit (companion d a.val z) := by
    rw [← rawOne]
    exact rawUnit a 1 z
  have h1 (a : Good A n d) : IsUnit (companion d a.val 1) := by
    simpa only [Circle.coe_one] using hu a 1
  have hc (z : ℂ) : Continuous (fun a : Good A n d => companion d a.val z) :=
    contFlat (contBlocks continuous_subtype_val continuous_const)
  refine ⟨fun a => (companion d a.val 1 - companion d a.val 0) *
    Ring.inverse (companion d a.val 1), path,
    ((hc 1).sub (hc 0)).matrix_mul (contInv (hc 1) h1),
    contPath continuous_fst continuous_snd.fst continuous_snd.snd, ?_⟩
  intro a
  have hp := pathHom a
  refine ⟨fun z => ⟨hu a z, ?_⟩, hp, a.property, ?_, d*n, 0, rfl, path a, ?_⟩
  · unfold linearLoop
    rw [affine d a.val (z : ℂ), add_mul, smul_mul_assoc, Ring.mul_inverse_cancel _ (h1 a)]
  · rw [← hp.2.2.1]
    exact hp.2.2.2 1
  · have e := funext (stabId (linearLoop d a.val))
    rw [e]
    exact hp

end IndexGeometry.AN10.CompanionLoop
