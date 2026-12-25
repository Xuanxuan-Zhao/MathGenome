import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_ResolutionDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_06_Cancel
import Mathlib.Algebra.MvPolynomial.Division

namespace JointGeometry.GEO02.Cancel

open Specs.JointGeometry.GEO02
open Specs.JointGeometry.GEO02.Cancel
open Specs.JointGeometry.GEO02.ModuleDefs
open Specs.JointGeometry.GEO02.ResolutionDefs
open scoped BigOperators

noncomputable section

variable {k : Type*} [Field k] {n r : ℕ}
variable {target : Fin r → ℤ} {N : Submodule (Polynomial k n) (FreeModule k n r)}

local notation "S" => Polynomial k n
local notation "V" => FreeModule k n

private theorem mem_maximalIdeal_of_constantCoeff_zero (p : S)
    (hp : MvPolynomial.constantCoeff p = 0) : p ∈ homogeneousMaximalIdeal k n := by
  classical
  nth_rw 1 [p.as_sum]
  apply Submodule.sum_mem
  intro d hd
  have hn : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hd) hp
  obtain ⟨v, hv⟩ : ∃ v, d v ≠ 0 := by
    by_contra! h
    exact hn (Finsupp.ext h)
  obtain ⟨q, hq⟩ := (MvPolynomial.X_dvd_monomial (i := v) (j := d)
    (r := p.coeff d)).2 (Or.inr hv)
  rw [hq]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)

private theorem pivot_constant (R : Res (target := target) (N := N)) (i : ℕ)
    (a : Fin (R.rank i)) (b : Fin (R.rank (i+1)))
    (h : R.differential i a b ∉ homogeneousMaximalIdeal k n) :
    ∃ c : k, c ≠ 0 ∧ R.differential i a b = MvPolynomial.C c ∧
      R.shifts (i+1) b = R.shifts i a := by
  let p := R.differential i a b
  let c := MvPolynomial.constantCoeff p
  have hc : c ≠ 0 := fun hh => h (mem_maximalIdeal_of_constantCoeff_zero p hh)
  have hdeg (d : Exponent n) (hd : p.coeff d ≠ 0) :
      (∑ v, d v : ℕ) + R.shifts i a = R.shifts (i+1) b :=
    R.differential_degree_zero i b (d, a) (mem_support _ _ |>.mpr hd)
  have hs : R.shifts (i+1) b = R.shifts i a := by
    simpa using (hdeg 0 hc).symm
  refine ⟨c, hc, ?_, hs⟩
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_C]
  split_ifs with hd
  · subst d
    rfl
  · by_contra hn
    have hh := hdeg d hn
    rw [hs] at hh
    have hz : (∑ v, d v) = 0 := by omega
    apply hd
    ext v
    symm
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (d j))).mp hz v
      (Finset.mem_univ v)

private theorem differential_differential (R : Res (target := target) (N := N))
    (j : ℕ) (x : V (R.rank (j+2))) :
    D R j (D R (j+1) x) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [← R.exact_differential j]
  exact ⟨x, rfl⟩

private theorem augmentation_differential (R : Res (target := target) (N := N))
    (x : V (R.rank 1)) : R.augmentation (D R 0 x) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [← R.exact_augmentation]
  exact ⟨x, rfl⟩

private theorem degreePreserving_comp {p q t : ℕ}
    {sp : Fin p → ℤ} {sq : Fin q → ℤ} {st : Fin t → ℤ}
    {f : V p →ₗ[S] V q} {g : V q →ₗ[S] V t}
    (hf : degreePreserving sp sq f) (hg : degreePreserving sq st g) :
    degreePreserving sp st (g.comp f) :=
  fun d x hx => hg d (f x) (hf d x hx)

private theorem single_one_homogeneous {q : ℕ} (sh : Fin q → ℤ) (j : Fin q) :
    (Pi.single j (1 : S)) ∈ freeDegreePiece sh (sh j) := by
  rintro ⟨d, v⟩ h
  have hn := (mem_support _ _).mp h
  change ( (Pi.single j (1 : S) : V q) v).coeff d ≠ 0 at hn
  by_cases hv : v = j
  · subst v
    have hd : d = 0 := by
      by_contra hd
      exact hn (by simp [Pi.single_eq_same, MvPolynomial.coeff_one, Ne.symm hd])
    subst d
    simp [termDegree]
  · exact False.elim (hn (by simp [Pi.single_eq_of_ne hv]))

private theorem matrix_degreeZero_of_map {p q : ℕ} {sp : Fin p → ℤ} {sq : Fin q → ℤ}
    (f : V p →ₗ[S] V q) (hf : degreePreserving sp sq f) :
    isDegreeZeroMatrix sp sq f.toMatrix' := by
  intro j
  have he : f.toMatrix'.col j = f (Pi.single j 1) := by
    funext v
    exact LinearMap.toMatrix'_apply f v j
  rw [he]
  exact hf _ _ (single_one_homogeneous sp j)


variable (R : Res (target := target) (N := N))

private abbrev Homotopy :=
  ∀ j, V (R.rank j) →ₗ[S] V (R.rank (j+1))

private def complement (H : Homotopy R) (j : ℕ) :
    V (R.rank j) →ₗ[S] V (R.rank j) :=
  LinearMap.id - diskProjection R H j

private theorem complement_chain (H : Homotopy R) (j : ℕ) (x : V (R.rank (j+1))) :
    D R j (complement R H (j+1) x) = complement R H j (D R j x) := by
  cases j <;>
    simp only [complement, diskProjection, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
      differential_differential, map_zero, zero_add, add_zero]

private theorem complement_augmentation (H : Homotopy R) (x : V (R.rank 0)) :
    R.augmentation (complement R H 0 x) = R.augmentation x := by
  simp only [complement, diskProjection, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, map_sub, augmentation_differential, sub_zero]

/-- Exactness and augmentation descend to a graded chain retract. -/
private abbrev resolutionOfRetract (H : Homotopy R)
    (rank : ℕ → ℕ) (hrank : ∀ j, rank j ≤ R.rank j)
    (sh : ∀ j, Fin (rank j) → ℤ)
    (inc : ∀ j, V (rank j) →ₗ[S] V (R.rank j))
    (pr : ∀ j, V (R.rank j) →ₗ[S] V (rank j))
    (hi : ∀ j, degreePreserving (sh j) (R.shifts j) (inc j))
    (hp : ∀ j, degreePreserving (R.shifts j) (sh j) (pr j))
    (hleft : ∀ j x, pr j (inc j x) = x)
    (hright : ∀ j x, inc j (pr j x) = complement R H j x) :
    Res (target := target) (N := N) := by
  let d' := fun j => (pr j).comp ((D R j).comp (inc (j+1)))
  have ci (j : ℕ) (x : V (rank (j+1))) :
      inc j (d' j x) = D R j (inc (j+1) x) := by
    change inc j (pr j (D R j (inc (j+1) x))) = _
    rw [hright, ← complement_chain, ← hright, hleft]
  have cp (j : ℕ) (x : V (R.rank (j+1))) :
      d' j (pr (j+1) x) = pr j (D R j x) := by
    change pr j (D R j (inc (j+1) (pr (j+1) x))) = _
    rw [hright, complement_chain, ← hright, hleft]
  let aug := R.augmentation.comp (inc 0)
  have ca (x : V (R.rank 0)) : aug (pr 0 x) = R.augmentation x := by
    change R.augmentation (inc 0 (pr 0 x)) = _
    rw [hright, complement_augmentation]
  have dm (j : ℕ) : (d' j).toMatrix'.mulVecLin = d' j :=
    LinearMap.toMatrix'.symm_apply_apply (d' j)
  refine {
    homogeneous := R.homogeneous
    length := R.length
    rank := rank
    rank_eq_zero := fun j hj => Nat.eq_zero_of_le_zero ((hrank j).trans (R.rank_eq_zero j hj).le)
    shifts := sh
    differential := fun j => (d' j).toMatrix'
    differential_degree_zero := ?_
    augmentation := aug
    augmentation_degree_zero := ?_
    augmentation_surjective := ?_
    exact_augmentation := ?_
    exact_differential := ?_ }
  · intro j
    apply matrix_degreeZero_of_map
    exact degreePreserving_comp (degreePreserving_comp (hi (j+1))
      (fun _ _ => ResolutionDefs.mapsTo_degreePiece_of_isDegreeZeroMatrix
        (R.differential_degree_zero j))) (hp j)
  · intro d x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact R.augmentation_degree_zero d (Submodule.mem_map.mpr
      ⟨inc 0 y, hi 0 d y hy, rfl⟩)
  · intro x
    obtain ⟨y, rfl⟩ := R.augmentation_surjective x
    exact ⟨pr 0 y, ca y⟩
  · rw [dm]
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      change R.augmentation (inc 0 (d' 0 y)) = _
      rw [ci, augmentation_differential]
    · intro hx
      have h : inc 0 x ∈ LinearMap.range (D R 0) := by
        rw [R.exact_augmentation]
        exact LinearMap.mem_ker.mpr hx
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp h
      exact ⟨pr 1 y, by rw [cp, hy, hleft]⟩
  · intro j
    rw [dm, dm]
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      change pr j (D R j (inc (j+1) (d' (j+1) y))) = _
      rw [ci, differential_differential, map_zero]
    · intro hx
      have h : inc (j+1) x ∈ LinearMap.range (D R (j+1)) := by
        rw [R.exact_differential]
        exact LinearMap.mem_ker.mpr (by rw [← ci, hx, map_zero])
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp h
      exact ⟨pr (j+2) y, by rw [cp, hy, hleft]⟩


private abbrev Kept {q : ℕ} (o : Option (Fin q)) := {a : Fin q // some a ≠ o}

private abbrev keptRank {q : ℕ} (o : Option (Fin q)) := Fintype.card (Kept o)

private def keptEquiv {q : ℕ} (o : Option (Fin q)) : Kept o ≃ Fin (keptRank o) :=
  Fintype.equivFin _

private def restrict {q : ℕ} (o : Option (Fin q)) : V q →ₗ[S] V (keptRank o) :=
  LinearMap.funLeft S S (fun j => ((keptEquiv o).symm j).val)

private def extend {q : ℕ} (o : Option (Fin q)) : V (keptRank o) →ₗ[S] V q where
  toFun x a := if h : some a ≠ o then x (keptEquiv o ⟨a, h⟩) else 0
  map_add' x y := by
    funext a
    by_cases h : some a ≠ o
    · simp only [dite_eq_left h, Pi.add_apply]
    · simp only [Pi.add_apply, dite_eq_right h, zero_add]
  map_smul' c x := by
    funext a
    by_cases h : some a ≠ o
    · simp only [dite_eq_left h, Pi.smul_apply, RingHom.id_apply]
    · simp only [Pi.smul_apply, dite_eq_right h, smul_zero]

@[simp] private theorem restrict_extend {q : ℕ} (o : Option (Fin q))
    (x : V (keptRank o)) : restrict o (extend o x) = x := by
  funext j
  change (if h : some ((keptEquiv o).symm j).val ≠ o then
    x (keptEquiv o ⟨((keptEquiv o).symm j).val, h⟩) else 0) = x j
  rw [dite_eq_left ((keptEquiv o).symm j).property]
  exact congrArg x ((keptEquiv o).apply_symm_apply j)

private theorem extend_restrict_apply {q : ℕ} (o : Option (Fin q)) (x : V q) (a : Fin q) :
    extend o (restrict o x) a = if some a ≠ o then x a else 0 := by
  change (if h : some a ≠ o then x ((keptEquiv o).symm (keptEquiv o ⟨a,h⟩)).val else 0) = _
  by_cases h : some a ≠ o
  · simp only [dite_eq_left h, ite_eq_left h, Equiv.symm_apply_apply]
  · simp only [dite_eq_right h, ite_eq_right h]

private theorem extend_restrict_none {q : ℕ} (x : V q) :
    extend none (restrict none x) = x := by
  funext a
  simp [extend_restrict_apply]

private theorem extend_restrict_some {q : ℕ} (a : Fin q) (x : V q) :
    extend (some a) (restrict (some a) x) = x - Pi.single a (x a) := by
  funext j
  rw [extend_restrict_apply]
  by_cases h : j = a
  · subst j
    simp [Pi.single_eq_same]
  · simp [h]

private theorem extend_at_removed {q : ℕ} (a : Fin q) (x : V (keptRank (some a))) :
    extend (some a) x a = 0 := by
  change (if h : some a ≠ some a then _ else _) = _
  rw [dite_eq_right (not_not.mpr rfl)]

private theorem restrict_single_removed {q : ℕ} (a : Fin q) (p : S) :
    restrict (some a) (Pi.single a p : V q) = 0 := by
  funext j
  have h : ((keptEquiv (some a)).symm j).val ≠ a := by
    intro he
    exact ((keptEquiv (some a)).symm j).property (congrArg some he)
  change (Pi.single a p : V q) ((keptEquiv (some a)).symm j).val = (0 : S)
  rw [Pi.single_eq_of_ne h]

private def keptShifts {q : ℕ} (o : Option (Fin q)) (sh : Fin q → ℤ) :
    Fin (keptRank o) → ℤ := fun j => sh ((keptEquiv o).symm j).val

private theorem restrict_graded {q : ℕ} (o : Option (Fin q)) (sh : Fin q → ℤ) :
    degreePreserving sh (keptShifts o sh) (restrict (k := k) (n := n) o) := by
  rintro d x h ⟨e,j⟩ hj
  have hn := (mem_support _ _).mp hj
  exact h (e, ((keptEquiv o).symm j).val) ((mem_support _ _).mpr hn)

private theorem extend_graded {q : ℕ} (o : Option (Fin q)) (sh : Fin q → ℤ) :
    degreePreserving (keptShifts o sh) sh (extend (k := k) (n := n) o) := by
  rintro d x h ⟨e,j⟩ hj
  have hz := (mem_support _ _).mp hj
  change (extend o x j).coeff e ≠ 0 at hz
  by_cases he : some j ≠ o
  · change (if h : some j ≠ o then x (keptEquiv o ⟨j,h⟩) else 0).coeff e ≠ 0 at hz
    rw [dite_eq_left he] at hz
    have hd := h (e, keptEquiv o ⟨j,he⟩) ((mem_support _ _).mpr hz)
    simpa [termDegree, keptShifts] using hd
  · change (if h : some j ≠ o then x (keptEquiv o ⟨j,h⟩) else 0).coeff e ≠ 0 at hz
    rw [dite_eq_right he] at hz
    simp at hz

private theorem keptRank_none {q : ℕ} : keptRank (none : Option (Fin q)) = q := by
  let e : Kept (none : Option (Fin q)) ≃ Fin q :=
    ⟨Subtype.val, fun j => ⟨j, by simp⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin q)

private theorem keptRank_some {q : ℕ} (a : Fin q) : keptRank (some a) + 1 = q := by
  let e : Kept (some a) ≃ {j : Fin q // j ≠ a} :=
    ⟨fun j => ⟨j, fun h => j.property (congrArg some h)⟩,
      fun j => ⟨j, fun h => j.property (Option.some.inj h)⟩, fun _ => rfl, fun _ => rfl⟩
  change Fintype.card (Kept (some a)) + 1 = q
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have := a.isLt
  omega


private def pivotHomotopy (i : ℕ) (a : Fin (R.rank i))
    (b : Fin (R.rank (i+1))) (c : k) : Homotopy R :=
  fun j => if h : i = j then h ▸
    (LinearMap.single S (fun _ : Fin (R.rank (i+1)) => S) b).comp
      ((MvPolynomial.C c⁻¹ : S) •
        (LinearMap.proj a : V (R.rank i) →ₗ[S] S))
    else 0

private theorem pivotHomotopy_at (i : ℕ) (a : Fin (R.rank i))
    (b : Fin (R.rank (i+1))) (c : k) (x : V (R.rank i)) :
    pivotHomotopy R i a b c i x = Pi.single b (MvPolynomial.C c⁻¹ * x a) := by
  rw [pivotHomotopy, dite_eq_left rfl]
  rfl

private theorem pivotHomotopy_off (i : ℕ) (a : Fin (R.rank i))
    (b : Fin (R.rank (i+1))) (c : k) (j : ℕ) (h : j ≠ i) :
    pivotHomotopy R i a b c j = 0 := by
  rw [pivotHomotopy, dite_eq_right (Ne.symm h)]

private theorem pivotHomotopy_graded (i : ℕ) (a : Fin (R.rank i))
    (b : Fin (R.rank (i+1))) (c : k) (he : R.shifts (i+1) b = R.shifts i a) :
    ∀ j, degreePreserving (R.shifts j) (R.shifts (j+1)) (pivotHomotopy R i a b c j) := by
  intro j d x hx
  by_cases hj : j = i
  · subst j
    rw [pivotHomotopy_at]
    rintro ⟨e,v⟩ hv
    have hn := (mem_support _ _).mp hv
    change ((Pi.single b (MvPolynomial.C c⁻¹ * x a) : V (R.rank (i+1))) v).coeff e ≠ 0 at hn
    by_cases hvb : v = b
    · subst v
      rw [Pi.single_eq_same, MvPolynomial.coeff_C_mul] at hn
      have hd := hx (e,a) ((mem_support _ _).mpr (right_ne_zero_of_mul hn))
      simpa [termDegree, he] using hd
    · rw [Pi.single_eq_of_ne hvb] at hn
      simp at hn
  · rw [pivotHomotopy_off _ _ _ _ _ _ hj, LinearMap.zero_apply]
    exact Submodule.zero_mem _

private theorem complement_graded (H : Homotopy R)
    (h : ∀ j, degreePreserving (R.shifts j) (R.shifts (j+1)) (H j)) :
    ∀ j, degreePreserving (R.shifts j) (R.shifts j) (complement R H j) := by
  have hd j : degreePreserving (R.shifts (j+1)) (R.shifts j) (D R j) :=
    fun _ _ => ResolutionDefs.mapsTo_degreePiece_of_isDegreeZeroMatrix
      (R.differential_degree_zero j)
  intro j d x hx
  apply Submodule.sub_mem _ hx
  cases j with
  | zero => exact hd 0 d _ (h 0 d x hx)
  | succ j =>
    exact Submodule.add_mem _ (hd (j+1) d _ (h (j+1) d x hx))
      (h j d _ (hd j d x hx))

private theorem complement_at (H : Homotopy R) (i : ℕ)
    (hoff : ∀ j, j ≠ i → H j = 0) (x : V (R.rank i)) :
    complement R H i x = x - D R i (H i x) := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [complement, diskProjection, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.add_apply, LinearMap.comp_apply, hoff i (by omega), LinearMap.zero_apply, add_zero]

private theorem complement_after (H : Homotopy R) (i : ℕ)
    (hoff : ∀ j, j ≠ i → H j = 0) (x : V (R.rank (i+1))) :
    complement R H (i+1) x = x - H i (D R i x) := by
  simp only [complement, diskProjection, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.add_apply, LinearMap.comp_apply, hoff (i+1) (by omega),
    LinearMap.zero_apply, map_zero, zero_add]

private theorem complement_off (H : Homotopy R) (i j : ℕ)
    (hoff : ∀ j, j ≠ i → H j = 0) (h₁ : j ≠ i) (h₂ : j ≠ i+1)
    (x : V (R.rank j)) : complement R H j x = x := by
  cases j with
  | zero =>
    simp only [complement, diskProjection, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, hoff _ h₁, LinearMap.zero_apply, map_zero, sub_zero]
  | succ j =>
    simp only [complement, diskProjection, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.add_apply, LinearMap.comp_apply, hoff _ h₁, hoff j (by omega),
      LinearMap.zero_apply, map_zero, add_zero, sub_zero]

/-- Coordinates for a direct summand obtained by clearing one pivot. -/
private structure Coordinates (H : Homotopy R) (j loss : ℕ) where
  rank : ℕ
  rank_add : rank + loss = R.rank j
  shifts : Fin rank → ℤ
  inc : V rank →ₗ[S] V (R.rank j)
  pr : V (R.rank j) →ₗ[S] V rank
  inc_graded : degreePreserving shifts (R.shifts j) inc
  pr_graded : degreePreserving (R.shifts j) shifts pr
  left : ∀ x, pr (inc x) = x
  right : ∀ x, inc (pr x) = complement R H j x

private def pivotCoordinates (i : ℕ) (a : Fin (R.rank i)) (b : Fin (R.rank (i+1)))
    (c : k) (hc : c ≠ 0) (hp : R.differential i a b = MvPolynomial.C c)
    (he : R.shifts (i+1) b = R.shifts i a) (j : ℕ) :
    Coordinates R (pivotHomotopy R i a b c) j (if j = i ∨ j = i+1 then 1 else 0) := by
  let H := pivotHomotopy R i a b c
  let Q := complement R H
  have hg := complement_graded R H (pivotHomotopy_graded R i a b c he)
  have hoff := pivotHomotopy_off R i a b c
  have hat (x : V (R.rank i)) :
      (D R i (H i x)) a = x a := by
    change (D R i (pivotHomotopy R i a b c i x)) a = _
    rw [pivotHomotopy_at]
    change dotProduct (R.differential i a) (Pi.single b (MvPolynomial.C c⁻¹ * x a)) = _
    rw [dotProduct_single, hp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc,
      map_one, one_mul]
  have haq (x : V (R.rank i)) : Q i x a = 0 := by
    change complement R H i x a = _
    rw [complement_at R H i hoff]
    change x a - (D R i (H i x)) a = _
    rw [hat, sub_self]
  have hbq (p : S) : Q (i+1) (Pi.single b p) = 0 := by
    change complement R H (i+1) (Pi.single b p) = _
    rw [complement_after R H i hoff]
    have hq : H i (D R i (Pi.single b p)) = Pi.single b p := by
      change pivotHomotopy R i a b c i (D R i (Pi.single b p)) = _
      rw [pivotHomotopy_at]
      congr 1
      change MvPolynomial.C c⁻¹ * dotProduct (R.differential i a) (Pi.single b p) = p
      rw [dotProduct_single, hp, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [hq, sub_self]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left (Or.inl rfl)]
    refine ⟨_, keptRank_some a, keptShifts (some a) (R.shifts i), extend (some a),
      (restrict (some a)).comp (Q i), extend_graded _ _,
      degreePreserving_comp (hg i) (restrict_graded _ _), ?_, ?_⟩
    · intro x
      change restrict (some a) (Q i (extend (some a) x)) = x
      have hz : H i (extend (some a) x) = 0 := by
        change pivotHomotopy R i a b c i (extend (some a) x) = _
        rw [pivotHomotopy_at, extend_at_removed, mul_zero]
        exact Pi.single_zero _
      change restrict (some a) (complement R H i (extend (some a) x)) = x
      rw [complement_at R H i hoff, hz, map_zero, sub_zero, restrict_extend]
    · intro x
      change extend (some a) (restrict (some a) (Q i x)) = Q i x
      rw [extend_restrict_some, haq, Pi.single_zero, sub_zero]
  · by_cases hs : j = i+1
    · subst j
      rw [ite_eq_left (Or.inr rfl)]
      refine ⟨_, keptRank_some b, keptShifts (some b) (R.shifts (i+1)),
        (Q (i+1)).comp (extend (some b)), restrict (some b),
        degreePreserving_comp (extend_graded _ _) (hg (i+1)),
        restrict_graded _ _, ?_, ?_⟩
      · intro x
        change restrict (some b) (complement R H (i+1) (extend (some b) x)) = x
        rw [complement_after R H i hoff, map_sub, restrict_extend]
        change x - restrict (some b) (pivotHomotopy R i a b c i
          (D R i (extend (some b) x))) = x
        rw [pivotHomotopy_at, restrict_single_removed, sub_zero]
      · intro x
        change Q (i+1) (extend (some b) (restrict (some b) x)) = Q (i+1) x
        rw [extend_restrict_some, map_sub, hbq, sub_zero]
    · rw [ite_eq_right (not_or.mpr ⟨hj, hs⟩)]
      refine ⟨_, by rw [Nat.add_zero, keptRank_none], keptShifts none (R.shifts j),
        extend none, restrict none, extend_graded _ _, restrict_graded _ _,
        restrict_extend _, ?_⟩
      intro x
      rw [extend_restrict_none, complement_off R H i j hoff hj hs]


/-- Cancel an entry outside the ideal of positive-degree polynomials. -/
theorem cancelPivot : cancelPivotType := by
  intro k _ n r target N R i a b hp
  obtain ⟨c, hc, hpc, he⟩ := pivot_constant R i a b hp
  let H := pivotHomotopy R i a b c
  let coord := pivotCoordinates R i a b c hc hpc he
  let inc := fun j => (coord j).inc
  let pr := fun j => (coord j).pr
  have hleft (j : ℕ) (x : FreeModule k n (coord j).rank) : pr j (inc j x) = x :=
    (coord j).left x
  have hright (j : ℕ) (x : FreeModule k n (R.rank j)) : inc j (pr j x) = complement R H j x :=
    (coord j).right x
  let R' := resolutionOfRetract R H (fun j => (coord j).rank)
    (fun j => Nat.le.intro (coord j).rank_add) (fun j => (coord j).shifts) inc pr
    (fun j => (coord j).inc_graded) (fun j => (coord j).pr_graded) hleft hright
  have hd j : D R' j = (pr j).comp ((D R j).comp (inc (j+1))) :=
    LinearMap.toMatrix'.symm_apply_apply _
  refine ⟨R', ⟨{
    scalar := c
    scalar_ne_zero := hc
    pivot := hpc
    equal_shift := he
    same_length := rfl
    rank_profile := fun j => (coord j).rank_add
    inclusion := inc
    project := pr
    homotopy := H
    include_graded := fun j => (coord j).inc_graded
    project_graded := fun j => (coord j).pr_graded
    homotopy_graded := pivotHomotopy_graded R i a b c he
    homotopy_at_pivot := pivotHomotopy_at R i a b c
    homotopy_off_pivot := pivotHomotopy_off R i a b c
    include_chain := ?_
    project_chain := ?_
    include_augmentation := fun _ => rfl
    project_augmentation := ?_
    retract := hleft
    split_identity := ?_ }⟩⟩
  · intro j x
    rw [hd]
    change D R j (inc (j+1) x) = inc j (pr j (D R j (inc (j+1) x)))
    rw [hright, ← complement_chain, ← hright, hleft]
  · intro j x
    rw [hd]
    change pr j (D R j x) = pr j (D R j (inc (j+1) (pr (j+1) x)))
    rw [hright, complement_chain, ← hright, hleft]
  · intro x
    change R.augmentation (inc 0 (pr 0 x)) = R.augmentation x
    rw [hright, complement_augmentation]
  · intro j x
    rw [hright]
    exact sub_add_cancel x (diskProjection R H j x)

private def totalRank (R : Res (target := target) (N := N)) : ℕ :=
  ∑ j ∈ Finset.range (R.length+1), R.rank j

private theorem totalRank_decreases {R R' : Res (target := target) (N := N)}
    (h : CancellationStep R' R) : totalRank R' < totalRank R := by
  obtain ⟨i,a,b,⟨C⟩⟩ := h
  unfold totalRank
  rw [C.same_length]
  apply Finset.sum_lt_sum
  · intro j _
    exact Nat.le.intro (C.rank_profile j)
  · have hi : i < R.length + 1 := by
      by_contra! hn
      have hz := R.rank_eq_zero i (by omega)
      have := a.isLt
      omega
    refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
    have hh := C.rank_profile i
    rw [ite_eq_left (Or.inl rfl)] at hh
    omega

/-- Repeated cancellation terminates at a minimal resolution of the same quotient. -/
theorem minimize : minimizeType := by
  classical
  intro k _ n r target N R
  have aux (m : ℕ) :
      ∀ R : FiniteGradedFreeResolution target N, totalRank R = m →
        ∃ R', Relation.ReflTransGen CancellationStep R' R ∧ isMinimal R' := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro R hm
      by_cases h : isMinimal R
      · exact ⟨R, .refl, h⟩
      · unfold isMinimal at h
        push Not at h
        obtain ⟨i,a,b,hp⟩ := h
        obtain ⟨R', hC⟩ := cancelPivot R i a b hp
        have hs : CancellationStep R' R := ⟨i,a,b,hC⟩
        obtain ⟨R'', hpath, hmin⟩ :=
          ih (totalRank R') (hm ▸ totalRank_decreases hs) R' rfl
        exact ⟨R'', hpath.tail hs, hmin⟩
  exact aux (totalRank R) R rfl

end
end JointGeometry.GEO02.Cancel
