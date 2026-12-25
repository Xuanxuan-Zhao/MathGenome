import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GradedPieces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_06_Compare
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace JointGeometry.GEO02.Compare

open ModuleDefs ResolutionDefs DirectSum
open Specs.JointGeometry.GEO02.Compare
open private freeDecomposition from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GradedPieces

noncomputable section

variable {k : Type*} [Field k] {n r a b c : ℕ}
variable {target : Fin r → ℤ} {N : Submodule (Polynomial k n) (FreeModule k n r)}

private abbrev diff (R : FiniteGradedFreeResolution target N) (i : ℕ) :=
  (R.differential i).mulVecLin

private theorem diff_degree (R : FiniteGradedFreeResolution target N) (i : ℕ) :
    PreservesDegree (R.shifts (i + 1)) (R.shifts i) (diff R i) :=
  fun _ _ hx => mapsTo_degreePiece_of_isDegreeZeroMatrix (R.differential_degree_zero i) hx

private theorem aug_diff (R : FiniteGradedFreeResolution target N) (x) :
    R.augmentation (diff R 0 x) = 0 := by
  have h : diff R 0 x ∈ LinearMap.range (diff R 0) := ⟨x, rfl⟩
  rwa [R.exact_augmentation] at h

private theorem diff_diff (R : FiniteGradedFreeResolution target N) (i : ℕ) (x) :
    diff R i (diff R (i + 1) x) = 0 := by
  have h : diff R (i + 1) x ∈ LinearMap.range (diff R (i + 1)) := ⟨x, rfl⟩
  rwa [R.exact_differential] at h

private theorem single_mem (shifts : Fin a → ℤ) (j : Fin a) :
    Pi.single j (1 : Polynomial k n) ∈ freeDegreePiece shifts (shifts j) := by
  intro t ht
  obtain ⟨u, i⟩ := t
  have h := (mem_support _ _).mp ht
  change ((Pi.single j (1 : Polynomial k n) : FreeModule k n a) i).coeff u ≠ 0 at h
  by_cases hi : i = j
  · subst i
    rw [Pi.single_eq_same, MvPolynomial.coeff_one] at h
    have hu : u = 0 := by
      by_contra hn
      exact h (by simp [hn, eq_comm])
    subst u
    simp [Specs.JointGeometry.GEO02.ModuleDefs.termDegree]
  · exact False.elim (h (by simp [Pi.single_eq_of_ne hi]))

private theorem ext_single_one {S ι M : Type*} [Semiring S] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module S M] {f g : (ι → S) →ₗ[S] M}
    (h : ∀ j : ι, f (Pi.single j 1) = g (Pi.single j 1)) : f = g := by
  apply LinearMap.pi_ext
  intro j x
  have hx : Pi.single j x = x • (Pi.single j 1 : ι → S) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [Pi.single_eq_of_ne hi]
  rw [hx, map_smul, map_smul, h]

/-- Projecting a preimage to the degree of the image preserves its image. -/
private theorem homogeneous_preimage {M : Type*} [AddCommGroup M]
    [Module (Polynomial k n) M] (P : ℤ → AddSubgroup M) [Decomposition P]
    (shifts : Fin b → ℤ) (f : FreeModule k n b →ₗ[Polynomial k n] M)
    (hf : ∀ (d : ℤ) ⦃x⦄, x ∈ freeDegreePiece shifts d → f x ∈ P d)
    {y : M} {d : ℤ} (hy : y ∈ P d) (hr : y ∈ LinearMap.range f) :
    ∃ x ∈ freeDegreePiece shifts d, f x = y := by
  let Q (e : ℤ) := (freeDegreePiece (k := k) (n := n) shifts e).toAddSubgroup
  let : Decomposition Q := freeDecomposition shifts
  have hproj (x : FreeModule k n b) :
      f (decompose Q x d : FreeModule k n b) = (decompose P (f x) d : M) := by
    induction x using Decomposition.inductionOn Q with
    | zero => simp
    | add x z hx hz =>
      simp only [decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, map_add, hx, hz]
    | @homogeneous e x =>
      have hx : f (x : FreeModule k n b) ∈ P e := hf e x.2
      by_cases h : e = d
      · subst e
        rw [decompose_of_mem_same Q x.2, decompose_of_mem_same P hx]
      · rw [decompose_of_mem_ne Q x.2 h, decompose_of_mem_ne P hx h, map_zero]
  obtain ⟨x, rfl⟩ := hr
  exact ⟨decompose Q x d, (decompose Q x d).2, (hproj x).trans (decompose_of_mem_same P hy)⟩

/-- Choose homogeneous preimages on the standard basis and extend by linearity. -/
private theorem lift_along {M : Type*} [AddCommGroup M] [Module (Polynomial k n) M]
    (P : ℤ → AddSubgroup M) [Decomposition P]
    (source : Fin a → ℤ) (middle : Fin b → ℤ)
    (f : FreeModule k n b →ₗ[Polynomial k n] M)
    (g : FreeModule k n a →ₗ[Polynomial k n] M)
    (hf : ∀ (d : ℤ) ⦃x⦄, x ∈ freeDegreePiece middle d → f x ∈ P d)
    (hg : ∀ (d : ℤ) ⦃x⦄, x ∈ freeDegreePiece source d → g x ∈ P d)
    (hr : ∀ x, g x ∈ LinearMap.range f) :
    ∃ l, PreservesDegree source middle l ∧ f.comp l = g := by
  classical
  have pre (j : Fin a) :=
    homogeneous_preimage P middle f hf (hg (source j) (single_mem source j))
      (hr (Pi.single j 1))
  choose v hv he using pre
  let A : Matrix (Fin b) (Fin a) (Polynomial k n) := Matrix.of fun i j => v j i
  have hA (j : Fin a) : A.col j = v j := rfl
  have hd : isDegreeZeroMatrix source middle A := fun j => by rw [hA]; exact hv j
  refine ⟨A.mulVecLin, fun _ _ hx => mapsTo_degreePiece_of_isDegreeZeroMatrix hd hx, ?_⟩
  apply ext_single_one
  intro j
  rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, hA, he]

private theorem lift_free (source : Fin a → ℤ) (middle : Fin b → ℤ) (dest : Fin c → ℤ)
    (f : FreeModule k n b →ₗ[Polynomial k n] FreeModule k n c)
    (g : FreeModule k n a →ₗ[Polynomial k n] FreeModule k n c)
    (hf : PreservesDegree middle dest f) (hg : PreservesDegree source dest g)
    (hr : ∀ x, g x ∈ LinearMap.range f) :
    ∃ l, PreservesDegree source middle l ∧ f.comp l = g := by
  let := freeDecomposition (k := k) (n := n) dest
  exact lift_along (fun d => (freeDegreePiece dest d).toAddSubgroup) source middle f g hf hg hr

private theorem lift_augmentation (R T : FiniteGradedFreeResolution target N) :
    ∃ l, PreservesDegree (R.shifts 0) (T.shifts 0) l ∧ T.augmentation.comp l = R.augmentation := by
  let G := GradedPieces.polynomialGrading k n
  let Q := GradedPieces.quotientGrading G (fun _ => rfl) target N R.homogeneous
  let : Decomposition (fun d => (quotientDegreePiece target N d).toAddSubgroup) := Q.decomposition
  exact lift_along (fun d => (quotientDegreePiece target N d).toAddSubgroup)
    (R.shifts 0) (T.shifts 0) T.augmentation R.augmentation
    (fun d x hx => T.augmentation_degree_zero d (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
    (fun d x hx => R.augmentation_degree_zero d (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
    (fun x => T.augmentation_surjective (R.augmentation x))

private structure LiftStage (R T : FiniteGradedFreeResolution target N) (i : ℕ) where
  map : FreeModule k n (R.rank i) →ₗ[Polynomial k n] FreeModule k n (T.rank i)
  degree : PreservesDegree (R.shifts i) (T.shifts i) map
  next : ∀ x, map (diff R i x) ∈ LinearMap.range (diff T i)

private def liftStart (R T : FiniteGradedFreeResolution target N) :
    {l : LiftStage R T 0 // T.augmentation.comp l.map = R.augmentation} := by
  let e := lift_augmentation R T
  refine ⟨⟨e.choose, e.choose_spec.1, ?_⟩, e.choose_spec.2⟩
  intro x
  rw [T.exact_augmentation, LinearMap.mem_ker]
  have h := LinearMap.congr_fun e.choose_spec.2 (diff R 0 x)
  exact h.trans (aug_diff R x)

private def liftNext (R T : FiniteGradedFreeResolution target N) (i : ℕ) (l : LiftStage R T i) :
    {m : LiftStage R T (i + 1) // (diff T i).comp m.map = l.map.comp (diff R i)} := by
  let e := lift_free (R.shifts (i + 1)) (T.shifts (i + 1)) (T.shifts i)
    (diff T i) (l.map.comp (diff R i)) (diff_degree T i)
    (fun d _ hx => l.degree d (diff_degree R i d hx)) l.next
  refine ⟨⟨e.choose, e.choose_spec.1, ?_⟩, e.choose_spec.2⟩
  intro x
  rw [T.exact_differential, LinearMap.mem_ker]
  have h := LinearMap.congr_fun e.choose_spec.2 (diff R (i + 1) x)
  simpa only [LinearMap.comp_apply, diff_diff, map_zero] using h

private def chainLift (R T : FiniteGradedFreeResolution target N) : ChainLift R T := by
  let stages : (i : ℕ) → LiftStage R T i :=
    Nat.rec (liftStart R T).val (fun i l => (liftNext R T i l).val)
  exact ⟨fun i => (stages i).map, fun i => (stages i).degree, (liftStart R T).property,
    fun i => (liftNext R T i (stages i)).property⟩

private theorem PreservesDegree.sub
    {source : Fin a → ℤ} {dest : Fin b → ℤ}
    {f g : FreeModule k n a →ₗ[Polynomial k n] FreeModule k n b}
    (hf : PreservesDegree source dest f) (hg : PreservesDegree source dest g) :
    PreservesDegree source dest (f - g) :=
  fun d _ hx => (freeDegreePiece dest d).sub_mem (hf d hx) (hg d hx)

private abbrev residual {R T : FiniteGradedFreeResolution target N}
    (f g : ChainLift R T) (i : ℕ)
    (h : FreeModule k n (R.rank i) →ₗ[Polynomial k n] FreeModule k n (T.rank (i + 1))) :=
  f.map (i + 1) - g.map (i + 1) - h.comp (diff R i)

private structure HomotopyStage {R T : FiniteGradedFreeResolution target N}
    (f g : ChainLift R T) (i : ℕ) where
  map : FreeModule k n (R.rank i) →ₗ[Polynomial k n] FreeModule k n (T.rank (i + 1))
  degree : PreservesDegree (R.shifts i) (T.shifts (i + 1)) map
  next : ∀ x, residual f g i map x ∈ LinearMap.range (diff T (i + 1))

private theorem residual_mem_range {R T : FiniteGradedFreeResolution target N}
    (f g : ChainLift R T) (i : ℕ)
    (h : FreeModule k n (R.rank i) →ₗ[Polynomial k n] FreeModule k n (T.rank (i + 1)))
    (hh : ∀ x, diff T i (h x) = f.map i x - g.map i x) (x) :
    residual f g i h x ∈ LinearMap.range (diff T (i + 1)) := by
  rw [T.exact_differential, LinearMap.mem_ker]
  have hf := LinearMap.congr_fun (f.commutes i) x
  have hg := LinearMap.congr_fun (g.commutes i) x
  simp only [LinearMap.comp_apply] at hf hg
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hf, hg, hh, sub_self]

private def homotopyStart {R T : FiniteGradedFreeResolution target N} (f g : ChainLift R T) :
    {h : HomotopyStage f g 0 // (diff T 0).comp h.map = f.map 0 - g.map 0} := by
  have hr (x) : (f.map 0 - g.map 0) x ∈ LinearMap.range (diff T 0) := by
    rw [T.exact_augmentation, LinearMap.mem_ker]
    have hf := LinearMap.congr_fun f.augmentation x
    have hg := LinearMap.congr_fun g.augmentation x
    simp only [LinearMap.comp_apply] at hf hg
    simp only [LinearMap.sub_apply, map_sub, hf, hg, sub_self]
  let e := lift_free (R.shifts 0) (T.shifts 1) (T.shifts 0) (diff T 0)
    (f.map 0 - g.map 0) (diff_degree T 0) (PreservesDegree.sub (f.degree 0) (g.degree 0)) hr
  refine ⟨⟨e.choose, e.choose_spec.1, ?_⟩, e.choose_spec.2⟩
  apply residual_mem_range
  exact LinearMap.congr_fun e.choose_spec.2

private def homotopyNext {R T : FiniteGradedFreeResolution target N} (f g : ChainLift R T)
    (i : ℕ) (h : HomotopyStage f g i) :
    {l : HomotopyStage f g (i + 1) //
      (diff T (i + 1)).comp l.map = residual f g i h.map} := by
  have hd : PreservesDegree (R.shifts (i + 1)) (T.shifts (i + 1)) (residual f g i h.map) :=
    PreservesDegree.sub (PreservesDegree.sub (f.degree _) (g.degree _))
      (fun d _ hx => h.degree d (diff_degree R i d hx))
  let e := lift_free (R.shifts (i + 1)) (T.shifts (i + 2)) (T.shifts (i + 1))
    (diff T (i + 1)) (residual f g i h.map) (diff_degree T (i + 1)) hd h.next
  refine ⟨⟨e.choose, e.choose_spec.1, ?_⟩, e.choose_spec.2⟩
  intro x
  rw [T.exact_differential, LinearMap.mem_ker]
  have hf := LinearMap.congr_fun (f.commutes (i + 1)) x
  have hg := LinearMap.congr_fun (g.commutes (i + 1)) x
  have he := LinearMap.congr_fun e.choose_spec.2 (diff R (i + 1) x)
  simp only [LinearMap.comp_apply] at hf hg
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, diff_diff, map_zero, sub_zero] at he
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hf, hg, he, sub_self]

theorem homotopy_exists : homotopy_existsType := by
  intro k _ n r target N R T f g
  let stages : (i : ℕ) → HomotopyStage f g i :=
    Nat.rec (homotopyStart f g).val (fun i h => (homotopyNext f g i h).val)
  refine ⟨fun i => (stages i).map, fun i => (stages i).degree, ?_, ?_⟩
  · intro x
    exact (LinearMap.congr_fun (homotopyStart f g).property x).symm
  · intro i x
    have h := LinearMap.congr_fun (homotopyNext f g i (stages i)).property x
    exact (eq_add_of_sub_eq h.symm)

private def ChainLift.comp {R T U : FiniteGradedFreeResolution target N}
    (g : ChainLift T U) (f : ChainLift R T) : ChainLift R U where
  map i := (g.map i).comp (f.map i)
  degree i d _ hx := g.degree i d (f.degree i d hx)
  augmentation := by rw [← LinearMap.comp_assoc, g.augmentation, f.augmentation]
  commutes i := by
    rw [← LinearMap.comp_assoc, g.commutes, LinearMap.comp_assoc, f.commutes, LinearMap.comp_assoc]

private def ChainLift.id (R : FiniteGradedFreeResolution target N) : ChainLift R R where
  map _ := LinearMap.id
  degree _ _ _ hx := hx
  augmentation := LinearMap.comp_id _
  commutes _ := by simp

theorem chainComparison : chainComparisonType := by
  intro k _ n r target N R T
  let f := chainLift R T
  let g := chainLift T R
  exact ⟨f, g, homotopy_exists (ChainLift.comp g f) (ChainLift.id R),
    homotopy_exists (ChainLift.comp f g) (ChainLift.id T)⟩

private theorem mem_variableIdeal_iff {p : Polynomial k n} :
    p ∈ homogeneousMaximalIdeal k n ↔ MvPolynomial.constantCoeff p = 0 := by
  change p ∈ Ideal.span (Set.range MvPolynomial.X) ↔ _
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    by_contra hn
    obtain ⟨i, _, hi⟩ := h 0 (MvPolynomial.mem_support_iff.mpr hn)
    exact hi rfl
  · intro h u hu
    have hn : u ≠ 0 := by
      rintro rfl
      exact (MvPolynomial.mem_support_iff.mp hu) h
    have hex : ∃ i, u i ≠ 0 := by
      by_contra! hh
      exact hn (Finsupp.ext hh)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Set.mem_univ i, hi⟩

private theorem constant_apply
    (f : FreeModule k n a →ₗ[Polynomial k n] FreeModule k n b)
    (v : FreeModule k n a) (i : Fin b) :
    MvPolynomial.constantCoeff (f v i) =
      ∑ j, MvPolynomial.constantCoeff (f (Pi.single j 1) i) *
        MvPolynomial.constantCoeff (v j) := by
  have hv : (∑ j, v j • (Pi.single j 1 : FreeModule k n a)) = v := by
    have hs (j : Fin a) : v j • (Pi.single j 1 : FreeModule k n a) = Pi.single j (v j) := by
      funext l
      by_cases hl : l = j
      · subst l
        simp
      · simp [Pi.single_eq_of_ne hl]
    simp only [hs, Finset.univ_sum_single]
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem const_off_degree {shifts : Fin b → ℤ} {d : ℤ} {v : FreeModule k n b}
    (hv : v ∈ freeDegreePiece shifts d) {i : Fin b} (hi : shifts i ≠ d) :
    MvPolynomial.constantCoeff (v i) = 0 := by
  by_contra hn
  have h := hv ((0 : Exponent n), i) ((mem_support _ _).mpr hn)
  exact hi (by simpa [Specs.JointGeometry.GEO02.ModuleDefs.termDegree] using h)

private theorem constant_diff (R : FiniteGradedFreeResolution target N) (hR : isMinimal R)
    (i : ℕ) (v : FreeModule k n (R.rank (i + 1))) (j : Fin (R.rank i)) :
    MvPolynomial.constantCoeff (diff R i v j) = 0 := by
  change MvPolynomial.constantCoeff (∑ l, R.differential i j l * v l) = 0
  simp only [map_sum, map_mul, fun l => mem_variableIdeal_iff.mp (hR i j l), zero_mul,
    Finset.sum_const_zero]

private theorem constant_apply_of_zero
    (f : FreeModule k n a →ₗ[Polynomial k n] FreeModule k n b)
    (v : FreeModule k n a) (hv : ∀ j, MvPolynomial.constantCoeff (v j) = 0) (i : Fin b) :
    MvPolynomial.constantCoeff (f v i) = 0 := by
  rw [constant_apply]
  simp only [hv, mul_zero, Finset.sum_const_zero]

private theorem residue_single (source : Fin a → ℤ) (dest : Fin b → ℤ) (d : ℤ)
    (f : FreeModule k n a →ₗ[Polynomial k n] FreeModule k n b)
    (j : {j // source j = d}) (i : {i // dest i = d}) :
    residueMap source dest d f (Pi.single j 1) i =
      MvPolynomial.constantCoeff (f (Pi.single j.val 1) i.val) := by
  let A : Matrix {j // dest j = d} {j // source j = d} k :=
    Matrix.of fun i j => MvPolynomial.constantCoeff (f (Pi.single j.val 1) i.val)
  change (A.mulVec (Pi.single j 1)) i = A i j
  rw [Matrix.mulVec_single_one]
  rfl

private theorem residue_apply (source : Fin a → ℤ) (dest : Fin b → ℤ) (d : ℤ)
    (f : FreeModule k n a →ₗ[Polynomial k n] FreeModule k n b)
    {v : FreeModule k n a} (hv : v ∈ freeDegreePiece source d)
    (i : {i // dest i = d}) :
    residueMap source dest d f (fun j => MvPolynomial.constantCoeff (v j.val)) i =
      MvPolynomial.constantCoeff (f v i.val) := by
  rw [constant_apply]
  let G (j : Fin a) := MvPolynomial.constantCoeff (f (Pi.single j 1) i.val) *
    MvPolynomial.constantCoeff (v j)
  change (∑ j : {j // source j = d}, G j.val) = ∑ j, G j
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j => source j = d), G j := by
      rw [show (Finset.univ : Finset {j // source j = d}) =
        (Finset.univ : Finset (Fin a)).subtype (fun j => source j = d) from by ext; simp]
      exact Finset.sum_subtype_eq_sum_filter G
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [G, const_off_degree hv hj, mul_zero]

private theorem residue_comp (source : Fin a → ℤ) (middle : Fin b → ℤ) (dest : Fin c → ℤ) (d : ℤ)
    (f : FreeModule k n a →ₗ[Polynomial k n] FreeModule k n b)
    (g : FreeModule k n b →ₗ[Polynomial k n] FreeModule k n c)
    (hf : PreservesDegree source middle f) :
    (residueMap middle dest d g).comp (residueMap source middle d f) =
      residueMap source dest d (g.comp f) := by
  apply ext_single_one
  intro j
  funext i
  rw [LinearMap.comp_apply, residue_single]
  have he : residueMap source middle d f (Pi.single j 1) =
      fun l => MvPolynomial.constantCoeff (f (Pi.single j.val 1) l.val) :=
    funext (residue_single source middle d f j)
  have hj : (Pi.single j.val 1 : FreeModule k n a) ∈ freeDegreePiece source d := by
    simpa only [j.property] using (single_mem (k := k) (n := n) source j.val)
  rw [he, residue_apply _ _ _ _ (hf d hj)]
  rfl

private theorem residue_eq_id_of_homotopy {R : FiniteGradedFreeResolution target N}
    (hR : isMinimal R) (u : LevelMaps R R)
    (hu : Homotopic R R u (fun _ => LinearMap.id)) (i : ℕ) (d : ℤ) :
    residueMap (R.shifts i) (R.shifts i) d (u i) = LinearMap.id := by
  obtain ⟨h, _, hzero, hsucc⟩ := hu
  have he (i : ℕ) (x : FreeModule k n (R.rank i)) (j : Fin (R.rank i)) :
      MvPolynomial.constantCoeff (u i x j) = MvPolynomial.constantCoeff (x j) := by
    apply sub_eq_zero.mp
    cases i with
    | zero =>
      have h0 := congrArg (fun v : FreeModule k n (R.rank 0) =>
        MvPolynomial.constantCoeff (v j)) (hzero x)
      simpa only [Pi.sub_apply, map_sub, LinearMap.id_apply, constant_diff R hR] using h0
    | succ i =>
      have hs := congrArg (fun v : FreeModule k n (R.rank (i + 1)) =>
        MvPolynomial.constantCoeff (v j)) (hsucc i x)
      simpa only [Pi.sub_apply, Pi.add_apply, map_sub, map_add, LinearMap.id_apply,
        constant_diff R hR, constant_apply_of_zero (h i) _ (constant_diff R hR i x),
        add_zero] using hs
  apply ext_single_one
  intro j
  funext l
  rw [residue_single, he, LinearMap.id_apply]
  by_cases hj : l = j
  · subst l
    simp
  · have hn : l.val ≠ j.val := fun e => hj (Subtype.ext e)
    simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hn]

theorem minimalComparison : minimalComparisonType := by
  intro k _ n r target N R T f g hR hT hf hg i d
  dsimp
  constructor
  · rw [residue_comp _ _ _ _ _ _ (f.degree i)]
    exact residue_eq_id_of_homotopy hR _ hf i d
  · rw [residue_comp _ _ _ _ _ _ (g.degree i)]
    exact residue_eq_id_of_homotopy hT _ hg i d

theorem bettiNumber_eq : bettiNumber_eqType := by
  intro k _ n r target N R T hR hT i d
  obtain ⟨f, g, hf, hg⟩ := chainComparison R T
  obtain ⟨hu, hv⟩ := minimalComparison f g hR hT hf hg i d
  let e : ({j // R.shifts i j = d} → k) ≃ₗ[k] ({j // T.shifts i j = d} → k) :=
    LinearEquiv.ofLinearMap _ _ hv hu
  have he := LinearEquiv.finrank_eq e
  simpa only [Module.finrank_pi, Fintype.card_subtype, bettiNumber,
    Specs.JointGeometry.GEO02.ResolutionDefs.bettiNumber] using he

end

end JointGeometry.GEO02.Compare
