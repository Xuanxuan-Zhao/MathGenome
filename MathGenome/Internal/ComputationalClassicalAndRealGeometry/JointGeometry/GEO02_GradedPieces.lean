import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_ResolutionDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GradedPieces
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace JointGeometry.GEO02.GradedPieces

open ModuleDefs ResolutionDefs P103.Graded DirectSum
open P103.Specs.Ch06.LinearGradedNormalization (Connected)
open Specs.JointGeometry.GEO02.GradedPieces

noncomputable section

variable {k : Type*} [Field k] {n r : ℕ}

/-- Orthogonal projections with a finite reconstruction for each vector give an
internal direct sum. -/
@[instance_reducible]
private def decompositionOfProjections {M : Type*} [AddCommGroup M]
    (P : ℤ → AddSubgroup M) (p : ∀ d, M →+ P d)
    (orthogonal : ∀ d (x : P d) e, p e x = (DirectSum.of (fun i => P i) d x) e)
    (reconstruct : ∀ x, ∃ s : Finset ℤ,
      (∀ d ∉ s, p d x = 0) ∧ ∑ d ∈ s, (p d x : M) = x) :
    DirectSum.Decomposition P := by
  classical
  let s (x : M) := (reconstruct x).choose
  have hs (x : M) := (reconstruct x).choose_spec
  let F (x : M) : ⨁ i, P i := ∑ d ∈ s x, DirectSum.of (fun i => P i) d (p d x)
  have hF (x : M) (d : ℤ) : F x d = p d x := by
    simp only [F, DirectSum.sum_apply, DirectSum.of_apply]
    rw [Finset.sum_dite_eq']
    split_ifs with hd
    · rfl
    · exact (hs x).1 d hd |>.symm
  let f : M →+ ⨁ i, P i :=
    { toFun := F
      map_zero' := by ext d; rw [hF, map_zero, DirectSum.zero_apply]
      map_add' := fun x y => by ext d; rw [DirectSum.add_apply, hF, hF, hF, map_add] }
  apply DirectSum.Decomposition.ofAddHom (ℳ := P) f
  · apply AddMonoidHom.ext
    intro x
    change DirectSum.coeAddMonoidHom P (F x) = x
    simpa only [F, map_sum, DirectSum.coeAddMonoidHom_of] using (hs x).2
  · apply DirectSum.addHom_ext
    intro d x
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
    apply DirectSum.ext
    intro e
    exact (hF x e).trans (orthogonal d x e)

private theorem free_ext_coeff {f g : FreeModule k n r}
    (h : ∀ t, coefficient f t = coefficient g t) : f = g := by
  funext i
  apply MvPolynomial.ext
  intro a
  exact h (a, i)

private theorem coeff_zero_of_degree_ne (shifts : Fin r → ℤ) {d : ℤ}
    {f : FreeModule k n r} (hf : f ∈ freeDegreePiece shifts d)
    {t : Term n r} (ht : termDegree shifts t ≠ d) : coefficient f t = 0 := by
  by_contra hn
  exact ht (hf t ((mem_support _ _).mpr hn))

private theorem projection_mem (shifts : Fin r → ℤ) (d : ℤ)
    (f : FreeModule k n r) : degreeProjection shifts d f ∈ freeDegreePiece shifts d := by
  intro t ht
  by_contra hn
  exact (mem_support _ _).mp ht (by simp [hn])

private def freeProjection (shifts : Fin r → ℤ) (d : ℤ) :
    FreeModule k n r →+ (freeDegreePiece (k := k) (n := n) shifts d).toAddSubgroup where
  toFun f := ⟨degreeProjection shifts d f, projection_mem shifts d f⟩
  map_zero' := by
    apply Subtype.ext
    apply free_ext_coeff
    intro t
    change coefficient (degreeProjection shifts d 0) t = coefficient 0 t
    rw [coefficient_degreeProjection, show coefficient (0 : FreeModule k n r) t = 0 from rfl]
    split_ifs <;> rfl
  map_add' f g := by
    apply Subtype.ext
    apply free_ext_coeff
    intro t
    change coefficient (degreeProjection shifts d (f + g)) t =
      coefficient (degreeProjection shifts d f + degreeProjection shifts d g) t
    have add_coeff (x y : FreeModule k n r) :
        coefficient (x + y) t = coefficient x t + coefficient y t :=
      rfl
    rw [add_coeff, coefficient_degreeProjection, coefficient_degreeProjection,
      coefficient_degreeProjection, add_coeff]
    split_ifs <;> simp

private theorem freeProjection_of_mem (shifts : Fin r → ℤ) {d : ℤ}
    {f : FreeModule k n r} (hf : f ∈ freeDegreePiece shifts d) (e : ℤ) :
    degreeProjection shifts e f = if d = e then f else 0 := by
  apply free_ext_coeff
  intro t
  rw [coefficient_degreeProjection]
  by_cases ht : termDegree shifts t = d
  · rw [ht]
    split_ifs <;> simp [coefficient, Specs.JointGeometry.GEO02.ModuleDefs.coefficient]
  · rw [coeff_zero_of_degree_ne shifts hf ht]
    split_ifs <;> simp only [coeff_zero_of_degree_ne shifts hf ht, show coefficient (0 : FreeModule k n r) t = 0 from rfl]

@[instance_reducible]
private def freeDecomposition (shifts : Fin r → ℤ) :
    DirectSum.Decomposition (fun d => (freeDegreePiece (k := k) (n := n) shifts d).toAddSubgroup) := by
  classical
  refine decompositionOfProjections _ (freeProjection shifts) ?_ ?_
  · intro d x e
    apply Subtype.ext
    change degreeProjection shifts e (x : FreeModule k n r) = _
    by_cases h : d = e
    · subst e
      rw [DirectSum.of_eq_same]
      simpa using freeProjection_of_mem shifts x.2 d
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      simpa [h] using freeProjection_of_mem shifts x.2 e
  · intro f
    refine ⟨(support f).image (termDegree shifts), ?_, ?_⟩
    · intro d hd
      apply Subtype.ext
      apply free_ext_coeff
      intro t
      change coefficient (degreeProjection shifts d f) t = coefficient 0 t
      have hz : coefficient (0 : FreeModule k n r) t = 0 := rfl
      rw [hz, coefficient_degreeProjection]
      split_ifs with ht
      · by_contra hn
        exact hd (Finset.mem_image.mpr ⟨t, (mem_support _ _).mpr hn, ht⟩)
      · rfl
    · apply free_ext_coeff
      intro t
      change ((∑ d ∈ (support f).image (termDegree shifts),
        degreeProjection shifts d f) t.2).coeff t.1 = coefficient f t
      rw [Finset.sum_apply]
      rw [MvPolynomial.coeff_sum]
      change (∑ d ∈ (support f).image (termDegree shifts),
        coefficient (degreeProjection shifts d f) t) = coefficient f t
      simp only [coefficient_degreeProjection, Finset.sum_ite_eq]
      split_ifs with ht
      · rfl
      · by_contra hn
        exact ht (Finset.mem_image.mpr ⟨t, (mem_support _ _).mpr (Ne.symm hn), rfl⟩)

private theorem mem_polynomialPiece_iff {d : ℤ} {f : Polynomial k n} :
    f ∈ polynomialPiece k n d ↔ ∀ a ∈ f.support, (a.degree : ℤ) = d := by
  by_cases hd : d < 0
  · rw [polynomialPiece, ite_eq_left hd, Submodule.mem_bot]
    constructor
    · rintro rfl
      simp
    · intro h
      apply MvPolynomial.ext
      intro a
      rw [AddMonoidAlgebra.coeff_zero]
      by_contra hn
      have h' := h a (MvPolynomial.mem_support_iff.mpr hn)
      omega
  · rw [polynomialPiece, ite_eq_right hd, MvPolynomial.mem_homogeneousSubmodule]
    constructor
    · intro h a ha
      have hh := h (MvPolynomial.mem_support_iff.mp ha)
      change Finsupp.weight (fun _ => (1 : ℕ)) a = d.toNat at hh
      rw [← Finsupp.degree_eq_weight_one] at hh
      omega
    · intro h a ha
      change Finsupp.weight (fun _ => (1 : ℕ)) a = d.toNat
      rw [← Finsupp.degree_eq_weight_one]
      have hh := h a (MvPolynomial.mem_support_iff.mpr ha)
      omega

private theorem polynomial_mul_mem {d e : ℤ} {f g : Polynomial k n}
    (hf : f ∈ polynomialPiece k n d) (hg : g ∈ polynomialPiece k n e) :
    f * g ∈ polynomialPiece k n (d + e) := by
  by_cases hd : d < 0
  · have hf0 : f = 0 := by simpa [polynomialPiece, hd] using hf
    simp [hf0]
  by_cases he : e < 0
  · have hg0 : g = 0 := by simpa [polynomialPiece, he] using hg
    simp [hg0]
  rw [polynomialPiece, ite_eq_right hd, MvPolynomial.mem_homogeneousSubmodule] at hf
  rw [polynomialPiece, ite_eq_right he, MvPolynomial.mem_homogeneousSubmodule] at hg
  rw [polynomialPiece, ite_eq_right (by omega), MvPolynomial.mem_homogeneousSubmodule]
  have h : (d + e).toNat = d.toNat + e.toNat := by omega
  rw [h]
  exact hf.mul hg

private theorem free_smul_mem {shifts : Fin r → ℤ} {d e : ℤ}
    {a : Polynomial k n} {f : FreeModule k n r}
    (ha : a ∈ polynomialPiece k n d) (hf : f ∈ freeDegreePiece shifts e) :
    a • f ∈ freeDegreePiece shifts (d + e) := by
  intro t ht
  obtain ⟨b, i⟩ := t
  by_contra h
  apply (mem_support _ _).mp ht
  change (a * f i).coeff b = 0
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro c hc
  by_contra hn
  have hsum := Finset.mem_antidiagonal.mp hc
  have ha' := mem_polynomialPiece_iff.mp ha c.1
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hn))
  have hf' := hf (c.2, i) ((mem_support _ _).mpr (right_ne_zero_of_mul hn))
  simp only [Specs.JointGeometry.GEO02.ModuleDefs.termDegree] at hf' h
  rw [Finsupp.degree_eq_sum] at ha'
  rw [← hsum] at h
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Nat.cast_add] at h
  omega

/-- The shifted grading on the finite free module. -/
def freeGrading (G : NonnegativeGrading (Polynomial k n))
    (hG : ∀ d, G.piece d = (polynomialPiece k n d).toAddSubgroup) (shifts : Fin r → ℤ) :
    ModuleGrading G (FreeModule k n r) where
  piece d := (freeDegreePiece shifts d).toAddSubgroup
  decomposition := freeDecomposition shifts
  compatible := by
    constructor
    intro d e a f ha hf
    rw [hG] at ha
    exact free_smul_mem ha hf


private theorem free_decompose_apply (shifts : Fin r → ℤ) (f : FreeModule k n r) (d : ℤ) :
    letI := freeDecomposition (k := k) (n := n) shifts
    (decompose (fun e => (freeDegreePiece shifts e).toAddSubgroup) f d : FreeModule k n r) =
      degreeProjection shifts d f := by
  let P (e : ℤ) := (freeDegreePiece (k := k) (n := n) shifts e).toAddSubgroup
  let _ := freeDecomposition (k := k) (n := n) shifts
  change (decompose P f d : FreeModule k n r) = degreeProjection shifts d f
  induction f using DirectSum.Decomposition.inductionOn P with
  | zero =>
    rw [DirectSum.decompose_zero, DirectSum.zero_apply]
    exact congrArg Subtype.val (map_zero (freeProjection (k := k) (n := n) shifts d)).symm
  | add f g hf hg =>
    rw [DirectSum.decompose_add, DirectSum.add_apply]
    change (decompose P f d : FreeModule k n r) + (decompose P g d : FreeModule k n r) = _
    rw [hf, hg]
    exact congrArg Subtype.val (map_add (freeProjection shifts d) f g).symm
  | @homogeneous e x =>
    rw [freeProjection_of_mem shifts x.2 d]
    by_cases h : e = d
    · subst e
      simp
    · simpa [h] using DirectSum.decompose_of_mem_ne P x.2 h

/-- A surjective additive map induces a decomposition on the images of the pieces
when its kernel is closed under taking homogeneous components. -/
@[instance_reducible]
private def imageDecomposition {M L : Type*} [AddCommGroup M] [AddCommGroup L]
    (P : ℤ → AddSubgroup M) (Q : ℤ → AddSubgroup L) [DirectSum.Decomposition P]
    (q : M →+ L) (hq : Function.Surjective q)
    (hQ : ∀ d y, y ∈ Q d ↔ ∃ x ∈ P d, q x = y)
    (hker : ∀ x, q x = 0 → ∀ d, q (decompose P x d : M) = 0) :
    DirectSum.Decomposition Q := by
  classical
  let g (d : ℤ) : P d →+ Q d :=
    { toFun x := ⟨q x, (hQ d _).mpr ⟨x, x.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero q)
      map_add' x y := Subtype.ext (map_add q (x : M) (y : M)) }
  let f := (DirectSum.map g).comp (decomposeAddEquiv P).toAddMonoidHom
  let F (y : L) := f (hq y).choose
  have hf (x : M) (hx : q x = 0) : f x = 0 := by
    apply DirectSum.ext
    intro d
    apply Subtype.ext
    exact hker x hx d
  have hF (x : M) : F (q x) = f x := by
    apply sub_eq_zero.mp
    change f (hq (q x)).choose - f x = 0
    rw [← map_sub, hf]
    rw [map_sub, (hq (q x)).choose_spec, sub_self]
  let F' : L →+ ⨁ i, Q i :=
    { toFun := F
      map_zero' := by rw [← map_zero q, hF, map_zero]
      map_add' := by
        intro y z
        obtain ⟨x, rfl⟩ := hq y
        obtain ⟨w, rfl⟩ := hq z
        change F (q x + q w) = F (q x) + F (q w)
        rw [← map_add, hF, hF, hF, map_add] }
  apply DirectSum.Decomposition.ofAddHom (ℳ := Q) F'
  · apply AddMonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hq y
    change DirectSum.coeAddMonoidHom Q (F (q x)) = q x
    rw [hF]
    have he : (DirectSum.coeAddMonoidHom Q).comp (DirectSum.map g) =
        q.comp (DirectSum.coeAddMonoidHom P) := by
      apply DirectSum.addHom_ext
      intro d v
      simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
      rfl
    exact (DFunLike.congr_fun he (decompose P x)).trans
      (congrArg q ((decompose P).left_inv x))
  · apply DirectSum.addHom_ext
    intro d y
    obtain ⟨x, hx, hxy⟩ := (hQ d y).mp y.2
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
    change F (y : L) = DirectSum.of (fun i => Q i) d y
    rw [← hxy, hF]
    change DirectSum.map g (decompose P x) = _
    rw [decompose_of_mem P hx, DirectSum.map_of]
    congr 1
    exact Subtype.ext hxy

private theorem rankOneEval_mem (f : FreeModule k n 1) (d : ℤ) :
    rankOneEval k n f ∈ polynomialPiece k n d ↔
      f ∈ freeDegreePiece (fun _ : Fin 1 => 0) d := by
  rw [mem_polynomialPiece_iff]
  constructor
  · intro h t ht
    obtain ⟨a, i⟩ := t
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have h' := h a (MvPolynomial.mem_support_iff.mpr ((mem_support _ _).mp ht))
    simpa [Specs.JointGeometry.GEO02.ModuleDefs.termDegree, Finsupp.degree_eq_sum] using h'
  · intro h a ha
    have h' := h (a, 0) ((mem_support _ _).mpr (MvPolynomial.mem_support_iff.mp ha))
    simpa [Specs.JointGeometry.GEO02.ModuleDefs.termDegree, Finsupp.degree_eq_sum] using h'

/-- The usual polynomial ring grading, extended by zero in negative degrees. -/
def polynomialGrading (k : Type*) [Field k] (n : ℕ) : NonnegativeGrading (Polynomial k n) where
  piece d := (polynomialPiece k n d).toAddSubgroup
  grading :=
    { one_mem := by
        change (1 : Polynomial k n) ∈ polynomialPiece k n 0
        rw [polynomialPiece, ite_eq_right (by omega), Int.toNat_zero,
          MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_one (Fin n) k
      mul_mem := by
        intro d e f g hf hg
        exact polynomial_mul_mem hf hg
      toDecomposition := by
        letI := freeDecomposition (k := k) (n := n) (fun _ : Fin 1 => 0)
        let E := rankOneEval k n
        refine imageDecomposition (fun d => (freeDegreePiece (fun _ : Fin 1 => 0) d).toAddSubgroup)
          _ E.toLinearMap.toAddMonoidHom E.surjective ?_ ?_
        · intro d y
          constructor
          · intro hy
            exact ⟨E.symm y, (rankOneEval_mem _ _).mp (by simpa [E] using hy), E.apply_symm_apply y⟩
          · rintro ⟨x, hx, rfl⟩
            exact (rankOneEval_mem x d).mpr hx
        · intro x hx d
          have hx' : x = 0 := E.injective (hx.trans (map_zero E).symm)
          simp [hx'] }
  negative d hd := by simp [polynomialPiece, hd]

theorem polynomialGrading_connected (k : Type*) [Field k] (n : ℕ) :
    Connected k (polynomialGrading k n) := by
  intro f
  change f ∈ polynomialPiece k n 0 ↔ _
  rw [polynomialPiece, ite_eq_right (by omega), Int.toNat_zero,
    MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C]
  exact ⟨fun h => ⟨_, h.symm⟩, by rintro ⟨c, rfl⟩; simp [MvPolynomial.algebraMap_eq]⟩

theorem polynomialGrading_standard (k : Type*) [Field k] (n : ℕ) :
    Specs.P103.Graded.standardValue (polynomialGrading k n) := by
  classical
  let G := polynomialGrading k n
  let X : Fin n → Polynomial k n := MvPolynomial.X
  refine ⟨Finset.univ.image X, ?_, ?_⟩
  · intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    change X i ∈ polynomialPiece k n 1
    simpa [polynomialPiece, MvPolynomial.mem_homogeneousSubmodule] using
      (MvPolynomial.isHomogeneous_X (R := k) i)
  · have hset : (↑(Finset.univ.image X) : Set (Polynomial k n)) = Set.range X := by simp
    rw [hset]
    let B := Algebra.adjoin (Base G) (Set.range X)
    let A : Subalgebra k (Polynomial k n) :=
      { __ := B.toSubsemiring
        algebraMap_mem' c := by
          have hc : algebraMap k (Polynomial k n) c ∈ G.piece 0 :=
            (polynomialGrading_connected k n _).mpr ⟨c, rfl⟩
          exact B.algebraMap_mem ⟨_, hc⟩ }
    have hA : A = ⊤ := by
      apply top_unique
      rw [← MvPolynomial.adjoin_range_X]
      exact Algebra.adjoin_le fun x hx => (Algebra.subset_adjoin hx : x ∈ B)
    change B = ⊤
    apply top_unique
    intro f _
    change f ∈ A
    rw [hA]
    trivial


/-- Only finitely many terms have a given shifted degree. -/
private theorem finite_degree_terms (shifts : Fin r → ℤ) (d : ℤ) :
    Finite {t : Term n r // termDegree shifts t = d} := by
  let B := ∑ i, (d - shifts i).toNat
  have hbound (t : {t : Term n r // termDegree shifts t = d}) (j : Fin n) :
      t.1.1 j < B + 1 := by
    have h := t.2
    change ((∑ a, t.1.1 a : ℕ) : ℤ) + shifts t.1.2 = d at h
    have hsum : (∑ a, t.1.1 a) = (d - shifts t.1.2).toNat := by omega
    have hle : t.1.1 j ≤ ∑ a, t.1.1 a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hB : (d - shifts t.1.2).toNat ≤ B :=
      Finset.single_le_sum (f := fun i => (d - shifts i).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1.2)
    omega
  let pack (t : {t : Term n r // termDegree shifts t = d}) :
      (Fin n → Fin (B + 1)) × Fin r := (fun j => ⟨t.1.1 j, hbound t j⟩, t.1.2)
  refine Finite.of_injective pack ?_
  intro t u h
  apply Subtype.ext
  apply Prod.ext
  · apply Finsupp.ext
    intro j
    exact congrArg (fun p : (Fin n → Fin (B + 1)) × Fin r => (p.1 j).val) h
  · exact congrArg (fun p : (Fin n → Fin (B + 1)) × Fin r => p.2) h

theorem freeDegreePiece_finite (shifts : Fin r → ℤ) (d : ℤ) :
    Module.Finite k (freeDegreePiece (k := k) (n := n) shifts d) := by
  classical
  let T := {t : Term n r // termDegree shifts t = d}
  let _ : Finite T := finite_degree_terms shifts d
  let _ : Fintype T := Fintype.ofFinite T
  let f : freeDegreePiece (k := k) (n := n) shifts d →ₗ[k] (T → k) :=
    LinearMap.pi fun t =>
      ((MvPolynomial.lcoeff k t.1.1).comp (LinearMap.proj t.1.2)).comp
        (freeDegreePiece (k := k) (n := n) shifts d).subtype
  refine FiniteDimensional.of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply free_ext_coeff
  intro t
  by_cases ht : termDegree shifts t = d
  · exact congrFun h ⟨t, ht⟩
  · rw [coeff_zero_of_degree_ne shifts x.2 ht, coeff_zero_of_degree_ne shifts y.2 ht]

theorem polynomialPiece_finite (k : Type*) [Field k] (n : ℕ) (d : ℤ) :
    Module.Finite k (polynomialPiece k n d) := by
  let P := freeDegreePiece (k := k) (n := n) (fun _ : Fin 1 => 0) d
  let Q := polynomialPiece k n d
  let E := rankOneEval k n
  let E' := E.symm.restrictScalars k
  let _ : Module.Finite k P := freeDegreePiece_finite _ _
  have hmem (y : Q) : E' (y : Polynomial k n) ∈ P := by
    apply (rankOneEval_mem _ d).mp
    change E (E.symm (y : Polynomial k n)) ∈ Q
    rw [E.apply_symm_apply]
    exact y.2
  let f : Q →ₗ[k] P := (E'.toLinearMap.comp Q.subtype).codRestrict P hmem
  apply FiniteDimensional.of_injective f
  intro x y h
  apply Subtype.ext
  exact E.symm.injective (congrArg Subtype.val h)

theorem quotientDegreePiece_finite (shifts : Fin r → ℤ)
    (N : Submodule (Polynomial k n) (FreeModule k n r)) (d : ℤ) :
    Module.Finite k (quotientDegreePiece shifts N d) := by
  let _ := freeDegreePiece_finite (k := k) (n := n) shifts d
  exact Module.Finite.map _ _

/-- Grading of a quotient by a submodule closed under homogeneous projections. -/
def quotientGrading (G : NonnegativeGrading (Polynomial k n))
    (hG : ∀ d, G.piece d = (polynomialPiece k n d).toAddSubgroup)
    (shifts : Fin r → ℤ) (N : Submodule (Polynomial k n) (FreeModule k n r))
    (hN : isHomogeneousSubmodule shifts N) : ModuleGrading G (FreeModule k n r ⧸ N) where
  piece d := (quotientDegreePiece shifts N d).toAddSubgroup
  decomposition := by
    letI := freeDecomposition (k := k) (n := n) shifts
    refine imageDecomposition (fun d => (freeDegreePiece shifts d).toAddSubgroup) _
      N.mkQ.toAddMonoidHom N.mkQ_surjective (fun _ _ => Iff.rfl) ?_
    intro x hx d
    change N.mkQ x = 0 at hx
    change N.mkQ _ = 0
    rw [free_decompose_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hN d x (by simpa using hx)
  compatible := by
    constructor
    intro d e a f ha hf
    rw [hG] at ha
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hf
    exact Submodule.mem_map.mpr ⟨a • x, free_smul_mem ha hx, map_smul N.mkQ a x⟩

private theorem rankOneProjectionEval (d : ℤ) (f : FreeModule k n 1) :
    rankOneEval k n (degreeProjection (fun _ : Fin 1 => 0) d f) =
      if d < 0 then 0 else MvPolynomial.homogeneousComponent d.toNat (rankOneEval k n f) := by
  apply MvPolynomial.ext
  intro a
  change coefficient (degreeProjection (fun _ : Fin 1 => 0) d f) (a, 0) = _
  rw [coefficient_degreeProjection]
  simp only [Specs.JointGeometry.GEO02.ModuleDefs.termDegree, add_zero, ← Finsupp.degree_eq_sum]
  by_cases hd : d < 0
  · rw [ite_eq_left hd, ite_eq_right (by omega)]
    rfl
  · rw [ite_eq_right hd, MvPolynomial.coeff_homogeneousComponent]
    have he : ((a.degree : ℤ) = d) ↔ a.degree = d.toNat := by omega
    simp only [he]
    rfl

theorem rankOneSubmodule_homogeneous (I : Ideal (Polynomial k n))
    (hI : ∀ (e : ℕ) (f : Polynomial k n), f ∈ I → MvPolynomial.homogeneousComponent e f ∈ I) :
    isHomogeneousSubmodule (fun _ : Fin 1 => 0) (rankOneSubmodule I) := by
  intro d f hf
  change rankOneEval k n f ∈ I at hf
  change rankOneEval k n (degreeProjection (fun _ : Fin 1 => 0) d f) ∈ I
  rw [rankOneProjectionEval]
  split_ifs
  · exact I.zero_mem
  · exact hI _ _ hf

theorem rankOneQuotientEquiv_map_piece (I : Ideal (Polynomial k n)) (d : ℤ) :
    (quotientDegreePiece (fun _ : Fin 1 => 0) (rankOneSubmodule I) d).map
      ((rankOneQuotientEquiv I).toLinearMap.restrictScalars k) = idealQuotientPiece I d := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨rankOneEval k n x, (rankOneEval_mem _ _).mpr hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    let E := rankOneEval k n
    have hx : E.symm p ∈ freeDegreePiece (fun _ : Fin 1 => 0) d :=
      (rankOneEval_mem _ _).mp (by simpa [E] using hp)
    refine ⟨(rankOneSubmodule I).mkQ (E.symm p), ⟨E.symm p, hx, rfl⟩, ?_⟩
    change (I : Submodule _ _).mkQ (E (E.symm p)) = (I : Submodule _ _).mkQ p
    rw [E.apply_symm_apply]

/-- The quotient grading on the ordinary polynomial quotient as an S-module. -/
def idealQuotientGrading (G : NonnegativeGrading (Polynomial k n))
    (hG : ∀ d, G.piece d = (polynomialPiece k n d).toAddSubgroup)
    (I : Ideal (Polynomial k n))
    (hI : ∀ (e : ℕ) (f : Polynomial k n), f ∈ I → MvPolynomial.homogeneousComponent e f ∈ I) :
    ModuleGrading G (Polynomial k n ⧸ I) where
  piece d := (idealQuotientPiece I d).toAddSubgroup
  decomposition := by
    let U := quotientGrading G hG _ _ (rankOneSubmodule_homogeneous I hI)
    let E := rankOneQuotientEquiv I
    refine imageDecomposition U.piece _ E.toLinearMap.toAddMonoidHom E.surjective ?_ ?_
    · intro d y
      change y ∈ idealQuotientPiece I d ↔ _
      rw [← rankOneQuotientEquiv_map_piece]
      rfl
    · intro x hx d
      have hx' : x = 0 := E.injective (hx.trans (map_zero E).symm)
      simp [hx']
  compatible := by
    constructor
    intro d e a f ha hf
    rw [hG] at ha
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hf
    exact Submodule.mem_map.mpr ⟨a * x, polynomial_mul_mem ha hx,
      map_smul (I : Submodule _ _).mkQ a x⟩

theorem idealQuotientPiece_finite (I : Ideal (Polynomial k n)) (d : ℤ) :
    Module.Finite k (idealQuotientPiece I d) := by
  let _ := polynomialPiece_finite k n d
  exact Module.Finite.map _ _

theorem polynomialGrading_exists : polynomialGradingType :=
  fun k _ n => ⟨polynomialGrading k n, fun _ => rfl, polynomialGrading_connected k n,
    polynomialGrading_standard k n, polynomialPiece_finite k n⟩

theorem freeGrading_exists : freeGradingType :=
  fun {_} _ {_ _} G hG shifts => ⟨freeGrading G hG shifts, fun _ => rfl, freeDegreePiece_finite shifts⟩

theorem quotientGrading_exists : quotientGradingType :=
  fun {_} _ {_ _} G hG shifts N hN =>
    ⟨quotientGrading G hG shifts N hN, fun _ => rfl, quotientDegreePiece_finite shifts N⟩

theorem idealQuotientGrading_exists : idealQuotientGradingType :=
  fun {_} _ {_} G hG I hI => ⟨rankOneSubmodule_homogeneous I hI, idealQuotientGrading G hG I hI,
    fun _ => rfl, rankOneQuotientEquiv_map_piece I, idealQuotientPiece_finite I⟩

end

end JointGeometry.GEO02.GradedPieces
