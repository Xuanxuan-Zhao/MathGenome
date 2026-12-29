import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MinorSupport
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GermAlgebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section
open FourVolumes.AN05 Matrix Module
open scoped TensorProduct
namespace JointExpansions.AN19
open MinorSpec

theorem commonDenominator : MinorSpec.commonDenominator := by
  intro R M _ _ _ _ e
  let p : PrimeSpectrum R := ⟨RingHom.ker e, RingHom.ker_isPrime e⟩
  rw [← Module.notMem_support_iff (p := p), Module.mem_support_iff_of_finite,
    IsConcreteLE.not_le_iff_exists]
  rfl

variable {s r n : ℕ} {R B : Type*} [CommRing R] [CommRing B]

private theorem minor_of_range (A : Matrix (Fin s) (Fin r) ℂ)
    (h : LinearMap.range A.mulVecLin = ⊤) : fullMinor A := by
  classical
  rw [range_mulVecLin] at h
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℂ A.col
  let := Fintype.ofInjective a ha
  let b := Basis.mk hi (hs.trans h).ge
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin s) = Fintype.card κ by
    simpa using finrank_eq_card_basis b)
  let j : Fin s ↪ Fin r := ⟨a ∘ e, ha.comp e.injective⟩
  refine ⟨j, IsUnit.ne_zero ((isUnit_iff_isUnit_det _).mp
    (mulVec_surjective_iff_isUnit.mp ?_))⟩
  change Function.Surjective (A.submatrix id j).mulVecLin
  rw [← LinearMap.range_eq_top, range_mulVecLin]
  change Submodule.span ℂ (Set.range ((A.col ∘ a) ∘ e)) = ⊤
  rw [e.surjective.range_comp, hs, h]

private theorem det_ann (A : Matrix (Fin s) (Fin r) R) (j : Fin s ↪ Fin r) :
    (A.submatrix id j).det ∈ annihilator R (Coker A) := by
  let D := A.submatrix id j
  rw [mem_annihilator]
  intro m
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  have le : LinearMap.range D.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [range_mulVecLin, range_mulVecLin]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨j i,rfl⟩)
  apply le
  refine ⟨D.adjugate *ᵥ v, ?_⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

private theorem range_of_images (A : Matrix (Fin s) (Fin r) B) (f : R →+* B)
    (h : ∀ v : Fin s → R, f ∘ v ∈ LinearMap.range A.mulVecLin) :
    LinearMap.range A.mulVecLin = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun B (Fin s)).span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have eq : f ∘ Pi.single i 1 = Pi.basisFun B (Fin s) i := by
    ext k
    by_cases hk : k = i <;> simp [hk]
  rw [← eq]
  exact h _

private theorem ann_minor (A : Matrix (Fin s) (Fin r) R) (e : R →+* ℂ) :
    (∃ a ∈ annihilator R (Coker A), e a ≠ 0) ↔ fullMinor (A.map e) := by
  constructor
  · rintro ⟨a,ha,hn⟩
    apply minor_of_range
    apply range_of_images _ e
    intro v
    have hv := (mem_annihilator.mp ha) (Submodule.Quotient.mk v)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨w, hw⟩ := hv
    have he : (A.map e).mulVecLin (e ∘ w) = e a • (e ∘ v) := by
      funext i
      rw [mulVecLin_apply, ← RingHom.map_mulVec, ← mulVecLin_apply, hw]
      exact map_mul e a (v i)
    refine ⟨(e a)⁻¹ • (e ∘ w), ?_⟩
    rw [map_smul, he, inv_smul_smul₀ hn]
  · rintro ⟨j,hj⟩
    refine ⟨_, det_ann A j, ?_⟩
    rw [RingHom.map_det]
    exact hj

private theorem tensor_range [Algebra R B] (A : Matrix (Fin s) (Fin r) R)
    (h : Subsingleton (B ⊗[R] Coker A)) :
    LinearMap.range (A.map (algebraMap R B)).mulVecLin = ⊤ := by
  let f := algebraMap R B
  let N := LinearMap.range (A.map f).mulVecLin
  let Q := (Fin s → B) ⧸ N
  let g : (Fin s → R) →ₗ[R] Q :=
    { toFun := fun v => N.mkQ (f ∘ v)
      map_add' := by
        intro v w
        rw [← map_add]
        congr 1
        funext i
        exact map_add f _ _
      map_smul' := by
        intro a v
        change N.mkQ (f ∘ (a • v)) = a • N.mkQ (f ∘ v)
        rw [← IsScalarTower.algebraMap_smul B a (N.mkQ (f ∘ v))]
        rw [← map_smul]
        congr 1
        funext i
        exact map_mul f _ _ }
  have hg : LinearMap.range A.mulVecLin ≤ LinearMap.ker g := by
    rintro _ ⟨w,rfl⟩
    change N.mkQ (f ∘ A.mulVecLin w) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨f ∘ w, funext fun i => (f.map_mulVec A w i).symm⟩
  let l := (LinearMap.range A.mulVecLin).liftQ g hg
  apply range_of_images _ f
  intro v
  have hv := congrArg (l.liftBaseChange B)
    (h.elim ((1 : B) ⊗ₜ[R] (Submodule.Quotient.mk v : Coker A)) 0)
  rw [LinearMap.liftBaseChange_tmul, one_smul, map_zero] at hv
  exact (Submodule.Quotient.mk_eq_zero N).mp hv

private theorem tensor_zero [Algebra R B] {M : Type*} [AddCommGroup M] [Module R M]
    {a : R} (ha : a ∈ annihilator R M) (hu : IsUnit (algebraMap R B a)) :
    Subsingleton (B ⊗[R] M) := by
  rw [subsingleton_iff_forall_eq 0]
  intro t
  induction t with
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul b m =>
    have hc : algebraMap R B a * (↑(hu.unit⁻¹) * b) = b := by
      change (↑hu.unit : B) * _ = b
      rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [← hc, ← Algebra.smul_def, TensorProduct.smul_tmul, mem_annihilator.mp ha m,
      TensorProduct.tmul_zero]

private theorem pull_value (n k : ℕ) (a : Rn n) :
    germValue 0 (pullBase n k a) = germValue 0 a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    change germValue 0 (adjoinLast (n+k) (pullBase n k a)) = _
    generalize pullBase n k a = u
    rcases u with ⟨_,g,_,rfl⟩
    rfl

private theorem extend_value (z : Cn n) :
    (germValue 0).comp (extend z) = atCovector z := by
  apply MvPolynomial.ringHom_ext <;> intro a
  · simp only [extend, atCovector, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    exact pull_value _ _ _
  · unfold extend atCovector
    rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', map_add]
    exact add_zero (z a)

private theorem zero_range (A : Matrix (Fin s) (Fin r) R)
    (h : LinearMap.range A.mulVecLin = ⊤) : Subsingleton (Coker A) := by
  rw [subsingleton_iff_forall_eq 0]
  intro m
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [Submodule.Quotient.mk_eq_zero, h]
  trivial

private theorem analytic_test (A : Matrix (Fin s) (Fin r) (Rn n)) :
    Subsingleton (Coker A) ↔ fullMinor (A.map (germValue 0)) := by
  rw [← ann_minor]
  constructor
  · intro h
    exact ⟨1, mem_annihilator.mpr (fun _ => h.elim _ _), by simp⟩
  · rintro ⟨a,ha,h⟩
    rw [subsingleton_iff_forall_eq 0]
    exact fun m => (germUnit a |>.mpr h).smul_eq_zero.mp (mem_annihilator.mp ha m)

theorem minorSupport : MinorSpec.minorSupport := by
  intro n s r A z
  let := (extend z).toAlgebra
  have ha := analytic_test (A.map (extend z))
  have eq : (A.map (extend z)).map (germValue 0) = A.map (atCovector z) :=
    congrArg (fun f : Symbols n →+* ℂ => A.map f) (extend_value z)
  rw [eq] at ha
  have ht : Subsingleton (Rn (n+n) ⊗[Symbols n] Coker A) ↔
      fullMinor (A.map (atCovector z)) := by
    constructor
    · intro h
      exact ha.mp (zero_range _ (tensor_range A h))
    · intro h
      obtain ⟨a,hann,hne⟩ := (ann_minor _ _).mpr h
      apply tensor_zero hann
      apply (germUnit _).mpr
      rw [← extend_value] at hne
      exact hne
  refine ⟨commonDenominator (atCovector z) |>.trans (ann_minor A _), ha, ht, ?_⟩
  rw [← not_subsingleton_iff_nontrivial, ht, ← ann_minor]
  simp

theorem boundary : MinorSpec.boundary := by
  constructor
  · intro r A
    exact ⟨⟨Function.Embedding.ofIsEmpty, by rw [det_isEmpty]; exact one_ne_zero⟩,
      fun _ => det_isEmpty⟩
  · intro s r h A
    have hn : ¬fullMinor A := by
      rintro ⟨j,_⟩
      exact h.not_ge (by simpa using Fintype.card_le_of_injective j j.injective)
    refine ⟨hn, not_subsingleton_iff_nontrivial.mp fun hs => hn (minor_of_range A ?_)⟩
    apply LinearMap.range_eq_top.mpr
    intro v
    exact (Submodule.Quotient.mk_eq_zero _).mp (hs.elim (Submodule.Quotient.mk v) 0)

end JointExpansions.AN19
