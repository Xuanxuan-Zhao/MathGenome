import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DedekindFractionalIdeals
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DedekindTorsionFreeModules
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Finite

open scoped DirectSum nonZeroDivisors TensorProduct

namespace KTheoryFoundations.DedekindTorsionFreeModules

universe u v w

variable {R : Type u} {F : Type v} [CommRing R] [IsDedekindDomain R]
  [Field F] [Algebra R F] [IsFractionRing R F]

/-- Peel off the nonzero coordinate images of an embedded finite module. -/
private theorem decompose_of_injective (n : ℕ) :
    ∀ (M : Type w) [AddCommGroup M] [Module R M] [Module.Finite R M]
      (f : M →ₗ[R] (Fin n → F)), Function.Injective f →
      ∃ (m : ℕ) (I : Fin m → FractionalIdeal R⁰ F),
        (∀ i, I i ≠ 0) ∧ Nonempty (M ≃ₗ[R] ⨁ i, (I i : Submodule R F)) := by
  classical
  induction n with
  | zero =>
    intro M _ _ _ f hf
    let _ : Subsingleton M := hf.subsingleton
    let I : Fin 0 → FractionalIdeal R⁰ F := Fin.elim0
    exact ⟨0, I, fun i => i.elim0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  | succ n ih =>
    intro M _ _ _ f hf
    let head : M →ₗ[R] F := (LinearMap.proj (0 : Fin (n + 1))).comp f
    let tail : M →ₗ[R] (Fin n → F) := (LinearMap.funLeft R F Fin.succ).comp f
    by_cases hhead : head = 0
    · apply ih M tail
      intro x y hxy
      apply hf
      funext i
      refine Fin.cases ?_ (fun j => congrFun hxy j) i
      change head x = head y
      simp [hhead]
    · let I : FractionalIdeal R⁰ F :=
        ⟨LinearMap.range head, FractionalIdeal.isFractional_of_fg
          (Module.Finite.iff_fg.mp (inferInstance : Module.Finite R (LinearMap.range head)))⟩
      have hI : I ≠ 0 := by
        apply FractionalIdeal.coeToSubmodule_ne_bot.mp
        exact fun h => hhead (LinearMap.range_eq_bot.mp h)
      let q : M →ₗ[R] (I : Submodule R F) := head.rangeRestrict
      let _ := (DedekindFractionalIdeals.finite_projective I hI).2
      obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective head.range_rangeRestrict
      have hker : LinearMap.ker q = LinearMap.ker head := LinearMap.ker_rangeRestrict head
      let tailKer := tail.comp (LinearMap.ker head).subtype
      have ht : Function.Injective tailKer := by
        intro x y hxy
        apply Subtype.ext
        apply hf
        funext i
        refine Fin.cases ?_ (fun j => congrFun hxy j) i
        change head x = head y
        rw [LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property]
      obtain ⟨m, J, hJ, ⟨e⟩⟩ := ih (LinearMap.ker head) tailKer ht
      let family : Option (Fin m) → FractionalIdeal R⁰ F := fun i => i.elim I J
      have split : ((LinearMap.ker head) × (I : Submodule R F)) ≃ₗ[R] M :=
        lequivProdOfRightSplitExact (LinearMap.ker head).injective_subtype
          (by rw [Submodule.range_subtype, hker]) hs
      refine ⟨m + 1, fun i => family (finSuccEquiv m i), ?_, ⟨?_⟩⟩
      · intro i
        cases hi : finSuccEquiv m i with
        | none => simpa [hi, family] using hI
        | some j => simpa [hi, family] using hJ j
      · exact split.symm ≪≫ₗ LinearEquiv.prodComm R _ _ ≪≫ₗ
          (LinearEquiv.refl R _).prodCongr e ≪≫ₗ
          (DirectSum.lequivProdDirectSum (R := R)
            (α := fun i => (family i : Submodule R F))).symm ≪≫ₗ
          DirectSum.lequivCongrLeft R (M := fun i => (family i : Submodule R F))
            (finSuccEquiv m).symm

/-- A finite torsion-free module over a Dedekind domain is a finite direct sum of
nonzero fractional ideals, and is projective. -/
theorem directSum_fractionalIdeals (R : Type u) (F : Type v) (M : Type w)
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    (∃ (n : ℕ) (I : Fin n → FractionalIdeal R⁰ F),
      (∀ i, I i ≠ 0) ∧ (n = 0 ↔ Subsingleton M) ∧
      Nonempty (M ≃ₗ[R] ⨁ i, (I i : Submodule R F))) ∧ Module.Projective R M := by
  classical
  let toFiber : M →ₗ[R] F ⊗[R] M := TensorProduct.mk R F M 1
  have hinj : Function.Injective toFiber :=
    (IsLocalizedModule.injective_iff_isRegular R⁰ toFiber).2 fun d =>
      (isRegular_iff_mem_nonZeroDivisors.mpr d.property).isSMulRegular
  let coordinates := (Module.finBasis F (F ⊗[R] M)).equivFun.restrictScalars R
  obtain ⟨n, I, hI, ⟨e⟩⟩ :=
    decompose_of_injective _ M (coordinates.toLinearMap.comp toFiber)
      (coordinates.injective.comp hinj)
  refine ⟨⟨n, I, hI, ?_, ⟨e⟩⟩, ?_⟩
  · constructor
    · rintro rfl
      exact e.injective.subsingleton
    · intro hM
      by_contra hn
      let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hSub : Subsingleton (I i : Submodule R F) :=
        (e.symm.injective.comp
          (DirectSum.of_injective (β := fun j => (I j : Submodule R F)) i)).subsingleton
      exact hI i (FractionalIdeal.coeToSubmodule_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hSub))
  · let _ : ∀ i, Module.Projective R (I i : Submodule R F) :=
      fun i => (DedekindFractionalIdeals.finite_projective (I i) (hI i)).2
    exact Module.Projective.of_equiv e.symm

end KTheoryFoundations.DedekindTorsionFreeModules
