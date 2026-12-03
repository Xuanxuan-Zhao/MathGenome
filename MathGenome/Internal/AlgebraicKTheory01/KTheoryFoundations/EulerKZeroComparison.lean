import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ModuleGZero
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ResolutionEulerAdditivity
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.EulerKZeroComparison
import Mathlib.Algebra.Homology.Single
import Mathlib.Tactic.Abel
import Batteries.Tactic.OpenPrivate

/-! The Euler class is inverse to the canonical comparison from K₀ to G₀. -/

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators ZeroObject

universe u v

namespace KTheoryFoundations

noncomputable section

namespace FiniteProjectiveResolution

variable {R : Type u} [Ring R]

private def single (A : FiniteProjective.{u, max u v} R) :
    FiniteProjectiveResolution R A.obj := by
  let C := (ChainComplex.single₀ (ModuleCat.{max u v} Rᵐᵒᵖ)).obj A.obj
  have hzero (n : ℕ) (hn : n ≠ 0) : Subsingleton (C.X n) :=
    ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 A.obj n hn)
  refine
    { resolution :=
        { complex := C
          ε := LinearMap.id
          surjective := Function.surjective_id
          exact_zero := by
            change LinearMap.range (0 : C.X 1 →ₗ[Rᵐᵒᵖ] A.obj) = LinearMap.ker LinearMap.id
            simp
          exact_succ := fun n => by
            let := hzero (n + 1) (Nat.succ_ne_zero n)
            exact Subsingleton.elim _ _ }
      length := 1
      zero_above := fun n hn => hzero n (Nat.ne_of_gt hn)
      projective := fun n => by
        cases n with
        | zero => exact A.property.2
        | succ n =>
          let := hzero (n + 1) (Nat.succ_ne_zero n)
          infer_instance
      finite := fun n => by
        cases n with
        | zero => exact A.property.1
        | succ n =>
          let := hzero (n + 1) (Nat.succ_ne_zero n)
          exact Module.Finite.of_finite }

private theorem euler_single (A : FiniteProjective.{u, max u v} R) :
    (single A).euler = KZero.of A := by
  change (∑ j ∈ Finset.range 1, ((-1 : ℤ) ^ j) • KZero.of ((single A).term j)) = _
  simp only [Finset.sum_range_one, pow_zero, one_zsmul]
  rfl

private def transport {M N : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module Rᵐᵒᵖ N] (P : FiniteProjectiveResolution R M)
    (e : M ≃ₗ[Rᵐᵒᵖ] N) : FiniteProjectiveResolution R N where
  resolution :=
    { P.resolution with
      ε := e.toLinearMap.comp P.resolution.ε
      surjective := e.surjective.comp P.resolution.surjective
      exact_zero := by
        rw [LinearEquiv.ker_comp, P.resolution.exact_zero] }
  projective := P.projective
  finite := P.finite
  length := P.length
  zero_above := P.zero_above

end FiniteProjectiveResolution

namespace GZero

open private ofObj_zero from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ExactRelationGroupProperties
open private projectiveClass_surjective from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ModuleGZero

variable {R : Type u} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]

private theorem of_subsingleton (X : FiniteModuleCategory.{u, v} R) [Subsingleton X.obj] :
    of X = 0 := by
  have hX : IsZero X := IsZero.of_full_of_faithful_of_isZero
    (FiniteModuleCategory.inclusion R) X (ModuleCat.isZero_of_subsingleton X.obj)
  exact (ExactKZero.ofObj_iso (FiniteModuleCategory.exactStructure R)
    (hX.iso (isZero_zero _))).trans (ofObj_zero _)

private def kernelModule {X Y : FiniteModuleCategory.{u, v} R}
    (p : X.obj →ₗ[Rᵐᵒᵖ] Y.obj) : FiniteModuleCategory.{u, v} R :=
  letI : Module.Finite Rᵐᵒᵖ X.obj := X.property
  ⟨ModuleCat.of Rᵐᵒᵖ (LinearMap.ker p), inferInstance⟩

private theorem of_surjective {X Y : FiniteModuleCategory.{u, v} R}
    (p : X.obj →ₗ[Rᵐᵒᵖ] Y.obj) (hp : Function.Surjective p) :
    of X = of (kernelModule p) + of Y := by
  let S : ShortComplex (FiniteModuleCategory.{u, v} R) :=
    ShortComplex.mk (X₁ := kernelModule p) (X₂ := X) (X₃ := Y)
      (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.ker p).subtype))
      (ObjectProperty.homMk (ModuleCat.ofHom p))
      (by
        apply (FiniteModuleCategory.inclusion R).map_injective
        exact p.shortComplexKer.zero)
  have hS : (S.map (FiniteModuleCategory.inclusion R)).ShortExact :=
    LinearMap.shortExact_shortComplexKer hp
  exact ExactKZero.ofObj_conflation _ ((FiniteModuleCategory.isConflation_iff R S).mpr hS)

section Cycles

open FiniteProjectiveResolution

variable (M : FiniteModuleCategory.{u, max u v} R)
variable (P : FiniteProjectiveResolution R M.obj)

private abbrev termModule (n : ℕ) : FiniteModuleCategory.{u, max u v} R :=
  (FiniteProjective.toFiniteModule R).obj (P.term n)

private abbrev previousTerm : ℕ → FiniteModuleCategory.{u, max u v} R
  | 0 => M
  | n + 1 => termModule M P n

private abbrev differential : (n : ℕ) →
    (termModule M P n).obj →ₗ[Rᵐᵒᵖ] (previousTerm M P n).obj
  | 0 => P.resolution.ε
  | n + 1 => (P.resolution.complex.d (n + 1) n).hom

omit [IsNoetherianRing Rᵐᵒᵖ] in
private theorem differential_exact (n : ℕ) :
    Function.Exact (differential M P (n + 1)) (differential M P n) :=
  LinearMap.exact_iff.mpr (match n with
    | 0 => P.resolution.exact_zero.symm
    | n + 1 => (P.resolution.exact_succ n).symm)

-- The index is the degree of the term surjecting onto the cycle module.
private abbrev cycles : ℕ → FiniteModuleCategory.{u, max u v} R
  | 0 => M
  | n + 1 => kernelModule (differential M P n)

private def toCycles : (n : ℕ) → (termModule M P n).obj →ₗ[Rᵐᵒᵖ] (cycles M P n).obj
  | 0 => P.resolution.ε
  | n + 1 => (differential M P (n + 1)).codRestrict (LinearMap.ker (differential M P n))
      ((differential_exact M P n).apply_apply_eq_zero)

private theorem toCycles_surjective (n : ℕ) : Function.Surjective (toCycles M P n) := by
  cases n with
  | zero => exact P.resolution.surjective
  | succ n =>
    intro x
    obtain ⟨y, hy⟩ := (differential_exact M P n x.val).mp x.property
    exact ⟨y, Subtype.ext hy⟩

private theorem toCycles_ker (n : ℕ) :
    LinearMap.ker (toCycles M P n) = LinearMap.ker (differential M P n) := by
  cases n with
  | zero => rfl
  | succ n => exact LinearMap.ker_codRestrict _ _ _

private theorem of_term (n : ℕ) :
    of (termModule M P n) = of (cycles M P (n + 1)) + of (cycles M P n) := by
  have h := of_surjective (toCycles M P n) (toCycles_surjective M P n)
  have e : (kernelModule (toCycles M P n)).obj ≃ₗ[Rᵐᵒᵖ] (cycles M P (n + 1)).obj :=
    LinearEquiv.ofEq _ _ (toCycles_ker M P n)
  have he : of (kernelModule (toCycles M P n)) = of (cycles M P (n + 1)) :=
    ExactKZero.ofObj_iso (FiniteModuleCategory.exactStructure R)
      (ObjectProperty.isoMk _ e.toModuleIso)
  exact h.trans (congrArg (· + of (cycles M P n)) he)

private theorem partial_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, ((-1 : ℤ) ^ j) • of (termModule M P j)) +
      ((-1 : ℤ) ^ n) • of (cycles M P n) = of M := by
  induction n with
  | zero => simp [cycles]
  | succ n ih =>
    rw [Finset.sum_range_succ, of_term, smul_add, ← ih]
    simp only [pow_succ, mul_neg, mul_one, neg_smul]
    abel

private theorem comparison_euler : comparison.{u, v} R P.euler = of M := by
  have : Subsingleton (termModule M P P.length).obj := P.zero_above _ le_rfl
  have : Subsingleton (cycles M P P.length).obj :=
    (toCycles_surjective M P P.length).subsingleton
  have h := partial_sum M P P.length
  rw [of_subsingleton, smul_zero, add_zero] at h
  change comparison.{u, v} R
    (∑ j ∈ Finset.range P.length, ((-1 : ℤ) ^ j) • KZero.of (P.term j)) = _
  simpa only [map_sum, map_zsmul, comparison_of] using h

end Cycles

private theorem exists_eulerHom (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (h : ∀ M : FiniteModuleCategory.{u, max u v} R, Nonempty (FiniteProjectiveResolution R M.obj)) :
    ∃ g : GZero.{u, max u v} R →+ KZero R,
      ∀ (M : FiniteModuleCategory.{u, max u v} R)
        (P : FiniteProjectiveResolution R M.obj), g (of M) = P.euler := by
  let resolution (M : FiniteModuleCategory.{u, max u v} R) := (h M).some
  let A := FiniteModuleCategory.exactStructure.{u, max u v} R
  obtain ⟨g, hg, _⟩ := ExactKZero.existsUnique_lift.{u} A
    (fun M => (resolution M).euler)
    (fun {X Y} i => by
      let e := ((FiniteModuleCategory.inclusion R).mapIso i).toLinearEquiv
      exact FiniteProjectiveResolution.euler_eq ((resolution X).transport e) (resolution Y))
    (by
      intro S hS
      let T := S.map (FiniteModuleCategory.inclusion R)
      have hT : T.ShortExact := (FiniteModuleCategory.isConflation_iff R S).mp hS
      obtain ⟨_, hEuler⟩ := FiniteProjectiveResolution.euler_additivity T.f.hom T.g.hom
        hT.moduleCat_injective_f
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact)
        hT.moduleCat_surjective_g (resolution S.X₁) (resolution S.X₃)
      exact hEuler (resolution S.X₂))
  exact ⟨g, fun M P => (hg M).trans (FiniteProjectiveResolution.euler_eq _ P)⟩

/-- The inclusion of finite projectives gives an isomorphism from K₀ to G₀
if every finite right module has a finite projective resolution. The inverse
on module classes is the Euler class of any such resolution. -/
theorem comparison_isomorphism (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (h : ∀ M : FiniteModuleCategory.{u, max u v} R, Nonempty (FiniteProjectiveResolution R M.obj)) :
    ∃ e : KZero R ≃+ GZero.{u, max u v} R,
      e.toAddMonoidHom = comparison.{u, v} R ∧
      ∀ (M : FiniteModuleCategory.{u, max u v} R)
        (P : FiniteProjectiveResolution R M.obj), e.symm (of M) = P.euler := by
  let f := comparison.{u, v} R
  obtain ⟨g, hg⟩ := exists_eulerHom.{u, v} R h
  have hleft : g.comp f = AddMonoidHom.id (KZero R) := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    apply AddMonoidHom.ext
    intro c
    obtain ⟨P, rfl⟩ := projectiveClass_surjective.{u, v} R c
    change g (comparison.{u, v} R (KZero.of P)) = KZero.of P
    rw [comparison_of]
    exact (hg ((FiniteProjective.toFiniteModule R).obj P)
      (FiniteProjectiveResolution.single P)).trans
      (FiniteProjectiveResolution.euler_single P)
  have hright : f.comp g = AddMonoidHom.id (GZero.{u, max u v} R) := by
    apply ExactKZero.hom_ext (FiniteModuleCategory.exactStructure R)
    intro M
    change f (g (of M)) = of M
    rw [hg M (h M).some]
    exact comparison_euler M (h M).some
  let e : KZero R ≃+ GZero.{u, max u v} R :=
    { toFun := f
      invFun := g
      left_inv := DFunLike.congr_fun hleft
      right_inv := DFunLike.congr_fun hright
      map_add' := f.map_add }
  exact ⟨e, AddMonoidHom.ext fun _ => rfl, hg⟩

end GZero
end
end KTheoryFoundations
