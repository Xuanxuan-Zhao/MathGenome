import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.Forms
import Mathlib.Algebra.Colimit.Module
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! The compact-complement system and its direct limit in each cochain degree. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Specs.Top03.DeRham

open _root_.Top03.DeRham

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

def FormsOutsideCompactType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  Manifold n M → Compacts M → CochainComplex (ModuleCat.{u} ℝ) ℤ

def formsOutsideCompactValue : FormsOutsideCompactType.{u} :=
  fun S K => formsValue (openManifold S (compactComplementValue S K))

def FormsOutsideCompactMapType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (S : Manifold n M) (K L : Compacts M), K ≤ L →
    (formsOutsideCompactValue S K ⟶ formsOutsideCompactValue S L)

def formsOutsideCompactMapValue : FormsOutsideCompactMapType.{u} :=
  fun S K L h => restrictBetweenValue S (compactComplementValue S K)
    (compactComplementValue S L) (Set.compl_subset_compl.mpr h)

abbrev compactTransition (S : Manifold n M) (q : ℤ) (K L : Compacts M) (h : K ≤ L) :=
  ((formsOutsideCompactMapValue S K L h).f q).hom

private def limitModule (S : Manifold n M) (q : ℤ) : ModuleCat.{u} ℝ := by
  classical
  exact ModuleCat.of ℝ
    (Module.DirectLimit (fun K : Compacts M => (formsOutsideCompactValue S K).X q)
      (compactTransition S q))

private def stageMap (S : Manifold n M) (K : Compacts M) (q : ℤ) :
    (formsOutsideCompactValue S K).X q ⟶ limitModule S q := by
  classical
  exact ModuleCat.ofHom (Module.DirectLimit.of ℝ (Compacts M)
    (fun K => (formsOutsideCompactValue S K).X q) (compactTransition S q) K)

private def limitDifferential (S : Manifold n M) (q r : ℤ) :
    limitModule S q ⟶ limitModule S r := by
  classical
  refine ModuleCat.ofHom (Module.DirectLimit.map
    (fun K => ((formsOutsideCompactValue S K).d q r).hom) ?_)
  intro K L h
  exact congrArg ModuleCat.Hom.hom ((formsOutsideCompactMapValue S K L h).comm q r)

@[simp] private theorem stageMap_d (S : Manifold n M) (K : Compacts M) (q r : ℤ)
    (x : (formsOutsideCompactValue S K).X q) :
    limitDifferential S q r (stageMap S K q x) =
      stageMap S K r ((formsOutsideCompactValue S K).d q r x) := by
  classical
  exact Module.DirectLimit.map_apply_of (f := compactTransition S q)
    (f' := compactTransition S r) _
    (fun K L h => congrArg ModuleCat.Hom.hom ((formsOutsideCompactMapValue S K L h).comm q r)) x

def formsAtInfinityValue : FormsType.{u} := fun S =>
  { X := limitModule S
    d := limitDifferential S
    shape := by
      classical
      intro q r h
      apply ModuleCat.hom_ext
      apply Module.DirectLimit.hom_ext
      intro K
      ext x
      change limitDifferential S q r (stageMap S K q x) = 0
      rw [stageMap_d, (formsOutsideCompactValue S K).shape q r h]
      simp
    d_comp_d' := by
      classical
      intro q r s _ _
      apply ModuleCat.hom_ext
      apply Module.DirectLimit.hom_ext
      intro K
      ext x
      change limitDifferential S r s (limitDifferential S q r (stageMap S K q x)) = 0
      rw [stageMap_d, stageMap_d]
      have h := DFunLike.congr_fun
        (congrArg ModuleCat.Hom.hom ((formsOutsideCompactValue S K).d_comp_d q r s)) x
      change (formsOutsideCompactValue S K).d r s ((formsOutsideCompactValue S K).d q r x) =
        0 at h
      rw [h, map_zero] }

def FormsAtInfinityOfType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (S : Manifold n M) (K : Compacts M), (formsOutsideCompactValue S K ⟶ formsAtInfinityValue S)

def formsAtInfinityOfValue : FormsAtInfinityOfType.{u} := fun S K =>
  { f := stageMap S K
    comm' := by
      intro q r _
      ext x
      exact stageMap_d S K q r x }

def RestrictAtInfinityType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (S : Manifold n M), (formsValue S ⟶ formsAtInfinityValue S)

def restrictAtInfinityValue : RestrictAtInfinityType.{u} := fun S =>
  restrictFormsValue S (compactComplementValue S ⊥) ≫ formsAtInfinityOfValue S ⊥

def FormsOutsideCompactSystem : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    (∀ K : Compacts M, formsOutsideCompactMapValue S K K le_rfl =
      𝟙 (formsOutsideCompactValue S K)) ∧
    ∀ (K L H : Compacts M) (h : K ≤ L) (k : L ≤ H),
      formsOutsideCompactMapValue S K L h ≫ formsOutsideCompactMapValue S L H k =
        formsOutsideCompactMapValue S K H (h.trans k)

def RestrictAtInfinityStage : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (K : Compacts M),
    restrictFormsValue S (compactComplementValue S K) ≫ formsAtInfinityOfValue S K =
      restrictAtInfinityValue S

def FormsAtInfinityRepresentative : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (q : ℤ)
    (z : (formsAtInfinityValue S).X q), ∃ (K : Compacts M)
    (x : (formsOutsideCompactValue S K).X q), (formsAtInfinityOfValue S K).f q x = z

def FormsAtInfinityEq : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (q : ℤ)
    (K L : Compacts M) (x : (formsOutsideCompactValue S K).X q)
    (y : (formsOutsideCompactValue S L).X q),
    (formsAtInfinityOfValue S K).f q x = (formsAtInfinityOfValue S L).f q y ↔
      ∃ (H : Compacts M) (h : K ≤ H) (k : L ≤ H),
        (formsOutsideCompactMapValue S K H h).f q x =
          (formsOutsideCompactMapValue S L H k).f q y

def RestrictAtInfinitySurjective : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (q : ℤ),
    Function.Surjective ((restrictAtInfinityValue S).f q)

def RestrictAtInfinityKernel : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    ∃ h : compactFormsInclusionValue S ≫ restrictAtInfinityValue S = 0,
      Nonempty (IsLimit (KernelFork.ofι (compactFormsInclusionValue S) h))

end Specs.Top03.DeRham
