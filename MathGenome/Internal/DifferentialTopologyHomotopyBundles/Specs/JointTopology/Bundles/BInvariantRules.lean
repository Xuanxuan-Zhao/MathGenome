import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BInvariant
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFormRules

namespace JointTopology.Bundles.InvariantRules
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open InvariantData FormData FormRules
noncomputable section
universe u

def polarizationType : Prop :=
  ∀ {d k : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    {L : Manifold d .euclidean G} {H : LieStructure L} (Q : homogeneous H k),
    (∀ x, polarization Q (fun _ => x) = Q.val x) ∧
    (∀ (σ : Equiv.Perm (Fin k)) v, polarization Q (v ∘ σ) = polarization Q v) ∧
    (∀ T : Tensor L k, (∀ x, T (fun _ => x) = Q.val x) →
      (∀ (σ : Equiv.Perm (Fin k)) v, T (v ∘ σ) = T v) → T = polarization Q) ∧
    ∀ g v, polarization Q (Ad L H g ∘ v) = polarization Q v

def infinitesimalType : Prop :=
  ∀ {d k : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    {L : Manifold d .euclidean G} {H : LieStructure L} (Q : homogeneous H k)
    (Y : PrincipalLieAlgebra L) (v : Fin k → PrincipalLieAlgebra L),
    ∑ i, polarization Q (Function.update v i (principalLieBracket H Y (v i))) = 0

variable {n d k l r : ℕ} {G M : Type u} [TopologicalSpace G] [Group G]
  [TopologicalSpace M] {L : Manifold d .euclidean G} {H : LieStructure L}
  {S : Manifold n .euclidean M}

def product (Q : homogeneous H k) (R : homogeneous H l) : homogeneous H (k+l) :=
  ⟨Q.val * R.val, SetLike.mul_mem_graded Q.property R.property⟩

def evenEval (Q : homogeneous H k) (F : LieForm S L r) : smoothFormValue S (k*r) :=
  shift (by simp : (∑ _ : Fin k, r) = k*r)
    (polarizedForm (S := S) Q (fun _ => r) (fun _ => F))

def multiplicationType : Prop :=
  ∀ {n d k l r : ℕ} {G M : Type u} [TopologicalSpace G] [Group G]
    [TopologicalSpace M] {L : Manifold d .euclidean G} {H : LieStructure L}
    {S : Manifold n .euclidean M} (Q : homogeneous H k) (R : homogeneous H l)
    (F : LieForm S L r), Even r →
    shift (Nat.add_mul k l r) (evenEval (S := S) (product Q R) F) =
      wedgeValue (evenEval (S := S) Q F) (evenEval (S := S) R F)

def insertion (Q : homogeneous H k) (p : Fin k → ℕ)
    (α : ∀ i, LieForm S L (p i)) (i : Fin k) (β : LieForm S L (p i + 1)) :
    smoothFormValue S ((∑ j, p j) + 1) :=
  let q := fun j => p j + if j = i then 1 else 0
  shift (show (∑ j, q j) = (∑ j, p j) + 1 by simp [q, Finset.sum_add_distrib])
    (polarizedForm (S := S) Q q (fun j => if h : j = i then
      cast (congrArg (LieForm S L) (show p i + 1 = q j by simp [q,h])) β
      else cast (congrArg (LieForm S L) (show p j = q j by simp [q,h])) (α j)))

def derivativeType : Prop :=
  ∀ {n d k : ℕ} {G M : Type u} [TopologicalSpace G] [Group G]
    [TopologicalSpace M] {L : Manifold d .euclidean G} {H : LieStructure L}
    {S : Manifold n .euclidean M} (Q : homogeneous H k) (A : LieForm S L 1)
    (p : Fin k → ℕ) (α : ∀ i, LieForm S L (p i)),
    exteriorDerivativeValue S _ (polarizedForm (S := S) Q p α) =
      ∑ i, (-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, p j) •
        insertion (S := S) Q p α i (covariantDerivative H A (α i))

end
end JointTopology.Bundles.InvariantRules
