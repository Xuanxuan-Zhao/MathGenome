import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitData
import MathGenome.Internal.LinearAlgebraicGroups.Specs.LinearAlgebraicGroups.Multiplicative.DiagonalizableGroups

open LinearAlgebraicGroups RationalRepresentations RepTheorySurvey.Invariants.Specs
open LinearAlgebraicGroups.Specs.DiagonalizableGroups
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GIT
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {V : Type u} [AddCommGroup V] [Module k V]

def average (ρ : RightComodule k H V) (h : H →ₗ[k] k) : V →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ h.lTensor V ∘ₗ ρ.coaction

structure Averaging (H : HopfAlgebraCategory k) (h : H →ₗ[k] k) : Prop where
  normalized : h 1 = 1
  integral : ∀ x : H, TensorProduct.rid k H (h.lTensor H (Coalgebra.comul x)) = h x • (1 : H)
  fixed : ∀ {V : Type u} [AddCommGroup V] [Module k V] (ρ : RightComodule k H V)
    (x : V), average ρ h x ∈ invariants H ρ
  retract : ∀ {V : Type u} [AddCommGroup V] [Module k V] (ρ : RightComodule k H V)
    (x : V), x ∈ invariants H ρ → average ρ h x = x
  natural : ∀ {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : RightComodule k H V) (σ : RightComodule k H W) (f : V →ₗ[k] W),
    isComoduleMap ρ σ f → ∀ x, average σ h (f x) = f (average ρ h x)
  stable : ∀ {V : Type u} [AddCommGroup V] [Module k V] (ρ : RightComodule k H V)
    (S : Submodule k V), ρ.IsSubcomodule S → ∀ x ∈ S, average ρ h x ∈ S
  reynolds : ∀ {A : Type u} [CommRing A] [Algebra k A] (ρ : RationalAlgebraAction H A),
    ∃ P : A →ₗ[k] rationalFixedSubalgebra ρ, rationalIsReynolds ρ P ∧
      ∀ x, (P x : A) = average (rationalToRightComodule ρ) h x

def UniversalAveraging (H : HopfAlgebraCategory k) (h : H →ₗ[k] k) : Prop :=
  Averaging H h ∧ ∀ (K : Type u) [Field K] [Algebra k K],
    ∃ t : scalarExtension H K →ₗ[K] K, Averaging (scalarExtension H K) t ∧
      ∀ (a : K) (x : H), t (a ⊗ₜ[k] x) = algebraMap k K (h x) * a
end GeoVolumeTwo.GIT

namespace Specs.GeoVolumeTwo.GitAverage
open _root_.GeoVolumeTwo.GIT

def reductive : Prop := ∀ {k : Type u} [Field k] {H : HopfAlgebraCategory k},
  rationalLinearlyReductive H → ∃ h, UniversalAveraging H h

/-- Includes the split torus for the free character lattice in any rank.
The functional extracts the coefficient at the trivial character. -/
def torus : Prop := ∀ (k M : Type u) [Field k] [CommGroup M],
  UniversalAveraging (groupAlgebra k M) ((MonoidAlgebra.basis M k).coord 1)
end Specs.GeoVolumeTwo.GitAverage
