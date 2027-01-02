import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Projectives
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section
namespace IndexGeometry.TOP05.Swan
open PlaneBundle
open scoped TensorProduct
universe u v
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
local notation "B" => PlaneBundle ℂ

abbrev Fields (E : B X) := ∀ x, E.Fiber x
instance fieldsModule (E : B X) : Module C(X,ℂ) (Fields E) :=
  letI : ∀ x, Module C(X,ℂ) (E.Fiber x) := fun x =>
    Module.compHom _ (ContinuousMap.evalAlgHom ℂ ℂ x).toRingHom
  Pi.module _ _ _

structure Sections (E : B X) where
  space : Submodule C(X,ℂ) (Fields E)
  mem : ∀ s, s ∈ space ↔ Continuous (fun x => E.point x (s x))

variable {E F : B X}
abbrev Γ (S : Sections E) := ↥S.space

def sumFiber (E F : B X) (x : X) : (E.Fiber x × F.Fiber x) ≃ₗ[ℂ] (E.sum F).Fiber x :=
  (Assembly.fiberEquiv (E.rank.prodMk F.rank)
    (fun j => (jointLeft E F j).sum (jointRight E F j)) x).toLinearEquiv

def finiteType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] (E : B X),
    Nonempty (Sections E) ∧ ∀ S : Sections E,
      Module.Finite C(X,ℂ) (Γ S) ∧ Module.Projective C(X,ℂ) (Γ S)

def fullType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {E F : B X} (S : Sections E) (T : Sections F),
    ∃ e : E.Hom F ≃ (Γ S →ₗ[C(X,ℂ)] Γ T),
      ∀ h s x, (e h s).val x = h.linear x (s.val x)

def essentialType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (M : Type v) [AddCommGroup M] [Module C(X,ℂ) M],
    Module.Finite C(X,ℂ) M → Module.Projective C(X,ℂ) M →
    ∃ (E : B X) (S : Sections E), Nonempty (M ≃ₗ[C(X,ℂ)] Γ S)

def sumType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {E F : B X} (S : Sections E) (T : Sections F) (U : Sections (E.sum F)),
    ∃ e : (Γ S × Γ T) ≃ₗ[C(X,ℂ)] Γ U,
      ∀ s t x, (e (s,t)).val x = sumFiber E F x (s.val x,t.val x)

def tensorType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {E F : B X} (S : Sections E) (T : Sections F) (U : Sections (E.tensor F)),
    ∃ e : (Γ S ⊗[C(X,ℂ)] Γ T) ≃ₗ[C(X,ℂ)] Γ U,
      ∀ s t x, (e (s ⊗ₜ[C(X,ℂ)] t)).val x = E.tensorEquiv F x (s.val x ⊗ₜ[ℂ] t.val x)

def pullType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (f : C(Y,X)) {E : B X} (S : Sections E) (T : Sections (E.pullback f)),
    letI := (ContinuousMap.compRightAlgHom ℂ ℂ f).toRingHom.toAlgebra
    ∃ e : (C(Y,ℂ) ⊗[C(X,ℂ)] Γ S) ≃ₗ[C(Y,ℂ)] Γ T,
      ∀ a s y, (e (a ⊗ₜ[C(X,ℂ)] s)).val y = a y • s.val (f y)

end IndexGeometry.TOP05.Swan
