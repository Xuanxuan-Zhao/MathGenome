import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Contraction

noncomputable section
open Bundle
open scoped Bundle TensorProduct
namespace JointTopology

/-- Finite rank on the base under consideration. The model need not be in
standard coordinates, so products and Hom can use their natural models. -/
structure VBundle (𝕜 : Type) [RCLike 𝕜] (X : Type*) [TopologicalSpace X] where
  F : Type
  [groupF : NormedAddCommGroup F]
  [spaceF : NormedSpace 𝕜 F]
  [finiteF : FiniteDimensional 𝕜 F]
  E : X → Type
  [groupE : ∀ x, AddCommGroup (E x)]
  [moduleE : ∀ x, Module 𝕜 (E x)]
  [topE : ∀ x, TopologicalSpace (E x)]
  [addE : ∀ x, IsTopologicalAddGroup (E x)]
  [smulE : ∀ x, ContinuousSMul 𝕜 (E x)]
  [topTotal : TopologicalSpace (TotalSpace F E)]
  [fiber : FiberBundle F E]
  [vector : VectorBundle 𝕜 F E]

namespace VBundle
attribute [instance] groupF spaceF finiteF groupE moduleE topE addE smulE topTotal fiber vector

variable {𝕜 : Type} [RCLike 𝕜] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (V W : VBundle 𝕜 X)

abbrev Total := TotalSpace V.F V.E
def proj : V.Total → X := TotalSpace.proj
def rank := Module.finrank 𝕜 V.F
def standard : V.F ≃L[𝕜] (Fin V.rank → 𝕜) :=
  (Module.finBasis 𝕜 V.F).equivFun.toContinuousLinearEquiv

instance finiteE (x : X) : FiniteDimensional 𝕜 (V.E x) :=
  VectorBundle.finiteDimensional 𝕜 V.F V.E x

instance t2E (x : X) : T2Space (V.E x) :=
  (VectorBundle.continuousLinearEquivAt 𝕜 V.F V.E x).toHomeomorph.symm.t2Space

structure MapOver (D : VBundle 𝕜 Y) (f : C(X,Y)) where
  linear : ∀ x, V.E x →ₗ[𝕜] D.E (f x)
  continuous : Continuous (fun p : V.Total => (⟨f p.1, linear p.1 p.2⟩ : D.Total))

structure Iso where
  equiv : ∀ x, V.E x ≃ₗ[𝕜] W.E x
  continuous : Continuous (fun p : V.Total => (⟨p.1, equiv p.1 p.2⟩ : W.Total))
  continuous_inv : Continuous (fun p : W.Total => (⟨p.1, (equiv p.1).symm p.2⟩ : V.Total))

def trivial (𝕜 : Type) [RCLike 𝕜] (X : Type*) [TopologicalSpace X] (n : ℕ) : VBundle 𝕜 X where
  F := Fin n → 𝕜
  E := Bundle.Trivial X (Fin n → 𝕜)

def pullback (f : C(Y,X)) : VBundle 𝕜 Y where
  F := V.F
  E := (f : Y → X) *ᵖ V.E
  groupE := fun x => V.groupE (f x)
  moduleE := fun x => V.moduleE (f x)
  addE := fun x => V.addE (f x)
  smulE := fun x => V.smulE (f x)
  vector := VectorBundle.pullback 𝕜 f

def sum : VBundle 𝕜 X where
  F := V.F × W.F
  E := V.E ×ᵇ W.E

def hom : VBundle 𝕜 X where
  F := V.F →L[𝕜] W.F
  E := fun x => V.E x →L[𝕜] W.E x

def scalar (𝕜 : Type) [RCLike 𝕜] (X : Type*) [TopologicalSpace X] : VBundle 𝕜 X where
  F := 𝕜
  E := Bundle.Trivial X 𝕜

def dual := V.hom (scalar 𝕜 X)
def tensor := V.dual.hom W

/-- The canonical tensor interpretation of the Hom bundle, by evaluation. -/
def tensorEquiv (x : X) :
    V.E x ⊗[𝕜] W.E x ≃ₗ[𝕜] (V.tensor W).E x :=
  let d : Module.Dual 𝕜 (V.E x) ≃ₗ[𝕜] V.dual.E x :=
    (LinearMap.toContinuousLinearMap : (V.E x →ₗ[𝕜] 𝕜) ≃ₗ[𝕜] (V.E x →L[𝕜] 𝕜))
  let ev := (Module.evalEquiv 𝕜 (V.E x)).trans
    (d.arrowCongr (LinearEquiv.refl 𝕜 𝕜))
  (TensorProduct.congr ev (LinearEquiv.refl 𝕜 (W.E x))).trans
    ((dualTensorHomEquiv 𝕜 (V.dual.E x) (W.E x)).trans LinearMap.toContinuousLinearMap)

/-- Continuous Euclidean or Hermitian forms, linear in the second slot. -/
structure Metric where
  inner : ∀ x, V.E x → V.E x → 𝕜
  symm : ∀ x u v, star (inner x u v) = inner x v u
  add : ∀ x u v w, inner x u (v + w) = inner x u v + inner x u w
  smul : ∀ x u c v, inner x u (c • v) = c * inner x u v
  pos : ∀ x u, u ≠ 0 → 0 < RCLike.re (inner x u u)
  continuous : Continuous (fun p : (V.sum V).Total => inner p.1 p.2.1 p.2.2)

def underlyingReal (D : VBundle ℂ X) : VBundle ℝ X := by
  letI m : ∀ x, Module ℝ (D.E x) := fun x => Module.compHom _ (algebraMap ℝ ℂ)
  letI s : ∀ x, ContinuousSMul ℝ (D.E x) := fun x =>
    ⟨((Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd)⟩
  have lin (e : Trivialization D.F (π D.F D.E)) [MemTrivializationAtlas e] :
      e.IsLinear ℝ := by
    refine ⟨fun b hb => ⟨(e.linear ℂ hb).map_add, ?_⟩⟩
    intro c v
    exact map_smul ((e.linearEquivAt ℂ b hb).restrictScalars ℝ) c v
  letI : VectorBundle ℝ D.F D.E := {
    trivialization_linear' := lin
    continuousOn_coordChange' := by
      intro e e' he he'
      refine ((ContinuousLinearMap.restrictScalarsL ℂ D.F D.F ℝ ℝ).continuous.comp_continuousOn
        (continuousOn_coordChange ℂ e e')).congr ?_
      intro b hb
      ext v
      change (e.coordChangeL ℝ e' b) v = (e.coordChangeL ℂ e' b) v
      rw [e.coordChangeL_apply e' hb, e.coordChangeL_apply e' hb] }
  exact { F := D.F, E := D.E }

end VBundle
end JointTopology

namespace JointTopology.VBundleSpec
open JointTopology.VBundle

def signature {α : Sort u} (_ : α) := α

def pureTensorStatement : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type*} [TopologicalSpace X]
    (V W : VBundle 𝕜 X) (x : X) (v : V.E x) (w : W.E x) (φ : V.dual.E x),
    let t : V.dual.E x →L[𝕜] W.E x := V.tensorEquiv W x (v ⊗ₜ[𝕜] w)
    let l : V.E x →L[𝕜] 𝕜 := φ
    t φ = l v • w

def VBundleValue := @JointTopology.VBundle
def VBundleType := signature (@JointTopology.VBundle)
def TotalType := signature (@JointTopology.VBundle.Total)
def projType := signature (@JointTopology.VBundle.proj)
def rankType := signature (@JointTopology.VBundle.rank)
def standardType := signature (@JointTopology.VBundle.standard)
def MapOverValue := @JointTopology.VBundle.MapOver
def MapOverType.{u,v} := signature (@JointTopology.VBundle.MapOver.{u,v})
def IsoValue := @JointTopology.VBundle.Iso
def IsoType := signature (@JointTopology.VBundle.Iso)
def trivialType := signature (@JointTopology.VBundle.trivial)
def pullbackType.{u,v} := signature (@JointTopology.VBundle.pullback.{u,v})
def sumType := signature (@JointTopology.VBundle.sum)
def homType := signature (@JointTopology.VBundle.hom)
def scalarType := signature (@JointTopology.VBundle.scalar)
def dualType := signature (@JointTopology.VBundle.dual)
def tensorType := signature (@JointTopology.VBundle.tensor)
def tensorEquivType := signature (@JointTopology.VBundle.tensorEquiv)
def MetricValue := @JointTopology.VBundle.Metric
def MetricType := signature (@JointTopology.VBundle.Metric)
def underlyingRealType := signature (@JointTopology.VBundle.underlyingReal)
end JointTopology.VBundleSpec
