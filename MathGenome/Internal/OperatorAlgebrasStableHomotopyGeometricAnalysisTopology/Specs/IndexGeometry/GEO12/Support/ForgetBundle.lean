import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Manifolds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bundles
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Geometry.Manifold.Algebra.Monoid

noncomputable section
open JointTopology IndexGeometry.TOP05 IndexGeometry.TOP05.PlaneBundle
open scoped TensorProduct Manifold ContDiff
namespace IndexGeometry.GEO12.Forget

variable {M N : Manifold} {K : Type} [RCLike K]
  {B : Type} [TopologicalSpace B]
abbrev Vec (E : SmoothBundle M K) := Fin E.rank → K
def change (E : SmoothBundle M K) (a b x : M) :=
  (E.coord a x).symm.trans (E.coord b x)

/-- Compare the actual transition functions in a fixed choice of model coordinates. -/
structure Charts (E : SmoothBundle M K) (D : VBundle K B) (g : M → B) where
  model : Vec E ≃ₗ[K] D.F
  domain : ∀ a x, x ∈ E.patch a → g x ∈ (chart D (g a)).baseSet
  law : ∀ a b x, x ∈ E.patch a → x ∈ E.patch b → ∀ v,
    (chart D (g a)).coordChangeL K (chart D (g b)) (g x) (model v) =
      model (change E a b x v)

structure Underlying (E : SmoothBundle M K) (V : PlaneBundle K M) where
  n : ℕ
  level : ∀ x, V.rank x = n
  charts : Charts E (V.part n) (fun x => ⟨x, level x⟩)

def Underlying.identify {E : SmoothBundle M K} {V : PlaneBundle K M}
    (h : Underlying E V) (x : M) : E.fiber x ≃ₗ[K] V.Fiber x := by
  obtain ⟨n,l,c⟩ := h
  have e := l x
  subst n
  exact ((E.coord x x).trans c.model).trans
    (VectorBundle.continuousLinearEquivAt K (V.part _).F (V.part _).E
      (⟨x,rfl⟩ : Level V.rank (V.rank x))).symm.toLinearEquiv

def existsUnderlying : Prop := ∀ {M : Manifold} {K : Type} [RCLike K]
  (E : SmoothBundle M K), ∃ V, Nonempty (Underlying E V)

def Regular (E H : SmoothBundle M K) (u : ∀ x, E.fiber x →ₗ[K] H.fiber x) :=
  ∀ a b v i, ScalarOn M (E.patch a ∩ H.patch b)
    (fun x => H.coord b x (u x ((E.coord a x).symm v)) i)

def morphisms : Prop := ∀ {M : Manifold} {K : Type} [RCLike K]
  {E H : SmoothBundle M K} {V W : PlaneBundle K M}
  (h : Underlying E V) (k : Underlying H W)
  (u : ∀ x, E.fiber x →ₗ[K] H.fiber x), Regular E H u →
    ∃ f : V.Hom W, ∀ x v, f.linear x (h.identify x v) = k.identify x (u x v)

def isomorphisms : Prop := ∀ {M : Manifold} {K : Type} [RCLike K]
  {E H : SmoothBundle M K} {V W : PlaneBundle K M}
  (h : Underlying E V) (k : Underlying H W)
  (u : ∀ x, E.fiber x ≃ₗ[K] H.fiber x),
  Regular E H (fun x => (u x).toLinearMap) →
  Regular H E (fun x => (u x).symm.toLinearMap) →
    ∃ f : V.Iso W, ∀ x v, f.hom.linear x (h.identify x v) = k.identify x (u x v)

def pullbacks : Prop := ∀ {M N : Manifold} {K : Type} [RCLike K]
  {E : SmoothBundle M K} {V : PlaneBundle K M}, Underlying E V →
  ∀ (f : N → M) (hf : Smooth N M f),
    Nonempty (Underlying (E.pullback f hf) (V.pullback ⟨f,ContMDiff.continuous hf⟩))

structure SumData (E H S : SmoothBundle M K) where
  fiber : ∀ x, S.fiber x ≃ₗ[K] E.fiber x × H.fiber x
  model : Vec S ≃ₗ[K] Vec E × Vec H
  patch : ∀ a, S.patch a = E.patch a ∩ H.patch a
  coord : ∀ a x v, model (S.coord a x v) =
    (E.coord a x (fiber x v).1, H.coord a x (fiber x v).2)

structure HomData (E H S : SmoothBundle M K) where
  fiber : ∀ x, S.fiber x ≃ₗ[K] (E.fiber x →ₗ[K] H.fiber x)
  model : Vec S ≃ₗ[K] (Vec E →ₗ[K] Vec H)
  patch : ∀ a, S.patch a = E.patch a ∩ H.patch a
  coord : ∀ a x v w, model (S.coord a x v) w =
    H.coord a x (fiber x v ((E.coord a x).symm w))

structure ScalarData (S : SmoothBundle M K) where
  fiber : ∀ x, S.fiber x ≃ₗ[K] K
  model : Vec S ≃ₗ[K] K
  patch : ∀ a, S.patch a = Set.univ
  coord : ∀ a x v, model (S.coord a x v) = fiber x v

def sums : Prop := ∀ {M : Manifold} {K : Type} [RCLike K]
  {E H : SmoothBundle M K} {V W : PlaneBundle K M},
  Underlying E V → Underlying H W →
  ∃ S, Nonempty (SumData E H S) ∧ Nonempty (Underlying S (V.sum W))

def duals : Prop := ∀ {M : Manifold} {K : Type} [RCLike K]
  {E : SmoothBundle M K} {V : PlaneBundle K M}, Underlying E V →
  ∃ L D, Nonempty (ScalarData L) ∧ Nonempty (HomData E L D) ∧ Nonempty (Underlying D V.dual)

/-- Tensor in the same finite-dimensional Hom-of-dual model as VBundle.tensorEquiv. -/
def tensors : Prop := ∀ {M : Manifold} {K : Type} [RCLike K]
  {E H : SmoothBundle M K} {V W : PlaneBundle K M},
  Underlying E V → Underlying H W →
  ∃ L D T, Nonempty (ScalarData L) ∧ Nonempty (HomData E L D) ∧
    Nonempty (HomData D H T) ∧ Nonempty (Underlying T (V.tensor W))

/-- Complexification in local frames, by extending each real frame over ℂ. -/
def complexifications : Prop := ∀ {M : Manifold} {E : SmoothBundle M ℝ}
  {V : PlaneBundle ℝ M} (h : Underlying E V),
  ∃ (C : SmoothBundle M ℂ) (W : PlaneBundle ℂ M) (k : Underlying C W)
    (e : ∀ x, (ℂ ⊗[ℝ] E.fiber x) ≃ₗ[ℂ] C.fiber x)
    (q : Vec C ≃ₗ[ℂ] (Fin E.rank → ℂ)),
    (∀ a, C.patch a = E.patch a) ∧
    (∀ a x z v i, q (C.coord a x (e x (z ⊗ₜ[ℝ] v))) i = E.coord a x v i • z) ∧
    ∃ t : ∀ x, (ℂ ⊗[ℝ] V.Fiber x) ≃ₗ[ℂ] W.Fiber x,
      ∀ x z v, t x (z ⊗ₜ[ℝ] h.identify x v) = k.identify x (e x (z ⊗ₜ[ℝ] v))
end IndexGeometry.GEO12.Forget
