import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSectionGeneral
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleGluing
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Models

noncomputable section
namespace JointTopology.NormalFrame
open SmoothManifolds BundleData BundleOperationsData OrientationData SectionData
  Filter Topology Module
universe u
set_option maxHeartbeats 450000
variable {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N}
  (B : NormalBundle S T f) (o : DetData.SmoothOrientation T)
  (c : TangentIndex S) (i x : M)

def rankEquiv (m : ℕ) : Euclidean ((m+m)-m) ≃L[ℝ] Euclidean m :=
  by exact (fun n (h : n = m) => show Euclidean n ≃L[ℝ] Euclidean m from by subst n; exact .refl ℝ _) _ (Nat.add_sub_cancel m m)

def domain (i : M) : Set M :=
  letI := (normal B).topology
  (normal B).bundle.baseSet i

def fiber (h : x ∈ domain B i) : BundleDefs.NormalFiber B x ≃ₗ[ℝ] Euclidean m :=
  letI := (normal B).topology
  ((normal B).bundle.fiberCoordinates i x h).trans (rankEquiv m).toLinearEquiv

def coord (h : x ∈ c.val.source) : TangentSpace S x ≃ₗ[ℝ] Euclidean m :=
  coordinateDerivationEquiv S x c.val c.property h

def standard (hc : x ∈ c.val.source) (hi : x ∈ domain B i) :=
  (coord c x hc).trans (fiber B i x hi).symm

def positive (y : N) (b : Basis (Fin (m+m)) ℝ (TangentSpace T y)) :=
  IsPositive (o.val y) (exteriorPower.ιMulti ℝ (m+m) b)

def Witness (s : ℝ) : Prop :=
  ∃ (hc : x ∈ c.val.source) (hi : x ∈ domain B i)
    (b : Basis (Fin (m+m)) ℝ (TangentSpace T (f x)))
    (L : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x)),
    positive o (f x) b ∧
    (QuotientData.quotientProjection (E := fun p => TangentData.TangentSpace T (f p)) (fun p => LinearMap.range (B.differential p)) x).comp L = (standard B c i x hc hi).toLinearMap ∧
    DoubleData.zeroSign (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x)) (b.reindex finSumFinEquiv.symm)
      ((Pi.basisFun ℝ (Fin m)).map (coord c x hc).symm) (B.differential x) L = s

open Classical in
def frameSign : ℝ :=
  if h : ∃ s, Witness B o c i x s then h.choose else 0

def PositiveAt (H : ℝ → ∀ y, BundleDefs.NormalFiber B y) (z : ℝ × M)
    (u : ℝ × M → ℝ) : Prop :=
  letI := (normal B).topology
  H z.1 z.2 = 0 ∧ ∃ (c : TangentIndex S) (i : M),
    z.2 ∈ c.val.source ∧ z.2 ∈ domain B i ∧
    ∃ (U : ℝ × Euclidean m → ℝ) (F : ℝ × Euclidean m → Euclidean m),
      ContDiffAt ℝ 1 U (z.1,(c.val z.2).val) ∧ ContDiffAt ℝ 1 F (z.1,(c.val z.2).val) ∧
      (fun w : ℝ × M => U (w.1,(c.val w.2).val)) =ᶠ[𝓝 z] u ∧
      (fun w : ℝ × M => F (w.1,(c.val w.2).val)) =ᶠ[𝓝 z]
        (fun w => rankEquiv m (((normal B).bundle.trivialization i ⟨w.2,H w.1 w.2⟩).2)) ∧
      frameSign B o c i z.2 * Real.sign
        (fderiv ℝ (fun p => (U p,F p)) (z.1,(c.val z.2).val)).toLinearMap.det = 1

def lawsType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N},
    2 ≤ m → IsClosedManifold S → IsSmoothImmersion S T f →
    ∀ (B : NormalBundle S T f) (e : TangentIndex T), e.val.source = Set.univ →
    ∀ (o : DetData.SmoothOrientation T) (c : TangentIndex S) (i x : M)
      (hc : x ∈ c.val.source) (hi : x ∈ domain B i),
    Witness B o c i x (frameSign B o c i x) ∧
    (∀ s, Witness B o c i x s → s = frameSign B o c i x) ∧
    (frameSign B o c i x = -1 ∨ frameSign B o c i x = 1) ∧
    (∀ᶠ y in 𝓝 x, frameSign B o c i y = frameSign B o c i x) ∧
    (∀ (d : TangentIndex S) (j : M) (hd : x ∈ d.val.source) (hj : x ∈ domain B j),
      frameSign B o d j x = frameSign B o c i x *
        Real.sign ((coord c x hc).symm.trans (coord d x hd)).toLinearMap.det *
        Real.sign ((fiber B i x hi).symm.trans (fiber B j x hj)).toLinearMap.det) ∧
    (∀ (D : TangentSpace S x →ₗ[ℝ] BundleDefs.NormalFiber B x)
       (L : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x))
       (p : Basis (Fin m) ℝ (TangentSpace S x))
       (b : Basis (Fin (m+m)) ℝ (TangentSpace T (f x))),
     Function.Bijective D → (QuotientData.quotientProjection (E := fun p => TangentData.TangentSpace T (f p)) (fun p => LinearMap.range (B.differential p)) x).comp L = D →
     positive o (f x) b →
     DoubleData.zeroSign (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x)) (b.reindex finSumFinEquiv.symm) p (B.differential x) L =
       frameSign B o c i x * Real.sign
         ((fiber B i x hi).toLinearMap.comp (D.comp (coord c x hc).symm.toLinearMap)).det)
end JointTopology.NormalFrame
