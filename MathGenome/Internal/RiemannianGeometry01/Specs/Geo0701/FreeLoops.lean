import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CompleteExponentialMinimizers
import Mathlib.Topology.Path
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! The loop space, free homotopy, and length used in GEO-07, D03.14. -/

namespace Geo0701.FreeLoops.Specs

open unitInterval
open scoped ENNReal BigOperators
open SmoothManifolds.AtlasData P202.MetricData P202.CompleteExponentialData

universe u

def LoopType := ∀ (M : Type u) [TopologicalSpace M], Type u

/-- A parametrized closed path, including its basepoint. -/
def Loop : LoopType.{u} := fun M _ => Σ x : M, Path x x

def constantType := ∀ {M : Type u} [TopologicalSpace M], M → Loop M

def constant : constantType.{u} := fun x => ⟨x, Path.refl x⟩

def freelyHomotopicType := ∀ {M : Type u} [TopologicalSpace M], Loop M → Loop M → Prop

/-- The first coordinate is homotopy time and the second is loop time. -/
def freelyHomotopic : freelyHomotopicType.{u} := fun {M} _ α β =>
  ∃ H : C(I × I, M),
    (∀ t : I, H (0, t) = α.2 t) ∧
    (∀ t : I, H (1, t) = β.2 t) ∧
    (∀ s : I, H (s, 0) = H (s, 1))

def nontrivialType := ∀ {M : Type u} [TopologicalSpace M], Loop M → Prop

def nontrivial : nontrivialType.{u} := fun {M} _ α =>
  ¬ ∃ x : M, freelyHomotopic α (constant x)

def lengthType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
  {S : SmoothManifold n .euclidean M}, RiemannianMetric S → Loop M → ℝ≥0∞

/-- A finite partition uses the first `k + 1` terms of a monotone sequence.
Every finite partition extends to such a sequence by repeating its last term. -/
noncomputable def length : lengthType.{u} := fun g α =>
  ⨆ p : ℕ × {t : ℕ → I // Monotone t},
    ∑ i ∈ Finset.range p.1,
      ENNReal.ofReal (lengthDistance g (α.2 (p.2.1 (i + 1))) (α.2 (p.2.1 i)))

def normalizeType := ∀ {M : Type u} [TopologicalSpace M] {a b : ℝ} (hab : a < b)
  (γ : C(Set.Icc a b, M)),
  γ ⟨a, le_rfl, hab.le⟩ = γ ⟨b, hab.le, le_rfl⟩ → Loop M

/-- Pull back by the affine homeomorphism `t ↦ (b - a) * t + a`. -/
noncomputable def normalize : normalizeType.{u} := fun {M} _ {a b} hab γ hγ =>
  ⟨γ ⟨a, le_rfl, hab.le⟩,
    { toContinuousMap := γ.comp ⟨_, (iccHomeoI a b hab).symm.continuous⟩
      source' := by
        change γ ((iccHomeoI a b hab).symm 0) = γ ⟨a, le_rfl, hab.le⟩
        congr 1
        apply Subtype.ext
        simp
      target' := by
        change γ ((iccHomeoI a b hab).symm 1) = γ ⟨a, le_rfl, hab.le⟩
        rw [hγ]
        congr 1
        apply Subtype.ext
        simp }⟩

def affineParameterType : Prop :=
  ∀ {a b : ℝ} (hab : a < b), StrictMono (iccHomeoI a b hab).symm

def length_eq_eVariationOnType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (α : Loop M)
    (d : MetricSpace M) (_hd : ∀ x y, @dist M d.toDist x y = lengthDistance g x y),
    length g α =
      @eVariationOn I _ M d.toUniformSpace.toTopologicalSpace
        d.toPseudoMetricSpace.toPseudoEMetricSpace.toWeakPseudoEMetricSpace
        (fun t => α.2 t) Set.univ

end Geo0701.FreeLoops.Specs
