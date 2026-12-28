import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPrism
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrass
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace JointTopology.Homotopy.HHopf
open Bundles.Grass Topology
abbrev V := EuclideanSpace ℂ (Fin 2)
abbrev S := ↥(Metric.sphere (0 : V) 1)
abbrev B := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
abbrev L := Plane ℂ 1 (↑(2 : ℕ))
abbrev F := Stiefel ℂ 1 (↑(2 : ℕ))

def affine (i : Fin 2) (z : ℂ) : V :=
  WithLp.toLp 2 (fun j => if j = i then 1 else z)

def Spec : Prop :=
  Nonempty (S ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
  ∃ (a : C(S,F)) (p : C(S,L)) (e : L ≃ₜ B),
    (∀ x j, columns (a x) 0 (j : Fin 2).val = x.val j) ∧
    (∀ x, p x = spanMap (a x)) ∧
    (∃ s : Fin 2 → C(ℂ,S),
      (∀ i z, (s i z).val = NormedSpace.normalize (affine i z)) ∧
      (∀ i, IsOpenEmbedding (p.comp (s i))) ∧
      (∀ l, ∃ i z, p (s i z) = l)) ∧
    (∀ l, ∃ x : S, p x = l ∧ ∃ h : Circle ≃ₜ {y : S // p y = l},
      ∀ c, (h c).val.val = (c : ℂ) • x.val) ∧
    C1_5.Spec.IsSerreFibration (⟨fun x => e (p x), e.continuous.comp p.continuous⟩ : C(S,B))
end JointTopology.Homotopy.HHopf
