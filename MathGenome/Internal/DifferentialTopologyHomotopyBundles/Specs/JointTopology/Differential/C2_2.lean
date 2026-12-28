import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DChartSign
import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section
open CategoryTheory Filter Topology
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open JointTopology.DiskSpec JointTopology.LinearSignSpec JointTopology.ChartSignSpec
namespace JointTopology.LocalDegree
universe u
variable {n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {x : M} {y : N}

/-- Centered inverse coordinate chart. Only local Euclidean structure is needed. -/
structure Chart (n : ℕ) (x : M) where
  e : OpenPartialHomeomorph (E n) M
  mem : 0 ∈ e.source
  center : e 0 = x

def Chart.domain (p : Chart n x) : Patch (E n) := ⟨p.e.source,p.e.open_source,p.mem⟩

def Chart.param (p : Chart n x) (B : Patch (E n)) (h : B.carrier ⊆ p.e.source) :
    B.cut.excised ⟶ localPair M x where
  map := TopCat.ofHom ⟨fun z => p.e z.val,
    p.e.continuousOn.comp_continuous continuous_subtype_val
      (fun z => h (not_not.mp z.property))⟩
  mapsTo := fun z hz eq => hz (p.e.injOn (h (not_not.mp z.property)) p.mem
    (eq.trans p.center.symm))

abbrev frame (n : ℕ) := ContinuousLinearEquiv.refl ℝ (E n)

variable (R : Type u) [CommRing R]

def Signed (p : Chart n x) (s : ℤˣ) (a : LocalGroup R M x n) : Prop :=
  let F := relativeHomologyFunctor R R (n : ℤ)
  ∃ z, Oriented R (frame n) s (F.map p.domain.cut.inclusion z) ∧
    F.map (p.param p.domain Set.Subset.rfl) z = a

def generator_type : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M] [T1Space M] (x : M)
    (p : Chart n x) (s : ℤˣ), ∃! a, Signed R p s a ∧ IsGenerator R a

/-- A C¹ germ in the chosen coordinates. The derivative is given as an
equivalence. No regularity or control of the fiber is required away from x. -/
def degree_type : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (M N : Type) [TopologicalSpace M]
    [TopologicalSpace N] [T1Space M] [T1Space N] (x : M) (y : N)
    (p : Chart n x) (q : Chart n y) (g : M → N), g x = y → ContinuousAt g x →
    ∀ A : E n ≃L[ℝ] E n, Germ (fun z => q.e.symm (g (p.e z))) A →
    let F := relativeHomologyFunctor R R (n : ℤ)
    (∃ (B : Patch (E n)) (_ : B.carrier ⊆ p.e.source)
      (k : B.cut.excised ⟶ localPair N y), ∀ z, k.map z = g (p.e z.val)) ∧
    ∀ (B : Patch (E n)) (h : B.carrier ⊆ p.e.source)
      (k : B.cut.excised ⟶ localPair N y), (∀ z, k.map z = g (p.e z.val)) →
    IsIso (F.map (p.param B h)) ∧
    ∃! L : F.obj (localPair M x) ⟶ F.obj (localPair N y),
      F.map (p.param B h) ≫ L = F.map k ∧
      ∀ (s t : ℤˣ) (a : LocalGroup R M x n) (b : LocalGroup R N y n),
        Signed R p s a → Signed R q t b →
        L a = (s.val * t.val * sign A) • b ∧ (CharP R 2 → L a = b)
end JointTopology.LocalDegree
