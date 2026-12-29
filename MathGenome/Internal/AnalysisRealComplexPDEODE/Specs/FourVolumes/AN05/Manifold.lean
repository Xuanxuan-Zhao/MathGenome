import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Sheaves
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff
universe u
namespace FourVolumes.AN05

/-- Chart dimensions may vary between components. -/
structure ComplexAtlas (X : TopCat.{u}) where
  hausdorff : T2Space X
  charts : ∀ n : ℕ, Set (OpenPartialHomeomorph X (Cn n))
  cover : ∀ x : X, ∃ n, ∃ e ∈ charts n, x ∈ e.source
  change : ∀ {n m} (e : OpenPartialHomeomorph X (Cn n)) (d : OpenPartialHomeomorph X (Cn m)),
    e ∈ charts n → d ∈ charts m →
      HolomorphicMapOn (d ∘ e.symm) (e.target ∩ e.symm ⁻¹' d.source)

variable {X : TopCat.{u}} (A : ComplexAtlas X)

def ManifoldAnalyticSubset (Z : Set X) : Prop :=
  ∀ n, ∀ e ∈ A.charts n, IsAnalyticSubset e.target (e.target ∩ e.symm ⁻¹' Z)

/-- A representative in each chart, agreeing on some open neighborhood of the point. -/
def chartPredicate (P : ∀ n, (Cn n → ℂ) → Cn n → Prop) :
    TopCat.LocalPredicate (fun _ : X => ℂ) where
  pred {U} f := ∀ x : U, ∀ n, ∀ e ∈ A.charts n, x.val ∈ e.source →
    ∃ g : Cn n → ℂ, P n g (e x.val) ∧
      ∃ V : Opens X, x.val ∈ V ∧ ∀ y : U, y.val ∈ V → f y = g (e y.val)
  res {U V} i f h x n e he hx := by
    obtain ⟨g, hg, W, hw, heq⟩ := h (i x) n e he hx
    exact ⟨g, hg, W, hw, fun y hy => heq (i y) hy⟩
  locality {U} f h x n e he hx := by
    obtain ⟨V, hv, i, hi⟩ := h x
    obtain ⟨g, hg, W, hw, heq⟩ := hi ⟨x.val, hv⟩ n e he hx
    exact ⟨g, hg, V ⊓ W, ⟨hv, hw⟩, fun y hy => heq ⟨y.val, hy.1⟩ hy.2⟩

def holomorphicPredicate := chartPredicate A fun _ g z =>
  ∃ r c, HasPolydiscSeries g c z r

def smoothPredicate := chartPredicate A fun _ g z => ContDiffAt ℝ ∞ g z

def ManifoldHolomorphicOn (f : X → ℂ) (U : Set X) : Prop :=
  ∃ h : IsOpen U, (holomorphicPredicate A).pred (U := ⟨U, h⟩) (fun x => f x.val)

def ManifoldSmoothOn (f : X → ℂ) (U : Set X) : Prop :=
  ∃ h : IsOpen U, (smoothPredicate A).pred (U := ⟨U, h⟩) (fun x => f x.val)

def holomorphicSheaf : X.Sheaf (Type u) := TopCat.subsheafToTypes (holomorphicPredicate A)
def smoothSheaf : X.Sheaf (Type u) := TopCat.subsheafToTypes (smoothPredicate A)

/-- A presentation as a sheaf of rings with the specified sections and pointwise operations. -/
structure FunctionRingSheaf (P : TopCat.LocalPredicate (fun _ : X => ℂ)) where
  ring : Rings X
  eval : ∀ U : Opens X, Scalars ring U →+* (U → ℂ)
  inj : ∀ U, Function.Injective (eval U)
  image : ∀ (U : Opens X) (f : U → ℂ), (∃ s, eval U s = f) ↔ P.pred (U := U) f
  res : ∀ {U V : Opens X} (i : V ⟶ U) (s : Scalars ring U) (x : V),
    eval V (ring.obj.map i.op s) x = eval U s (i x)

abbrev HolomorphicRingSheaf := FunctionRingSheaf (holomorphicPredicate A)
abbrev SmoothRingSheaf := FunctionRingSheaf (smoothPredicate A)

namespace Expected
def holoRingExists : Prop := ∀ {X : TopCat.{u}} (A : ComplexAtlas X),
  Nonempty (HolomorphicRingSheaf A)
def smoothRingExists : Prop := ∀ {X : TopCat.{u}} (A : ComplexAtlas X),
  Nonempty (SmoothRingSheaf A)
-- Types
def ComplexAtlasType := type_of% (@ComplexAtlas.{u})
def ComplexAtlasValue := @ComplexAtlas.{u}
def ManifoldAnalyticSubsetType := type_of% (@ManifoldAnalyticSubset.{u})
def chartPredicateType := type_of% (@chartPredicate.{u})
def holomorphicPredicateType := type_of% (@holomorphicPredicate.{u})
def smoothPredicateType := type_of% (@smoothPredicate.{u})
def ManifoldHolomorphicOnType := type_of% (@ManifoldHolomorphicOn.{u})
def ManifoldSmoothOnType := type_of% (@ManifoldSmoothOn.{u})
def holomorphicSheafType := type_of% (@holomorphicSheaf.{u})
def smoothSheafType := type_of% (@smoothSheaf.{u})
def FunctionRingSheafType := type_of% (@FunctionRingSheaf.{u})
def FunctionRingSheafValue := @FunctionRingSheaf.{u}
def HolomorphicRingSheafType := type_of% (@HolomorphicRingSheaf.{u})
def SmoothRingSheafType := type_of% (@SmoothRingSheaf.{u})
end Expected
end FourVolumes.AN05
