import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_OKA

noncomputable section
open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05

variable {X Y : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y}

/-- Pullback restricted to the chosen source open. -/
def chartPull (f : HolomorphicMorphism A B) (V : Opens Y) (T : Opens X)
    (h : T ≤ (Opens.map f.map).obj V) (a : Scalars B.ring V) : Scalars A.ring T :=
  A.ring.obj.map (homOfLE h).op (f.pull.hom.app (op V) a)

/-- The section conditions for a local closed immersion, in a form that suffices
even without assuming the local topological embedding. After shrinking the
chart, the defining ideal has a finite family of generators. On every smaller
open its sections are locally combinations of these, and sections of the
quotient lift locally. T is the preimage in the source chart U. -/
def LocalImmersionSections (f : HolomorphicMorphism A B) : Prop :=
  ∀ x : X, ∃ (U : Opens X) (V : Opens Y), x ∈ U ∧ f.map x ∈ V ∧
    U ≤ (Opens.map f.map).obj V ∧
    ∃ (n : ℕ) (s : Fin n → Scalars B.ring V),
    ∀ (W : Opens Y) (k : W ≤ V) (T : Opens X) (h : T ≤ (Opens.map f.map).obj W),
      T = U ⊓ (Opens.map f.map).obj W →
      (∀ i, chartPull f W T h (restrict (SheafOfModules.unit B.ring) k (s i)) = 0) ∧
      (∀ a : Scalars B.ring W, chartPull f W T h a = 0 →
        ∀ y : Y, y ∈ W → ∃ (D : Opens Y) (l : D ≤ W), y ∈ D ∧
          ∃ b, familyMap (SheafOfModules.unit B.ring) s (l.trans k) b =
            restrict (SheafOfModules.unit B.ring) l a) ∧
      (∀ t : Scalars A.ring T, ∀ y : Y, y ∈ W →
        ∃ (D : Opens Y) (l : D ≤ W), y ∈ D ∧ ∃ a : Scalars B.ring D,
          ∀ (P : Opens X) (p : P ≤ T) (d : P ≤ (Opens.map f.map).obj D),
            chartPull f D P d a = A.ring.obj.map (homOfLE p).op t)

def Expected.properImmersion : Prop :=
  ∀ {X Y : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y}
    (f : HolomorphicMorphism A B),
    (∀ K : Set Y, IsCompact K → IsCompact (f.map ⁻¹' K)) →
    Function.Injective f.map → LocalImmersionSections f → ClosedImmersion f

end FourVolumes.AN05
