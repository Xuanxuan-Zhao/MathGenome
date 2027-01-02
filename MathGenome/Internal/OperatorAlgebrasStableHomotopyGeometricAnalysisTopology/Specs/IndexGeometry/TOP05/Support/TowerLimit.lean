import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Tower

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.TowerLimitSpec
open TheoriesSpec AdamsSpec TowerSpec TowerSpec.Multiplication Couples
universe u
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X}
  {T : Quotients D} (L : Completion T)

def Bounded (F : Fiber P R) (X : Ho.{u}) : Prop :=
  ∀ j : ℤ, ∃ N : ℕ, ∀ s ≥ N, Subsingleton (group (stage F X s) j) ∧
    Subsingleton (group (layer F X s) j)

def FiniteLayers (F : Fiber P R) (X : Ho.{u}) : Prop :=
  ∀ (s : ℕ) (j : ℤ), Finite (group (layer F X s) j)

def Milnor : Prop :=
  ∀ (j : ℤ) (a : ∀ s, group (T.obj s) j),
    (∀ s, (homotopy j).map (T.down s) (a (s+1)) = a s) →
    ∃! x : group L.target j, ∀ s, (homotopy j).map (L.into ≫ L.pr s) x = a s

def InputComparison : Prop :=
  ∀ j : ℤ, Function.Bijective ((homotopy j).map L.compare) ∧
    (∃ N : ℕ, ∀ s ≥ N, Function.Bijective ((homotopy j).map (T.q s))) ∧
    ∀ s (x : group X j), (homotopy j).map L.compare x ∈ filtration L j s ↔
      x ∈ ((homotopy j).map (toInput D s)).hom.range

def convergence : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X}
    {T : Quotients D} (L : Completion T),
    FiniteLayers F X ∨ Bounded F X →
    (FiniteLayers F X → ∀ s j, Finite (group (T.obj s) j)) ∧
    Milnor L ∧ StrongConvergence L ∧ (Bounded F X → InputComparison L)

def pages : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} (D : Resolution F X),
    (∃ V : Data D, Nonempty (Symbols V)) ∧
    ∀ (V : Data D) (U : Symbols V), FiniteLayers F X ∨ Bounded F X →
    ∀ (p : ℕ) (n : ℤ), ∃ N : ℕ, ∀ t ≥ N, ∃ h : p ≤ t,
      (∀ a, Z V.cpl t p n a ↔ ∀ r, Z V.cpl r p n a) ∧
      (∀ a, B V.cpl t p n a ↔ ∃ r, B V.cpl r p n a) ∧
      Function.Bijective (U.symbol p t n h)
end IndexGeometry.TOP05.TowerLimitSpec
