import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.InternalMass
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

open Filter
namespace JointAnalysis.Loeb
universe u
noncomputable section
variable {U : Ultrafilter ℕ} {X : Type u}

def Hyperfinite (H : InternalSet U X) : Prop :=
  ∃ (N : StarNat U) (f : InternalFun U X ℕ),
    Set.BijOn (evalFun f) (realize H) (Set.Icc 1 N)

def subFamily (H : InternalSet U X) : InternalFamily U X :=
  Germ.map Set.powerset H

def restrictedGraph (A : Set X) (f : X → ℝ) : Set (X × ℝ) :=
  {p | p.1 ∈ A ∧ f p.1 = p.2}

def mapFamily (H : InternalSet U X) : InternalFamily U (X × ℝ) :=
  Germ.map (fun A => Set.range (restrictedGraph A)) H

def graphOn (H : InternalSet U X) (f : InternalFun U X ℝ) : InternalSet U (X × ℝ) :=
  Germ.map₂ restrictedGraph H f

def finitePart (A : Set X) : Finset X := by
  classical
  exact if h : A.Finite then h.toFinset else ∅

def hfSum (H : InternalSet U X) (f : InternalFun U X ℝ) : StarReal U :=
  hyperSum (Germ.map finitePart H) f

namespace HyperfiniteExpected

def HyperfiniteType := ∀ {U : Ultrafilter ℕ} {X : Type u}, InternalSet U X → Prop
def HyperfiniteValue : HyperfiniteType.{u} := @Hyperfinite

def subFamilyType := ∀ {U : Ultrafilter ℕ} {X : Type u}, InternalSet U X → InternalFamily U X
def subFamilyValue : subFamilyType.{u} := @subFamily

def mapFamilyType := ∀ {U : Ultrafilter ℕ} {X : Type u}, InternalSet U X → InternalFamily U (X × ℝ)
def mapFamilyValue : mapFamilyType.{u} := @mapFamily

def graphOnType := ∀ {U : Ultrafilter ℕ} {X : Type u}, InternalSet U X → InternalFun U X ℝ → InternalSet U (X × ℝ)
def graphOnValue : graphOnType.{u} := @graphOn

def hfSumType := ∀ {U : Ultrafilter ℕ} {X : Type u}, InternalSet U X → InternalFun U X ℝ → StarReal U
def hfSumValue : hfSumType.{u} := @hfSum

def finite_iff : Prop := ∀ (U : Ultrafilter ℕ) {X : Type u} [Nonempty X] (A : ℕ → Set X),
  Hyperfinite (starMk U A) ↔ Large U (fun i => (A i).Finite)

def normalize : Prop := ∀ (U : Ultrafilter ℕ) {X : Type u} [Nonempty X] (A : ℕ → Set X),
  Hyperfinite (starMk U A) →
    starMk U (fun i => (↑(finitePart (A i)) : Set X)) = starMk U A ∧
    ∀ i, ¬ (A i).Finite → finitePart (A i) = ∅

def subsets : Prop := ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H A : InternalSet U X),
  A ∈ realize (subFamily H) ↔ realize A ⊆ realize H

def restrictSubset : Prop := ∀ (U : Ultrafilter ℕ) {X : Type u} (H A : ℕ → Set X),
  realize (starMk U (fun i => A i ∩ H i)) =
    realize (starMk U A) ∩ realize (starMk U H)

def maps : Prop := ∀ {U : Ultrafilter ℕ} {X : Type u} (H : InternalSet U X)
    (G : InternalSet U (X × ℝ)),
  G ∈ realize (mapFamily H) ↔ ∃ f : InternalFun U X ℝ, graphOn H f = G

/-- Fibres are singletons on H and empty elsewhere. -/
def graphCriterion : Prop := ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (G : InternalSet U (X × ℝ)),
  G ∈ realize (mapFamily H) ↔
    ∀ x : Star U X, ∃ y : StarReal U, ∀ z : StarReal U,
      Germ.map₂ Prod.mk x z ∈ realize G ↔ x ∈ realize H ∧ y = z

def emptyGraph : Prop := ∀ {X : Type u},
  Set.range (restrictedGraph (∅ : Set X)) = {∅}

def evaluate : Prop := ∀ {U : Ultrafilter ℕ} {X : Type u} (H : InternalSet U X)
    (f : InternalFun U X ℝ) (x : Star U X) (y : StarReal U),
  Germ.map₂ Prod.mk x y ∈ realize (graphOn H f) ↔ x ∈ realize H ∧ evalFun f x = y

def graphExt : Prop := ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (f g : InternalFun U X ℝ),
  graphOn H f = graphOn H g ↔ Set.EqOn (evalFun f) (evalFun g) (realize H)

def sumMk : Prop := ∀ (U : Ultrafilter ℕ) {X : Type u} (s : ℕ → Finset X) (f : ℕ → X → ℝ),
  hfSum (starMk U (fun i => (↑(s i) : Set X))) (starMk U f) =
    starMk U (fun i => (s i).sum (f i))

def sumCongr : Prop := ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (A B : InternalSet U X) (f g : InternalFun U X ℝ),
  realize A = realize B → Set.EqOn (evalFun f) (evalFun g) (realize A) →
    hfSum A f = hfSum B g

def sumUnion : Prop := ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (A B C : InternalSet U X) (f : InternalFun U X ℝ),
  Hyperfinite C → Disjoint (realize A) (realize B) → realize C = realize A ∪ realize B →
    hfSum C f = hfSum A f + hfSum B f

def sumLinear : Prop := ∀ {U : Ultrafilter ℕ} {X : Type u}
    (H : InternalSet U X) (f g : InternalFun U X ℝ) (a : StarReal U),
  hfSum H (f + g) = hfSum H f + hfSum H g ∧
  hfSum H (Germ.map₂ (fun c (k : X → ℝ) x => c * k x) a f) = a * hfSum H f

def sumMono : Prop := ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (f g : InternalFun U X ℝ),
  (∀ x ∈ realize H, evalFun f x ≤ evalFun g x) → hfSum H f ≤ hfSum H g

def sumBound : Prop := ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (f g : InternalFun U X ℝ),
  (∀ x ∈ realize H, evalFun (standard U (fun r : ℝ => |r|)) (evalFun f x) ≤ evalFun g x) →
  evalFun (standard U (fun r : ℝ => |r|)) (hfSum H f) ≤ hfSum H g
end HyperfiniteExpected
end
end JointAnalysis.Loeb
