import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RankPieces
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SectionTopology
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Stein
import Mathlib.Topology.GDelta.Basic

noncomputable section
open Filter Topology TopologicalSpace Set Module
namespace FourVolumes.AN05.Directions

variable {X : TopCat.{0}} (A : ComplexSpace X) {m n q : ℕ}

/-- The embedded Zariski tangent space uses every generator of the chart ideal. -/
def tangent (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain) :
    Submodule ℂ (Cn m) :=
  ⨅ i, LinearMap.ker (fderiv ℂ (C.eqn i) (C.coord x)).toLinearMap

def cotangentBound (e : ℕ) : Prop :=
  ∀ m (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain),
    finrank ℂ (tangent A C x) ≤ e

def liftAt (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain)
    (s : GlobalHolomorphic A) (g : Cn m → ℂ) : Prop :=
  ∃ a : germRing (C.coord x), a.val = (g : Germ (𝓝 (C.coord x)) ℂ) ∧
    C.proj x a = globalGerm A s x.val

def killed (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain)
    (F : Fin n → GlobalHolomorphic A) (v : Cn m) : Prop :=
  ∀ i g, liftAt A C x (F i) g → fderiv ℂ g (C.coord x) v = 0

def detects (F : Fin n → GlobalHolomorphic A) (H : Fin q → GlobalHolomorphic A) : Prop :=
  ∀ m (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain)
    (v : Cn m), v ∈ tangent A C x → killed A C x F v → killed A C x H v → v = 0

def discreteFibers (F : Fin n → GlobalHolomorphic A) : Prop :=
  ∀ b : Cn n, IsDiscrete {x : X | ∀ i, globalValue A (F i) x = b i}

@[instance_reducible] def globalTopology : TopologicalSpace (GlobalHolomorphic A) :=
  SectionTopology.canonical A (SheafOfModules.unit A.ring) ⊤

/-- Affine chart v_j = 1 of the projectivized kernel, in ambient coordinates. -/
def slice (C : AnalyticChart A.toLocalComplexSheaf m)
    (F : Fin n → GlobalHolomorphic A) (j : Fin m) : Set (Cn m × Cn m) :=
  {p | ∃ x : C.domain, C.coord x = p.1 ∧ p.2 j = 1 ∧
    p.2 ∈ tangent A C x ∧ killed A C x F p.2}

/-- The rank of the base projection is constant and bounded by the
rank of dF on the full tangent space, computed using any lifts. -/
def piece (C : AnalyticChart A.toLocalComplexSheaf m)
    (F : Fin n → GlobalHolomorphic A) (e : ℕ) (P : Set (Cn m × Cn m)) : Prop :=
  IsLocallyClosed P ∧ ∃ (d r : ℕ) (U : Set (Cn d)) (g h : Cn d → Cn m),
    d < e ∧ HolomorphicMapOn g U ∧ HolomorphicMapOn h U ∧
    (fun z => (g z, h z)) '' U = P ∧
    (∃ p : Cn m × Cn m → Cn d, LeftInvOn p (fun z => (g z, h z)) U ∧
      ∀ y ∈ P, DifferentiableAt ℂ p y) ∧
    ∀ z ∈ U, finrank ℂ (fderiv ℂ g z).range = r ∧
      ∀ x : C.domain, C.coord x = g z → ∀ f : Cn m → Cn n,
        (∀ i, liftAt A C x (F i) (fun y => f y i)) →
        r ≤ finrank ℂ ((tangent A C x).map (fderiv ℂ f (g z)).toLinearMap)

end FourVolumes.AN05.Directions

namespace FourVolumes.AN05.Expected
open Directions

def directionCharts : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) {n e : ℕ} (F : Fin n → GlobalHolomorphic A),
    IsStein A → DimensionLE A n → discreteFibers A F → cotangentBound A e →
    ∀ m (C : AnalyticChart A.toLocalComplexSheaf m) (j : Fin m),
      ∃ S : Set (Set (Cn m × Cn m)), S.Countable ∧ ⋃₀ S = slice A C F j ∧
        ∀ P ∈ S, piece A C F e P

def directionSeparation : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) {n e q : ℕ} (F : Fin n → GlobalHolomorphic A),
    IsStein A → DimensionLE A n → discreteFibers A F → cotangentBound A e → e ≤ q →
    letI := globalTopology A
    ∀ᶠ H : Fin q → GlobalHolomorphic A in residual _, detects A F H

end FourVolumes.AN05.Expected
