import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.FlatSchauder

noncomputable section
open Set
open scoped ENNReal ContDiff
open ContinuousMultilinearMap
namespace IndexGeometry.GEO12.Localization
open Sobolev Parabolic.Systems Flat
open Filter Topology
structure BoundOn (M : Manifold) {V : Type} [NormedAddCommGroup V]
    (Q : Set (X M × ℝ)) (α B : ℝ) (g : Fn M V) : Prop where
  pos : 0 ≤ B
  norm : ∀ p ∈ Q, ‖g p‖ ≤ B
  diff : ∀ p ∈ Q, ∀ q ∈ Q, ‖g p - g q‖ ≤ B * distance (M := M) p q ^ α

namespace Higher
variable {M : Manifold} {K : Type} [RCLike K]
variable {k : ℕ} {α B H : ℝ} {D U : Set (X M)} {I J : Set ℝ} {v w : Fn M K}

def dx (M : Manifold) (e : X M) (v : Fn M K) : Fn M K :=
  fun p => fderiv ℝ (fun x => v (x,p.2)) p.1 e

def dt (M : Manifold) (I : Set ℝ) (v : Fn M K) : Fn M K :=
  fun p => derivWithin (fun t => v (p.1,t)) I p.2

def TimeBound (M : Manifold) (D : Set (X M)) (I : Set ℝ) (α B : ℝ) (v : Fn M K) :=
  ∀ x ∈ D, ∀ t ∈ I, ∀ u ∈ I, ‖v (x,t)-v (x,u)‖ ≤ B * |t-u|^((1+α)/2)

def Spatial (M : Manifold) (D : Set (X M)) (I : Set ℝ) (v : Fn M K) :=
  ∀ p ∈ D ×ˢ I, DifferentiableAt ℝ (fun y => v (y,p.2)) p.1

def Temporal (M : Manifold) (D : Set (X M)) (I : Set ℝ) (v : Fn M K) :=
  ∀ p ∈ D ×ˢ I, DifferentiableWithinAt ℝ (fun s => v (p.1,s)) I p.2

/-- Recursive estimates in unit spatial directions and in time. -/
def Jets (M : Manifold) (D : Set (X M)) (I : Set ℝ) (k : ℕ) (α B : ℝ) (v : Fn M K) : Prop :=
  BoundOn M (D ×ˢ I) α B v ∧
  (1 ≤ k → TimeBound M D I α B v ∧ Spatial M D I v ∧
    ∀ e : X M, ‖e‖ ≤ 1 → Jets M D I (k-1) α B (dx M e v)) ∧
  (2 ≤ k → Temporal M D I v ∧ Jets M D I (k-2) α B (dt M I v))
termination_by k

def move (M : Manifold) (z : X M) (p : X M × ℝ) := (p.1 + z,p.2)
def translate (M : Manifold) (z : X M) (v : Fn M K) := v ∘ move M z
def diffQ (M : Manifold) (h : ℝ) (e : X M) (v : Fn M K) : Fn M K :=
  fun p => h⁻¹ • (v (move M (h • e) p) - v p)

end Higher
open Higher

def expectedBoundOn_mono : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {α H B : ℝ} 
    {Q Q' : Set (X M × ℝ)} {g : Fn M K}
    (h : BoundOn M Q α B g) (hQ : Q' ⊆ Q) (hB : B ≤ H),
    BoundOn M Q' α H g

def expectedBoundOn_add : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {α B : ℝ} {v f : Fn M K} {Q : Set (X M × ℝ)} {F : ℝ} 
    (hv : BoundOn M Q α B v) (hf : BoundOn M Q α F f),
    BoundOn M Q α (B+F) (fun p => v p + f p)

def expectedBoundOn_mul : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {α B : ℝ} {v f : Fn M K} {Q : Set (X M × ℝ)} {F : ℝ} 
    (hv : BoundOn M Q α B v) (hf : BoundOn M Q α F f),
    BoundOn M Q α (2*B*F) (fun p => v p * f p)

def expectedJets_lower : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {k : ℕ} {α B : ℝ} {H : ℝ} {D : Set (X M)} {I : Set ℝ} {v : Fn M K} 
    {l : ℕ} (h : Jets M D I k α B v) (hl : l ≤ k) (hB : B ≤ H),
    Jets M D I l α H v

def expectedJets_restrict : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {k : ℕ} {α B : ℝ} {D U : Set (X M)} {I J : Set ℝ} {v w : Fn M K} 
    (h : Jets M D I k α B v) (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J)
    (hs : U ⊆ D) (ht : J ⊆ I) (he : EqOn w v (U ×ˢ J)),
    Jets M U J k α B w

def expectedJets_add : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {k : ℕ} {α B : ℝ} {D : Set (X M)} {I : Set ℝ} {v w : Fn M K} {F : ℝ} 
    (hv : Jets M D I k α B v) (hw : Jets M D I k α F w)
    (hD : IsOpen D) (hI : UniqueDiffOn ℝ I),
    Jets M D I k α (B+F) (fun p => v p + w p)

def expectedJets_smul : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {k : ℕ} {α B : ℝ} {D : Set (X M)} {I : Set ℝ} {v : Fn M K} 
    (hv : Jets M D I k α B v) (a : ℝ)
    (hD : IsOpen D) (hI : UniqueDiffOn ℝ I),
    Jets M D I k α (‖a‖*B) (fun p => a • v p)

def expectedJets_mul : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {k : ℕ} {α B : ℝ} {D : Set (X M)} {I : Set ℝ} {v w : Fn M K} {F : ℝ} 
    (hv : Jets M D I k α B v) (hw : Jets M D I k α F w)
    (hD : IsOpen D) (hI : UniqueDiffOn ℝ I),
    Jets M D I k α (2^(k+1)*B*F) (fun p => v p * w p)

def expectedJets_translate : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {k : ℕ} {α B : ℝ} {D U : Set (X M)} {I : Set ℝ} {v : Fn M K} 
    {z : X M} (hv : Jets M D I k α B v)
    (hs : ∀ x ∈ U, x+z ∈ D), Jets M U I k α B (translate M z v)

def expectedJets_diffQ : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {k : ℕ} {α B : ℝ} {D U : Set (X M)} {I : Set ℝ} {v : Fn M K} {h : ℝ} {e : X M} 
    {l : ℕ} (hv : Jets M D I k α B v) (hl : l+1 ≤ k)
    (hh : 0 < h) (he : ‖e‖ ≤ 1) (hU : IsOpen U) (hI : UniqueDiffOn ℝ I)
    (hs : ∀ x ∈ U, ∀ s ∈ Icc 0 h, x+s • e ∈ D),
    Jets M U I l α B (diffQ M h e v)

def expectedJets_limit : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {k : ℕ} {α B : ℝ} {D : Set (X M)} {I : Set ℝ} {v : Fn M K} 
    {ι : Type} {L : Filter ι} [L.NeBot] {u : ι → Fn M K}
    (ho : IsOpen D) (hc : Convex ℝ D) (hi : Convex ℝ I) (hI : UniqueDiffOn ℝ I)
    (ha : 0 < α) (hu : ∀ᶠ i in L, Jets M D I k α B (u i))
    (hv : ∀ p ∈ D ×ˢ I, Tendsto (fun i => u i p) L (𝓝 (v p))),
    Jets M D I k α B v

end IndexGeometry.GEO12.Localization
