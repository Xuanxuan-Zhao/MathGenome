import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CapacityConvergence

open TopologicalSpace Set
open scoped ENNReal
namespace FourVolumes.AN05.Expected

def capacityMono : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (B : Opens (Cn n)) (hb : IsCapacityBall B)
    (E F : Set (Cn n)) (he : MeasurableSet E) (hf : MeasurableSet F)
    (h : E ⊆ F) (hs : F ⊆ B),
    relativeCapacity hn B hb E he (h.trans hs) ≤ relativeCapacity hn B hb F hf hs

def capacitySubadditive : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (B : Opens (Cn n)) (hb : IsCapacityBall B)
    (E : ℕ → Set (Cn n)) (he : ∀ i, MeasurableSet (E i)) (hs : ∀ i, E i ⊆ B),
    relativeCapacity hn B hb (⋃ i, E i) (MeasurableSet.iUnion he) (iUnion_subset hs) ≤
      ∑' i, relativeCapacity hn B hb (E i) (he i) (hs i)

def capacityFinite : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (B : Opens (Cn n)) (hb : IsCapacityBall B)
    (K : Set (Cn n)) (hk : IsCompact K) (hs : K ⊆ B),
    relativeCapacity hn B hb K hk.measurableSet hs < ∞

def localCapacityConvergence : Prop := capacityConvergence

def quasiContinuity : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (B D : Opens (Cn n)) (a : Cn n) (R : ℝ)
    (hR : 0 < R) (hB : (B : Set _) = euclideanBall a R),
    euclideanClosedBall a R ⊆ D → ∀ u : Cn n → ℝ, BoundedPSH D u →
    ∀ K : Set (Cn n), IsCompact K → K ⊆ B → ∀ ε : ℝ, 0 < ε →
      ∃ G : Set (Cn n), ∃ ho : IsOpen G, ∃ hs : G ⊆ B,
        relativeCapacity hn B ⟨a,R,hR,hB⟩ G ho.measurableSet hs < ENNReal.ofReal ε ∧
        ContinuousOn u (K \ G)
end FourVolumes.AN05.Expected
