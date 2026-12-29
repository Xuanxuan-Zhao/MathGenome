import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Stein

noncomputable section
open TopologicalSpace Filter Topology
universe u
namespace FourVolumes.AN05

def tupleValue {X : TopCat.{u}} (A : ComplexSpace X) {n : ℕ}
    (F : Fin n → GlobalHolomorphic A) (x : X) : Cn n :=
  fun j => globalValue A (F j) x

/-- Closed complex subspace in local equations. At every image point a
chart for the given sheaf presents exactly the part in an ambient open
of the polydisk. Its quotient maps send coordinates to the specified
sections in the full stalks. -/
def PolydiskEmbedding {X : TopCat.{u}} (A : ComplexSpace X) {n : ℕ}
    (F : Fin n → GlobalHolomorphic A) (W : Set X) : Prop :=
  ∃ f : W → {z : Cn n // ∀ j, ‖z j‖ < 1},
    (∀ x, (f x).val = tupleValue A F x.val) ∧ IsClosedEmbedding f ∧
    (∀ K, IsCompact K → IsCompact (f ⁻¹' K)) ∧
    ∀ x ∈ W, ∃ e : AnalyticChart A.toLocalComplexSheaf n,
      x ∈ e.domain ∧ (∀ z ∈ e.ambient, ∀ j, ‖z j‖ < 1) ∧
      (e.domain : Set X) = W ∩ tupleValue A F ⁻¹' (e.ambient : Set (Cn n)) ∧
      (∀ y, e.coord y = tupleValue A F y.val) ∧
      ∀ (y : e.domain) (j : Fin n), ∃ g : germRing (e.coord y),
        g.val = ((fun z : Cn n => z j) : Germ (𝓝 (e.coord y)) ℂ) ∧
        e.proj y g = globalGerm A (F j) y.val

def Expected.polyhedron : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X), IsStein A →
    ∀ K U : Set X, IsCompact K → K = A.holomorphicHull K → IsOpen U → K ⊆ U →
    ∃ (V W : Set X) (n : ℕ) (F : Fin n → GlobalHolomorphic A),
      IsOpen V ∧ IsOpen W ∧ K ⊆ W ∧ closure W ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ U ∧
      W = {x | x ∈ V ∧ ∀ j, ‖tupleValue A F x j‖ < 1} ∧
      (∀ x ∈ frontier V, ∃ j, 1 < ‖tupleValue A F x j‖) ∧
      PolydiskEmbedding A F W
end FourVolumes.AN05
