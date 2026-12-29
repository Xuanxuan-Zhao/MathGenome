import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Stein
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Branches

noncomputable section
open Filter Topology TopologicalSpace
namespace FourVolumes.AN05.Axes

def locus (n : ℕ) : Set (Cn n) :=
  {z | ∀ i j, i ≠ j → z i * z j = 0}

abbrev component (k : ℕ) := ↥(locus (k+1))
abbrev total := Σ k, component k

def dimensionType : Prop :=
  ∀ {n : ℕ} [NeZero n] {x : Cn n}, x ∈ locus n →
    ∀ S : AnalyticSetGerm x, RepresentsGerm S (locus n) → GermDimension S 1

def mixed (x : Cn n) : Ideal (germRing x) :=
  Ideal.span {u | ∃ i j : Fin n, i ≠ j ∧
    u.val = ((fun z : Cn n => z i * z j) : Germ (𝓝 x) ℂ)}

def idealType : Prop :=
  ∀ {n : ℕ} [NeZero n] {x : Cn n}, x ∈ locus n →
    ∀ S : AnalyticSetGerm x, RepresentsGerm S (locus n) → germVanishingIdeal S = mixed x

def singularType : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ d, ¬ ReducedRegularAt (locus n) 0 d

variable {X : TopCat.{0}}

/-- A basis of the maximal ideal modulo its square, written using representatives. -/
def cotangentDimension (A : ComplexSpace X) (x : X) (n : ℕ) : Prop :=
  let R := analyticStalk A.ring x
  let c := fun t => TopCat.Presheaf.germ A.ring.obj ⊤ x (by trivial) (A.scalar ⊤ t)
  ∃ v : R →+* ℂ, (∀ t, v (c t) = t) ∧ (∀ a, v a = 0 ↔ ¬IsUnit a) ∧
    ∃ b : Fin n → R, (∀ i, b i ∈ RingHom.ker v) ∧
      ∀ a ∈ RingHom.ker v, ∃! t : Cn n,
        a - ∑ i, c (t i) * b i ∈ (RingHom.ker v)^2

def axesChart (A : ComplexSpace X) {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n) :=
  e.ambient = ⊤ ∧ Set.range e.coord = locus n ∧
    (∀ y, RingHom.ker (e.proj y) = mixed (e.coord y)) ∧ GlobalChartCoordinates A e

def properties (A : ComplexSpace X) : Prop :=
  SpaceReduced A ∧ IsStein A ∧ ∀ x, LocalDimension A x 1

def origin (k : ℕ) : component k := ⟨0,fun _ _ _ => by simp⟩

def componentType : Prop :=
  ∀ k, ∃ (A : ComplexSpace (TopCat.of (component k)))
    (e : AnalyticChart A.toLocalComplexSheaf (k+1)), e.domain = ⊤ ∧
    (∀ y, e.coord y = y.val.val) ∧ axesChart A e ∧ properties A ∧
    cotangentDimension A (origin k) (k+1)

def affine {N : ℕ} (B : ComplexSpace (TopCat.of (Cn N))) : Prop :=
  ∃ e : AnalyticChart B.toLocalComplexSheaf N, e.domain = ⊤ ∧
    (∀ y, e.coord y = y.val) ∧ e.ambient = ⊤ ∧ e.count = 0

def exampleType : Prop :=
  ∃ A : ComplexSpace (TopCat.of total), properties A ∧
    (∀ k, ∃ e : AnalyticChart A.toLocalComplexSheaf (k+1),
      (e.domain : Set total) = Set.range (@Sigma.mk ℕ component k) ∧
      (∀ y, ∃ z : component k, y.val = Sigma.mk k z ∧ e.coord y = z.val) ∧
      axesChart A e) ∧
    (∀ k, cotangentDimension A ⟨k,origin k⟩ (k+1)) ∧
    ∀ (N : ℕ) (B : ComplexSpace (TopCat.of (Cn N))), affine B →
      ∀ f : HolomorphicMorphism A B, ¬ ClosedImmersion f

end FourVolumes.AN05.Axes
