import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CleanPhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseGeometry

noncomputable section
open scoped ContDiff
open Module
namespace JointExpansions.AN19.Matching
variable {x y w n k : ℕ}

abbrev Block (n k y : ℕ) := E n × E k × E y
abbrev Coordinates (n k y : ℕ) := E (n+k+y) ≃L[ℝ] Block n k y
abbrev Point (x w n k y : ℕ) := (E x × E w) × E (n+k+y)
abbrev Leg (x y n : ℕ) := (E x × E y) × E n

def radius (u : Block n k y) := Real.sqrt (‖u.1‖^2 + ‖u.2.1‖^2)

def decode (b : E y) (u : Block n k y) : Block n k y :=
  (u.1,u.2.1,b + (radius u)⁻¹ • u.2.2)

def encode (b : E y) (u : Block n k y) : Block n k y :=
  (u.1,u.2.1,radius u • (u.2.2 - b))

variable (L : Coordinates n k y) (b : E y)
def left (q : Point x w n k y) : Leg x y n :=
  ((q.1.1,(decode b (L q.2)).2.2),(L q.2).1)
def right (q : Point x w n k y) : Leg y w k :=
  (((decode b (L q.2)).2.2,q.1.2),(L q.2).2.1)

variable (f : Leg x y n → ℝ) (g : Leg y w k → ℝ)
def combined (q : Point x w n k y) := f (left L b q) + g (right L b q)

/-- Original frequency equations and the sum of middle covectors, tested
against arbitrary independent variations of θ, η and y. -/
def equations (q : Point x w n k y) (h : Block n k y) :=
  fderiv ℝ f (left L b q) ((0,h.2.2),h.1) +
  fderiv ℝ g (right L b q) ((h.2.2,0),h.2.1)

def matchingSet (S : Set (Point x w n k y)) :=
  {q ∈ S | ∀ h, equations L b f g q h = 0}

def outer (q : Point x w n k y) :=
  (q.1, ((phaseLift f (left L b q)).2.comp (ContinuousLinearMap.inl ℝ (E x) (E y))).coprod
    ((phaseLift g (right L b q)).2.comp (ContinuousLinearMap.inr ℝ (E y) (E w))))

/-- Fiber product of immersed branches in coordinates (x,w,θ,η,v).
The independent θ and η tests linearize the two critical sets.
The y tests linearize equality of twisted middle covectors.
The output relation is written untwisted, as required by IsCleanPhase. -/
def CleanMatching (S : Set (Point x w n k y)) (e : ℕ)
    (Λ : Set ((E x × E w) × ((E x × E w) →L[ℝ] ℝ))) : Prop :=
  let M := matchingSet L b f g S
  let d := finrank ℝ (E x × E w)
  outer L b f g '' M = Λ ∧ ConicLagrangianPatch Λ ∧
  (M = ∅ → e ≤ n+k+y) ∧
  ∀ q ∈ M, ∃ T : Submodule ℝ (Point x w n k y),
    (∀ z, z ∈ T ↔ ∀ h, fderiv ℝ (fun p => equations L b f g p h) q z = 0) ∧
    finrank ℝ T = d + e ∧ EmbeddedPatchAt M q (d + e) T ∧
    let P := (fderiv ℝ (outer L b f g) q).toLinearMap.comp T.subtype
    EmbeddedPatchAt Λ (outer L b f g q) d (LinearMap.range P) ∧
    finrank ℝ (LinearMap.ker P) = e

def Expected.geometry : Prop :=
  ∀ {x y w n k : ℕ} (L : Coordinates n k y) (b : E y)
    {f : Leg x y n → ℝ} {g : Leg y w k → ℝ} {A B S e Λ},
    NondegeneratePhase A f → NondegeneratePhase B g → PhaseCone S →
    (∀ q ∈ S, left L b q ∈ A ∧ right L b q ∈ B) →
    CleanMatching L b f g S e Λ →
    criticalSet S (combined L b f g) = matchingSet L b f g S ∧
    IsCleanPhase S (combined L b f g) e Λ

def Expected.change : Prop :=
  ∀ {n k y : ℕ} (b : E y) (u : Block n k y), 0 < radius u →
    decode b (encode b u) = u ∧ encode b (decode b u) = u ∧
    |LinearMap.det (fderiv ℝ (fun v : E y => b + (radius u)⁻¹ • v) u.2.2).toLinearMap| =
      (radius u ^ y)⁻¹

def Expected.normalization : Prop :=
  ∀ (x y w n k : ℕ) (m₁ m₂ : ℝ),
    phaseOrder (x+y) n m₁ + phaseOrder (y+w) k m₂ - y =
      phaseOrder (x+w) (n+k+y) (m₁+m₂) ∧
    phaseFactor (x+y) n * phaseFactor (y+w) k = phaseFactor (x+w) (n+k+y)

def Expected.amplitude : Prop :=
  ∀ {x y w n k : ℕ} (L : Coordinates n k y) (b : E y)
    {U : Set (E x × E y)} {V : Set (E y × E w)}
    {S : Set (Point x w n k y)} {m₁ m₂ : ℝ}
    {a : Leg x y n → ℂ} {c : Leg y w k → ℂ}
    {χ : E (n+k+y) → ℂ} {ψ : Point x w n k y → ℂ},
    IsOpen U → IsOpen V → PhaseCone S →
    (∀ q ∈ S, (left L b q).1 ∈ U ∧ (right L b q).1 ∈ V ∧
      (L q.2).1 ≠ 0 ∧ (L q.2).2.1 ≠ 0) →
    classicalPhaseAmplitude U (phaseOrder (x+y) n m₁) a →
    classicalPhaseAmplitude V (phaseOrder (y+w) k m₂) c →
    SymbolCutoff χ → angularLocalization S ψ →
    ContDiffOn ℝ ∞ ψ {q | q.2 ≠ 0} →
    (∀ q ∈ S, ∀ r : ℝ, 0 < r → ψ (q.1,r • q.2) = ψ q) →
    classicalPhaseAmplitude Set.univ (phaseOrder (x+w) (n+k+y) (m₁+m₂))
      (fun q => χ q.2 * ψ q * ((radius (L q.2) ^ y)⁻¹ : ℝ) *
        a (left L b q) * c (right L b q))

end JointExpansions.AN19.Matching
