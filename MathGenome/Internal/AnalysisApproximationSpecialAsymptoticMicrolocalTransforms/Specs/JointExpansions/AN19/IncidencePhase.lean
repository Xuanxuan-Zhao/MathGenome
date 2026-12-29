import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierScale

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped Real ContDiff
namespace JointExpansions.AN19.Incidence
variable {l n : ℕ}
abbrev Z (l n : ℕ) := E l × E n

def dy (F : Z l n → ℝ) (z : Z l n) := fderiv ℝ (fun y => F (y,z.2)) z.1
def dx (F : Z l n → ℝ) (z : Z l n) := fderiv ℝ (fun x => F (z.1,x)) z.2
def regular (F : Z l n → ℝ) (z : Z l n) := F z = 0 → dy F z ≠ 0 ∧ dx F z ≠ 0

def relation (V : Opens (Z l n)) (F : Z l n → ℝ) :=
  {p : (E l × (E l →L[ℝ] ℝ)) × (E n × (E n →L[ℝ] ℝ)) |
    ∃ z ∈ V, F z = 0 ∧ ∃ t : ℝ, t ≠ 0 ∧
      ((z.1,t • dy F z),(z.2,-(t • dx F z))) = p}

def cone (V : Opens (Z l n)) := (V : Set (Z l n)) ×ˢ {t : E 1 | t ≠ 0}
def phase (F : Z l n → ℝ) (q : Z l n × E 1) := q.2 0 * F q.1
def order (l n : ℕ) : ℝ := 1/2 - ((l : ℝ) + n)/4
def halfWeight (w : Z l n → ℂ) (b : E l → ℝ) (c : E n → ℝ) (z : Z l n) :=
  w z * ↑(Real.sqrt (b z.1 * c z.2))
def amp (g : Z l n → ℂ) (q : Z l n × E 1) :=
  ((2 * (π : ℂ))⁻¹ / phaseFactor (l+n) 1) * g q.1

/-- Inverse Fourier regularization in the single defining coordinate. -/
def delta (χ : E 1 → ℂ) (ε s : ℝ) :=
  (2 * (π : ℂ))⁻¹ * ∫ t : E 1, Complex.exp (Complex.I * ↑(t 0 * s)) * χ (ε • t)

def Expected.inversion : Prop :=
  ∀ χ, FrequencyCutoff χ → ∀ v : TestSpace (⊤ : Opens (E 1)),
    Tendsto (fun ε => ∫ x : E 1, delta χ ε (x 0) * v x) (𝓝[>] 0) (𝓝 (v 0))

def Pullback (V : Opens (Z l n)) (F : Z l n → ℝ)
    (D : TestFunction V ℂ ⊤ →L[ℂ] ℂ) : Prop :=
  ∀ χ, FrequencyCutoff χ → ∀ v : TestFunction V ℂ ⊤,
    Tendsto (fun ε => ∫ z, delta χ ε (F z) * v z) (𝓝[>] 0) (𝓝 (D v))

/-- In every conic neighborhood there is a localized part of this very
kernel with a mixed chart over q. Its reduced top coefficient at q
is the converted amplitude, and is nonzero. -/
def LocalNonzero {Y : Opens (E l)} {X : Opens (E n)}
    (V : Opens (Z l n)) (F : Z l n → ℝ) (g : Z l n → ℂ)
    (K : RectangleTest Y X →L[ℂ] ℂ) (q : Z l n × E 1) : Prop :=
  ∀ P ⊆ cone V, PhaseCone P → q ∈ P →
    ∃ Γ ⊆ P, ∃ a L,
      Principal.LocalPart (rectangle Y X) (cone V) Γ (phase F) (order l n) (amp g) K q a L ∧
      ∃ A : Principal.Branch (rectangle Y X) Γ (phase F),
        ∃ p, ∃ hp : p ∈ A.W, A.point p = q ∧
          (∃ σ, A.Reads L (order l n) σ) ∧
          ∀ σ, A.Reads L (order l n) σ →
            σ p = (A.frame p hp).coeff (amp g q) ∧ σ p ≠ 0

def Expected.incidence : Prop :=
  ∀ {l n : ℕ} (Y : Opens (E l)) (X : Opens (E n)) (F : Z l n → ℝ)
    (w : Z l n → ℂ) (b : E l → ℝ) (c : E n → ℝ),
    ContDiffOn ℝ ∞ F (rectangle Y X) → ContDiffOn ℝ ∞ w (rectangle Y X) →
    HasCompactSupport w → tsupport w ⊆ rectangle Y X →
    (∀ z ∈ tsupport w, regular F z) →
    ContDiffOn ℝ ∞ b Y → (∀ y ∈ Y, 0 < b y) →
    ContDiffOn ℝ ∞ c X → (∀ x ∈ X, 0 < c x) →
    let g := halfWeight w b c
    ∃ V : Opens (Z l n), tsupport w ⊆ V ∧ V ≤ rectangle Y X ∧
      (∀ z ∈ V, regular F z) ∧
      ∃ (D : TestFunction V ℂ ⊤ →L[ℂ] ℂ) (K : RectangleTest Y X →L[ℂ] ℂ),
        Pullback V F D ∧
        (∀ v : RectangleTest Y X, ∃ u : TestFunction V ℂ ⊤,
          (∀ z, u z = g z * v z) ∧ K v = D u) ∧
        productPhaseKernel Y X (cone V) (phase F) (order l n) (amp g) K ∧
        twistedRelation (cone V) (phase F) = relation V F ∧
        (∀ q ∈ criticalSet (cone V) (phase F), w q.1 ≠ 0 →
          amp g q ≠ 0 ∧ LocalNonzero V F g K q ∧ ((Conversion.jac (phase F) q).det ≠ 0 →
            Conversion.transition (phase F) q (amp g q) ≠ 0)) ∧
        ∀ χ W Q, Principal.Chart (U := rectangle Y X) (cone V) (phase F) χ W Q →
          Principal.Section K χ W (Principal.generating Q) (order l n)
            (fun p => Conversion.transition (phase F) (Q p) (amp g (Q p)))
end JointExpansions.AN19.Incidence
