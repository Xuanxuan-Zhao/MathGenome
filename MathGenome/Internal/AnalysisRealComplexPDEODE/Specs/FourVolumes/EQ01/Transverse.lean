import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace FourVolumes.EQ01.Transverse.Spec
open FourVolumes.EQ01.Spatial.Spec Filter Topology
open scoped ContDiff

abbrev Chart (n : ℕ) := Space n × ℝ
abbrev Vec (N : ℕ) := Fin N → ℝ
abbrev Data (n N : ℕ) := ℕ → Space n → Vec N
variable {n N : ℕ}

def Reg {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ∞ω) (p : E) (f : E → F) :=
  ∀ᶠ x in 𝓝 p, ContDiffAt ℝ r f x

def D {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : E) (f : E → F) (x : E) :=
  fderiv ℝ f x v

def e (i : Fin n) : Space n := EuclideanSpace.single i 1
def T (n : ℕ) : Chart n := (0,1)
def X (i : Fin n) : Chart n := (e i,0)
def tr {F : Type} (f : Chart n → F) (x : Space n) := f (x,0)
def normal (u : Chart n → Vec N) : Data n N := fun j => tr ((D (T n))^[j] u)

def field (b : Chart n → ℝ) (a : Fin n → Chart n → ℝ)
    (u : Chart n → Vec N) : Chart n → Vec N :=
  b • D (T n) u + ∑ i, a i • D (X i) u

def tang (w : List (Fin n)) (f : Space n → Vec N) :=
  w.foldr (fun i g => D (e i) g) f

/-- Binary sums allow repeated indices. Words record successive coordinate partials. -/
inductive Row (n : ℕ)
| zero
| term (c : Chart n → ℝ) (l : ℕ) (w : List (Fin n))
| add (s t : Row n)

def Good (r : ℕ∞ω) (p : Chart n) (j : ℕ) : Row n → Prop
| .zero => True
| .term c l w => Reg r p c ∧ l < j ∧ w.length + l ≤ j
| .add s t => Good r p j s ∧ Good r p j t

def lower (d : Data n N) : Row n → Space n → Vec N
| .zero => 0
| .term c l w => tr c • tang w (d l)
| .add s t => lower d s + lower d t

def forward (b : Chart n → ℝ) (R : ℕ → Row n) (d : Data n N) : Data n N :=
  fun j => (tr b ^ j) • d j + lower d (R j)

def Agree (p : Space n) (m : ℕ) (d g : Data n N) :=
  ∀ j < m, d j =ᶠ[𝓝 p] g j

def Regular (r : ℕ∞ω) (p : Space n) (m : ℕ) (d : Data n N) :=
  ∀ j < m, Reg r p (d j)

/-- r = ∞ for smooth germs, r = ω for real analytic germs. -/
def Conversion : Prop :=
  ∀ (n N : ℕ) (r : ℕ∞ω), ∞ ≤ r → ∀ (p : Space n)
    (b : Chart n → ℝ) (a : Fin n → Chart n → ℝ),
    Reg r (p,0) b → (∀ i, Reg r (p,0) (a i)) → b (p,0) ≠ 0 →
    ∃ R : ℕ → Row n, (∀ j, Good r (p,0) j (R j)) ∧
      (∀ u : Chart n → Vec N, Reg ∞ (p,0) u → ∀ j,
        tr ((field b a)^[j] u) =ᶠ[𝓝 p] forward b R (normal u) j) ∧
      ∀ m, (∀ d : Data n N, Regular r p m d → Regular r p m (forward b R d)) ∧
        (∀ d g : Data n N, Agree p m (forward b R d) (forward b R g) ↔ Agree p m d g) ∧
        (∀ g : Data n N, Regular r p m g →
          ∃ d, Regular r p m d ∧ Agree p m (forward b R d) g)
end FourVolumes.EQ01.Transverse.Spec
