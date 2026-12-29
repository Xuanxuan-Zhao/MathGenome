import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_WEIGHTS

noncomputable section
open TopologicalSpace Filter
open scoped ContDiff Topology
namespace FourVolumes.AN05.Gradient
variable {n : ℕ} {Ω : Opens (Cn n)}

abbrev Rep (n : ℕ) := (Cn n → ℝ) × (Cn n → ℝ)
def val (a : Rep n) := a.1 - a.2
def Valid (Ω : Opens (Cn n)) (a : Rep n) := BoundedPSH Ω a.1 ∧ BoundedPSH Ω a.2

/-- Only used on products for which existence and uniqueness hold. -/
def weight (f : Cn n → ℝ) (S : Current Ω) : Current Ω :=
  Classical.epsilon (fun W => IsBorelProduct (fun z => ↑(f z)) S W)

def product (T : Current Ω) (us : List (Cn n → ℝ)) : Current Ω :=
  Classical.epsilon (RecursiveProduct T us)

def term (S : Current Ω) (a b : Rep n) : Current Ω :=
  weight (val a) (product S [b.1]) - weight (val a) (product S [b.2])

/-- Polarized square identity, with the differentiated product taken by duality. -/
def Formula (S : Current Ω) (a b : Rep n) (G : Current Ω) : Prop :=
  ∀ φ, G φ = (currentDDcAction (weight (val a * val b) S) φ -
    term S a b φ - term S b a φ) / 2

def grad (S : Current Ω) (a b : Rep n) : Current Ω :=
  Classical.epsilon (Formula S a b)

def pairForm (f : Cn n → ℝ) : FunctionForm n :=
  fun I J z => positivePair (fun j => partialZ j (fun x => ↑(f x)) z) I J

def Regular (Ω : Opens (Cn n)) (u : PotentialSequence n) :=
  DecreasingPSH Ω u ∧ ∀ k, ContDiffOn ℝ ∞ (u.1 k) Ω

abbrev Path (n : ℕ) := PotentialSequence n × PotentialSequence n
def stage (a : Path n) (k : ℕ) : Rep n := (a.1.1 k, a.2.1 k)
def limit (a : Path n) : Rep n := (a.1.2, a.2.2)
def SmoothPath (Ω : Opens (Cn n)) (a : Path n) := Regular Ω a.1 ∧ Regular Ω a.2

/-- The fixed positive closed current can include all the smooth factors.
Convergence on any smaller open set allows local smoothings. -/
def Convergence : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ClosedCurrent T →
    ∀ us : List (PotentialSequence n), p + us.length + 1 = n →
    (∀ u ∈ us, Regular Ω u) → ∀ a b : Path n, SmoothPath Ω a → SmoothPath Ω b →
    weakCurrentLimit (fun k => grad (product T (us.map (fun u => u.1 k)))
      (stage a k) (stage b k)) atTop (grad (product T (us.map Prod.snd)) (limit a) (limit b))

def Laws : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {S : Current Ω},
    PositiveCurrent (n-1) S → ClosedCurrent S →
    ∀ a b : Rep n, Valid Ω a → Valid Ω b →
    Formula S a b (grad S a b) ∧ CurrentDegree n n (grad S a b) ∧
    grad S a b = grad S b a ∧ PositiveCurrent n (grad S a a) ∧
    (ContDiffOn ℝ ∞ (val a) Ω → Wedges (pairForm (val a)) S (grad S a a)) ∧
    (∀ c d : Rep n, Valid Ω c → Valid Ω d → ∀ r t : ℝ,
      Set.EqOn (val d) (r • val a + t • val c) Ω →
      grad S d b = r • grad S a b + t • grad S c b) ∧
    (∀ φ : TestForm Ω, Disjoint (testSupport φ) (tsupport (val a)) → grad S a b φ = 0) ∧
    (∀ φ : TestForm Ω, StronglyPositiveTest 0 φ →
      (grad S a b φ).im = 0 ∧ (grad S a b φ).re ^ 2 ≤
        (grad S a a φ).re * (grad S b b φ).re)

def Construction : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ClosedCurrent T →
    (∀ us, p + List.length us ≤ n → (∀ u ∈ us, BoundedPSH Ω u) →
      RecursiveProduct T us (product T us)) ∧
    ∀ a b : Rep n, Valid Ω a → Valid Ω b →
      PotentialProduct (val a) T (weight (val a) T) ∧
      PotentialProduct (val a * val b) T (weight (val a * val b) T)

end FourVolumes.AN05.Gradient
