import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.InteriorBoxes
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BoxPolynomials

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 ExpandedFA.PartIV.HardyWhitney
open ExpandedFA.Distributions (Domain)
open scoped ENNReal ContDiff
namespace JointAnalysis.AN11.Exterior
open BoxPoly

abbrev coords (d : ℕ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

/-- The geometric data are those supplied by exteriorCubes and interiorBoxes.
G can be any open set containing the closed comparison boxes. -/
structure Cover (n : ℕ) where
  G : Opens (Space (n+1))
  U : Opens (Domain (n+1))
  outside : (U : Set (Domain (n+1)))ᶜ.Nonempty
  S : Set (DyadicCube (n+1))
  geom : CubeGeometry U S
  neighbors : ∀ Q : S, {T : S | (Q.val.star ∩ T.val.star).Nonempty}.Finite ∧
    {T : S | (Q.val.star ∩ T.val.star).Nonempty}.ncard ≤ 30 ^ (n+1)
  φ : S → Domain (n+1) → ℝ
  smooth : ∀ Q, ContDiff ℝ ∞ (φ Q)
  supp : ∀ Q, tsupport (φ Q) ⊆ Q.val.star
  unity : ∀ x ∈ U, ∑ᶠ Q, φ Q x = 1
  bounds : ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ Q x,
    ‖iteratedFDeriv ℝ k (φ Q) x‖ ≤ B * Q.val.side ^ (-(k : ℤ))
  A : ℝ
  C : ℝ
  size : 1 ≤ A ∧ A ≤ C
  lo : S → Domain (n+1)
  hi : S → Domain (n+1)
  lengths : ∀ Q : S, ∀ i, Q.val.side ≤ hi Q i - lo Q i ∧
    hi Q i - lo Q i ≤ C * Q.val.side
  contains : ∀ Q T : S, (Q.val.star ∩ T.val.star).Nonempty →
    raisedCube A T.val ⊆ Icc (lo Q) (hi Q)
  inside : ∀ Q, ∀ x ∈ Icc (lo Q) (hi Q), (coords _).symm x ∈ G
  overlap : ∃ N : ℕ, ∀ x, {Q : S | x ∈ Icc (lo Q) (hi Q)}.Finite ∧
    {Q : S | x ∈ Icc (lo Q) (hi Q)}.ncard ≤ N

variable {n j : ℕ} {𝕜 : Type} [RCLike 𝕜] (W : Cover n)

def cube (Q : W.S) := coords _ ⁻¹' Q.val.carrier
def starBox (Q : W.S) := interior (coords _ ⁻¹' raisedCube W.A Q.val)
def rectangle (Q : W.S) := interior (coords _ ⁻¹' Icc (W.lo Q) (W.hi Q))
def adjacent (Q : W.S) := (W.neighbors Q).1.toFinset

abbrev Jet (d j : ℕ) (𝕜 : Type) := SobolevIndex d (j+1) → Space d → 𝕜

def moments {d : ℕ} (V : Set (Space d)) (v : Jet d j 𝕜) : Coeff d j 𝕜 :=
  fun α => ⨍ x in V, v (lowerIndex α) x

open Classical in
def project {d : ℕ} (V : Set (Space d)) (v : Jet d j 𝕜) : Coeff d j 𝕜 :=
  let Ω : Opens (Space d) := ⟨interior V, isOpen_interior⟩
  if h : ∃ c : Coeff d j 𝕜, means Ω c = moments V v then h.choose else 0

def extension (v : Jet (n+1) j 𝕜) (x : Space (n+1)) : 𝕜 :=
  ∑ᶠ Q : W.S, W.φ Q (coords _ x) • polynomial (project (starBox W Q) v) x

def admissible (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Jet (n+1) j 𝕜) : Prop :=
  (p ≠ ⊤ ∧ ∃ u : Sobolev 𝕜 W.G (j+1) p, ∀ α x, v α x = sobolevDerivative u α x) ∨
  (p = ⊤ ∧ ∃ f : Space (n+1) → 𝕜, ContDiff ℝ ∞ f ∧ ∀ α, v α = multiPartial f α.val)

def lp {d : ℕ} (p : ℝ≥0∞) (V : Set (Space d)) (f : Space d → 𝕜) :=
  eLpNorm f p (volume.restrict V)

def highest {d : ℕ} (p : ℝ≥0∞) (V : Set (Space d)) (v : Jet d j 𝕜) :=
  ∑ β : SobolevIndex d (j+1), if β.val.card = j+1 then lp p V (v β) else 0

namespace Expected
def ExtensionType := {n j : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Cover n →
  Jet (n+1) j 𝕜 → Space (n+1) → 𝕜
def ExtensionValue : ExtensionType := @extension

def Local : Prop :=
  ∀ {n j : ℕ} {𝕜 : Type} [RCLike 𝕜] (W : Cover n) (p : ℝ≥0∞) [Fact (1 ≤ p)],
  ∃ C : ℝ, 0 < C ∧ ∀ v : Jet (n+1) j 𝕜, admissible W p v →
    ContDiffOn ℝ ∞ (extension W v) (coords _ ⁻¹' (W.U : Set _)) ∧
    ∀ (Q : W.S) (α : SobolevIndex (n+1) (j+1)),
    lp p (cube W Q) (multiPartial (extension W v) α.val) ≤
      ENNReal.ofReal C *
        ((if α.val.card = j+1 then 0 else lp p (starBox W Q) (v α)) +
          ENNReal.ofReal (Q.val.side ^ (j+1-α.val.card)) *
            ∑ _T ∈ adjacent W Q, highest p (rectangle W Q) v)

def CompactEstimate : Prop :=
  ∀ {n j : ℕ} {𝕜 : Type} [RCLike 𝕜] (W : Cover n) (p : ℝ≥0∞) [Fact (1 ≤ p)],
  ∀ K : Set (Space (n+1)), IsCompact K →
  ∃ C : ℝ, 0 < C ∧ ∀ v : Jet (n+1) j 𝕜, admissible W p v →
    ∀ α : SobolevIndex (n+1) (j+1),
    lp p (K ∩ coords _ ⁻¹' (W.U : Set _)) (multiPartial (extension W v) α.val) ≤
      ENNReal.ofReal C * ∑ β, lp p W.G (v β)
end Expected
end JointAnalysis.AN11.Exterior
