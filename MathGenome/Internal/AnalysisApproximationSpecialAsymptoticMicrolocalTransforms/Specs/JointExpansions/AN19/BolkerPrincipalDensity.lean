import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_06

import Mathlib.Order.Filter.Curry

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Bolker.PrincipalDensity

def Expected.identify : Prop :=
  ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
    (F : Family Y X r) (C : Set (Rel l n)) (m : ℝ),
    Hyp F C m → n ≤ l → ∀ K : Kernel X, Normal F K →
    let μ := 2*m + ((l : ℝ)-n)/2
    IsClassicalPsi μ K → ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 →
    ∀ v : ℝ, FiberIntegral F C z v → Change.PrincipalAt K μ z.1 z.2 (v : ℂ)


open FioLimits Conversion
variable {l n N M r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}

/- Common expressions for the separate localization and stationary integration proofs. -/
def scale (l n N M : ℕ) : ℂ :=
  star (phaseFactor (l+n) N) * phaseFactor (l+n) M *
    ↑((2 * π : ℝ) ^ (((2*n+N+M : ℕ) : ℝ) / 2))

def sheet (F : Family Y X r) (A : SplitBase l n) (j : Fin r)
    (q : Space l n (F.N j)) : ℂ :=
  Conversion.transition (fun u : Space A.i A.k (F.N j) => (F.P j).φ (A.B u.1,u.2))
    (A.B.symm q.1,q.2)
    (limUnder atTop fun R : ℝ => (R ^ (-phaseOrder (l+n) (F.N j) (F.P j).order) : ℝ) •
      (F.P j).a (q.1,R • q.2))

def patchSum (F : Family Y X r) (A : SplitBase l n) (c : Rel l n) (j : Fin r) :=
  ∑ᶠ q, (branches F c j).indicator (sheet F A j) q

def pairSum (F : Family Y X r) (P : Piece l n) (z : E n × E n) (t : E (l-n)) : ℂ :=
  ∑ i, ∑ j, scale l n (F.N i) (F.N j) *
    (↑(P.weight t * P.D t) *
      (star (patchSum F P.A (P.point z t) i) * patchSum F P.A (P.point z t) j))

def cutOutput {N : ℕ} (P : Patch Y X N) (χ : E N → ℂ) (ε : ℝ)
    (u : TestSpace X) (y : E l) :=
  ∫ x, cut P χ ε (y,x) * u x

def wave (ξ x : E n) : ℂ := Complex.exp (Complex.I * (dot x ξ : ℂ))

def modulate (u : TestSpace X) (ξ : E n) : TestSpace X :=
  P102.U4.coefficientTestProduct ⟨wave ξ,by
    have h : ContDiff ℝ ∞ (fun x => inner ℝ x ξ) := by
      simp_rw [real_inner_comm ξ _]
      exact (InnerProductSpace.toDual ℝ (E n) ξ).contDiff
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp.contDiffOn⟩ u

def cutNormal {N M : ℕ} (P : Patch Y X N) (Q : Patch Y X M)
    (χ : E N → ℂ) (ψ : E M → ℂ) (ε : ℝ) (u : TestSpace X) (x : E n) :=
  ∫ y, star (cut P χ ε (y,x)) * cutOutput Q ψ ε u y

def cutResponse (F : Family Y X r) (χ : ∀ j, E (F.N j) → ℂ)
    (μ : ℝ) (x ξ : E n) (u : TestSpace X) (p : ℝ × ℝ) :=
  (p.1 ^ (-μ) : ℝ) • (star (wave (p.1 • ξ) x) *
    ∑ i, ∑ j, cutNormal (F.P i) (F.P j) (χ i) (χ j) p.2
      (modulate u (p.1 • ξ)) x)

abbrev Cross (l n N M : ℕ) := U l N × V n M

def firstArg (x : E n) (w : Cross l n N M) : Space l n N :=
  ((w.1.1,x),w.1.2)

def secondArg (w : Cross l n N M) : Space l n M :=
  ((w.1.1,w.2.1),w.2.2)

/-- Phase after rescaling both frequencies, including modulation of the
input and removal of the output oscillation. -/
def crossPhase (P : Patch Y X N) (Q : Patch Y X M) (z : E n × E n)
    (w : Cross l n N M) :=
  Q.φ (secondArg w) - P.φ (firstArg z.1 w) + (object z).2 (w.2.1 - z.1)


def Matches (F : Family Y X r) (i j : Fin r) (z : E n × E n)
    (w : Cross l n (F.N i) (F.N j)) : Prop :=
  ∃ c : Rel l n, c.2 = object z ∧ firstArg z.1 w ∈ branches F c i ∧ secondArg w ∈ branches F c j

def Window (F : Family Y X r) (i j : Fin r) (z : E n × E n)
    (β : Cross l n (F.N i) (F.N j) → ℝ) : Prop :=
  ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
  (∀ w ∈ tsupport β, firstArg z.1 w ∈ (F.P i).Ω ∧ secondArg w ∈ (F.P j).Ω) ∧
  ∀ w, Matches F i j z w → ∀ᶠ v in 𝓝 w, β v = 1

def rayAmplitude (P : Patch Y X N) (R : ℝ) (q : Space l n N) :=
  (R ^ (-phaseOrder (l+n) N P.order) : ℝ) • P.a (q.1,R • q.2)

/-- The compact part after both frequency substitutions. -/
def core (P : Patch Y X N) (Q : Patch Y X M) (z : E n × E n)
    (u : TestSpace X) (β : Cross l n N M → ℝ) (R : ℝ) : ℂ :=
  star (phaseFactor (l+n) N) * phaseFactor (l+n) M *
    ↑(R ^ (((2*n+N+M : ℕ) : ℝ) / 2)) *
    ∫ w : Cross l n N M,
      Complex.exp (Complex.I * ↑(R * crossPhase P Q z w)) *
        (↑(β w) * u w.2.1 * star (rayAmplitude P R (firstArg z.1 w)) *
          rayAmplitude Q R (secondArg w))

def coreSum (F : Family Y X r) (z : E n × E n) (u : TestSpace X)
    (β : ∀ i j, Cross l n (F.N i) (F.N j) → ℝ) (R : ℝ) :=
  ∑ i, ∑ j, core (F.P i) (F.P j) z u (β i j) R

end JointExpansions.AN19.Bolker.PrincipalDensity
