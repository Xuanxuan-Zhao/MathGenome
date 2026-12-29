import MathGenome.Internal.FourierSobolev.P102.U4.CompactSupportExtension
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ProjectionFamily
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.Backprojection

noncomputable section
open JointExpansions.AN19 MeasureTheory TopologicalSpace Set
open JointAnalysis.AN11 (compactExtension)
open P102.U4 (IsSupportCutoff smoothCutoffProduct smoothSeminorm)
open JointExpansions.AN16.ProjectionFamily
namespace JointExpansions.AN16.ProjectionSmooth

variable {n : ℕ}

def semin (K : Compacts (E n)) (m : ℕ) : Seminorm ℂ (Smooth n) :=
  smoothSeminorm ℂ K (Ω := ⊤) (subset_univ _) m

/-- Iterated directional derivatives in the strong dual. The empty word gives
the original data. At every order the next derivative is linear in the
increment. The Lipschitz and quadratic bounds hold on the whole smooth
offset space, so on each bounded family the same constants work multiplied
by any common bound for the indicated continuous seminorm. -/
def StrongChart (D : Direction n → Dist 1) (c : Direction n) : Prop :=
  ∃ J : List (perp c) → perp c → Smooth 1 →L[ℂ] ℂ,
    (∀ y (k : IsCompact (relativeSupport (D (angularParam c y)))),
      J [] y = compactExtension _ k) ∧
    (∀ w y φ, ∃ L : perp c →ₗ[ℝ] ℂ, ∀ v, J (v :: w) y φ = L v) ∧
    ∀ (A : Set (perp c)), IsCompact A → ∀ r : ℕ,
      ∃ (K : Compacts (E 1)) (m : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ (w : List (perp c)), w.length = r → (∀ v ∈ w, ‖v‖ ≤ 1) →
        ∀ y ∈ A, ∀ φ : Smooth 1,
          ‖J w y φ‖ ≤ C * semin K m φ ∧
          ∀ z ∈ A,
            ‖J w z φ - J w y φ‖ ≤ C * semin K m φ * ‖z - y‖ ∧
            ‖J w z φ - J w y φ - J ((z-y) :: w) y φ‖ ≤
              C * semin K m φ * ‖z - y‖ ^ 2

def Expected.smooth : Prop :=
  ∀ {n : ℕ} (T : Dist n) (h : IsCompact (relativeSupport T)) (D : Direction n → Dist 1),
    Data T h D → ∀ c, StrongChart D c

/-- The same derivatives before applying T, measured after any fixed cutoff
in the coordinate seminorms of its fixed support stage. -/
def Expected.cutoff : Prop :=
  ∀ {n : ℕ} (T : Dist n) (h : IsCompact (relativeSupport T))
    (χ : TestSpace (n := n) ⊤), IsSupportCutoff T χ → ∀ c : Direction n,
    ∃ J : List (perp c) → perp c → Smooth 1 → Smooth n,
      (∀ y φ x, (J [] y φ).val x = φ.val (project (angularParam c y) x)) ∧
      (∀ w y φ x v, (J (v :: w) y φ).val x =
        fderiv ℝ (fun z => (J w z φ).val x) y v) ∧
      ∀ (A : Set (perp c)), IsCompact A → ∀ r l : ℕ,
        ∃ (K : Compacts (E 1)) (m : ℕ) (C : ℝ), 0 ≤ C ∧
          let q := fun f : Smooth n => P102.U4.coordinateSupSeminorm ℂ
            ⟨tsupport χ, χ.hasCompactSupport⟩ l (P102.U4.smoothCutoffStage χ f)
          ∀ (w : List (perp c)), w.length = r → (∀ v ∈ w, ‖v‖ ≤ 1) →
          ∀ y ∈ A, ∀ φ : Smooth 1,
            q (J w y φ) ≤ C * semin K m φ ∧
            ∀ z ∈ A,
              q (J w z φ - J w y φ) ≤ C * semin K m φ * ‖z - y‖ ∧
              q (J w z φ - J w y φ - J ((z-y) :: w) y φ) ≤
                C * semin K m φ * ‖z - y‖ ^ 2

def Expected.interchange : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (T : Dist n) (h : IsCompact (relativeSupport T))
    (D : Direction n → Dist 1), Data T h D →
    ∀ (g : Direction n → ℝ → ℂ), smoothHyperplaneData g →
    ∃ (φ : Direction n → Smooth 1) (ψ : Smooth n)
      (k : ∀ v, IsCompact (relativeSupport (D v))),
      (∀ v s, (φ v).val (line s) = g v s) ∧ ψ.val = backprojection g ∧
      Integrable (fun v => compactExtension (D v) (k v) (φ v)) (surfaceMeasure n) ∧
      (∫ v, compactExtension (D v) (k v) (φ v) ∂surfaceMeasure n) = compactExtension T h ψ

end JointExpansions.AN16.ProjectionSmooth
