import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_04

open ExpandedFA.PartIV.Periodic ExpandedFA.Distributions MeasureTheory
open scoped ContDiff
noncomputable section
namespace JointAnalysis.AN07.TorusProductSpec

variable {a b : ℕ}

def blocks (a b : ℕ) (X : Type) : (Fin (a+b) → X) ≃ (Fin a → X) × (Fin b → X) where
  toFun x := (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j))
  invFun y := Fin.append y.1 y.2
  left_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  right_inv y := by ext <;> simp

def tensor (f : Smooth ℂ a) (g : Smooth ℂ b) : Smooth ℂ (a+b) :=
  ⟨fun x => f.val (blocks a b _ x).1 * g.val (blocks a b _ x).2, by
    have hl : ContDiff ℝ (⊤ : ℕ∞) (fun x : Domain (a+b) => fun i : Fin a => x (Fin.castAdd b i)) :=
      contDiff_pi.mpr fun i => (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (a+b) => ℝ) (Fin.castAdd b i)).contDiff
    have hr : ContDiff ℝ (⊤ : ℕ∞) (fun x : Domain (a+b) => fun i : Fin b => x (Fin.natAdd a i)) :=
      contDiff_pi.mpr fun i => (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (a+b) => ℝ) (Fin.natAdd a i)).contDiff
    exact ((contDiff_lift f).comp hl).mul ((contDiff_lift g).comp hr)⟩

inductive Split (a b : ℕ) : {k r s : ℕ} → (Fin k → Fin (a+b)) →
    (Fin r → Fin a) → (Fin s → Fin b) → Prop where
  | nil : Split a b (Fin.elim0) (Fin.elim0) (Fin.elim0)
  | left {k r s} {w : Fin k → Fin (a+b)} {u : Fin r → Fin a} {v : Fin s → Fin b}
      (i : Fin a) : Split a b w u v →
      Split a b (Fin.cons (Fin.castAdd b i) w) (Fin.cons i u) v
  | right {k r s} {w : Fin k → Fin (a+b)} {u : Fin r → Fin a} {v : Fin s → Fin b}
      (i : Fin b) : Split a b w u v →
      Split a b (Fin.cons (Fin.natAdd a i) w) u (Fin.cons i v)

def partialAt {d k : ℕ} (f : Smooth ℂ d) (w : Fin k → Fin d) (x : Domain d) :=
  iteratedFDeriv ℝ k (lift f) x (fun j => coordinateVector (w j))

def haar : Prop := ∀ a b : ℕ, MeasurePreserving (blocks a b UnitAddCircle)
  (torusHaar (a+b)) ((torusHaar a).prod (torusHaar b))

def chars : Prop := ∀ (a b : ℕ) (n : Lattice (a+b)),
  character n = tensor (character (blocks a b ℤ n).1) (character (blocks a b ℤ n).2)

def mixed : Prop := ∀ (a b k : ℕ) (w : Fin k → Fin (a+b)),
  ∃ (r s : ℕ) (u : Fin r → Fin a) (v : Fin s → Fin b), r+s = k ∧ Split a b w u v ∧
    ∀ (f : Smooth ℂ a) (g : Smooth ℂ b) (x : Domain (a+b)),
      partialAt (tensor f g) w x =
        partialAt f u (blocks a b ℝ x).1 * partialAt g v (blocks a b ℝ x).2

def estimate : Prop := ∀ (a b m : ℕ) (f : Smooth ℂ a) (g : Smooth ℂ b),
  smoothPartialSeminorm ℂ (a+b) m (tensor f g) ≤
    smoothPartialSeminorm ℂ a m f * smoothPartialSeminorm ℂ b m g

def joint : Prop := ∀ a b : ℕ,
  Continuous (fun p : Smooth ℂ a × Smooth ℂ b => tensor p.1 p.2)

end JointAnalysis.AN07.TorusProductSpec
