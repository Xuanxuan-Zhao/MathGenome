import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open scoped ContDiff
namespace IndexGeometry.GEO12.D04JetChain

abbrev X (n : ℕ) := Fin n → ℝ
abbrev Gradient (n : ℕ) := Fin n → X n

section
variable {n : ℕ} (L : X n × X n → X n) (C : Fin n → X n × X n → X n)

def e (i : Fin n) : X n := Pi.single i 1

def w (i : Fin n) (p : X n × X n) (N : Gradient n) := N i - C i p

def P (j : Fin n) (p : X n × X n) (N : Gradient n) :=
  fderiv ℝ L p (e j, w C j p N)

def J (p : X n × X n) := fderiv ℝ (fun b => L (p.1, b)) p.2

def row (j : Fin n) (z : (X n × X n) × X n) :=
  fderiv ℝ L z.1 (e j, z.2 - C j z.1)

def R (i j : Fin n) (p : X n × X n) (N : Gradient n) (B : X n) :=
  fderiv ℝ (row L C j) (p, N j) ((e i, w C i p N), B)
end

namespace Spec

def P_smooth : Prop :=
  ∀ {n : ℕ} {L : X n × X n → X n} {C : Fin n → X n × X n → X n}
    {p : X n × X n} (N : Gradient n) (j : Fin n),
    ContDiffAt ℝ ∞ L p → (∀ k, ContDiffAt ℝ ∞ (C k) p) →
    ContDiffAt ℝ ∞ (fun z : (X n × X n) × Gradient n => P L C j z.1 z.2) (p, N)

def R_smooth : Prop :=
  ∀ {n : ℕ} {L : X n × X n → X n} {C : Fin n → X n × X n → X n}
    {p : X n × X n} (N : Gradient n) (B : X n) (i j : Fin n),
    ContDiffAt ℝ ∞ L p → (∀ k, ContDiffAt ℝ ∞ (C k) p) →
    ContDiffAt ℝ ∞ (fun z : (X n × X n) × Gradient n × X n =>
      R L C i j z.1 z.2.1 z.2.2) (p, N, B)

def first_chain : Prop :=
  ∀ {n : ℕ} {L : X n × X n → X n} {C : Fin n → X n × X n → X n}
    {V : X n → X n} {A : X n → Gradient n} {q : X n} (j : Fin n),
    ContDiffAt ℝ ∞ L (q, V q) → (∀ k, ContDiffAt ℝ ∞ (C k) (q, V q)) →
    ContDiffAt ℝ ∞ V q → ContDiffAt ℝ ∞ A q →
    (∀ k, fderiv ℝ V q (e k) = w C k (q, V q) (A q)) →
    fderiv ℝ (fun y => L (y, V y)) q (e j) = P L C j (q, V q) (A q)

def second_chain : Prop :=
  ∀ {n : ℕ} {L : X n × X n → X n} {C : Fin n → X n × X n → X n}
    {V : X n → X n} {A : X n → Gradient n} {q : X n} (i j : Fin n) (S B : X n),
    ContDiffAt ℝ ∞ L (q, V q) → (∀ k, ContDiffAt ℝ ∞ (C k) (q, V q)) →
    ContDiffAt ℝ ∞ V q → ContDiffAt ℝ ∞ A q →
    (∀ k, fderiv ℝ V q (e k) = w C k (q, V q) (A q)) →
    fderiv ℝ (fun y => A y j) q (e i) = S + B →
    fderiv ℝ (fun y => P L C j (y, V y) (A y)) q (e i) =
      J L (q, V q) S + R L C i j (q, V q) (A q) B

end Spec
end IndexGeometry.GEO12.D04JetChain
