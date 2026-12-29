import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TaylorJet

noncomputable section
namespace FourVolumes.EQ01.C01_01
open Spatial.Spec Symbols.Spec

def orderCriterionType : Prop :=
  ∀ {n N M m : ℕ} (Ω : Domain n) (I : Index n (m+1) → Fin N → Set ℝ)
    (F : Expression n N M (m+1)),
    HasOrder Ω (jetBox I) F (m+1) ↔ TopAffects Ω (jetBox I) F

def fieldTestType : Prop :=
  ∀ {n N M m r : ℕ} (Ω : Domain n) (D : Set (Jet ℝ n N m)) (F : Expression n N M m),
    FactorsThrough Ω D F r ↔ r ≤ m ∧ ∃ G : Expression n N M r,
      ∀ x ∈ Ω, ∀ u : Space n → Fin N → ℝ, jet m u x ∈ D → F x (jet m u x) = G x (jet r u x)

def classificationType : Prop :=
  ∀ {n N M m : ℕ} (Ω : Domain n) (D : Set (Jet ℝ n N (m+1))) (F : Expression n N M (m+1)),
    (AffineInTop Ω D F ↔ Quasilinear Ω D F) ∧
    (FullyNonlinear Ω D F ↔ ¬ Quasilinear Ω D F) ∧
    (Semilinear Ω D F → Quasilinear Ω D F)

def linearFormType : Prop :=
  ∀ {n N M m : ℕ} (Ω : Domain n) (D : Set (Jet ℝ n N (m+1))) (F : Expression n N M (m+1))
    (A : Space n → Sym (Fin n) (m+1) → Matrix (Fin M) (Fin N) ℝ)
    (B : Expression n N M m) (c : Space n → Fin M → ℝ),
    (∀ x ∈ Ω, ∀ z ∈ D, F x z = (∑ a, (A x a).mulVec (top z a)) + B x (project (Nat.le_succ m) z)) →
    (∀ x ∈ Ω, ∃ L : Jet ℝ n N m →ₗ[ℝ] (Fin M → ℝ),
      ∀ w ∈ project (Nat.le_succ m) '' D, B x w = L w + c x) →
    AffineLowerTerm Ω (project (Nat.le_succ m) '' D) B (-c) ∧
    LinearEquation Ω D F (-c) ∧ (ZeroForcing Ω (-c) → Homogeneous Ω D F) ∧
    ∃ P : Coefficients ℝ n N M (m+1), ∀ x ∈ Ω, ∀ u, jet (m+1) u x ∈ D →
      (F x (jet (m+1) u x) = 0 ↔ action P u x = -c x)

def divExpr (n : ℕ) : Expression n n 1 1 :=
  fun _ z _ => ∑ i : Fin n, top z ⟨{i}, by simp⟩ i

def divergenceType : Prop :=
  ∀ (n : ℕ) (Ω : Domain n), Homogeneous Ω Set.univ (divExpr n) ∧
    ∀ (u : Space n → Fin n → ℝ) x,
      divExpr n x (jet 1 u x) 0 = ∑ i, multiPartial (fun y => u y i) {i} x

abbrev valueIndex : Index 1 2 := ⟨0, ⟨0, by simp⟩⟩
abbrev firstIndex : Index 1 2 := ⟨1, ⟨{0}, by simp⟩⟩
abbrev secondIndex : Index 1 2 := ⟨2, ⟨{0,0}, by simp⟩⟩

def cancelled : Expression 1 1 1 2 :=
  fun _ z _ => z secondIndex 0 - z secondIndex 0 + (z firstIndex 0)^2 + z valueIndex 0

def variation : Expression 1 1 1 2 := fun _ z => z valueIndex

def cancellationType : Prop :=
  ∀ (Ω : Domain 1) (p : Space 1), p ∈ Ω →
    HasOrder Ω Set.univ cancelled 1 ∧ HasOrder Ω Set.univ variation 0 ∧
    ∀ x : Space 1, cancelled x (jet 2 (fun _ => (0 : Fin 1 → ℝ)) x) = 0 ∧
      (∀ z, HasDerivAt (fun s : ℝ => cancelled x (s • z) 0) (variation x z 0) 0) ∧
      ∀ v : Space 1 → Fin 1 → ℝ, variation x (jet 2 v x) = v x

end FourVolumes.EQ01.C01_01
