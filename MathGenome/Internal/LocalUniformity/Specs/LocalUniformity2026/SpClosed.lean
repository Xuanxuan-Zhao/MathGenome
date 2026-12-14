import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRecords
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Coef
import Mathlib.Data.Fintype.Vector
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LocalUniformity.SpClosedSpec

open SpRecordsSpec Filter

universe u v w z

noncomputable section

variable {V : Type w} {E : Type z}

/-- The records are traversed in list order, keeping their individual identities. -/
def Joins (I : Incidence V E) : V → List E → V → Prop
  | a, [], b => a = b
  | a, e :: l, b => I.src e = a ∧ Joins I (I.dst e) l b

def Walk (I : Incidence V E) (j : ℕ) (a b : V) :=
  {l : List.Vector E j // Joins I a l.val b}

instance [Finite E] (I : Incidence V E) (j : ℕ) (a b : V) :
    Finite (Walk I j a b) :=
  Subtype.finite

def qProduct (I : Incidence V E) (l : List E) : ℕ := (l.map I.q).prod

def pProduct (I : Incidence V E) (l : List E) : ℕ := (l.map I.p).prod

def EqualProductWalk (I : Incidence V E) (j : ℕ) (a : V) :=
  {l : Walk I j a a // qProduct I l.val.val = pProduct I l.val.val}

instance [Finite E] (I : Incidence V E) (j : ℕ) (a : V) :
    Finite (EqualProductWalk I j a) :=
  Subtype.finite

def outDegree [Fintype V] [Fintype E] (I : Incidence V E) (a : V) : ℕ :=
  edgeCount I {a} Finset.univ

def lowerCountStatement : Prop :=
  ∀ {V : Type w} {E : Type z} [Fintype V] [Fintype E]
    (I : Incidence V E) (D : ℝ) (j : ℕ) (a : V),
    0 ≤ D → Even j → (∀ b, D ≤ (outDegree I b : ℝ)) →
    D ^ j / (Fintype.card V : ℝ) ≤ (Nat.card (Walk I j a a) : ℝ)

def equalCountStatement : Prop :=
  ∀ {V : Type w} {E : Type z} [Fintype E] (I : Incidence V E)
    (P : Finset ℕ) (J j : ℕ) (a : V),
    (∀ p ∈ P, Nat.Prime p) → (∀ e, I.p e ∈ P ∧ I.q e ∈ P) →
    (∀ b p q, multiplicity I b p q ≤ J) →
    Nat.card (EqualProductWalk I j a) ≤ P.card ^ j * j.factorial * J ^ j

/-- The common (S^{o(1)}) bound, for (S=log n). -/
def Subpower (B : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, B n ≤ (Real.log n) ^ ε

/-- The moving parameters for the walk count. The lower band power can be
taken to be four, since all the larger lower cutoffs are included. -/
def CountRange (K c C : ℝ) (B : ℝ → ℝ) (n T δ ϖ : ℝ) (J _j : ℕ) : Prop :=
  1 < n ∧ 1 < T ∧ Real.log n ^ 4 ≤ T ∧ T ≤ (Real.log n) ^ K ∧
    0 < δ ∧ δ⁻¹ ≤ B n ∧ (J : ℝ) ≤ B n ∧
    c * (T / Real.log T) ≤ ϖ ∧ ϖ ≤ C * (T / Real.log T)

def WalkLength (C' n T : ℝ) (j : ℕ) : Prop :=
  Even j ∧ |(j : ℝ) - C' * Real.log n / Real.log T| ≤ 2

def negligibleStatement : Prop :=
  ∀ (K c C C' C_V : ℝ) (B : ℝ → ℝ),
    0 < c → 4 < C' → 0 < C_V → Subpower B →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (T δ ϖ : ℝ) (J j : ℕ),
      CountRange K c C B n T δ ϖ J j → WalkLength C' n T j →
      ϖ ^ j * (j.factorial : ℝ) * (J : ℝ) ^ j <
        ε * ((δ * ϖ ^ 2) ^ j / (C_V * n))

/-- The structural power is chosen before the upper band power and the lifted
length. The threshold for (n) may depend on the fixed band power. -/
def selfComparisonStatement : Prop :=
  ∀ (k d : ℕ) (C' : ℝ), 4 < C' → ∃ L : ℕ,
    ∀ (K c C C_V : ℝ) (P : PositionBounds) (B : ℝ → ℝ),
      0 < c → 0 < C_V → Subpower B →
      ∀ᶠ n in atTop,
        ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
          {V : Type w} {E : Type z} [Fintype V] [Fintype E]
          (G : ComparisonGraph X d V E P) (A : Lift G)
          (δ modelHeight : ℝ) (j : ℕ),
          n = SpScaleSpec.N G.Y G.windows.length →
          (Fintype.card V : ℝ) ≤ C_V * n →
          CountRange K c C B n G.T δ (primeCount G.T : ℝ) G.J₀ j →
          WalkLength C' n G.T j →
          (∀ a, δ * (primeCount G.T : ℝ) ^ 2 ≤ outDegree G.incidence a) →
          GridDSpec.ControlledModel X G.lattice G.basis modelHeight →
          modelHeight ≤ B n →
          (∀ e, X.IsAdapted (liftError A e) ∧
            ∃ c₀ : Fin (k + 1) → Fin d → ℝ,
              (∀ i l, |c₀ i l| ≤ B n) ∧
              ∀ t l, G.basis.repr (N.log (liftError A e t)) l =
                ∑ i : Fin (k + 1),
                  ((G.incidence.q e : ℝ) * t / liftLength A -
                    SpRelationSpec.position G.windows (G.incidence.src e)) ^ (i : ℕ) * c₀ i l) →
          ∀ a : V, ∃ (r s : ℕ) (F R : ℝ → N.G),
            0 < r ∧ 0 < s ∧ r ≠ s ∧ (r : ℝ) ≤ n ^ L ∧ (s : ℝ) ≤ n ^ L ∧
            X.IsAdapted F ∧ CoefSpec.height k G.basis (liftLength A) F ≤ n ^ L ∧
            X.OnGrid 1 G.lattice R ∧
            ∀ t : ℝ, A.trajectory a ((r : ℝ) * t) =
              F t * A.trajectory a ((s : ℝ) * t) * R t

end

end LocalUniformity.SpClosedSpec
