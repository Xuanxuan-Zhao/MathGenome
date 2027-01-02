import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedZero

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open P202.Cellular
namespace IndexGeometry.TOP08.FixedZeroPresentationSpec
open NormalSpec NormalMapSpec FixedZeroSpec

variable {X : TopCat.{0}} {A : Oriented X} {n : ℕ} {D : Stage n A}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U O : Set E} {m : ℕ}

def Represents (w : C(U,(B D).Total)) (j : O ⊆ U) (L : Presentation D O m) : Prop :=
  ∀ x : O, (B D).point (L.base x) (L.decode x (L.s x)) = w ⟨x,j x.property⟩

def splittingType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [Finite (Σ k, Cell X k)] {A : Oriented X} {n : ℕ} (D : Stage n A)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U K : Set E), IsOpen U → IsCompact K → K ⊆ U → ∀ w : C(U,(B D).Total),
    ∃ (O : Set E) (j : O ⊆ U) (m : ℕ) (L : Presentation D O m),
      IsOpen O ∧ K ⊆ O ∧ Represents w j L

variable {U O : Set (Ambient (dim D))}

def Matches (w : C(U,(B D).Total)) (F : Model D (V (dim D))) (i b : ℝ) : Prop :=
  ∀ z : U, |z.val.1 - i| < b → ∃ k : z.val.2 ∈ F.U,
    w z = (B D).point (F.base ⟨z.val.2,k⟩) (F.decode ⟨z.val.2,k⟩ (F.s z.val.2))

def Retains (L : Presentation D O m) (F : Model D (V (dim D))) (i a : ℝ) : Prop :=
  ∃ (e : V F.m →ₗ[ℝ] V m) (p : V m →ₗ[ℝ] V F.m), Function.LeftInverse p e ∧
    ∀ z : O, |z.val.1 - i| < a → ∃ k : z.val.2 ∈ F.U,
      L.s z.val = e (F.s z.val.2) ∧ L.base z = F.base ⟨z.val.2,k⟩ ∧
      ∀ v, L.P z.val v = e (F.P z.val.2 (p v)) ∧
        HEq (L.decode z v) (F.decode ⟨z.val.2,k⟩ (p v))

def relativeType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [Finite (Σ k, Cell X k)] {A : Oriented X} {n : ℕ} (D : Stage n A)
    (U K : Set (Ambient (dim D))), IsOpen U → IsCompact K → K ⊆ U →
    ∀ (w : C(U,(B D).Total)) (F G : Model D (V (dim D))) (b : ℝ),
    0 < b → b < 1/2 → Matches w F 0 b → Matches w G 1 b →
    ∃ (O : Set (Ambient (dim D))) (j : O ⊆ U) (m : ℕ) (L : Presentation D O m)
      (a : ℝ), IsOpen O ∧ K ⊆ O ∧ Represents w j L ∧ 0 < a ∧ a ≤ b ∧
      Retains L F 0 a ∧ Retains L G 1 a

end IndexGeometry.TOP08.FixedZeroPresentationSpec
