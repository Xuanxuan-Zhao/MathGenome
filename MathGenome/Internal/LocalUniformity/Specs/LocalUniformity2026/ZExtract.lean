import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Reflect

open scoped BigOperators

namespace LocalUniformity.Eisenstein.ZExtractSpec

open CompletedSpec ReflectSpec ZMellinSpec ZMaskSpec
open Hyperbolic (Coordinates)
open KubSpec (level)

noncomputable section

/-- The row decomposition uses the same generators as the sextic symbol. -/
structure Split (S : Set (Ideal Integer)) (k : NonzeroElement) (f : GoodIdeal S) where
  u : Integerˣ
  v : NonzeroIdeal
  t : NonzeroIdeal
  m : SquarefreeGoodIdeal S
  g : NonzeroIdeal
  g_eq : g.val = f.val.val * v.val ^ 2
  t_squarefree : CoeffSpec.Squarefree t
  coprime : CoeffSpec.Coprime t m.val.val
  coprime_g : CoeffSpec.Coprime m.val.val g
  t_supported : ∀ P : NonzeroIdeal, P.val.IsPrime → t.val ≤ P.val →
    P.val ∈ S ∨ g.val ≤ P.val
  row_eq : k.val = (u : Integer) * normalizedGenerator t *
    normalizedGenerator m.val.val * normalizedGenerator v ^ 2

def splitStatement : Prop :=
  ∀ {moduli S} (_D : ResidueData moduli S) (k : NonzeroElement) (f : GoodIdeal S)
    (hw : rowElement k f ≠ 0) (H : ℝ), normSquared (embedding k.val) ≤ H →
    ∃ a : Split S k f,
      (idealNorm a.m.val.val : ℝ) ≤ H / ((idealNorm a.v : ℝ) ^ 2 * idealNorm a.t) ∧
      ∀ P : NonzeroIdeal, P.val.IsPrime → P.val ∉ S →
        idealValuation P.val (elementIdeal (rowElement k f) hw) % 6 =
          (idealValuation P.val a.t + idealValuation P.val a.m.val.val +
            4 * idealValuation P.val a.g) % 6

def activeStatement : Prop :=
  ∀ {moduli S} {D : ResidueData moduli S} {h₀ L} (A : Row D h₀ L)
    (a : Split S A.k A.f) (s : AllowedSubset A),
    ∃ F F₀ : Finset NonzeroIdeal,
      (∀ P, P ∈ F ↔ P.val.IsPrime ∧ a.m.val.val.val ≤ P.val) ∧
      Disjoint F F₀ ∧ activeIdeals s = F ∪ F₀ ∧
      (∀ P ∈ F, exponent P (elementIdeal _ A.hw) = 1) ∧
      (∀ P ∈ F₀, P.val.IsPrime ∧ P.val ∉ S ∧ a.t.val * a.g.val ≤ P.val ∧
        (exponent P (elementIdeal _ A.hw)).val =
          (idealValuation P.val a.t + 4 * idealValuation P.val a.g) % 6) ∧
      ZLocalReflectionSpec.activeProduct (activeIdeals s) =
        normalizedGenerator a.m.val.val * ZLocalReflectionSpec.activeProduct F₀ ∧
      ∀ h : Integer,
        (∏ P ∈ F, ZLocalReflectionSpec.localFactor P 1 (Ideal.Quotient.mk P.val h)) =
          quadraticSymbol a.m.val.val h

/-- Each term in the local expansion, with the two divisibility cases disjoint. -/
inductive LocalChoice
  | nonprincipal | zeroExponent | constantFour | extractN | extractB
  deriving DecidableEq

def LocalChoice.allowed (a : LocalChoice) (j : Fin 6) : Prop :=
  match a with
  | .nonprincipal => j ≠ 0 ∧ j ≠ 4
  | .zeroExponent => j = 0
  | .constantFour | .extractN | .extractB => j = 4

def LocalChoice.weightSq (a : LocalChoice) (q : ℝ) : ℝ :=
  match a with
  | .nonprincipal | .extractN => 1
  | .zeroExponent | .constantFour | .extractB => 1 / q

def LocalChoice.scale (a : LocalChoice) (q : ℝ) : ℝ :=
  match a with
  | .nonprincipal | .zeroExponent | .constantFour => q ^ 2
  | .extractN => q
  | .extractB => 1 / q

def scaleStatement : Prop :=
  ∀ (F : Finset NonzeroIdeal) (t g : NonzeroIdeal) (a : NonzeroIdeal → LocalChoice),
    (∀ P ∈ F, P.val.IsPrime ∧
      1 ≤ idealNorm P ∧
      idealValuation P.val t + idealValuation P.val g ≠ 0 ∧
      (a P).allowed (⟨(idealValuation P.val t + 4 * idealValuation P.val g) % 6,
        Nat.mod_lt _ (by decide)⟩ : Fin 6)) →
    (∏ P ∈ F, (a P).weightSq (idealNorm P)) ≤ 1 ∧
    (∏ P ∈ F, (a P).weightSq (idealNorm P)) *
      (∏ P ∈ F, (a P).scale (idealNorm P)) ≤
      ∏ P ∈ F, (idealNorm P : ℝ) ^
        (2 * idealValuation P.val t + idealValuation P.val g)

/-- The new n is squarefree and good. The cube part may share its primes. -/
structure DualIndex (S : Set (Ideal Integer)) where
  unit : Integerˣ
  ramification : ℕ
  n : SquarefreeGoodIdeal S
  b : NonzeroIdeal
  b_primary : IsPrimary (normalizedGenerator b)

def dualNorm {S} (z : DualIndex S) : ℝ :=
  (3 : ℝ) ^ z.ramification * idealNorm z.n.val.val * (idealNorm z.b : ℝ) ^ 3

def dualWeight {S} (z : DualIndex S) : ℝ :=
  (3 : ℝ) ^ (-(z.ramification : ℝ) / 3) /
    (Real.sqrt (idealNorm z.n.val.val) * idealNorm z.b)

abbrev RowIndex {moduli S} {D : ResidueData moduli S} {h₀ L}
    (ξ : ResidueCharacter D) (f : GoodIdeal S) (u : Integerˣ)
    (v t g : NonzeroIdeal) (H H₁ : ℝ) :=
  {A : Row D h₀ L // A.ξ = ξ ∧ A.f = f ∧
    normSquared (embedding A.k.val) ≤ H ∧
    ∃ s : Split S A.k A.f, s.u = u ∧ s.v = v ∧ s.t = t ∧ s.g = g ∧
      InDyadicBand H₁ (idealNorm s.m.val.val)}

def rowM {moduli S} {D : ResidueData moduli S} {h₀ L}
    {ξ : ResidueCharacter D} {f : GoodIdeal S} {u v t g H H₁}
    (A : RowIndex (h₀ := h₀) (L := L) ξ f u v t g H H₁) :
    SquarefreeGoodIdeal S :=
  (Classical.choose A.property.2.2.2).m

/-- The coefficient, scale factors and set of summands are common to the
rows in the band. The test enters only when evaluating the series. -/
def extractionStatement : Prop :=
  ∀ (h₀ : Integer) (θ : Coordinates → ℂ), ThetaData h₀ θ →
    ∀ {moduli S} (D : ResidueData moduli S) (L : Integer) (hL : L ≠ 0),
      FixedSpec.Supported S L → level ∣ L →
      normalizedGenerator (elementIdeal L hL) = L →
      ∃ C : ℝ, 0 < C ∧
      ∀ (ξ : ResidueCharacter D) (f : GoodIdeal S) (u : Integerˣ)
        (v t g I : NonzeroIdeal), I.val = t.val * g.val →
        ∀ (H H₁ : ℝ), 0 < H₁ → H₁ ≤ H / ((idealNorm v : ℝ) ^ 2 * idealNorm t) →
        let Rows := RowIndex (h₀ := h₀) (L := L) ξ f u v t g H H₁
        ∃ (J : ℕ) (a₀ Y₀ : Fin J → ℝ) (c : Fin J → DualIndex S → ℂ)
          (scalar : Fin J → Rows → ℂ),
          (J : ℝ) ≤ C * (idealDivisorCount I : ℝ) ^ 2 ∧
          (∀ i, 0 ≤ a₀ i ∧ a₀ i ≤ 1 ∧ 0 < Y₀ i ∧
            a₀ i ^ 2 * Y₀ i ≤
              C * (H / ((idealNorm v : ℝ) ^ 2 * idealNorm t)) ^ 2 *
                (idealNorm t : ℝ) ^ 2 * idealNorm g ∧
            ∀ z, ‖c i z‖ ≤ C * a₀ i * dualWeight z) ∧
          (∀ i A, ‖scalar i A‖ ≤ C) ∧
          ∀ (A : Rows) (R : CompactRatios) (V : Test R) (X : PositiveScale),
            let m := (rowM A).val.val
            let r := (idealNorm m : ℝ) / H₁
            let term := fun i (z : DualIndex S) =>
              c i z * quadraticSymbol m (normalizedGenerator z.n.val.val) *
                quadraticSymbol m (normalizedGenerator z.b) *
                LocalUniformity.ZGammaSpec.sharp V
                  (dualNorm z / ((Y₀ i / X.val) * r ^ 2))
            (∀ i, Summable (term i)) ∧
            tValue D ξ A.val.k f V X =
              ∑ i : Fin J, scalar i A * ∑' z : DualIndex S, term i z

end
end LocalUniformity.Eisenstein.ZExtractSpec
