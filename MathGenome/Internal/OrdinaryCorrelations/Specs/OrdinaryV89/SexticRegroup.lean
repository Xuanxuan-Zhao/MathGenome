import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticExchange
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFirstPoissonDivisors
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCount

namespace OrdinaryV89.SexticRegroup.Spec

open LocalUniformity.Eisenstein FixedSpec FirstPoissonDivisorsSpec CompletedSpec
open Classical
open scoped ContDiff

noncomputable section

def product (a b : NonzeroIdeal) : NonzeroIdeal :=
  if hn : a.val * b.val ≠ ⊥ then ⟨a.val * b.val, hn⟩ else ⟨⊤, top_ne_bot⟩

def RowFiber (r f : NonzeroIdeal) (k : Integer) :=
  {p : NonzeroIdeal × NonzeroIdeal × NonzeroIdeal × Integer //
    p.1 = product r p.2.1 ∧ f = product p.2.1 p.2.2.1 ∧
    k = normalizedGenerator p.2.1 * p.2.2.2}

def rowFiberBound : Prop :=
  ∀ (r f : NonzeroIdeal) (k : Integer),
    Finite (RowFiber r f k) ∧ Nat.card (RowFiber r f k) ≤
      idealDivisorCount f

def rowChange : Prop :=
  ∀ {moduli S}, ValidExclusions moduli S → ∀ (g e w : NonzeroIdeal) (h : Integer),
    RowsSpec.GoodSquarefree S g → RowsSpec.GoodSquarefree S w →
    CoeffSpec.Coprime g w → g.val ≤ e.val → h ≠ 0 →
    ∃ r : NonzeroIdeal, g = product r e ∧
      RowsSpec.GoodSquarefree S r ∧ RowsSpec.GoodSquarefree S (product e w) ∧
      CoeffSpec.Coprime r (product e w) ∧ normalizedGenerator e * h ≠ 0

def point (D : ℝ) (r f n : NonzeroIdeal) : ℝ :=
  (idealNorm n : ℝ) * idealNorm r * idealNorm f / D

def scales : Prop :=
  ∀ (D : PositiveScale) (r e w n₁ n₂ : NonzeroIdeal) (h : Integer),
    let x₁ := point D.val r (product e w) n₁
    let x₂ := point D.val r (product e w) n₂
    let b := product w n₁
    let c := product w n₂
    D.val / ((idealNorm e : ℝ) * Real.sqrt ((idealNorm b : ℝ) * idealNorm c)) =
      (idealNorm r : ℝ) / Real.sqrt (x₁ * x₂) ∧
    D.val * PairSpec.integralNorm h / ((idealNorm b : ℝ) * idealNorm c * idealNorm e) =
      PairSpec.integralNorm (normalizedGenerator e * h) * (idealNorm r : ℝ)^2 /
        (D.val * x₁ * x₂)

def rowCutoff : Prop :=
  ∀ (D : PositiveScale) (r f n₁ n₂ : NonzeroIdeal) (k : Integer)
    {Φ : ℝ → ℝ} {s : SchwartzMap ℂ ℂ} {CΦ : ℝ},
    SexticIdeals.Spec.majorantValue Φ s CΦ →
    let x₁ := point D.val r f n₁
    let x₂ := point D.val r f n₂
    x₁ ∈ Set.Icc (1/2 : ℝ) 2 → x₂ ∈ Set.Icc (1/2 : ℝ) 2 →
    RadialSpec.profile (fourier s)
      (PairSpec.integralNorm k * (idealNorm r : ℝ)^2 / (D.val * x₁ * x₂)) ≠ 0 →
    ∀ (band : CompactRatios) (R C : ℝ), 0 < R →
      band.lower * R ≤ (idealNorm r : ℝ) →
      SexticEnergy.Spec.cutoffConstantValue band CΦ C →
      PairSpec.integralNorm k ≤ SexticEnergy.Spec.rowCutoffValue C D.val R

def symbolChange : Prop :=
  ∀ {moduli S} (n e w : NonzeroIdeal) (h : Integer),
    CoeffSpec.Good moduli S n →
    sexticSymbol n h * residueSymbolPower 6 n (-1) (normalizedGenerator e) *
      sexticSymbol n (normalizedGenerator w)^4 =
      sexticSymbol n (normalizedGenerator e * h * normalizedGenerator (product e w)^4)

def column {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : Character M hm) (e : NonzeroIdeal) (h : Integer) (n : NonzeroIdeal) : ℂ :=
  CoeffSpec.aValue n * RowsSpec.fixedValue ξ n *
    residueSymbolPower 6 n (-1) (normalizedGenerator e) * sexticSymbol n h

def rowColumn {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : Character M hm) (r f : NonzeroIdeal) (k : Integer) (n : NonzeroIdeal) : ℂ :=
  if CoeffSpec.Coprime n r then
    CoeffSpec.aValue n * RowsSpec.fixedValue ξ n * sexticSymbol n (k * normalizedGenerator f ^ 4)
  else 0

def rowScalar {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : Character M hm) (e w : NonzeroIdeal) (h : Integer) : ℂ :=
  (idealMobius e : ℂ) * (idealMobius w : ℂ) *
    (‖column ξ e h w‖ ^ 2 : ℝ)

def phaseExpansion : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3},
    let S := SexticExchange.Spec.exclusions ψ
    let m := SexticExchange.Spec.moduli ψ
    AdmissibleModulus m S M →
    ∃ c : Character M hm → ℂ, (∀ ξ, ‖c ξ‖ ≤ 1) ∧
      ∀ b d : NonzeroIdeal, IsGood S b.val → IsGood S d.val →
        ∀ vb vd : PrimaryResidues M hm, Represents b vb → Represents d vd →
        characterSequence ψ (idealNorm b) * star (characterSequence ψ (idealNorm d)) *
            PairSpec.phaseAt S (vd / vb) =
          ∑ᶠ ξ, c ξ * (RowsSpec.fixedValue ξ b * star (RowsSpec.fixedValue ξ d))

def weighted (v : ℝ) (W : SexticEnergy.Spec.weightValue) (x : ℝ) (n : NonzeroIdeal) : ℂ :=
  LocalUniformity.archimedeanTwist v (idealNorm n) * W.val x

def smoothTwist (v x : ℝ) : ℂ :=
  Complex.exp ((v : ℂ) * Complex.I * (Real.log x : ℂ))

def smoothWeight : Prop :=
  ∀ (v : ℝ) (W : SexticEnergy.Spec.weightValue),
    ContDiffOn ℝ ∞ (fun x => smoothTwist v x * W.val x) (Set.Ioi 0) ∧
    ∀ (X : PositiveScale) (n : NonzeroIdeal),
      weighted v W ((idealNorm n : ℝ) / X.val) n =
        smoothTwist v X.val *
          (smoothTwist v ((idealNorm n : ℝ) / X.val) * W.val ((idealNorm n : ℝ) / X.val))

def coupledKernel (s : SchwartzMap ℂ ℂ) (D : ℝ)
    (r : NonzeroIdeal) (k : Integer) (x y : ℝ) : ℂ :=
  ((idealNorm r : ℝ) / Real.sqrt (x * y) : ℝ) *
    RadialSpec.profile (fourier s)
      (PairSpec.integralNorm k * (idealNorm r : ℝ)^2 / (D * x * y))

def characterTerm {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : Character M hm) (D : PositiveScale) (W : SexticEnergy.Spec.weightValue)
    (s : SchwartzMap ℂ ℂ) (v : ℝ) (g e b c : NonzeroIdeal) (h : Integer) : ℂ :=
  (idealMobius e : ℂ) *
    (column ξ e h b * weighted v W ((idealNorm g : ℝ) * idealNorm b / D.val) b) *
    star (column ξ e h c * weighted v W ((idealNorm g : ℝ) * idealNorm c / D.val) c) *
    ((D.val / ((idealNorm e : ℝ) * Real.sqrt ((idealNorm b : ℝ) * idealNorm c)) : ℝ) : ℂ) *
    RadialSpec.profile (fourier s)
      (D.val * PairSpec.integralNorm h / ((idealNorm b : ℝ) * idealNorm c * idealNorm e))

def rowSum (S : Set (Ideal Integer)) {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : Character M hm) (D : PositiveScale) (W : SexticEnergy.Spec.weightValue)
    (s : SchwartzMap ℂ ℂ) (v : ℝ) (r e : NonzeroIdeal) (h : Integer) : ℂ :=
  let g := product r e
  ∑ᶠ w : compatibleFactors S (2 * D.val) g,
    let f := product e w.val
    let k := normalizedGenerator e * h
    rowScalar ξ e w.val h *
      ∑ᶠ n₁ : windowColumns S (1/2) 2 D.val g w.val,
      ∑ᶠ n₂ : windowColumns S (1/2) 2 D.val g w.val,
        let x₁ := point D.val r f n₁.val
        let x₂ := point D.val r f n₂.val
        (rowColumn ξ r f k n₁.val * weighted v W x₁ n₁.val) *
          star (rowColumn ξ r f k n₂.val * weighted v W x₂ n₂.val) *
          coupledKernel s D.val r k x₁ x₂

/-- Exact identity for each divisor, nonzero frequency and fixed character
after expanding the phase. The window on each new column is independent. -/
def regroup : Prop :=
  ∀ {moduli S M} {hm : M.val ≤ principal 3}, ValidExclusions moduli S →
    AdmissibleModulus moduli S M →
    ∀ (ξ : Character M hm) (D : PositiveScale) (W : SexticEnergy.Spec.weightValue)
      (s : SchwartzMap ℂ ℂ) (v : ℝ) (r e : NonzeroIdeal) (h : Integer),
    let g := product r e
    RowsSpec.GoodSquarefree S g → h ≠ 0 →
    (∑ᶠ b : residualColumns S (2 * D.val) g, ∑ᶠ c : residualColumns S (2 * D.val) g,
      if CoeffSpec.Coprime b.val c.val then characterTerm ξ D W s v g e b.val c.val h else 0) =
      rowSum S ξ D W s v r e h

/-- This is the fixed-divisor and fixed-frequency integrand of the exchange block. -/
def exchangeTerm {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (D : PositiveScale)
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3) (s : SchwartzMap ℂ ℂ)
    (g e b c : NonzeroIdeal) (h : Integer) : ℂ :=
  let vb : PrimaryResidues M hm := Classical.epsilon (Represents b)
  let vc : PrimaryResidues M hm := Classical.epsilon (Represents c)
  SexticExchange.Spec.columnWeight ψ v W D g b *
    star (SexticExchange.Spec.columnWeight ψ v W D g c) *
    ((D.val / Real.sqrt ((idealNorm b : ℝ) * idealNorm c) : ℝ) : ℂ) *
    CoeffSpec.aValue b * star (CoeffSpec.aValue c) *
    PairSpec.phaseAt (SexticExchange.Spec.exclusions ψ) (vc / vb) *
    (((idealMobius e : ℂ) / (idealNorm e : ℂ)) *
      PairSpec.pairing b c (-1) (normalizedGenerator e) *
      SexticExchange.Spec.dualFrequency s D b c e h)

def exchangeRegroup : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    ∀ (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    let S := SexticExchange.Spec.exclusions ψ
    AdmissibleModulus (SexticExchange.Spec.moduli ψ) S M →
    ∃ c : Character M hm → ℂ, (∀ ξ, ‖c ξ‖ ≤ 1) ∧
      ∀ (D : PositiveScale) (W : SexticEnergy.Spec.weightValue) (s : SchwartzMap ℂ ℂ)
        (v : ℝ) (r e : NonzeroIdeal) (h : Integer),
        let g := product r e
        RowsSpec.GoodSquarefree S g → h ≠ 0 →
        (∑ᶠ b : residualColumns S (2 * D.val) g, ∑ᶠ d : residualColumns S (2 * D.val) g,
          if CoeffSpec.Coprime b.val d.val then
            exchangeTerm ψ v W D M hm s g e b.val d.val h else 0) =
          ∑ᶠ ξ, c ξ * rowSum S ξ D W s v r e h

def rowScalarBound : Prop :=
  ∀ {moduli S M} {hm : M.val ≤ principal 3}, ValidExclusions moduli S →
    ∀ (ξ : Character M hm) (e w : NonzeroIdeal) (h : Integer),
      RowsSpec.GoodSquarefree S w → ‖rowScalar ξ e w h‖ ≤ 1

end
end OrdinaryV89.SexticRegroup.Spec
