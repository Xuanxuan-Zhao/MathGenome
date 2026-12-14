import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveKernel
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSeparate

namespace LocalUniformity.Eisenstein.SieveStepBandEstimateSpec

noncomputable section

open scoped BigOperators ContDiff
open Classical
open SieveKernelSpec SieveNormSpec SeparationSpec

abbrev LogSide := SeparationSpec.Joint ℝ ℝ
abbrev LogPair := SeparationSpec.Joint LogSide LogSide

def logWindow : SeparationSpec.Window LogSide := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  refine ⟨e ⁻¹' (Set.Icc 0 1 ×ˢ Set.Icc 0 1),
    e ⁻¹' (Set.Ioo (-1) 2 ×ˢ Set.Ioo (-1) 2), ?_, ?_, ?_⟩
  · exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  · exact (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous
  · intro x hx
    obtain ⟨h1,h2⟩ := hx
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

def sizeLogs (b r : NonzeroIdeal) (N' R : ℝ) : LogSide :=
  WithLp.toLp 2 (Real.log (q b.val / N'), Real.log (q r.val / R))

def columnLog : LogPair →L[ℝ] ℝ :=
  (WithLp.fstL 2 ℝ ℝ ℝ).comp (WithLp.fstL 2 ℝ LogSide LogSide) +
    (WithLp.fstL 2 ℝ ℝ ℝ).comp (WithLp.sndL 2 ℝ LogSide LogSide)

def divisorLog : LogPair →L[ℝ] ℝ :=
  (WithLp.sndL 2 ℝ ℝ ℝ).comp (WithLp.fstL 2 ℝ LogSide LogSide) +
    (WithLp.sndL 2 ℝ ℝ ℝ).comp (WithLp.sndL 2 ℝ LogSide LogSide)

def directLog : LogPair →L[ℝ] ℝ := -divisorLog
def dualLog : LogPair →L[ℝ] ℝ := (1 / 2 : ℝ) • columnLog - divisorLog

def dualPrefactor (x : LogPair) : ℂ := (Real.exp (-(1 / 2 : ℝ) * columnLog x) : ℂ)

/-- Product of two nonzero ideals in the Eisenstein domain. -/
def rowProduct (a b : NonzeroIdeal) : NonzeroIdeal :=
  if h : a.val * b.val ≠ ⊥ then ⟨a.val * b.val, h⟩ else a

def directCenteredScale (M : ℝ) (a v : NonzeroIdeal) (R T : ℝ) : ℝ :=
  Real.sqrt (M / q a.val) / (q v.val * R * T)

def dualCenteredScale (M N' : ℝ) (a e : NonzeroIdeal) (R T : ℝ) : ℝ :=
  Real.sqrt (N' ^ 2 * q e.val / M / q a.val) / (R * T)

def dualScale (M : ℝ) (b c e : NonzeroIdeal) : ℝ :=
  q b.val * q c.val * q e.val / M

def dualEnvelope (M N' A : ℝ) (e t : NonzeroIdeal) : ℝ :=
  M / (q e.val * N') * min 1 (Real.sqrt (N' ^ 2 * q e.val / (M * q t.val * A)))

def tailDecay (A K : ℝ) : ℝ := ((1 + A / K) ^ 4)⁻¹

def directLogKernel (W : ℝ → ℝ) (Z : ℝ) (x : LogPair) : ℂ :=
  radialSum (fun u => (W u : ℂ)) (Real.exp (Real.log Z + directLog x)) -
    radialMain (fun u => (W u : ℂ)) (Real.exp (Real.log Z + directLog x))

def retainedLogKernel (W : ℝ → ℝ) (Z : ℝ) (x : LogPair) : ℂ :=
  dualPrefactor x *
    (radialSum (dualWeight W) (Real.exp (Real.log Z + dualLog x)) -
      radialMain (dualWeight W) (Real.exp (Real.log Z + dualLog x)))

def rawLogKernel (W : ℝ → ℝ) (Z : ℝ) (x : LogPair) : ℂ :=
  dualPrefactor x * radialSum (dualWeight W) (Real.exp (Real.log Z + dualLog x))

def directErrorKernel (W : ℝ → ℝ) (M : ℝ) (a v _b _c r s : NonzeroIdeal) : ℂ :=
  let Z := Real.sqrt (M / q a.val) / (q r.val * q s.val * q v.val)
  radialSum (fun u => (W u : ℂ)) Z - radialMain (fun u => (W u : ℂ)) Z

def retainedErrorKernel (W : ℝ → ℝ) (M : ℝ) (a e b c r s : NonzeroIdeal) : ℂ :=
  let Z := Real.sqrt (dualScale M b c e / q a.val) / (q r.val * q s.val)
  (M / (q e.val * Real.sqrt (q b.val * q c.val)) : ℝ) •
    (radialSum (dualWeight W) Z - radialMain (dualWeight W) Z)

def rawTailKernel (W : ℝ → ℝ) (M : ℝ) (a e b c r s : NonzeroIdeal) : ℂ :=
  let Z := Real.sqrt (dualScale M b c e / q a.val) / (q r.val * q s.val)
  (M / (q e.val * Real.sqrt (q b.val * q c.val)) : ℝ) • radialSum (dualWeight W) Z

/-- Independent inclusion divisors on one side of the kernel. -/
structure DivisorBand {S : Set (Ideal Integer)} {N' : ℝ} (R : ℝ) where
  family : Band S N' → Finset NonzeroIdeal
  norms : ∀ i r, r ∈ family i → InDyadicBand R (q r.val)
  card_le : ∀ i, (family i).card ≤ idealDivisorCount i.val

def divisorMass {S : Set (Ideal Integer)} {N' : ℝ} (cols : Finset (Band S N'))
    (z : Band S N' → ℂ) : ℝ :=
  ∑ i ∈ cols, (‖z i‖ * (idealDivisorCount i.val : ℝ)) ^ 2

/-- The absolute value is taken after both the column and divisor sums in each row. -/
def bandSum {S : Set (Ideal Integer)} {A N' R₁ R₂ : ℝ}
    (a : NonzeroIdeal) (rows : Finset (Band S A)) (cols : Finset (Band S N'))
    (D₁ : DivisorBand (S := S) (N' := N') R₁) (D₂ : DivisorBand (S := S) (N' := N') R₂)
    (z z' : Band S N' → ℂ) (F : Band S A → NonzeroIdeal → NonzeroIdeal →
      NonzeroIdeal → NonzeroIdeal → ℂ) : ℝ :=
  ∑ h ∈ rows, ‖∑ i ∈ cols, ∑ j ∈ cols, ∑ r ∈ D₁.family i, ∑ s ∈ D₂.family j,
    (z i * z' j) * pairCharacter i.val j.val (rowProduct a h.val) *
      (idealMobius r : ℂ) * (idealMobius s : ℂ) * F h i.val j.val r s‖

def InductionBound (S : Set (Ideal Integer)) (β : ℝ) : Prop :=
  EpsilonBound
    (fun X : Set.Ici (1 : ℝ) × Set.Ici (1 : ℝ) => 2 * X.1.val * X.2.val)
    (fun X => sieveBoundValue S X.1.val X.2.val)
    (fun X => X.1.val + X.2.val ^ β)

def normQuadraticStatement : Prop :=
  ∀ {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)},
    ValidExclusions moduli S → ∀ {I m : NonzeroIdeal}, IsGood S I.val →
      ‖quadraticSymbol I (normalizedGenerator m)‖ ≤ 1

def logKernelBoundsStatement : Prop :=
  ∀ W : ℝ → ℝ, IsWeight W →
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      (∀ Z > 0, HasCjBound 6 (jointOuter logWindow logWindow)
        (directLogKernel W Z) C₁) ∧
      (∀ Z > 0, HasCjBound 6 (jointOuter logWindow logWindow)
        (retainedLogKernel W Z) (C₂ * min 1 Z)) ∧
      (∀ Z x : ℝ, 0 < Z → 0 ≤ x → Z ≤ 2 → Z ^ 2 * x ≤ 4 →
        HasCjBound 6 (jointOuter logWindow logWindow)
          (rawLogKernel W Z) (C₃ * min 1 Z / (1 + x) ^ 4))

def twistedLogBandStatement : Prop :=
  ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)},
    ValidExclusions moduli S → ∀ {β : ℝ}, InductionBound S β →
    ∀ (δ : ℝ), 0 < δ → ∃ C > 0, ∀ {A N' R₁ R₂ U : ℝ},
      1 ≤ A → 1 ≤ N' → 0 < R₁ → 0 < R₂ → 0 ≤ U →
      ∀ (a : NonzeroIdeal) (rows : Finset (Band S A)) (cols : Finset (Band S N'))
        (D₁ : DivisorBand (S := S) (N' := N') R₁) (D₂ : DivisorBand (S := S) (N' := N') R₂)
        (z z' : Band S N' → ℂ) (F : Band S A → LogPair → ℂ),
        (∀ i ∈ cols, ‖z' i‖ ≤ ‖z i‖) →
        (∀ h ∈ rows, HasCjBound 6 (jointOuter logWindow logWindow) (F h) U) →
        bandSum a rows cols D₁ D₂ z z'
          (fun h b c r s => F h (join (sizeLogs b r N' R₁) (sizeLogs c s N' R₂))) ≤
          C * U * (2 * A * N') ^ δ * (N' + A ^ β) * divisorMass cols z

def directBandStatement : Prop :=
  ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)},
    ValidExclusions moduli S → ∀ {β : ℝ}, InductionBound S β →
    ∀ (δ : ℝ), 0 < δ → ∀ W : ℝ → ℝ, IsWeight W →
    ∃ C > 0, ∀ {M A N' R₁ R₂ : ℝ}, 0 < M → 1 ≤ A → 1 ≤ N' →
      0 < R₁ → 0 < R₂ →
      ∀ (f v : NonzeroIdeal) (rows : Finset (Band S A)) (cols : Finset (Band S N'))
        (D₁ : DivisorBand (S := S) (N' := N') R₁) (D₂ : DivisorBand (S := S) (N' := N') R₂)
        (z z' : Band S N' → ℂ),
        (∀ i ∈ cols, ‖z' i‖ ≤ ‖z i‖) →
        bandSum f rows cols D₁ D₂ z z'
          (fun h => directErrorKernel W M (rowProduct f h.val) v) ≤
          C * (2 * A * N') ^ δ * (N' + A ^ β) * divisorMass cols z

def retainedDualBandStatement : Prop :=
  ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)},
    ValidExclusions moduli S → ∀ {β : ℝ}, InductionBound S β →
    ∀ (δ : ℝ), 0 < δ → ∀ W : ℝ → ℝ, IsWeight W →
    ∃ C > 0, ∀ {M A N' R₁ R₂ : ℝ}, 0 < M → 1 ≤ A → 1 ≤ N' →
      1 ≤ R₁ → 1 ≤ R₂ →
      ∀ (e t f : NonzeroIdeal) (rows : Finset (Band S A)) (cols : Finset (Band S N'))
        (D₁ : DivisorBand (S := S) (N' := N') R₁) (D₂ : DivisorBand (S := S) (N' := N') R₂)
        (z z' : Band S N' → ℂ),
        (∀ i ∈ cols, ‖z' i‖ ≤ ‖z i‖) →
        bandSum (rowProduct (rowProduct e t) f) rows cols D₁ D₂ z z'
          (fun h => retainedErrorKernel W M (rowProduct (rowProduct t f) h.val) e) ≤
          C * dualEnvelope M N' A e t * (2 * A * N') ^ δ * (N' + A ^ β) * divisorMass cols z

def rawTailBandStatement : Prop :=
  ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)},
    ValidExclusions moduli S → ∀ {β : ℝ}, InductionBound S β →
    ∀ (δ : ℝ), 0 < δ → ∀ W : ℝ → ℝ, IsWeight W →
    ∃ C > 0, ∀ {M A N' R₁ R₂ K : ℝ}, 0 < M → 1 ≤ A → 1 ≤ N' →
      1 ≤ R₁ → 1 ≤ R₂ → 0 < K →
      ∀ (e t f : NonzeroIdeal) (rows : Finset (Band S A)) (cols : Finset (Band S N'))
        (D₁ : DivisorBand (S := S) (N' := N') R₁) (D₂ : DivisorBand (S := S) (N' := N') R₂)
        (z z' : Band S N' → ℂ),
        (∀ i ∈ cols, ‖z' i‖ ≤ ‖z i‖) →
        N' ^ 2 * q e.val / M ≤ 4 * K / q e.val →
        (∀ h ∈ rows, K / q e.val < q (rowProduct (rowProduct t f) h.val).val) →
        bandSum (rowProduct (rowProduct e t) f) rows cols D₁ D₂ z z'
          (fun h => rawTailKernel W M (rowProduct (rowProduct t f) h.val) e) ≤
          C * dualEnvelope M N' A e t * tailDecay A K * (2 * A * N') ^ δ * (N' + A ^ β) * divisorMass cols z

end

end LocalUniformity.Eisenstein.SieveStepBandEstimateSpec
