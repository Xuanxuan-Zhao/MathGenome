import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRowData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulusDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepthDef
import Mathlib.Order.Prod.Lex.Basic

/-! The finite families of competing return disks at fixed outer accuracy. -/

noncomputable section

open Set
open scoped ENNReal Function

namespace Specs.YeChenExp.LCompetition

abbrev CompetitionFamily_type :=
  ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → ℝ → Set ℂ →
    MeasureTheory.ProbabilityMeasure ℂ → ℕ → Set ℂ → ℕ → Type

/-- The choices at fixed outer accuracy. The number of disks, centers, scales,
directions and displacements are fixed before the inner index varies.
The index `i : Fin M` is zero-based and represents the paper's index `i + 1`. -/
structure CompetitionFamily (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ)
    (α : ℝ) (E : Set ℂ) (ν : MeasureTheory.ProbabilityMeasure ℂ) (h : ℕ)
    (Γ : Set ℂ) (m : ℕ) where
  M : ℕ
  positive : 0 < M
  w : Fin M → ℂ
  s : Fin M → ℝ
  ξ : Fin M → ℂ
  β : Fin M → ℝ
  p : Fin M → ℕ → ℕ
  T : Fin M → ℕ → ℕ
  x : Fin M → ℕ → ℂ
  ρ : Fin M → ℕ → ℕ → ℝ
  g : Fin M → ℕ → ℕ → ℂ → ℂ
  row : ∀ i, LRowData.IsRecordRow c U r α E ν (w i) h (s i) (ξ i) (β i)
    (p i) (T i) Γ m (x i) (ρ i) (g i)
  covers : LEntries.entrySupport ν ⊆ ⋃ i, Base.disk (w i) (s i / 2)

abbrev competitionFamilyValue : CompetitionFamily_type := CompetitionFamily

variable {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
  {ν : MeasureTheory.ProbabilityMeasure ℂ} {h : ℕ} {Γ : Set ℂ} {m : ℕ}

variable (F : CompetitionFamily c U r α E ν h Γ m)

def competitionBall (i : Fin F.M) : Set ℂ := Base.disk (F.w i) (F.s i / 2)

def competitionMaxTime (n : ℕ) : ℕ :=
  Finset.univ.sup fun i => F.T i n

def competitionMinScale : ℝ :=
  Finset.univ.inf' ⟨⟨0, F.positive⟩, Finset.mem_univ _⟩ F.s

/-- The preimage in the source set of the cover restricted to the stated
distance from the support. The radius `δ` is fixed in the inner limit. -/
def competitionSource (δ : ℝ) (n : ℕ) : Set ℂ :=
  {x ∈ E | LEntries.rescaledFirstEntry c r α n x ∈ ⋃ i, competitionBall F i} ∩
    {x | Metric.infDist (LEntries.rescaledFirstEntry c r α n x)
      (LEntries.entrySupport ν) < δ}

/-- The annulus coordinate with the direction of increasing modulus. -/
def competitionChart (i : Fin F.M) (n : ℕ) : ℂ → ℂ :=
  LRecordChart.recordChart (r n) (F.s i) (F.w i) (F.w i / (α : ℂ))

def competitionReturns (i : Fin F.M) (n : ℕ) : ℕ × ℕ :=
  if F.ξ i = F.w i / (α : ℂ) then (F.p i n, F.T i n - F.p i n)
  else (F.T i n - F.p i n, F.p i n)

def competitionLengths (i : Fin F.M) : ℝ × ℝ :=
  if F.ξ i = F.w i / (α : ℂ) then (1, 1 + F.β i)
  else (1 + F.β i, 1)

/-- The same marked inverse of the full return, expressed in the oriented chart. -/
def competitionInverse (i : Fin F.M) (n : ℕ) (Z : ℂ) : ℂ :=
  let a := LEntries.rescaledFirstEntry c r α n (F.x i n)
  let γ := LMarkedBranches.rescaledHistoryBranch (r n) a (F.g i n) (F.T i n)
  LRecordChart.recordChartInv (r n) (F.s i) (F.w i) (F.w i / (α : ℂ))
    ((r n : ℂ) * γ (competitionChart F i n Z / (r n : ℂ)))

/-- The sum of the actual slice lengths, using their multiplicities. -/
def competitionHeight (i : Fin F.M) (n : ℕ) : ℝ :=
  let (p, q) := competitionReturns F i n
  let (a, b) := competitionLengths F i
  CReturnDef.returnHeight p q a b

/-- The glued map in the oriented chart. The affine coordinate is global.
`V` is the local source neighborhood of the chosen inverse of the down-return. -/
def competitionAnnulus (i : Fin F.M) (n : ℕ) (V : Set ℂ) :
    ℝ → AddCircle (competitionHeight F i n) → ℂ :=
  CAnnulusDef.annulusPhi (Exp.f c) (competitionChart F i n) univ V
    (competitionReturns F i n).1 (competitionReturns F i n).2
    (competitionLengths F i).1 (competitionLengths F i).2

def competitionCylinder (i : Fin F.M) (n : ℕ) (V : Set ℂ) :
    Icc (-3 : ℝ) 3 × AddCircle (competitionHeight F i n) → ℂ :=
  CAnnulusDef.annulusCylinderMap (competitionAnnulus F i n V) (-3) 3

def competitionBoundary (i : Fin F.M) (n : ℕ) (V : Set ℂ) : Set ℂ :=
  CAnnulusDef.annulusCrossSection (competitionAnnulus F i n V) (-1)

def competitionDisk (i : Fin F.M) (n : ℕ) (V : Set ℂ) : Set ℂ :=
  CAnnulusDef.annulusInnerDisk (competitionAnnulus F i n V) (-1)

/-- The fixed point of the oriented up-return in the inner disk. The choice is
canonical on indices where the periodic center theorem applies. -/
def competitionCenter (i : Fin F.M) (n : ℕ) (V : Set ℂ) : ℂ := by
  classical
  exact if hc : ∃ z ∈ competitionDisk F i n V,
      ((Exp.f c)^[ (competitionReturns F i n).1 ]) z = z then Classical.choose hc else 0

def competitionCoordinate (i : Fin F.M) (n : ℕ) (V : Set ℂ) : ℂ → ℂ :=
  CAnnulusDef.annulusRiemannCoordinate (competitionDisk F i n V) (competitionCenter F i n V)

def competitionDepth (i : Fin F.M) (n : ℕ) (V : Set ℂ) : ℂ → ℝ≥0∞ :=
  CDepthDef.depth (competitionDisk F i n V) (competitionCoordinate F i n V)
    (competitionHeight F i n)

def competitionEntryKey {M : ℕ} (T : Fin M → ℕ) (label : ℕ × Fin M) : ℕ ×ₗ Fin M :=
  toLex (label.1 + T label.2, label.2)

/-- The selected entry minimizes the return end time, with ties broken by index. -/
def IsCompetitionEntry {M : ℕ} (f : ℂ → ℂ) (D : Fin M → Set ℂ) (T : Fin M → ℕ)
    (x : ℂ) (label : ℕ × Fin M) : Prop :=
  (f^[label.1]) x ∈ D label.2 ∧
    ∀ other : ℕ × Fin M, (f^[other.1]) x ∈ D other.2 →
      competitionEntryKey T label ≤ competitionEntryKey T other

/-- The value is empty at points with no admissible entry. -/
def selectCompetitionEntry {M : ℕ} (f : ℂ → ℂ) (D : Fin M → Set ℂ) (T : Fin M → ℕ)
    (x : ℂ) : Option (ℕ × Fin M) := by
  classical
  exact if hex : ∃ label, IsCompetitionEntry f D T x label then some (Classical.choose hex)
    else none

def competitionLabel (n : ℕ) (V : Fin F.M → Set ℂ) (x : ℂ) : Option (ℕ × Fin F.M) :=
  selectCompetitionEntry (Exp.f c) (fun i => competitionDisk F i n (V i))
    (fun i => F.T i n) x

abbrev competitionBall_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → Set ℂ

abbrev competitionMaxTime_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  ℕ → ℕ

abbrev competitionMinScale_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  ℝ

abbrev competitionSource_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  ℝ → ℕ → Set ℂ

abbrev competitionChart_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → ℕ → ℂ → ℂ

abbrev competitionReturns_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → ℕ → ℕ × ℕ

abbrev competitionLengths_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → ℝ × ℝ

abbrev competitionInverse_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → ℕ → ℂ → ℂ

abbrev competitionHeight_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → ℕ → ℝ

abbrev competitionAnnulus_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  (i : Fin F.M) → (n : ℕ) → Set ℂ → ℝ → AddCircle (competitionHeight F i n) → ℂ

abbrev competitionCylinder_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  (i : Fin F.M) → (n : ℕ) → Set ℂ →
    Icc (-3 : ℝ) 3 × AddCircle (competitionHeight F i n) → ℂ

abbrev competitionBoundary_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → ℕ → Set ℂ → Set ℂ

abbrev competitionDisk_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → ℕ → Set ℂ → Set ℂ

abbrev competitionCenter_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → ℕ → Set ℂ → ℂ

abbrev competitionCoordinate_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → ℕ → Set ℂ → ℂ → ℂ

abbrev competitionDepth_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  Fin F.M → ℕ → Set ℂ → ℂ → ℝ≥0∞

abbrev competitionLabel_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) →
  ℕ → (Fin F.M → Set ℂ) → ℂ → Option (ℕ × Fin F.M)

abbrev competitionEntryKey_type := {M : ℕ} → (Fin M → ℕ) → ℕ × Fin M → ℕ ×ₗ Fin M

abbrev IsCompetitionEntry_type := {M : ℕ} →
  (ℂ → ℂ) → (Fin M → Set ℂ) → (Fin M → ℕ) → ℂ → (ℕ × Fin M) → Prop

abbrev selectCompetitionEntry_type := {M : ℕ} →
  (ℂ → ℂ) → (Fin M → Set ℂ) → (Fin M → ℕ) → ℂ → Option (ℕ × Fin M)

def selectCompetitionEntry_eq_some_type : Prop :=
  ∀ {M : ℕ} {f : ℂ → ℂ} {D : Fin M → Set ℂ} {T : Fin M → ℕ} {x : ℂ}
    {label : ℕ × Fin M}, selectCompetitionEntry f D T x = some label ↔
      IsCompetitionEntry f D T x label

def selectCompetitionEntry_eq_none_type : Prop :=
  ∀ {M : ℕ} {f : ℂ → ℂ} {D : Fin M → Set ℂ} {T : Fin M → ℕ} {x : ℂ},
    selectCompetitionEntry f D T x = none ↔ ¬ ∃ (k : ℕ) (i : Fin M), (f^[k]) x ∈ D i

end Specs.YeChenExp.LCompetition
