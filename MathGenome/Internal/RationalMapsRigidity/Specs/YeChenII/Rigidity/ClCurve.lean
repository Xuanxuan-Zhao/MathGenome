import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.OpenPartialHomeomorph.Composition

open Set Filter Topology
open scoped Topology BigOperators

noncomputable section

namespace YeChenII.ClCurveSpec

/-- The four distinct finite branch values, in the chosen affine coordinate. -/
abbrev Roots := Fin 4 ↪ ℂ

def quartic (s : Roots) (z : ℂ) : ℂ := ∏ i, (z - s i)

def reciprocalQuartic (s : Roots) (t : ℂ) : ℂ := ∏ i, (1 - s i * t)

abbrev Locus (P : ℂ → ℂ) := {p : ℂ × ℂ // p.2 ^ 2 = P p.1}

abbrev FinitePatch (s : Roots) := Locus (quartic s)
abbrev ReciprocalPatch (s : Roots) := Locus (reciprocalQuartic s)

def reciprocalEquation_type : Prop :=
  ∀ (s : Roots) (z w : ℂ), z ≠ 0 → w ^ 2 = quartic s z →
    (w / z ^ 2) ^ 2 = reciprocalQuartic s z⁻¹

def finiteEquation_type : Prop :=
  ∀ (s : Roots) (t v : ℂ), t ≠ 0 → v ^ 2 = reciprocalQuartic s t →
    (v / t ^ 2) ^ 2 = quartic s t⁻¹

/-- Normal forms for the gluing. Keep the entire finite patch and just the two
reciprocal-patch points over zero. -/
def Curve (s : Roots) := FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1}

def finiteInclusion (s : Roots) : FinitePatch s → Curve s := Sum.inl

def reciprocalInclusion (s : Roots) (p : ReciprocalPatch s) : Curve s := by
  classical
  by_cases h : p.val.1 = 0
  · exact Sum.inr ⟨p.val.2, by simpa [h, reciprocalQuartic] using p.property⟩
  · exact Sum.inl ⟨(p.val.1⁻¹, p.val.2 / p.val.1 ^ 2), by
      have hi : (p.val.1⁻¹ : ℂ) * p.val.1 = 1 := inv_mul_cancel₀ h
      rw [div_pow, p.property, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ h))]
      have hf (i : Fin 4) : 1 - s i * p.val.1 = (p.val.1⁻¹ - s i) * p.val.1 := by
        rw [sub_mul, hi]
      simp only [quartic, reciprocalQuartic, hf, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_mul]⟩

/-- The final topology of the two full affine patches. -/
instance curveTopology (s : Roots) : TopologicalSpace (Curve s) where
  IsOpen U := IsOpen (finiteInclusion s ⁻¹' U) ∧ IsOpen (reciprocalInclusion s ⁻¹' U)
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    simpa only [preimage_inter] using And.intro (hU.1.inter hV.1) (hU.2.inter hV.2)
  isOpen_sUnion F hF := by
    simp only [preimage_sUnion]
    exact ⟨isOpen_biUnion fun U hU => (hF U hU).1, isOpen_biUnion fun U hU => (hF U hU).2⟩

def finiteCoordinates (s : Roots) : Curve s → ℂ × ℂ
  | .inl p => p.val
  | .inr _ => (0, 0)

def reciprocalCoordinates (s : Roots) : Curve s → ℂ × ℂ
  | .inl p => (p.val.1⁻¹, p.val.2 / p.val.1 ^ 2)
  | .inr v => (0, v.val)

def projection (s : Roots) : Curve s → DiskSpec.S
  | .inl p => DiskSpec.sphereFinite p.val.1
  | .inr _ => DiskSpec.sphereInfty

def involution (s : Roots) : Curve s → Curve s
  | .inl p => .inl ⟨(p.val.1, -p.val.2), by simpa using p.property⟩
  | .inr v => .inr ⟨-v.val, by simpa using v.property⟩

inductive ChartKind
  | finite
  | branch
  | reciprocal

def coordinates (s : Roots) : ChartKind → Curve s → ℂ × ℂ
  | .finite | .branch => finiteCoordinates s
  | .reciprocal => reciprocalCoordinates s

def chartDomain (s : Roots) : ChartKind → Set (Curve s)
  | .finite => {x ∈ range (finiteInclusion s) | (finiteCoordinates s x).2 ≠ 0}
  | .branch => {x ∈ range (finiteInclusion s) | deriv (quartic s) (finiteCoordinates s x).1 ≠ 0}
  | .reciprocal => {x ∈ range (reciprocalInclusion s) | (reciprocalCoordinates s x).2 ≠ 0}

def chartCoordinate (s : Roots) : ChartKind → Curve s → ℂ
  | .finite => fun x => (finiteCoordinates s x).1
  | .branch => fun x => (finiteCoordinates s x).2
  | .reciprocal => fun x => (reciprocalCoordinates s x).1

/-- On a chart near a branch point the independent coordinate is the second
coordinate. On a regular sheet it is the first coordinate. The two
components of the inverse chart are holomorphic in the relevant affine patch. -/
structure Chart (s : Roots) where
  kind : ChartKind
  chart : OpenPartialHomeomorph (Curve s) ℂ
  source_subset : chart.source ⊆ chartDomain s kind
  coordinate_eq : EqOn chart (chartCoordinate s kind) chart.source
  first_analytic : AnalyticOnNhd ℂ (fun u => (coordinates s kind (chart.symm u)).1) chart.target
  second_analytic : AnalyticOnNhd ℂ (fun u => (coordinates s kind (chart.symm u)).2) chart.target

def transition {s : Roots} (c d : Chart s) : ℂ → ℂ := d.chart ∘ c.chart.symm

def transitionDomain {s : Roots} (c d : Chart s) : Set ℂ :=
  c.chart.target ∩ c.chart.symm ⁻¹' d.chart.source

def holomorphicOn {s r : Roots} (U : Set (Curve s)) (f : Curve s → Curve r) : Prop :=
  IsOpen U ∧ ContinuousOn f U ∧
    ∀ (c : Chart s) (d : Chart r),
      AnalyticOnNhd ℂ (d.chart ∘ f ∘ c.chart.symm)
        (c.chart.target ∩ c.chart.symm ⁻¹' (U ∩ f ⁻¹' d.chart.source))

abbrev oneForm (s : Roots) := Chart s → ℂ → ℂ

def pullCoefficient (g a : ℂ → ℂ) (u : ℂ) : ℂ := a (g u) * deriv g u

def omega {s : Roots} (c : Chart s) (u : ℂ) : ℂ :=
  let p := coordinates s c.kind (c.chart.symm u)
  match c.kind with
  | .finite => 1 / p.2
  | .branch => 2 / deriv (quartic s) p.1
  | .reciprocal => -1 / p.2

def oneFormCompatible {s : Roots} (α : oneForm s) : Prop :=
  ∀ (c d : Chart s), EqOn (α c) (pullCoefficient (transition c d) (α d))
    (transitionDomain c d)

def omega_compatible_type : Prop :=
  ∀ s : Roots, oneFormCompatible (@omega s)

def finiteInclusion_openEmbedding_type : Prop :=
  ∀ s : Roots, IsOpenEmbedding (finiteInclusion s)

def reciprocalInclusion_openEmbedding_type : Prop :=
  ∀ s : Roots, IsOpenEmbedding (reciprocalInclusion s)

def chart_exists_type : Prop :=
  ∀ (s : Roots) (k : ChartKind) (x : Curve s), x ∈ chartDomain s k →
    ∃ c : Chart s, c.kind = k ∧ x ∈ c.chart.source

def chart_covers_type : Prop :=
  ∀ (s : Roots) (x : Curve s), ∃ c : Chart s, x ∈ c.chart.source

def transition_analytic_type : Prop :=
  ∀ (s : Roots) (c d : Chart s),
    AnalyticOnNhd ℂ (transition c d) (transitionDomain c d)


abbrev Roots_type := Type
abbrev quartic_type := Roots → ℂ → ℂ
abbrev reciprocalQuartic_type := Roots → ℂ → ℂ
abbrev Locus_type := (ℂ → ℂ) → Type
abbrev FinitePatch_type := Roots → Type
abbrev ReciprocalPatch_type := Roots → Type
abbrev Curve_type := Roots → Type
abbrev finiteInclusion_type := (s : Roots) → FinitePatch s → Curve s
abbrev reciprocalInclusion_type := (s : Roots) → ReciprocalPatch s → Curve s
abbrev curveTopology_type := (s : Roots) → TopologicalSpace (Curve s)
abbrev finiteCoordinates_type := (s : Roots) → Curve s → ℂ × ℂ
abbrev reciprocalCoordinates_type := (s : Roots) → Curve s → ℂ × ℂ
abbrev projection_type := (s : Roots) → Curve s → DiskSpec.S
abbrev involution_type := (s : Roots) → Curve s → Curve s
abbrev ChartKind_type := Type
abbrev coordinates_type := (s : Roots) → ChartKind → Curve s → ℂ × ℂ
abbrev chartDomain_type := (s : Roots) → ChartKind → Set (Curve s)
abbrev chartCoordinate_type := (s : Roots) → ChartKind → Curve s → ℂ
abbrev Chart_type := Roots → Type
abbrev chartKindValue : ChartKind_type := ChartKind
abbrev chartValue : Chart_type := Chart
abbrev transition_type := {s : Roots} → Chart s → Chart s → ℂ → ℂ
abbrev transitionDomain_type := {s : Roots} → Chart s → Chart s → Set ℂ
abbrev holomorphicOn_type := {s r : Roots} → Set (Curve s) → (Curve s → Curve r) → Prop
abbrev oneForm_type := Roots → Type
abbrev pullCoefficient_type := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ
abbrev oneFormCompatible_type := {s : Roots} → oneForm s → Prop
abbrev omega_type := {s : Roots} → oneForm s

end YeChenII.ClCurveSpec
