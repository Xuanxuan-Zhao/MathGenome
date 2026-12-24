import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulusDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepthDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDiffDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LComponentData

/-! # The two settings and first-entry data for §21 -/

noncomputable section

open Filter Set
open scoped ENNReal Function Topology

namespace Specs.YeChenExp.LLiftData

universe u

/-- The inward end, measured with the sign of the nesting of the sections. -/
def LiftInwardUnbounded (I : Set ℝ) (σ : ℝ) : Prop :=
  ∀ M : ℝ, ∃ X ∈ I, M < σ * X

/-- The annular disk at a fixed section of the glued two-return cylinder. -/
def liftDisk (f chart : ℂ → ℂ) (U V : Set ℂ) (p q : ℕ) (a b X : ℝ) : Set ℂ :=
  CAnnulusDef.annulusInnerDisk (CAnnulusDef.annulusPhi f chart U V p q a b) X

/-- The logarithmic disk height, with the same pole and exterior convention as depth. -/
def liftHeight (D : Set ℂ) (φ : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  CDepthDef.depth D φ (2 * Real.pi) z

/-- The depth with the circumference of the two-return cylinder. -/
def liftDepth (f chart : ℂ → ℂ) (U V : Set ℂ) (p q : ℕ) (a b X : ℝ)
    (φ : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  CDepthDef.depth (liftDisk f chart U V p q a b X) φ (CReturnDef.returnHeight p q a b) z

/-- Common annulus data. The two coordinate neighborhoods are used to represent
the forward and backward returns on the fixed section interval. The interval
is nondegenerate so its nesting determines the inward sign. -/
def LiftAnnulusData {ι : Type u} (l : Ultrafilter ι) (param : ℂ) (μ : ℂ → ℂ)
    (r : ι → ℝ) (I : Set ℝ) (chart : ι → ℂ → ℂ) (p q : ι → ℕ)
    (a b α γ X σ : ℝ) (U V : Set ℂ) (c : ι → ℂ) (φ ψ : ι → ℂ → ℂ) : Prop :=
  let f := Exp.f param
  let D := fun i y => liftDisk f (chart i) U V (p i) (q i) a b y
  Standing.Standing_value param μ ∧
  (∀ᶠ i in l.toFilter, 0 < r i) ∧ Tendsto r l.toFilter (𝓝 0) ∧
  CReturnDef.ReturnData l f I chart p q a b ∧
  CAnnulusDef.IsAnnulusInterval I α γ ∧ α < γ ∧ X ∈ Icc α γ ∧
  LiftInwardUnbounded I σ ∧ V ⊆ U ∧ U ⊆ CReturnDef.returnStrip I ∧
  TendstoUniformlyOn (fun i => CReturnDef.returnMap f (chart i) U (p i))
    (fun Z => Z + (a : ℂ) * Complex.I) l.toFilter (Complex.ofReal '' Icc α γ) ∧
  TendstoUniformlyOn (fun i => CAnnulusDef.annulusBackwardReturn f (chart i) U V (q i))
    (fun Z => Z + (b : ℂ) * Complex.I) l.toFilter (Complex.ofReal '' Icc α γ) ∧
  ∀ᶠ i in l.toFilter,
    Base.UnivalentOn U (chart i) ∧
    Complex.ofReal '' Icc α γ ⊆ CReturnDef.returnMapDomain f (chart i) U (p i) ∧
    Complex.ofReal '' Icc α γ ⊆
      CReturnDef.returnMap f (chart i) U (q i) '' (V ∩ CReturnDef.returnMapDomain f (chart i) U (q i)) ∧
    Topology.IsEmbedding (CAnnulusDef.annulusCylinderMap
      (CAnnulusDef.annulusPhi f (chart i) U V (p i) (q i) a b) α γ) ∧
    CAnnulusDef.IsAnnulusInwardSign α γ (D i) σ ∧
    0 ∉ closure (D i X) ∧
    CAnnulusDef.IsAnnulusRiemannCoordinate (D i X) (c i) (φ i) (ψ i) ∧
    (f^[CReturnDef.returnGCD (p i) (q i)]) (c i) = c i ∧
    ∀ y ∈ D i X, (f^[p i]) y = y → y = c i

/-- A fixed chart of the parabolic return component from §§18 and 20.
The coordinate change conjugates the return group to vertical translations. -/
def ParabolicLiftData (U : Limits.FreeUltrafilter) (param : ℂ) (μ : ℂ → ℂ)
    (r : ℕ → ℝ) (chart : ℕ → ℂ → ℂ) (p q d : ℕ → ℕ) (mark : ℂ)
    (P Pinv : ℂ → ℂ) : Prop :=
  let A := LReturns.returnComponent param U r d mark
  let S := CReturnDef.returnStrip (Ioi 0)
  LComponentData.LComponentData param μ U r d mark ∧
  D12Complex.BiholomorphicPair S A P Pinv ∧
  (∀ g : LReturns.returnGroup param U r A, ∃ β : ℝ, ∀ Z ∈ S,
    LAut.toPlaneMap (g : LAut.Aut A) (P Z) = P (Z + (β : ℂ) * Complex.I)) ∧
  (∀ᶠ n in Limits.freeFilter U, ∀ Z ∈ S, chart n Z = (r n : ℂ) * P Z) ∧
  Tendsto (fun n => (d n : ℝ) / CReturnDef.returnTime (p n) (q n))
    (Limits.freeFilter U) atTop

/-- A shrinking affine chart on the whole parameter plane. -/
def AffineLiftData {ι : Type u} (l : Ultrafilter ι) (param : ℂ) (r : ι → ℝ)
    (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (ζ ξ Z₀ : ι → ℂ) (s : ι → ℝ) : Prop :=
  Limits.Asymp l.toFilter (fun i => ‖ζ i‖) (fun _ => 1) ∧
  Tendsto s l.toFilter (𝓝 0) ∧
  (∀ᶠ i in l.toFilter, 0 < s i ∧ ‖ξ i‖ = 1 ∧
    ∀ Z, chart i Z = (r i : ℂ) * (ζ i + (s i : ℂ) * ξ i * Z)) ∧
  Tendsto (fun i => Exp.b param (CReturnDef.returnTime (p i) (q i)) / ENNReal.ofReal (r i))
    l.toFilter (𝓝 0) ∧
  ∃ M ε : ℝ, 0 < ε ∧ ∀ᶠ i in l.toFilter, ‖Z₀ i‖ ≤ M ∧
    ∀ j ≤ CReturnDef.returnTime (p i) (q i),
      ε * r i ≤ ‖((Exp.f param)^[j]) (chart i (Z₀ i))‖

/-- The initial times to control have cutoff d in the parabolic case and T in
the shrinking affine case. -/
def liftCutoff (d : Option ℕ) (p q : ℕ) : ℕ :=
  d.getD (CReturnDef.returnTime p q)

/-- Uniform Lebesgue point estimates on a fixed bounded source set. -/
def LiftLebesgueSet (μ : ℂ → ℂ) (E : Set ℂ) : Prop :=
  Bornology.IsBounded E ∧
  (∀ x ∈ E, ‖μ x‖ = 1 ∧ Field.IsLebesguePoint μ x) ∧
  ∀ ε > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ∈ Ioo 0 t₀, ∀ x ∈ E,
    |Field.meanNormError μ x t| < ε

/-- The first entry at a single index. Time zero has an empty prior history. -/
def IsFirstLiftEntry (param : ℂ) (D : Set ℂ) (r c₀ : ℝ) (x : ℂ) (k : ℕ) (z : ℂ) : Prop :=
  z = ((Exp.f param)^[k]) x ∧ z ∈ D ∧
  ∀ j < k, ((Exp.f param)^[j]) x ∉ D ∧ c₀ * r ≤ ‖((Exp.f param)^[j]) x‖

/-- One lower-bound constant is shared by every prior iterate and index. -/
def FirstLiftEntryData {ι : Type u} (l : Ultrafilter ι) (param : ℂ) (μ : ℂ → ℂ)
    (E : Set ℂ) (D : ι → Set ℂ) (r : ι → ℝ) (c₀ : ℝ)
    (x z : ι → ℂ) (k : ι → ℕ) : Prop :=
  LiftLebesgueSet μ E ∧ 0 < c₀ ∧
  ∀ᶠ i in l.toFilter, x i ∈ E ∧ IsFirstLiftEntry param (D i) (r i) c₀ (x i) (k i) (z i)

/-- The complete parabolic setup. An enumeration of the index set identifies
the chosen ultrafilter with the free ultrafilter used by the return-component
interface. For a sequence one can use the identity enumeration. -/
def ParabolicLiftSetup {ι : Type u} (l : Ultrafilter ι) (param : ℂ) (μ : ℂ → ℂ)
    (r : ι → ℝ) (chart : ι → ℂ → ℂ) (p q d : ι → ℕ) (mark : ℂ)
    (P Pinv : ℂ → ℂ) (a b α γ X : ℝ) (W V : Set ℂ)
    (c : ι → ℂ) (φ ψ : ι → ℂ → ℂ) : Prop :=
  LiftAnnulusData l param μ r (Ioi 0) chart p q a b α γ X 1 W V c φ ψ ∧
  ∃ (e : ℕ ≃ ι) (U : Limits.FreeUltrafilter), U.1.map e = l ∧
    ParabolicLiftData U param μ (r ∘ e) (chart ∘ e) (p ∘ e) (q ∘ e) (d ∘ e) mark P Pinv

/-- The complete shrinking affine setup, including product ultrafilters. -/
def AffineLiftSetup {ι : Type u} (l : Ultrafilter ι) (param : ℂ) (μ : ℂ → ℂ)
    (r : ι → ℝ) (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (ζ ξ Z₀ : ι → ℂ) (s : ι → ℝ)
    (a b α γ X σ : ℝ) (U V : Set ℂ) (c : ι → ℂ) (φ ψ : ι → ℂ → ℂ) : Prop :=
  LiftAnnulusData l param μ r univ chart p q a b α γ X σ U V c φ ψ ∧
  AffineLiftData l param r chart p q ζ ξ Z₀ s

abbrev LiftInwardUnbounded_type := type_of% (@LiftInwardUnbounded)
abbrev liftDisk_type := type_of% (@liftDisk)
abbrev liftHeight_type := type_of% (@liftHeight)
abbrev liftDepth_type := type_of% (@liftDepth)
abbrev LiftAnnulusData_type := type_of% (@LiftAnnulusData.{u})
abbrev ParabolicLiftData_type := type_of% (@ParabolicLiftData)
abbrev AffineLiftData_type := type_of% (@AffineLiftData.{u})
abbrev liftCutoff_type := type_of% (@liftCutoff)
abbrev LiftLebesgueSet_type := type_of% (@LiftLebesgueSet)
abbrev IsFirstLiftEntry_type := type_of% (@IsFirstLiftEntry)
abbrev FirstLiftEntryData_type := type_of% (@FirstLiftEntryData.{u})
abbrev ParabolicLiftSetup_type := type_of% (@ParabolicLiftSetup.{u})
abbrev AffineLiftSetup_type := type_of% (@AffineLiftSetup.{u})

end Specs.YeChenExp.LLiftData
