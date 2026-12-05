import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerForms
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ResolvedFaceOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothPartitions

/-! Signed integration on the common maximal corner atlas (GEO-06 D01.04). -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace Specs.Geo06.CornerIntegration

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.CornerData
  _root_.SmoothManifolds.CornerOrientationData _root_.SmoothManifolds.CornerProductData
  _root_.SmoothManifolds.CornerStokesData _root_.SmoothManifolds.LocalStokesData
  Set MeasureTheory
open Specs.Geo06.CornerForms (IsPullback coordinateDerivativeValue AgreesWithOrdinary)

universe u
variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
variable {S : CornerManifold n M} {T : CornerManifold n N}

/-- The integral of compactly supported continuous top forms, characterized by
linearity and the signed chart formula. -/
def integralValue (o : CornerOrientation S) : CompactTopForm S → ℝ :=
  Classical.epsilon (IsIntegral o)

abbrev integralType := type_of% @integralValue.{u}
abbrev exists_integralType := _root_.Specs.SmoothManifolds.Corners.Stokes.exists_integralType.{u}
abbrev unique_integralType := _root_.Specs.SmoothManifolds.Corners.Stokes.unique_integralType.{u}
abbrev chart_independenceType := _root_.Specs.SmoothManifolds.Corners.Stokes.chart_independenceType.{u}
abbrev coordinate_integrableType := _root_.Specs.SmoothManifolds.Corners.Stokes.coordinate_integrableType.{u}
abbrev finite_localizationType := _root_.Specs.SmoothManifolds.Corners.Stokes.finite_localizationType.{u}

def integral_specType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (o : CornerOrientation S), IsIntegral o (integralValue o)

/-- Points with every constrained coordinate strictly positive. -/
def sectorInteriorValue (n : ℕ) (k : Fin (n+1)) : Set (Euclidean n) :=
  {x | ∀ i : Fin n, i.val < k.val → 0 < x i}

abbrev sectorInteriorType := type_of% @sectorInteriorValue

def coordinate_face_nullType : Prop :=
  ∀ (n : ℕ) (i : Fin n), volume {x : Euclidean n | x i = 0} = 0

def coordinate_interiorType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (o : CornerOrientation S) (c : CornerChart n M) (hc : c ∈ S.atlas) (ω : Form S n),
    chartIntegral o c hc ω =
      ∫ x in sectorInteriorValue n c.1, chartCoefficient o c hc ω x

/-- The smooth scalar regularity used for the partition weights. -/
def IsSmoothScalarValue (S : CornerManifold n M) (ρ : M → ℝ) : Prop :=
  ∀ c : CornerChart n M, c ∈ S.atlas →
    LocallyContDiffAlong ⊤ (fun p : c.2.source => (c.2 p.val).val) (fun p => ρ p.val)

abbrev IsSmoothScalarType := type_of% @IsSmoothScalarValue.{u}

def smooth_localizersType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (K : Set M), IsCompact K →
    ∃ (m : ℕ) (c : Fin m → CornerChart n M) (_hc : ∀ i, c i ∈ S.atlas)
      (ρ : Fin m → M → ℝ),
      (∀ i, Continuous (ρ i)) ∧ (∀ i, IsSmoothScalarValue S (ρ i)) ∧
      (∀ i p, 0 ≤ ρ i p) ∧
      (∀ i, sectionSupport (ρ i) ⊆ (c i).2.source) ∧
      (∀ i, IsCompact (sectionSupport (ρ i))) ∧
      ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ ∀ p ∈ V, ∑ i, ρ i p = 1

/-- The positive density associated to a top form, expressed as a positive
top form using the given orientation, has these signed coefficients. -/
def IsAbsoluteFormValue (o : CornerOrientation S) (ω η : Form S n) : Prop :=
  ∀ c hc (p : c.2.source),
    signValue (o.sign c hc p) * η.field c hc p (frame n) =
      |ω.field c hc p (frame n)|

abbrev IsAbsoluteFormType := type_of% @IsAbsoluteFormValue.{u}

def absolute_formType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (o : CornerOrientation S) (ω : CompactTopForm S),
    ∃! η : CompactTopForm S, IsAbsoluteFormValue o ω.form η.form ∧
      formSupport η.form = formSupport ω.form

/-- Signed and absolute integration on the depth-zero stratum. Each summand
uses the same localized chart coefficient, so no compactness is required
of the restriction to the open stratum. -/
def interior_localizationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (o : CornerOrientation S) (ω η : CompactTopForm S),
    IsAbsoluteFormValue o ω.form η.form →
    ∀ (m : ℕ) (c : Fin m → CornerChart n M)
      (hc : ∀ i, c i ∈ S.atlas) (ρ : Fin m → M → ℝ),
      (∀ i, Continuous (ρ i)) →
      (∀ i p, 0 ≤ ρ i p) →
      (∀ i, sectionSupport (ρ i) ⊆ (c i).2.source) →
      (∀ p ∈ formSupport ω.form, ∑ i, ρ i p = 1) →
      ∃ α : Fin m → CompactTopForm S,
        (∀ i e he p, (α i).form.field e he p = ρ i p.val • ω.form.field e he p) ∧
        (∀ i, formSupport (α i).form ⊆ (c i).2.source) ∧
        (∀ i, IntegrableOn (chartCoefficient o (c i) (hc i) (α i).form)
          (sectorInteriorValue n (c i).1) ∧
          IntegrableOn (fun x => |chartCoefficient o (c i) (hc i) (α i).form x|)
            (sectorInteriorValue n (c i).1)) ∧
        integralValue o ω = ∑ i, ∫ x in sectorInteriorValue n (c i).1,
          chartCoefficient o (c i) (hc i) (α i).form x ∧
        integralValue o η = ∑ i, ∫ x in sectorInteriorValue n (c i).1,
          |chartCoefficient o (c i) (hc i) (α i).form x|

/-- Opposite chart orientations reverse the integral. -/
def reversalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (o : CornerOrientation S), ∃ b : CornerOrientation S,
      (∀ c hc p, b.sign c hc p = !(o.sign c hc p)) ∧
      ∀ ω, integralValue b ω = -integralValue o ω

/-- The orientation sign on the target, computed from the actual
coordinate differential and both chart signs. -/
def IsDiffeomorphismSignValue (o : CornerOrientation S) (b : CornerOrientation T)
    (F : M ≃ₜ N) (ε : N → Bool) : Prop :=
  IsLocallyConstant ε ∧
    ∀ (c : CornerChart n M) (hc : c ∈ S.atlas)
      (d : CornerChart n N) (hd : d ∈ T.atlas) (p : c.2.source)
      (hq : F p.val ∈ d.2.source),
      signValue (ε (F p.val)) =
        signValue (o.sign c hc p) * signValue (b.sign d hd ⟨F p.val, hq⟩) *
          Real.sign (coordinateDerivativeValue F c d p.val).det

abbrev IsDiffeomorphismSignType := type_of% @IsDiffeomorphismSignValue.{u}

def substitutionType : Prop :=
  ∀ {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : CornerManifold n M} {T : CornerManifold n N}
    (o : CornerOrientation S) (b : CornerOrientation T) (F : M ≃ₜ N),
    CornerMapContDiff ⊤ S T F → CornerMapContDiff ⊤ T S F.symm →
    ∃ ε : N → Bool, IsDiffeomorphismSignValue o b F ε ∧
      ∀ η : CompactTopForm T, ∃ (α : CompactTopForm S) (β : CompactTopForm T),
        IsPullback F η.form α.form ∧
        (∀ d hd p, β.form.field d hd p = signValue (ε p.val) • η.form.field d hd p) ∧
        integralValue o α = integralValue b β

/-- Comparison uses actual exterior evaluations in the converted chart
and the determinant sign of the linear conversion of the models. -/
def ordinary_agreementType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    (A : SmoothManifold n a M) (C : CotangentBundle A)
    (E : ModelOrthantCoordinates n a) (R : CornerManifold n M)
    (hR : ordinaryCornerAtlas E A.smoothStructure.val ⊆ R.atlas)
    (o : Orientation A) (b : CornerOrientation R),
    IsOrdinaryOrientation A E R hR b o →
    ∀ (ω : _root_.SmoothManifolds.LocalIntegrationData.CompactTopForm A)
      (η : CompactTopForm R), AgreesWithOrdinary A C E ω.field η.form →
      OrientedIntegration.integralValue o ω = integralValue b η

/-- The ordinary comparison applies to all compact continuous forms in both
directions on the realized atlas. -/
def ordinary_compact_formsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    (A : SmoothManifold n a M) (C : CotangentBundle A)
    (E : ModelOrthantCoordinates n a) (R : CornerManifold n M),
    CornerForms.IsOrdinaryRealization A E R →
    (∀ ω : _root_.SmoothManifolds.LocalIntegrationData.CompactTopForm A,
      ∃ η : CompactTopForm R, AgreesWithOrdinary A C E ω.field η.form) ∧
    (∀ η : CompactTopForm R,
      ∃ ω : _root_.SmoothManifolds.LocalIntegrationData.CompactTopForm A,
        AgreesWithOrdinary A C E ω.field η.form)

/-- In dimension zero the integral is the finite sum of signed evaluations
on the compact support, with the sign retained at each point. -/
def zero_finite_sumType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : CornerManifold 0 M}
    (o : CornerOrientation S) (ω : CompactTopForm S),
    ∃ (a : M → ℝ) (h : (formSupport ω.form).Finite),
      (∀ c hc (p : c.2.source),
        a p.val = signValue (o.sign c hc p) * ω.form.field c hc p (frame 0)) ∧
      integralValue o ω = ∑ p ∈ h.toFinset, a p

end Specs.Geo06.CornerIntegration
