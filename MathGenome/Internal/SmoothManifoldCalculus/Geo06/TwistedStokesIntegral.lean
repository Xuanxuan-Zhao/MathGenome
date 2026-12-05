import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TwistedStokesIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TwistedFormsOnOrientationCover
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrdinaryStokes

/-! Reduction of twisted Stokes to ordinary Stokes on the orientation cover. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Geo06.TwistedStokesIntegral

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationCoverData
  SmoothManifolds.OrientationProductData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.BundleOperationsData
  SmoothManifolds.MetricVolumeData SmoothManifolds.DensityIntegrationData
  SmoothManifolds.LocalIntegrationData SmoothManifolds.GlobalIntegrationData
open Specs.Geo06.TwistedStokesIntegral Specs.Geo06.TwistedFormsOnOrientationCover
open Set

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
variable {S : SmoothManifold (n + 1) a M}
variable {B : SmoothManifold n .euclidean (intrinsicBoundary S)}

private theorem pullback_inverse_on_right
    {d e : ℕ} {i j : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (U : SmoothManifold d i X) (V : SmoothManifold e j Y)
    (f : X → Y) (g : Y → X) (hf : IsSmoothMap U V f) (hg : IsSmoothMap V U g)
    (h : f ∘ g = id) {k : ℕ} (α : Field V k) :
    Specs.Geo06.FormPullback.smoothPullbackValue V U g hg
        (Specs.Geo06.FormPullback.smoothPullbackValue U V f hf α) = α := by
  let L := Specs.Geo06.TangentDifferential.differentialValue V U g hg
  let K := Specs.Geo06.TangentDifferential.differentialValue U V f hf
  have hL := Geo06.TangentDifferential.differential_spec V U g hg
  have hK := Geo06.TangentDifferential.differential_spec U V f hf
  let H := fun y => (K (g y)).comp (L y)
  have hH y := SmoothManifolds.differential_comp V U V g f hg hf y (L y) (K (g y))
    (hL y) (hK (g y))
  have hid (r : Y → Y) (A : ∀ y, TangentSpace V y →ₗ[ℝ] TangentSpace V (r y))
      (hr : r = id) (hA : ∀ y, IsDifferential V V r y (A y)) :
      SmoothManifolds.FormPullbackData.pullbackField V V r A α = α := by
    subst r
    exact Geo06.FormPullback.pullback_id V A hA k α
  exact (Geo06.FormPullback.pullback_comp V U V g f hg hf L K H hL hK hH k α).symm.trans
    (hid _ H h hH)

private theorem compactDensity_of_compact_lift
    {d : ℕ} {i : ModelKind} {X : Type u} [TopologicalSpace X]
    (U : SmoothManifold d i X) (C : CotangentBundle U)
    (P : Cover U) (A : CotangentBundle P.manifold)
    (e : ∀ p, DensityLine U p ≃ₗ[ℝ] ↥(twistedFiberValue U d p))
    (he : ∀ p (ρ : DensityLine U p) (r : DeterminantRay U p) (v : DeterminantLine U p),
      IsPositive r v → pairing p ((e p ρ).val r) v = ρ.val v)
    (η : TwistedField U d) (α : CompactTopForm P.manifold)
    (hα : α.field = liftValue P η) :
    ∃ ρ : CompactDensity U, (fun p => e p (ρ.field p)) = η := by
  let σ : DensityField U := fun p => (e p).symm (η p)
  have hσ : (fun p => e p (σ p)) = η := funext fun p => (e p).apply_symm_apply _
  have hc : IsCompact (twistedSupport η) :=
    (Geo06.TwistedFormsOnOrientationCover.support U P d η).2.mp (hα ▸ α.compact_support)
  have hs : sectionSupport σ = twistedSupport η := by
    change closure {p | σ p ≠ 0} = closure {p | η p ≠ 0}
    congr 1
    ext p
    exact not_congr ((e p).symm.map_eq_zero_iff)
  have hcont := (Geo06.TwistedFormsOnOrientationCover.density_top_forms U e he C P A σ).2
  rw [hσ, ← hα] at hcont
  exact ⟨⟨σ, hcont.mpr ((Geo06.OrientedIntegration.continuous_top_form_iff A α.field).mp
    α.continuous), hs.symm ▸ hc⟩, hσ⟩

private theorem compactTopForm_ext
    {d : ℕ} {i : ModelKind} {X : Type u} [TopologicalSpace X]
    {U : SmoothManifold d i X} {α η : CompactTopForm U} (h : α.field = η.field) : α = η := by
  cases α
  cases η
  cases h
  rfl

private theorem transport_boundary_integral
    (P : Cover S) (Q : Cover B)
    (D : SmoothManifold n .euclidean (intrinsicBoundary P.manifold))
    (F : Diffeomorph D.smoothStructure.val Q.manifold.smoothStructure.val)
    (t : Orientation D) (q : Orientation Q.manifold)
    (hF : ∀ (E : ∀ z, TangentSpace D z ≃ₗ[ℝ] TangentSpace Q.manifold (F.toEquiv z)),
      (∀ z, IsDifferential D Q.manifold F.toEquiv z (E z).toLinearMap) →
      ∀ z, Module.Ray.map (determinantMap n (E z)) (t.val z) = q.val (F.toEquiv z))
    (θ : TwistedField B n) (ξ : CompactTopForm D)
    (hpb : Specs.Geo06.FormPullback.smoothPullbackValue D Q.manifold F.toEquiv
      F.contDiff_toFun (liftValue Q θ) = ξ.field) :
    ∃ ξ' : CompactTopForm Q.manifold, ξ'.field = liftValue Q θ ∧
      Specs.Geo06.OrientedIntegration.integralValue t ξ =
        Specs.Geo06.OrientedIntegration.integralValue q ξ' := by
  let G : Diffeomorph Q.manifold.smoothStructure.val D.smoothStructure.val :=
    ⟨F.toEquiv.symm, F.contDiff_invFun, F.contDiff_toFun⟩
  obtain ⟨E, hE, _⟩ := Geo06.OrientedIntegration.diffeomorphism_differential D Q.manifold F
  obtain ⟨E', hE', _⟩ := Geo06.OrientedIntegration.diffeomorphism_differential Q.manifold D G
  obtain ⟨ξ', hξ'⟩ := Geo06.OrientedIntegration.diffeomorphism_form Q.manifold D G E' hE' ξ
  have hξ'pb := (Geo06.OrientedIntegration.diffeomorphism_pullback_eq
    Q.manifold D G E' hE' G.contDiff_toFun ξ).trans hξ'.symm
  have hξ'lift : ξ'.field = liftValue Q θ := by
    rw [← hξ'pb, ← hpb]
    apply pullback_inverse_on_right
    exact funext fun y => F.toEquiv.apply_symm_apply y
  have hsign (z : intrinsicBoundary P.manifold) : orientationSign t q E z = true := by
    simp [orientationSign, hF E hE z]
  have hξF : ξ.field = SmoothManifolds.FormPullbackData.pullbackField D Q.manifold F.toEquiv
      (fun z => (E z).toLinearMap) ξ'.field := by
    rw [← Geo06.OrientedIntegration.diffeomorphism_pullback_eq
      D Q.manifold F E hE F.contDiff_toFun ξ', hξ'lift, hpb]
  have hchange := Geo06.OrientedIntegration.constant_sign_substitution D Q.manifold F t q E hE
    true hsign _ _ (Geo06.OrientedIntegration.integral_spec t)
    (Geo06.OrientedIntegration.integral_spec q) ξ' ξ hξF
  exact ⟨ξ', hξ'lift, by simpa [signValue] using hchange⟩

private theorem half_integral_of_twisted_top
    (halfIntegral : Specs.Geo06.DensityCoverIntegral.integral_eq_half_coverType.{u})
    {d : ℕ} {i : ModelKind} {X : Type u} [TopologicalSpace X]
    (U : SmoothManifold d i X) (C : CotangentBundle U)
    (P : Cover U) (A : CotangentBundle P.manifold) (o : Orientation P.manifold)
    (ho : IsTautologicalOrientation P.manifold o)
    (I : CompactDensity U → ℝ) (hI : IsDensityIntegral I)
    (η : TwistedField U d) (α : CompactTopForm P.manifold) (hα : α.field = liftValue P η) :
    ∃ μ : CompactDensity U,
      (∀ p r v, IsPositive r v → pairing p ((η p).val r) v = (μ.field p).val v) ∧
      I μ = (1 / 2 : ℝ) * Specs.Geo06.OrientedIntegration.integralValue o α := by
  obtain ⟨e, he, _⟩ := Geo06.TwistedFormsOnOrientationCover.density_identification U
  obtain ⟨μ, hμ⟩ := compactDensity_of_compact_lift U C P A e he η α hα
  obtain ⟨α', hα', hIμ⟩ := halfIntegral U P o ho e he I hI μ
  have eα : α' = α := compactTopForm_ext
    (hα'.trans ((congrArg (liftValue P) hμ).trans hα.symm))
  refine ⟨μ, ?_, eα ▸ hIμ⟩
  rw [← hμ]
  exact fun p r v hv => he p (μ.field p) r v hv

set_option maxHeartbeats 4500000 in
theorem stokes_of_boundary_comparison : stokes_of_boundary_comparisonType.{u} := by
  intro halfIntegral n a M _ S C B _ P Q o q ho hq D hD t ht F hF I hI J hJ β hβ hcompact θ hpb
  obtain ⟨A⟩ := Geo06.CotangentBundles.exists_cotangent P.manifold
  obtain ⟨C'⟩ := Geo06.CotangentBundles.exists_cotangent B
  obtain ⟨A'⟩ := Geo06.CotangentBundles.exists_cotangent Q.manifold
  have hlift := (Geo06.TwistedFormsOnOrientationCover.regular_iff S C P A ⊤ n β).mp hβ
  have hlift₁ : IsRegularField A 1 n (liftValue P β) :=
    SmoothManifolds.ExteriorDerivativeResults.regularField_mono A n le_top hlift
  have hliftCompact := (Geo06.TwistedFormsOnOrientationCover.support S P n β).2.mpr hcompact
  obtain ⟨η, hη, _, hηlift⟩ :=
    (Geo06.TwistedFormsOnOrientationCover.exterior_derivative S C P A n β hβ).exists
  obtain ⟨α, ξ, hα, hξ, hstokes⟩ :=
    Geo06.OrdinaryStokes.stokes_on_natural_boundary P.manifold A o D hD t ht
      (liftValue P β) hlift₁ hliftCompact
  obtain ⟨ξ', hξ', hchange⟩ :=
    transport_boundary_integral P Q D F t q hF θ ξ (hpb.trans hξ.symm)
  obtain ⟨μ, hμ, hIμ⟩ :=
    half_integral_of_twisted_top halfIntegral S C P A o ho I hI η α (hα.trans hηlift.symm)
  obtain ⟨ν, hν, hJν⟩ :=
    half_integral_of_twisted_top halfIntegral B C' Q A' q hq J hJ θ ξ' hξ'
  refine ⟨η, μ, ν, hη, hμ, hν, ?_⟩
  calc
    I μ = (1 / 2 : ℝ) * Specs.Geo06.OrientedIntegration.integralValue o α := hIμ
    _ = (1 / 2 : ℝ) * Specs.Geo06.OrientedIntegration.integralValue t ξ := by rw [hstokes]
    _ = (1 / 2 : ℝ) * Specs.Geo06.OrientedIntegration.integralValue q ξ' := by rw [hchange]
    _ = J ν := hJν.symm

end Geo06.TwistedStokesIntegral
