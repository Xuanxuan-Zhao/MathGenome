import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OneFormPathHomotopy
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.LocalPoincareLemma
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OneFormPeriods
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.LocalPrimitiveHomotopy
import Batteries.Tactic.OpenPrivate

/-! Continuous homotopy invariance from local Poincaré primitives (GEO-06 C04.06). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Geo06.OneFormPathHomotopy

open SmoothManifolds (ModelKind scalarContDiffAt_iff coordinateDerivationEquiv)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ExteriorData SmoothManifolds.CovectorData SmoothManifolds.PartitionData
  SmoothManifolds.DeRhamData SmoothManifolds.ClosedOneFormPeriodData
open Specs.Geo06.OneFormPathHomotopy Specs.Geo06.DeRhamComplex
open Set Filter
open scoped Topology

open private covector_exteriorDerivative from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OneFormPeriods

universe u

section

variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n k M} {C : CotangentBundle S} {s : Set M} {hs : IsOpen s}

private theorem inclusion_differential_surjective (U : OpenSubset S s hs) (p : s) :
    Function.Surjective (Specs.Geo06.TangentDifferential.differentialValue
      U.manifold S Subtype.val U.smooth_inclusion p) := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
  let e := c.subtypeRestr (s := ⟨s, hs⟩) ⟨p⟩
  have he : e ∈ U.manifold.smoothStructure.val := by
    rw [U.induced]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 s hs)
      ⟨⟨p⟩, c, hc, rfl⟩
  have hep : p ∈ e.source := by simpa [e] using hp
  let E := coordinateDerivationEquiv U.manifold p e he hep
  let F := coordinateDerivationEquiv S p.val c hc hp
  let L := Specs.Geo06.TangentDifferential.differentialValue
    U.manifold S Subtype.val U.smooth_inclusion
  have hL := Geo06.TangentDifferential.differential_spec U.manifold S
    Subtype.val U.smooth_inclusion p
  have hcoords := Geo06.TangentDifferential.differential_jacobian U.manifold S Subtype.val
    U.smooth_inclusion p (L p) hL e c he hc hep hp E F
    (SmoothManifolds.coordinateDerivationEquiv_isChartCoordinates _ _ _ _ _)
    (SmoothManifolds.coordinateDerivationEquiv_isChartCoordinates _ _ _ _ _)
    univ id isOpen_univ (mem_univ _) contDiff_id.contDiffOn
    (EventuallyEq.rfl : (fun q : s => id (e q).val) =ᶠ[𝓝 p] fun q => (c q.val).val)
  intro v
  refine ⟨E.symm (F v), F.injective ?_⟩
  simpa only [fderiv_id, ContinuousLinearMap.id_apply, LinearEquiv.apply_symm_apply] using
    hcoords (E.symm (F v))

/-- A scalar primitive on an induced open submanifold can be represented near
any point by a globally smooth function on the ambient manifold. -/
private theorem ambient_potential (U : OpenSubset S s hs) (A : CotangentBundle U.manifold)
    (ω : Field S 1) (f : s → ℝ)
    (hf : ScalarSmooth U.manifold.smoothStructure.val f)
    (hdf : Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue A 0
      (SmoothManifolds.FormPullbackData.scalarField U.manifold f) =
        Specs.Geo06.FormPullback.smoothPullbackValue U.manifold S Subtype.val U.smooth_inclusion ω)
    (p : s) :
    ∃ V : Set M, IsOpen V ∧ p.val ∈ V ∧
      ∃ (g : M → ℝ) (hg : ScalarSmooth S.smoothStructure.val g),
        ∀ q ∈ V, dFunction S g hg q = PathIntegrals.covector S ω q := by
  have hsub : openSubsetAtlas S.smoothStructure.val s hs ⊆ U.manifold.smoothStructure.val := by
    rw [U.induced]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 s hs)
  have hf' : SmoothManifolds.FrameData.VectorSmooth (openSubsetAtlas S.smoothStructure.val s hs) f := by
    intro q
    obtain ⟨hc, hcharts⟩ := (scalarContDiffAt_iff _ _ _ q).mp (hf q)
    exact ⟨hc, fun c hcp => hcharts c (hsub hcp)⟩
  obtain ⟨g, hg, heq⟩ :=
    SmoothManifolds.ExteriorDerivativeResults.scalar_globalize_open S s hs f hf' p
  let L := Specs.Geo06.TangentDifferential.differentialValue
    U.manifold S Subtype.val U.smooth_inclusion
  obtain ⟨hgr, hdg⟩ := SmoothManifolds.Covectors.pullback_differential
    S U.manifold Subtype.val U.smooth_inclusion L
    (Geo06.TangentDifferential.differential_spec U.manifold S Subtype.val U.smooth_inclusion) g hg
  obtain ⟨V, hV, ho, hp⟩ := eventually_nhds_iff.mp
    (heq.and (hs.mem_nhds p.property))
  refine ⟨V, ho, hp, g, hg, ?_⟩
  intro q hq
  let x : s := ⟨q, (hV q hq).2⟩
  have hgerm : functionGerm U.manifold (g ∘ Subtype.val) hgr x =
      functionGerm U.manifold f hf x := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [((ho.preimage continuous_subtype_val).mem_nhds hq : Subtype.val ⁻¹' V ∈ 𝓝 x)]
      with y hy
    exact (hV y.val hy).1.trans (SmoothManifolds.FrameData.totalize_of_mem f y.val y.property)
  have hlocal : dFunction U.manifold (g ∘ Subtype.val) hgr x =
      dFunction U.manifold f hf x :=
    congrArg (germDifferential U.manifold x) hgerm
  have hpull := LinearMap.congr_fun
    (exteriorPower.oneEquiv_naturality (R := ℝ) (L x).dualMap) (ω q)
  have hform := congrFun (congrArg (PathIntegrals.covector U.manifold) hdf) x
  rw [covector_exteriorDerivative A f hf] at hform
  apply LinearMap.ext
  intro v
  obtain ⟨w, hw⟩ := inclusion_differential_surjective U x v
  have he := congrArg (fun α : CotangentFiber U.manifold x => α w)
    ((congrFun hdg x).symm.trans (hlocal.trans (hform.trans hpull)))
  change dFunction S g hg q (L x w) = PathIntegrals.covector S ω q (L x w) at he
  exact hw ▸ he

private theorem local_covector_potentials
    {B : FormBundle C 1} (ω : Form B)
    (hclosed : Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C 1 ω.field = 0)
    (p : M) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
      ∃ (g : M → ℝ) (hg : ScalarSmooth S.smoothStructure.val g),
        ∀ q ∈ V, dFunction S g hg q = PathIntegrals.covector S ω.field q := by
  classical
  have hex (j : ℕ) : Nonempty (FormBundle C j) := by
    obtain ⟨B', _⟩ := DifferentialForms.exists_formBundle C j
    exact ⟨B'⟩
  let B' : ∀ j, FormBundle C j := fun j => Classical.choice (hex j)
  let K := DeRhamComplex.canonicalCalculus C B'
  have hω : IsForm (B' 1) ω.field :=
    (PathIntegrals.smooth_covector_iff C (B' 1) ω.field).mpr
      ((PathIntegrals.smooth_covector_iff C B ω.field).mp ω.smooth)
  let α : K.val.forms 1 := ⟨ω.field, (K.val.mem_forms 1 _).mpr hω⟩
  have hα : K.val.d 1 α = 0 := Subtype.ext hclosed
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨hr, hloc⟩ := Geo06.LocalPoincareLemma.local_primitives K c hc p hp
  obtain ⟨r, hr, hrt⟩ := hr
  obtain ⟨hp', hs', U, A, E, J, P, hprim⟩ := hloc r hr hrt
  obtain ⟨η, hη⟩ := hprim 0 α hα
  let f := Specs.Geo06.DifferentialForms.scalarEquivValue U.manifold η.val
  have hf := (DifferentialForms.scalar_smooth A (E 0) η.val).mp
    ((J.val.mem_forms 0 _).mp η.property)
  have hηf : SmoothManifolds.FormPullbackData.scalarField U.manifold f = η.val := by
    funext q
    exact (exteriorPower.zeroEquiv ℝ (CotangentFiber U.manifold q)).symm_apply_apply (η.val q)
  have hdf : Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue A 0
      (SmoothManifolds.FormPullbackData.scalarField U.manifold f) =
      Specs.Geo06.FormPullback.smoothPullbackValue U.manifold S Subtype.val
        U.smooth_inclusion ω.field := by
    rw [hηf]
    calc
      _ = J.val.D 0 η.val := (congrFun (congrFun J.property 0) η.val).symm
      _ = _ := (congrArg Subtype.val hη).trans (P.forms_apply 1 α)
  exact ambient_potential U A ω.field f hf hdf ⟨p, hp'⟩

end

/-- A continuous homotopy fixing the endpoints preserves the integral of a closed one-form. -/
theorem homotopy_invariance : homotopy_invarianceType.{u} := by
  intro n k M _ S C B ω hclosed γ η a b c d hγ hη hH
  obtain ⟨H, hH, h0, h1, hs0, hs1⟩ := hH
  exact SmoothManifolds.LocalPrimitiveHomotopy.homotopy_invariance S
    (PathIntegrals.covector S ω.field) (local_covector_potentials ω hclosed)
    γ η a b c d hγ.1 hη.1 hγ hη H hH h0 h1 hs0 hs1

private theorem loop_homotopic_to_singleton {M : Type u} [TopologicalSpace M]
    [SimplyConnectedSpace M] (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hloop : γ a = γ b) :
    EndpointHomotopic γ γ a b a a := by
  let δ : Path (γ a) (γ b) :=
    { toFun := fun t => γ (a + (b - a) * t.val)
      continuous_toFun := hγ.comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) (by
          intro t
          refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) t.property.1), ?_⟩
          have h := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr hab)
          linarith)
      source' := by simp
      target' := by simp }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (δ.cast rfl hloop) (Path.refl (γ a))
  refine ⟨H, H.continuous, fun s => H.map_zero_left s, ?_, ?_, ?_⟩
  · intro s
    simp
  · intro t
    exact Path.Homotopy.source H t
  · intro t
    exact (Path.Homotopy.target H t).trans hloop

/-- Every closed smooth one-form on a simply connected manifold has a smooth primitive. -/
theorem simply_connected_exact : simply_connected_exactType.{u} := by
  intro n k M _ S C B ω hsimply hclosed
  let _ := hsimply
  apply (OneFormPeriods.exact_iff_zero_periods ω).mpr
  intro γ a b hγ hloop
  exact (homotopy_invariance ω hclosed γ γ a b a a hγ
    (SmoothManifolds.PeriodCriterion.piecewiseSmoothOn_singleton S γ a)
    (loop_homotopic_to_singleton γ a b hγ.1 hγ.2.1 hloop)).trans
    (PathIntegrals.integral_same S ω.field γ a)

end Geo06.OneFormPathHomotopy
