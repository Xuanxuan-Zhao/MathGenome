import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometrySmoothAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryOrbitCharts
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold Bundle Topology
open Set Filter Topology
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.FrameInterpolation
open Specs.GeoEleven.IsometryFrames Specs.GeoEleven.IsometryFrameTopology
open Specs.GeoEleven.IsometrySmoothAction

namespace GeoEleven

noncomputable section

section Transport

variable {A X Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace A Y]

private abbrev pullbackCharts (e : X ≃ₜ Y) : ChartedSpace A X where
  atlas := e.transOpenPartialHomeomorph '' atlas A Y
  chartAt x := e.transOpenPartialHomeomorph (chartAt A (e x))
  mem_chart_source x := mem_chart_source A (e x)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas A (e x))

private theorem pullbackManifold [IsManifold 𝓘(ℝ, A) ∞ Y] (e : X ≃ₜ Y) :
    letI := pullbackCharts (A := A) e
    IsManifold 𝓘(ℝ, A) ∞ X := by
  letI := pullbackCharts (A := A) e
  apply IsManifold.mk' (gr := ⟨?_⟩)
  rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
  simpa only [Homeomorph.transOpenPartialHomeomorph_symm_trans] using
    (HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, A)) hc hd)

private def pullbackDiffeomorph (e : X ≃ₜ Y) :
    letI := pullbackCharts (A := A) e
    Diffeomorph 𝓘(ℝ, A) 𝓘(ℝ, A) X Y ∞ := by
  letI := pullbackCharts (A := A) e
  have coord (y : Y) :
      ContDiffWithinAt ℝ ∞ ((chartAt A y) ∘ (chartAt A y).symm)
        (range (𝓘(ℝ, A))) (chartAt A y y) := by
    have hid := (contMDiffAt_iff.mp
      (contMDiffAt_id : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ id y)).2
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, id_eq] using hid
  refine { e.toEquiv with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · intro x
    refine contMDiffAt_iff.mpr ⟨e.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun a => chartAt A (e x) (e (e.symm ((chartAt A (e x)).symm a))))
      (range (𝓘(ℝ, A))) (chartAt A (e x) (e x))
    simpa only [Function.comp_def, e.apply_symm_apply] using coord (e x)
  · intro y
    refine contMDiffAt_iff.mpr ⟨e.symm.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun a => chartAt A (e (e.symm y)) (e (e.symm ((chartAt A y).symm a))))
      (range (𝓘(ℝ, A))) (chartAt A y y)
    simpa only [Function.comp_def, e.apply_symm_apply] using coord y

end Transport

section Action

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)} {h : IsOpen (frameSet E M)}

local notation "IE" => 𝓘(ℝ, E)
local notation "IF" => frameModel E
local notation "Iso" => isometryGroup g
local notation "D" => (E × (E →L[ℝ] E))

open private frameJet_one frameJet_mul frameJetDiffeomorph from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryOrbitCharts in
private theorem smoothEvaluationAndMultiplication
    (u : frameOpen h) {A B : Submodule ℝ D}
    [c : ChartedSpace A (range (frameJet (g := g) u))]
    [hOrbit : IsManifold 𝓘(ℝ, A) ∞ (range (frameJet (g := g) u))]
    (hc : letI : ChartedSpace D (frameOpen h) :=
            inferInstanceAs (ChartedSpace (ModelProd E (E →L[ℝ] E)) (frameOpen h))
          IsSliceAtlas (E := D) B (range (frameJet (g := g) u)) c)
    (hincl : ContMDiff 𝓘(ℝ, A) IF ∞
      (Subtype.val : range (frameJet (g := g) u) → frameOpen h))
    [ChartedSpace A Iso] [IsManifold 𝓘(ℝ, A) ∞ Iso]
    (j : Diffeomorph 𝓘(ℝ, A) 𝓘(ℝ, A) Iso (range (frameJet (g := g) u)) ∞)
    (hj : ∀ f : Iso, (j f).val = frameJet u f) :
    ContMDiff (𝓘(ℝ, A).prod IE) IE ∞ (fun p : Iso × M => p.1.val p.2) ∧
    ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, A)) 𝓘(ℝ, A) ∞ (fun p : Iso × Iso => p.1 * p.2) := by
  obtain ⟨hMF, hTF, hSF, hD⟩ := FrameCharts.frameGeometry h
  letI := hTF
  letI := hSF
  letI := hD
  letI : ChartedSpace D (frameOpen h) :=
    inferInstanceAs (ChartedSpace (ModelProd E (E →L[ℝ] E)) (frameOpen h))
  letI : IsManifold 𝓘(ℝ, D) ∞ (frameOpen h) := by
    rw [modelWithCornersSelf_prod]
    exact hMF
  have hT : T2Space Iso := (j.toHomeomorph.isEmbedding).t2Space
  have hS : SecondCountableTopology Iso := (j.toHomeomorph.isEmbedding).secondCountableTopology
  letI := hT
  letI := hS
  have factor := @embeddedSliceFactor D A B (frameOpen h)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (range (frameJet (g := g) u)) c hOrbit hc
  have jetSmooth : ContMDiff 𝓘(ℝ, A) IF ∞ (frameJet (g := g) u) := by
    rw [← (funext hj : (Subtype.val ∘ j) = frameJet u)]
    exact hincl.comp j.contMDiff
  have leftSmooth (f : Iso) : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ (fun k : Iso => f * k) := by
    intro k
    have hLift : ContMDiff 𝓘(ℝ, A) IF ∞ (Subtype.val ∘ fun l : Iso => j (f * l)) := by
      have heq : (Subtype.val ∘ fun l : Iso => j (f * l)) =
          (fun v => frameJet v f) ∘ frameJet u := by
        funext l
        exact (hj (f * l)).trans (frameJet_mul u f l)
      rw [heq]
      exact (frameJetDiffeomorph f).contMDiff.comp jetSmooth
    have hOrb := factor (F := A) (fun l : Iso => j (f * l)) k
      (by simpa only [modelWithCornersSelf_prod] using hLift.contMDiffAt)
    simpa only [Function.comp_def, j.symm_apply_apply] using
      j.symm.contMDiff.contMDiffAt.comp k hOrb
  let ev : Iso × M → M := fun p => p.1.val p.2
  have evAtOne (x : M) : ContMDiffAt (𝓘(ℝ, A).prod IE) IE ∞ ev (1, x) := by
    obtain ⟨U, V, Φ, hU, h1, hV, hx, hΦ, _⟩ :=
      FrameInterpolation.localInterpolation g h u x
    let ψ : Iso × M → frameOpen h × M := fun p => (frameJet u p.1, p.2)
    have hψ : ContMDiff (𝓘(ℝ, A).prod IE) (ModelWithCorners.prod IF IE) ∞ ψ :=
      (jetSmooth.comp contMDiff_fst).prodMk contMDiff_snd
    have hmem : ψ (1, x) ∈ U ×ˢ V := ⟨by simpa only [ψ, frameJet_one] using h1, hx⟩
    have hLoc := ((hΦ.1 _ hmem).contMDiffAt ((hU.prod hV).mem_nhds hmem)).comp
      (1, x) hψ.contMDiffAt
    apply hLoc.congr_of_eventuallyEq
    filter_upwards [hψ.continuous.continuousAt.eventually_mem ((hU.prod hV).mem_nhds hmem)] with p hp
    exact (hΦ.2.2 p.1 (frameJet u p.1) rfl hp.1 p.2 hp.2).symm
  have evSmooth : ContMDiff (𝓘(ℝ, A).prod IE) IE ∞ ev := by
    intro p
    let ψ : Iso × M → Iso × M := fun q => (p.1⁻¹ * q.1, q.2)
    have hψ : ContMDiff (𝓘(ℝ, A).prod IE) (𝓘(ℝ, A).prod IE) ∞ ψ :=
      ((leftSmooth p.1⁻¹).comp contMDiff_fst).prodMk contMDiff_snd
    have hp : ψ p = (1, p.2) := by simp [ψ]
    have hb : ContMDiffAt (𝓘(ℝ, A).prod IE) IE ∞ ev (ψ p) := hp ▸ evAtOne p.2
    have hloc := hb.comp p hψ.contMDiffAt
    have heq : ((p.1.val : M → M) ∘ ev ∘ ψ) = ev := by
      funext q
      change (p.1 * (p.1⁻¹ * q.1)).val q.2 = q.1.val q.2
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [← heq]
    exact p.1.val.contMDiff.contMDiffAt.comp p hloc
  let U : TopologicalSpace.Opens (Iso × M) := ⊤
  have hi (q : Iso × M) (_ : q ∈ U) :
      (mfderiv IE IE (fun x => ev (q.1, x)) q.2).IsInvertible :=
    q.1.val.isInvertible_mfderiv (by simp)
  let liftInclusion (p : Iso × frameOpen h) : familyDomain h U := ⟨p, by trivial⟩
  have hLiftInclusion : ContMDiff (𝓘(ℝ, A).prod IF) (𝓘(ℝ, A).prod IF) ∞ liftInclusion :=
    (ContMDiff.subtypeVal_comp_iff (familyDomain h U) liftInclusion).mp contMDiff_id
  have liftSmooth : ContMDiff (𝓘(ℝ, A).prod IF) IF ∞
      (fun p : Iso × frameOpen h => frameJet p.2 p.1) :=
    (FrameCharts.familyLift_smooth h U ev hi evSmooth.contMDiffOn).comp hLiftInclusion
  have mulJetSmooth : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, A)) IF ∞
      (Subtype.val ∘ fun p : Iso × Iso => j (p.1 * p.2)) := by
    have heq : (Subtype.val ∘ fun p : Iso × Iso => j (p.1 * p.2)) =
        (fun p : Iso × frameOpen h => frameJet p.2 p.1) ∘
          (fun p : Iso × Iso => (p.1, frameJet u p.2)) := by
      funext p
      exact (hj (p.1 * p.2)).trans (frameJet_mul u p.1 p.2)
    rw [heq]
    exact liftSmooth.comp (contMDiff_fst.prodMk (jetSmooth.comp contMDiff_snd))
  refine ⟨evSmooth, fun p => ?_⟩
  letI : ChartedSpace (A × A) (Iso × Iso) :=
    inferInstanceAs (ChartedSpace (ModelProd A A) (Iso × Iso))
  letI : IsManifold 𝓘(ℝ, A × A) ∞ (Iso × Iso) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, A)) (I' := 𝓘(ℝ, A)) Iso Iso
  have horb := factor (F := A × A) (fun q : Iso × Iso => j (q.1 * q.2)) p
    (by simpa only [modelWithCornersSelf_prod] using mulJetSmooth.contMDiffAt)
  simpa only [modelWithCornersSelf_prod, Function.comp_def, j.symm_apply_apply] using
    j.symm.contMDiff.contMDiffAt.comp p horb

end Action

/-- The compact-open isometry group inherits its smooth structure from the
frame orbit. In this structure both evaluation and composition are smooth. -/
theorem isometrySmoothAction : isometrySmoothActionType := by
  intro E M _ _ _ _ _ _ _ _ _ g hg h u Iso O
  obtain ⟨_, hT, hS, _⟩ := FrameCharts.frameGeometry h
  letI := hT
  letI := hS
  let emb := IsometryFrameTopology.embedding (g := g) u
  let e := emb.toHomeomorph
  obtain ⟨A, B, c, _, hc, hMO, hInc⟩ :=
    IsometryOrbitCharts.embeddedOrbit g hg u (KillingVelocities.killingSubmodule g)
      (KillingVelocities.velocityLinearMap u)
  letI := c
  letI := hMO
  let cIso := pullbackCharts (A := A) e
  letI := cIso
  let hm := pullbackManifold (A := A) e
  letI := hm
  let j := pullbackDiffeomorph (A := A) e
  have hj (f : Iso) : (j f).val = frameJet u f := rfl
  obtain ⟨heval, hmul⟩ := smoothEvaluationAndMultiplication u hc hInc.1.1 j hj
  exact ⟨A, B, c, cIso, isometryGroupInstance, hc, hMO, hm,
    emb.t2Space, emb.secondCountableTopology, isometryGroup_val_one,
    isometryGroup_val_mul, isometryGroup_val_inv, ⟨j, hj⟩, heval, hmul⟩

end

end GeoEleven
