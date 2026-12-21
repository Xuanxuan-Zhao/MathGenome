import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.TransvectionAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.TransvectionJets
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryLieGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.AutomaticSmoothness
import Batteries.Tactic.OpenPrivate

open Set Filter Bundle
open scoped ContDiff Manifold Topology Bundle

namespace GeoEleven.TransvectionAction

open Specs.GeoEleven.TransvectionAction
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.ComponentGeneration
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.GlobalSymmetryDefs Specs.GeoEleven.IsometryFrames
open Specs.GeoEleven.IsometryFrameTopology Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.ParallelTransport

open private hom_coordinates from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameCharts
open private geodesic_smooth from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.TransvectionJets
open private transport_eq_of_parallel from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GeodesicNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle I M
local notation "Metric" => RiemannianMetricData (M := M) I
local notation "Conn" => AffineConnectionValue (M := M) I

/-- Continuity in operator norm can be tested on the vectors of a finite basis. -/
private theorem continuousAt_of_basis {X : Type*} [TopologicalSpace X]
    {x : X} {L : X → E →L[ℝ] E}
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (h : ∀ i, ContinuousAt (fun y => L y (b i)) x) : ContinuousAt L x := by
  classical
  have he : (fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ E E
      (b.coord i).toContinuousLinearMap (L y (b i))) = L := by
    funext y
    ext v
    rw [sum_apply]
    change ∑ i, b.coord i v • L y (b i) = L y v
    calc
      ∑ i, b.coord i v • L y (b i) = L y (∑ i, b.coord i v • b i) := by
        rw [map_sum]
        simp only [map_smul]
      _ = L y v := congrArg (L y) (b.sum_repr v)
  rw [← he]
  exact tendsto_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ E E (b.coord i).toContinuousLinearMap).continuous.continuousAt.comp (h i))

/-- Following a fixed frame by parallel transport gives a continuous path in
the frame bundle, so the isometry path is continuous in the compact-open topology. -/
private theorem continuous_transvection {g : Metric} {C : Conn}
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (τ : ℝ → isometryGroupValue g)
    (hshift : ∀ t r, (τ t).val (γ r) = γ (r + t))
    (htransport : ∀ t (v : TangentSpace I (γ 0)),
      (show E from mfderiv I I (τ t).val (γ 0) v) =
        transportValue C γ univ ⟨0, mem_univ _⟩ ⟨0 + t, mem_univ _⟩ v) :
    letI := isometryCompactOpenTopologyValue g
    Continuous τ := by
  letI := isometryCompactOpenTopologyValue g
  let h := GeoEleven.FrameCharts.frameSet_isOpen (E := E) (M := M)
  let u : frameOpen h := ⟨⟨γ 0, ContinuousLinearMap.id ℝ E⟩,
    ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩⟩
  have hj := (GeoEleven.isometryFrameEmbedding g h u).1
  apply hj.isInducing.continuous_iff.mpr
  let L (t : ℝ) : E →L[ℝ] E := mfderiv I I (τ t).val (γ 0)
  have hbase (t : ℝ) : (τ t).val (γ 0) = γ t := by simpa only [zero_add] using hshift t 0
  let F (t : ℝ) : FrameHom E M := ⟨γ t, L t⟩
  have hF (t : ℝ) : F t = (frameJet u (τ t)).val := by
    change F t = ⟨(τ t).val (γ 0), (L t).comp (ContinuousLinearMap.id ℝ E)⟩
    rw [hbase, ContinuousLinearMap.comp_id]
  change Continuous (fun t => frameJet u (τ t))
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun t => (frameJet u (τ t)).val)
  simp_rw [← hF]
  rw [continuous_iff_continuousAt]
  intro t
  rw [continuousAt_hom_bundle]
  refine ⟨hγ.continuous.continuousAt, ?_⟩
  change ContinuousAt (fun r => ContinuousLinearMap.inCoordinates E (Bundle.Trivial M E)
    E (TangentSpace I : M → Type _) (γ t) (γ r) (γ t) (γ r) (L r)) t
  simp only [hom_coordinates]
  let b := Module.finBasis ℝ E
  apply continuousAt_of_basis b
  intro i
  obtain ⟨W, hW, hv, _⟩ := GeoEleven.ParallelTransport.existsUnique C γ univ
    isOpen_univ ordConnected_univ hγ.contMDiffOn ⟨0, mem_univ _⟩ (b i)
  have hcol (r : ℝ) : L r (b i) = W r := by
    have hp := transport_eq_of_parallel isOpen_univ ordConnected_univ hγ.contMDiffOn
      hW (⟨0, mem_univ _⟩ : (univ : Set ℝ)) (⟨0 + r, mem_univ _⟩ : (univ : Set ℝ))
    change W 0 = b i at hv
    change transportValue C γ univ ⟨0, mem_univ _⟩ ⟨0 + r, mem_univ _⟩ (W 0) = W (0 + r) at hp
    rw [hv] at hp
    exact (htransport r (b i)).trans (hp.trans (congrArg (fun q => (show E from W q)) (zero_add r)))
  have hw : Continuous (fun r => (⟨γ r, W r⟩ : TM)) :=
    (contMDiffOn_univ.mp (GeoEleven.ParallelTransport.smooth C γ univ W isOpen_univ
      hγ.contMDiffOn hW)).continuous
  have hcoords := ((FiberBundle.continuousAt_totalSpace E
    (fun r => (⟨γ r, W r⟩ : TM))).mp (hw.continuousAt (x := t))).2
  refine hcoords.congr_of_eventuallyEq ?_
  let e := trivializationAt E (TangentSpace I : M → Type _) (γ t)
  have hnear : ∀ᶠ r in 𝓝 t, γ r ∈ e.baseSet :=
    hγ.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
  filter_upwards [hnear] with r hr
  change (e.continuousLinearMapAt ℝ (γ r)) (L r (b i)) = (e ⟨γ r, W r⟩).2
  rw [hcol, Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hr]

/-- The additive parameter group can be used with the multiplicative
continuous homomorphism theorem. -/
private theorem smooth_real_hom {A K : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace A K] [IsManifold 𝓘(ℝ, A) ∞ K] [LieGroup 𝓘(ℝ, A) ∞ K]
    {f : ℝ → K} (h0 : f 0 = 1) (hmul : ∀ t u, f (t + u) = f t * f u)
    (hf : Continuous f) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, A) ∞ f := by
  let : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  let : SecondCountableTopology (Multiplicative ℝ) := inferInstanceAs (SecondCountableTopology ℝ)
  letI : ChartedSpace ℝ (Multiplicative ℝ) := inferInstanceAs (ChartedSpace ℝ ℝ)
  let : IsManifold 𝓘(ℝ) ∞ (Multiplicative ℝ) := inferInstanceAs (IsManifold 𝓘(ℝ) ∞ ℝ)
  let : ContMDiffMul 𝓘(ℝ) ∞ (Multiplicative ℝ) := ⟨by
    change ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ => p.1 + p.2)
    exact contMDiff_add 𝓘(ℝ) ∞⟩
  let : LieGroup 𝓘(ℝ) ∞ (Multiplicative ℝ) := ⟨by
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => -t)
    exact contMDiff_neg 𝓘(ℝ) ∞⟩
  let F : Multiplicative ℝ →* K :=
    { toFun := fun t => f (Multiplicative.toAdd t)
      map_one' := h0
      map_mul' := hmul }
  exact GeoEleven.continuousHomomorphism_smooth (G := Multiplicative ℝ) (E := ℝ) F hf

theorem transvectionAction : transvectionActionType := by
  classical
  intro E M _ _ _ _ _ _ _ _ _ g hsymmetric
  let Iso := isometryGroupValue g
  letI : TopologicalSpace Iso := isometryCompactOpenTopologyValue g
  have hcomplete := SymmetricComplete.complete hsymmetric
  obtain ⟨A, charts, ops, hA, hM, hT, hSc, hone, hmul, hinv, hLie, heval⟩ :=
    GeoEleven.isometryLieGroup g hcomplete
  letI := charts
  letI := ops
  letI := hA
  letI := hM
  letI := hT
  letI := hSc
  letI := hLie
  let G := component A Iso
  have ho : IsOpen (G : Set Iso) := GeoEleven.identityComponent_isOpen (E := A)
  let U : TopologicalSpace.Opens Iso := ⟨G, ho⟩
  letI : ChartedSpace A G := U.instChartedSpace
  obtain ⟨⟨_, hGLie⟩, hsub⟩ := GeoEleven.identityComponent_openLieGroup (E := A) (G := Iso) ho
  have hfamily (s : M → Iso) (hs : ∀ p, IsPointSymmetryValue g p (s p))
      {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)} (hC : IsLeviCivitaValue g C)
      {γ : ℝ → M} {V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)} (hγ : IsGeodesicOnValue C γ V univ) :
      ∃ τ : ℝ → G,
        τ 0 = 1 ∧ (∀ t u, τ (t + u) = τ t * τ u) ∧
        ContMDiff 𝓘(ℝ) 𝓘(ℝ, A) ∞ τ ∧
        (∀ t, (τ t).val.val = (s (γ 0)).val.trans (s (γ (t / 2))).val) ∧
        (∀ t r, (τ t).val.val (γ r) = γ (r + t)) ∧
        ∀ (t r : ℝ) (v : TangentSpace 𝓘(ℝ, E) (γ r)),
          (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (τ t).val.val (γ r) v) =
            transportValue C γ univ ⟨r, mem_univ _⟩ ⟨r + t, mem_univ _⟩ v := by
    obtain ⟨τ, hval, hshift, htransport, hzero, hadd⟩ :=
      TransvectionJets.transvectionJets hC s hs hγ
    have hc : Continuous τ := continuous_transvection (geodesic_smooth hγ) τ hshift
      (fun t v => htransport t 0 v)
    have h0 : τ 0 = (1 : Iso) := Subtype.ext (hzero.trans hone.symm)
    have hm (t u : ℝ) : τ (t + u) = τ t * τ u :=
      Subtype.ext ((hadd t u).trans (hmul _ _).symm)
    have hmem (t : ℝ) : τ t ∈ G := by
      change τ t ∈ connectedComponent (1 : Iso)
      rw [← h0]
      apply hc.image_connectedComponent_subset 0
      exact ⟨t, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, rfl⟩
    let σ : ℝ → G := fun t => ⟨τ t, hmem t⟩
    have hsmooth := smooth_real_hom (A := A) (K := Iso) h0 hm hc
    have hsmooth' : ContMDiff 𝓘(ℝ) 𝓘(ℝ, A) ∞ σ :=
      (ContMDiff.subtypeVal_comp_iff U σ).mp hsmooth
    exact ⟨σ, Subtype.ext h0, fun t u => Subtype.ext (hm t u), hsmooth',
      hval, hshift, htransport⟩
  refine ⟨A, charts, ops, hLie, ho, hA, hM, hT, hSc, hGLie, hone, hmul, hinv, heval,
    heval.comp ((hsub.comp contMDiff_fst).prodMk contMDiff_snd), ?_, @hfamily⟩
  intro p q
  by_cases hpq : p = q
  · exact ⟨1, by change (1 : Iso).val p = q; rw [hone]; exact hpq⟩
  choose s hs using hsymmetric
  obtain ⟨C, hC, _⟩ := GeoEleven.LeviCivitaBasic.existsUnique g
  obtain ⟨γ, V, hγ, hstart, hend, _, _, _⟩ :=
    GeoEleven.HopfRinow.minimizingGeodesic g C hC hcomplete p q
  obtain ⟨τ, _, _, _, _, hshift, _⟩ := hfamily s hs hC hγ
  exact ⟨τ 1, by simpa only [hstart, zero_add, hend] using hshift 1 0⟩

end
end GeoEleven.TransvectionAction
