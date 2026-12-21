import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometryOrbitCharts
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameLimitDirections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryFrameTopology
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.EmbeddedCharts
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold Bundle Topology
open Set Filter ContinuousLinearMap
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.FrameInterpolation
open Specs.GeoEleven.IsometryFrames Specs.GeoEleven.IsometryFrameTopology
open Specs.GeoEleven.KillingVelocities Specs.GeoEleven.IsometryOrbitCharts

namespace GeoEleven.IsometryOrbitCharts

noncomputable section

/-- A transverse plane has no nontrivial orbit secants arbitrarily near the center
if every normalized limit of orbit secants lies in a complementary subspace. -/
private theorem transverseIsolation {D N : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace N] [FirstCountableTopology N]
    (κ : OpenPartialHomeomorph N D) (u : N) (hu : u ∈ κ.source) (O : Set N)
    (A K : Submodule ℝ D) (hAK : Disjoint A K)
    (hlimit : ∀ (v : ℕ → N) (w : D), (∀ i, v i ∈ O) →
      Tendsto v atTop (𝓝 u) →
      (∀ i, 0 < ‖κ (v i) - κ u‖) →
      Tendsto (fun i => ‖κ (v i) - κ u‖⁻¹ • (κ (v i) - κ u)) atTop (𝓝 w) →
      w ∈ A) :
    ∃ U : Set N, IsOpen U ∧ u ∈ U ∧
      ∀ v ∈ U, v ∈ O → κ v - κ u ∈ K → v = u := by
  let bad := {v ∈ κ.source | v ∈ O ∧ κ v - κ u ∈ K ∧ v ≠ u}
  have hnot : u ∉ closure bad := by
    intro hx
    obtain ⟨v, hv, hvu⟩ := mem_closure_iff_seq_limit.mp hx
    let d := fun i => κ (v i) - κ u
    have hd (i : ℕ) : d i ≠ 0 := by
      intro he
      exact (hv i).2.2.2 (κ.injOn (hv i).1 hu (sub_eq_zero.mp he))
    let n := fun i => ‖d i‖⁻¹ • d i
    let C : Set D := Metric.sphere 0 1 ∩ K
    have hn (i : ℕ) : n i ∈ C :=
      ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (hd i)),
        K.smul_mem _ (hv i).2.2.1⟩
    letI : ProperSpace D := FiniteDimensional.proper ℝ D
    have hC : IsCompact C :=
      (isCompact_sphere (0 : D) 1).inter_right K.closed_of_finiteDimensional
    obtain ⟨w, hw, φ, hφ, hconv⟩ := hC.isSeqCompact hn
    have hwA : w ∈ A := hlimit (v ∘ φ) w (fun i => (hv (φ i)).2.1)
      (hvu.comp hφ.tendsto_atTop) (fun i => norm_pos_iff.mpr (hd (φ i))) hconv
    have hw0 : w = 0 := (Submodule.disjoint_def.mp hAK) w hwA hw.2
    have hn1 := mem_sphere_zero_iff_norm.mp hw.1
    simp [hw0] at hn1
  refine ⟨κ.source ∩ (closure bad)ᶜ, κ.open_source.inter isClosed_closure.isOpen_compl,
    ⟨hu, hnot⟩, ?_⟩
  intro v hv hO hK
  by_contra hne
  exact hv.2 (subset_closure ⟨hv.1, hO, hK, hne⟩)


section FrameAction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)} {h : IsOpen (frameSet E M)}

local notation "Base" => 𝓘(ℝ, E)
local notation "B" => frameModel E
local notation "R" => 𝓘(ℝ, ℝ)
local notation "D" => (E × (E →L[ℝ] E))
local notation "C" => 𝓘(ℝ, D)

private theorem frameJet_one (v : frameOpen h) : frameJet v (1 : isometryGroup g) = v := by
  apply Subtype.ext
  change (⟨v.val.1, (mfderiv Base Base id v.val.1).comp v.val.2⟩ : FrameHom E M) = v.val
  rw [mfderiv_id, ContinuousLinearMap.id_comp]

private theorem frameJet_mul (v : frameOpen h) (f k : isometryGroup g) :
    frameJet v (f * k) = frameJet (frameJet v k) f := by
  exact FrameCharts.pushFrame_comp h k.val f.val v
    (k.val.contMDiff.mdifferentiableAt (by simp))
    (f.val.contMDiff.mdifferentiableAt (by simp)) _ _ _

private theorem frameJet_mem_orbit_iff (u v : frameOpen h) (f : isometryGroup g) :
    frameJet v f ∈ range (frameJet (g := g) u) ↔ v ∈ range (frameJet (g := g) u) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨f⁻¹ * k, ?_⟩
    rw [frameJet_mul, hk, ← frameJet_mul, inv_mul_cancel, frameJet_one]
  · rintro ⟨k, rfl⟩
    exact ⟨f * k, frameJet_mul u f k⟩

private def frameJetDiffeomorph (f : isometryGroup g) :
    Diffeomorph B B (frameOpen h) (frameOpen h) ∞ where
  toFun v := frameJet v f
  invFun v := frameJet v f⁻¹
  left_inv v := by
    change frameJet (frameJet v f) f⁻¹ = v
    rw [← frameJet_mul, inv_mul_cancel, frameJet_one]
  right_inv v := by
    change frameJet (frameJet v f⁻¹) f = v
    rw [← frameJet_mul, mul_inv_cancel, frameJet_one]
  contMDiff_toFun := (FrameCharts.diffeomorphLift_smooth h f.val (fun _ => f.val.isInvertible_mfderiv (by simp))).1
  contMDiff_invFun := (FrameCharts.diffeomorphLift_smooth h (f⁻¹).val (fun _ => (f⁻¹).val.isInvertible_mfderiv (by simp))).1

private theorem smoothLiftedFamily (φ : ℝ → isometryGroup g)
    (hφ : ContMDiff (ModelWithCorners.prod R Base) Base ∞ (fun p : ℝ × M => (φ p.1).val p.2)) :
    ContMDiff (ModelWithCorners.prod R B) B ∞ (fun p : ℝ × frameOpen h => frameJet p.2 (φ p.1)) := by
  let U : TopologicalSpace.Opens (ℝ × M) := ⊤
  let f : ℝ × M → M := fun p => (φ p.1).val p.2
  have hi (q : ℝ × M) (_ : q ∈ U) :
      (mfderiv Base Base (fun x => f (q.1, x)) q.2).IsInvertible :=
    (φ q.1).val.isInvertible_mfderiv (by simp)
  let j (p : ℝ × frameOpen h) : familyDomain h U := ⟨p, by trivial⟩
  have hj : ContMDiff (ModelWithCorners.prod R B) (ModelWithCorners.prod R B) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff (familyDomain h U) j).mp contMDiff_id
  exact (FrameCharts.familyLift_smooth h U f hi hφ.contMDiffOn).comp hj

open private liftedFlow_val from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.KillingVelocities in
private theorem frameJet_eq_liftedFlow (u : frameOpen h) (φ : ℝ → isometryGroup g) :
    (fun t => frameJet u (φ t)) = liftedFlow g u φ := by
  funext t
  exact Subtype.ext (liftedFlow_val u g φ t).symm

private theorem orbit_secant_limit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (hg : Specs.GeoEleven.LengthDistance.completeDef g) (u : frameOpen h)
    (S : KillingSubmodule g) (J : VelocityLinearMap u)
    (v : ℕ → frameOpen h) (w : D)
    (hv : ∀ i, v i ∈ range (frameJet (g := g) u))
    (hvu : Tendsto v atTop (𝓝 u))
    (ha : ∀ i, 0 < ‖extChartAt B u (v i) - extChartAt B u u‖)
    (hw : Tendsto (fun i => ‖extChartAt B u (v i) - extChartAt B u u‖⁻¹ •
      (extChartAt B u (v i) - extChartAt B u u)) atTop (𝓝 w)) :
    w ∈ (show Submodule ℝ D from S.val.map J.val) := by
  choose f hf using hv
  have hx := FrameLimitDirections.limitDirection_mem g hg u S J f v w
    (fun i => congrArg Subtype.val (hf i).symm) hvu ha hw
  have hid := mfderivWithin_range_extChartAt_symm (I := B) (x := u)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
  change mfderiv C B (extChartAt B u).symm (extChartAt B u u) w ∈ _ at hx
  rw [hid] at hx
  exact hx

end FrameAction


section ComposeFamilies

variable {P N D H ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  {I : ModelWithCorners ℝ D H}

private theorem composeFamilies
    (u : N) (O : Set N) (U : Set P) (hU : IsOpen U) (hzero : 0 ∈ U)
    (disk : P → N) (hdisk : disk 0 = u)
    (hsmooth : ContMDiffOn 𝓘(ℝ, P) I ∞ disk U)
    (L : ι → ℝ × N → N) (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (L i))
    (h0 : ∀ i x, L i (0, x) = x)
    (hO : ∀ i t x, L i (t, x) ∈ O ↔ x ∈ O)
    (b : ι → D)
    (hvel : ∀ i, mfderiv 𝓘(ℝ, ℝ) I (fun t => L i (t, u)) 0 (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from (1 : ℝ)) = b i)
    (time : ι → P →L[ℝ] ℝ) (s : Finset ι) :
    ∃ G : P → N, G 0 = u ∧ ContMDiffOn 𝓘(ℝ, P) I ∞ G U ∧
      (∀ p, G p ∈ O ↔ disk p ∈ O) ∧
      (∀ v : P, (show D from mfderiv 𝓘(ℝ, P) I G 0 v) =
        (show D from mfderiv 𝓘(ℝ, P) I disk 0 v) + ∑ i ∈ s, time i v • b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨disk, hdisk, hsmooth, fun _ => Iff.rfl, by intro v; rw [Finset.sum_empty, add_zero]⟩
  | @insert i s hi ih =>
    obtain ⟨G, hG0, hGs, hGO, hGD⟩ := ih
    let Q := fun p => (time i p, G p)
    have hQs : ContMDiffOn 𝓘(ℝ, P) (𝓘(ℝ, ℝ).prod I) ∞ Q U :=
      (time i).contMDiffOn.prodMk hGs
    have hQ0 : Q 0 = (0, u) := by simp [Q, hG0]
    have hQD := (hQs.contMDiffAt (hU.mem_nhds hzero)).mdifferentiableAt (by simp)
    have hLD := (hs i (0, u)).mdifferentiableAt (by simp)
    refine ⟨L i ∘ Q, by simp [hQ0, h0], (hs i).comp_contMDiffOn hQs,
      fun p => (hO i (time i p) (G p)).trans (hGO p), ?_⟩
    intro v
    erw [mfderiv_comp_apply_of_eq (0 : P) hLD hQD hQ0 v, mfderiv_prod_eq_add_apply hLD]
    have hGd := (hGs.contMDiffAt (hU.mem_nhds hzero)).mdifferentiableAt (by simp)
    have htDiff : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, ℝ) (time i) 0 :=
      ((time i).contMDiffAt (n := ∞)).mdifferentiableAt (by simp)
    erw [show mfderiv 𝓘(ℝ, P) (𝓘(ℝ, ℝ).prod I) Q 0 =
      (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, ℝ) (time i) 0).prod (mfderiv 𝓘(ℝ, P) I G 0)
      from htDiff.mfderiv_prod hGd]
    erw [show (fun x => L i (0, x)) = id from funext (h0 i), mfderiv_id,
      ContinuousLinearMap.prod_apply, mfderiv_eq_fderiv]
    let T := mfderiv 𝓘(ℝ, ℝ) I (fun t => L i (t, u)) 0
    change (show D from T (fderiv ℝ (time i) 0 v)) +
      (show D from mfderiv 𝓘(ℝ, P) I G 0 v) = _
    rw [(time i).fderiv, hGD, Finset.sum_insert hi]
    have ht : (show D from T (time i v)) = time i v • b i := by
      have hmap := T.map_smul (time i v) (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from (1 : ℝ))
      change T (time i v * 1) = (time i v) • T (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from (1 : ℝ)) at hmap
      have hmul : (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from (time i v * 1)) =
          (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from time i v) := by
        change (time i v) * 1 = time i v
        exact mul_one _
      exact ((congrArg T hmul).symm.trans hmap).trans (congrArg (fun z : D => time i v • z) (hvel i))
    rw [ht]
    abel

end ComposeFamilies


section SliceConstruction

variable {D N H A K : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  {I : ModelWithCorners ℝ D H} [I.Boundaryless] [IsManifold I ∞ N]

private def smoothExtChart (u : N) : PartialDiffeomorph I 𝓘(ℝ, D) N D ∞ where
  toPartialEquiv := extChartAt I u
  open_source := isOpen_extChartAt_source _
  open_target := isOpen_extChartAt_target _
  contMDiffOn_toFun := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm u

open private modelLocalInverse from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse in
private theorem sliceFromLocalProduct (u : N) (O : Set N)
    (U : Set (A × K)) (hU : IsOpen U) (h0 : 0 ∈ U)
    (G : A × K → N) (hG0 : G 0 = u)
    (hG : ContMDiffOn 𝓘(ℝ, A × K) I ∞ G U)
    (hD : Function.Bijective (mfderiv 𝓘(ℝ, A × K) I G 0))
    (hO : ∀ p ∈ U, G p ∈ O ↔ p.2 = 0) :
    ∃ a : PartialDiffeomorph I 𝓘(ℝ, A × K) N (A × K) ∞,
      u ∈ a.source ∧ ∀ v ∈ a.source, v ∈ O ↔ (a v).2 = 0 := by
  let c : PartialDiffeomorph I 𝓘(ℝ, D) N D ∞ := smoothExtChart u
  have huc : u ∈ c.source := mem_extChartAt_source (I := I) u
  let W := U ∩ G ⁻¹' c.source
  have hW : IsOpen W := hG.continuousOn.isOpen_inter_preimage hU c.open_source
  have hW0 : 0 ∈ W := ⟨h0, show G 0 ∈ c.source by rwa [hG0]⟩
  have hs : ContMDiffOn 𝓘(ℝ, A × K) 𝓘(ℝ, D) ∞ (c ∘ G) W :=
    c.contMDiffOn.comp (hG.mono inter_subset_left) inter_subset_right
  have hdG := (hG.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp)
  have hd : Function.Bijective (fderiv ℝ (c ∘ G) 0) := by
    rw [← show mfderiv 𝓘(ℝ, A × K) 𝓘(ℝ, D) (c ∘ G) 0 = fderiv ℝ (c ∘ G) 0 by
      ext v
      rw [mfderiv_eq_fderiv]
      rfl, mfderiv_comp_of_eq (c.mdifferentiableAt (by simp) huc) hdG hG0]
    have hc : IsLocalDiffeomorphAt I 𝓘(ℝ, D) ∞ c (G 0) :=
      ⟨c, by rwa [hG0], Set.eqOn_refl _ _⟩
    exact (hc.isInvertible_mfderiv (by simp)).bijective.comp hD
  obtain ⟨j, hj0, hjW, hj, hjs⟩ := modelLocalInverse hW hW0 hs.contDiffOn hd
  let d : PartialDiffeomorph 𝓘(ℝ, A × K) 𝓘(ℝ, D) (A × K) D ∞ :=
    { toPartialEquiv := j.toPartialEquiv
      open_source := j.open_source
      open_target := j.open_target
      contMDiffOn_toFun := by
        change ContMDiffOn _ _ _ (j : A × K → D) j.source
        rw [hj]
        exact hs.mono hjW
      contMDiffOn_invFun := hjs.contMDiffOn }
  refine ⟨c.trans d.symm, ⟨huc, ?_⟩, ?_⟩
  · change c u ∈ j.target
    have hx := j.map_source hj0
    rwa [hj, Function.comp_apply, hG0] at hx
  · intro v hv
    have hc : v ∈ c.source := hv.1
    have hct : c v ∈ j.target := hv.2
    let p := j.symm (c v)
    have hp := j.map_target hct
    have hpc : G p ∈ c.source := (hjW hp).2
    have hpv : G p = v := c.toPartialEquiv.injOn hpc hc (by
      have he := j.right_inv hct
      change j p = c v at he
      rwa [hj] at he)
    change v ∈ O ↔ p.2 = 0
    rw [← hpv]
    exact hO p (hjW hp).1

end SliceConstruction


private theorem affine_fderiv {P D : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (L : P →L[ℝ] D) (d : D) (x : P) :
    fderiv ℝ (fun p => d + L p) x = L :=
  (L.hasFDerivAt.const_add d).fderiv

section Orbit

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)} {h : IsOpen (frameSet E M)}

local notation "Base" => 𝓘(ℝ, E)
local notation "B" => frameModel E
local notation "R" => 𝓘(ℝ, ℝ)
local notation "D" => (E × (E →L[ℝ] E))
local notation "C" => 𝓘(ℝ, D)

set_option maxHeartbeats 1000000 in
private theorem orbitChartAtBase
    (hg : Specs.GeoEleven.LengthDistance.completeDef g) (u : frameOpen h)
    (S : KillingSubmodule g) (J : VelocityLinearMap u)
    (K : Submodule ℝ D)
    (hK : IsCompl (show Submodule ℝ D from S.val.map J.val) K) :
    let A : Submodule ℝ D := S.val.map J.val
    let O := range (frameJet (g := g) u)
    ∃ a : PartialDiffeomorph B 𝓘(ℝ, A × K) (frameOpen h) (A × K) ∞,
      u ∈ a.source ∧ ∀ v ∈ a.source, v ∈ O ↔ (a v).2 = 0 := by
  intro A O
  classical
  obtain ⟨_, hT2, hSecond, _⟩ := FrameCharts.frameGeometry h
  letI := hT2
  letI := hSecond
  let c : PartialDiffeomorph B C (frameOpen h) D ∞ := smoothExtChart u
  have huc : u ∈ c.source := mem_extChartAt_source (I := B) u
  have huO : u ∈ O := ⟨1, frameJet_one u⟩
  obtain ⟨U, hU, huU, hiso⟩ := transverseIsolation c.toOpenPartialHomeomorph u huc O A K
    hK.disjoint (by
      change ∀ (v : ℕ → frameOpen h) (w : D), _
      intro v w hv ht ha hw
      exact orbit_secant_limit hg u S J v w hv ht ha hw)
  let inc : (A × K) →L[ℝ] D :=
    (K.subtypeL : K →L[ℝ] D).comp (ContinuousLinearMap.snd ℝ A K)
  let tr : A × K → D := fun p => c u + inc p
  let disk : A × K → frameOpen h := c.symm ∘ tr
  have htr0 : tr 0 = c u := by simp [tr]
  have hd0 : disk 0 = u := by
    change c.symm (tr 0) = u
    rw [htr0]
    exact c.toPartialEquiv.left_inv huc
  let T := tr ⁻¹' c.target
  have ht0 : 0 ∈ T := by
    change tr 0 ∈ c.target
    rw [htr0]
    exact c.toPartialEquiv.map_source huc
  have hinc : ContDiff ℝ ∞ (inc : A × K → D) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := A × K) (F := D) (n := ∞) inc
  have htr : ContDiff ℝ ∞ tr := (contDiff_const (c := c u)).add hinc
  have hT : IsOpen T := c.open_target.preimage htr.continuous
  have htrS : ContMDiff 𝓘(ℝ, A × K) C ∞ tr := htr.contMDiff
  have hds : ContMDiffOn 𝓘(ℝ, A × K) B ∞ disk T :=
    c.symm.contMDiffOn.comp htrS.contMDiffOn (fun _ hx => hx)
  have hV : IsOpen (T ∩ disk ⁻¹' U) :=
    hds.continuousOn.isOpen_inter_preimage hT hU
  have hv0 : (0 : A × K) ∈ T ∩ disk ⁻¹' U := ⟨ht0, show disk 0 ∈ U by rwa [hd0]⟩
  have hDiskO (p : A × K) (hp : p ∈ T ∩ disk ⁻¹' U) :
      disk p ∈ O ↔ p.2 = 0 := by
    have hct : c (disk p) = tr p := c.toPartialEquiv.right_inv hp.1
    have htrans : c (disk p) - c u = (p.2 : D) := by
      rw [hct]
      change c u + (p.2 : D) - c u = _
      abel
    constructor
    · intro hpO
      have he := hiso (disk p) hp.2 hpO (htrans.symm ▸ p.2.property)
      exact Subtype.ext (by simpa [he] using htrans.symm)
    · intro hz
      have ht : tr p = c u := by simp [tr, inc, hz]
      have hd : disk p = u := by
        change c.symm (tr p) = u
        rw [ht]
        exact c.toPartialEquiv.left_inv huc
      rwa [hd]
  have hDiskD (p : A × K) : mfderiv 𝓘(ℝ, A × K) B disk 0 p = (p.2 : D) := by
    have hcD := mfderivWithin_range_extChartAt_symm (I := B) (x := u)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hcD
    have hsm := c.symm.mdifferentiableAt (by simp) (c.toPartialEquiv.map_source huc)
    have htd := (htrS 0).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply_of_eq (0 : A × K) hsm htd htr0
      (show TangentSpace 𝓘(ℝ, A × K) (0 : A × K) from p)
    refine hcomp.trans ?_
    change mfderiv C B (extChartAt B u).symm (extChartAt B u u)
      (mfderiv 𝓘(ℝ, A × K) C tr 0 p) = _
    erw [hcD, ContinuousLinearMap.id_apply, mfderiv_eq_fderiv]
    change fderiv ℝ tr 0 p = _
    have htrD : fderiv ℝ tr (0 : A × K) = inc := affine_fderiv (P := A × K) inc (c u) (0 : A × K)
    exact congrArg (fun L : (A × K) →L[ℝ] D => L p) htrD
  let b := Module.finBasis ℝ A
  have hflow (i : Fin (Module.finrank ℝ A)) :
      ∃ φ : ℝ → isometryGroup g, φ 0 = 1 ∧
        ContMDiff (ModelWithCorners.prod R Base) Base ∞ (fun p : ℝ × M => (φ p.1).val p.2) ∧
        mfderiv R B (fun t => frameJet u (φ t)) 0 (show TangentSpace R 0 from (1 : ℝ)) = (b i : D) := by
    obtain ⟨V, hV, hJV⟩ := (b i).property
    have hKill := (S.property V).mp hV
    obtain ⟨F, φ, hF, ht, hs, hφ, hz, _⟩ :=
      KillingComplete.globalIsometricFlow_exists g hg (⇑V) hKill
    refine ⟨φ, ?_, ?_, ?_⟩
    · apply Subtype.ext
      ext x
      exact hz x
    · exact hs.congr (fun p => hφ p.1 p.2)
    · rw [frameJet_eq_liftedFlow]
      have hv := KillingVelocities.liftedFlow_hasVelocity g u V F φ ⟨hF, ht, hs, hφ⟩
      erw [hv.mfderiv]
      have he : ((1 : ℝ →L[ℝ] ℝ).smulRight (frameVelocity u V)) (1 : ℝ) =
          frameVelocity u V := by simp [ContinuousLinearMap.smulRight_apply]
      exact he.trans ((J.property V).symm.trans hJV)
  choose φ hφ0 hφs hφD using hflow
  let time (i : Fin (Module.finrank ℝ A)) :=
    ((b.coord i).toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ A K)
  obtain ⟨G, hG0, hGs, hGO, hGD⟩ := composeFamilies u O _ hV hv0 disk hd0
    (hds.mono inter_subset_left) (fun i p => frameJet p.2 (φ i p.1))
    (fun i => smoothLiftedFamily (φ i) (hφs i))
    (fun i v => by rw [hφ0, frameJet_one])
    (fun i t v => frameJet_mem_orbit_iff u v (φ i t))
    (fun i => (b i : D)) hφD time Finset.univ
  have hD : (fun p : A × K => (show D from mfderiv 𝓘(ℝ, A × K) B G 0 p)) =
      A.prodEquivOfIsCompl K hK := by
    funext p
    refine (hGD p).trans ?_
    have hder : (show D from mfderiv 𝓘(ℝ, A × K) B disk 0 p) = (p.2 : D) := hDiskD p
    erw [hder, Submodule.coe_prodEquivOfIsCompl', add_comm]
    congr 1
    have hsum := congrArg (fun a : A => (a : D)) (b.sum_repr p.1)
    have hfst : ContinuousLinearMap.fst ℝ A K p = p.1 := rfl
    simpa only [time, ContinuousLinearMap.comp_apply, hfst,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Submodule.coe_sum,
      Submodule.coe_smul] using hsum
  have hbij := hD.symm ▸ (A.prodEquivOfIsCompl K hK).bijective
  exact sliceFromLocalProduct u O _ hV hv0 G hG0 hGs hbij
    (fun p hp => (hGO p).trans (hDiskO p hp))

end Orbit

theorem embeddedOrbit : embeddedOrbitType := by
  intro E M _ _ _ _ _ _ _ _ _ g hg h u S J O
  letI : ChartedSpace (E × (E →L[ℝ] E)) (frameOpen h) :=
    inferInstanceAs (ChartedSpace (ModelProd E (E →L[ℝ] E)) (frameOpen h))
  let A : Submodule ℝ (E × (E →L[ℝ] E)) := S.val.map J.val
  obtain ⟨K, hK⟩ := A.exists_isCompl
  obtain ⟨a, hau, ha⟩ := orbitChartAtBase hg u S J K hK
  obtain ⟨_, hT2, hSecond, _⟩ := FrameCharts.frameGeometry h
  letI := hT2
  letI := hSecond
  letI : IsManifold 𝓘(ℝ, E × (E →L[ℝ] E)) ∞ (frameOpen h) := by
    rw [modelWithCornersSelf_prod]
    infer_instance
  have cover (x : O) : ∃ d : PartialDiffeomorph 𝓘(ℝ, E × (E →L[ℝ] E)) 𝓘(ℝ, A × K) (frameOpen h) (A × K) ∞,
      x.val ∈ d.source ∧ IsSliceChart O d := by
    obtain ⟨f, hf⟩ := x.property
    let F := frameJetDiffeomorph (h := h) f
    let d := F.symm.toPartialDiffeomorph.trans a
    have hx : F.symm x.val = u := by
      rw [← hf]
      exact F.left_inv u
    have hdx : x.val ∈ d.source := ⟨mem_univ _, show F.symm x.val ∈ a.source by rwa [hx]⟩
    have hslice : ∀ v ∈ d.source, v ∈ O ↔ (d v).2 = 0 := by
      intro v hv
      exact (frameJet_mem_orbit_iff u v f⁻¹).symm.trans (ha _ hv.2)
    let d' : PartialDiffeomorph 𝓘(ℝ, E × (E →L[ℝ] E)) 𝓘(ℝ, A × K)
        (frameOpen h) (A × K) ∞ :=
      { toPartialEquiv := d.toPartialEquiv
        open_source := d.open_source
        open_target := d.open_target
        contMDiffOn_toFun := by rw [modelWithCornersSelf_prod (E := E)]; exact d.contMDiffOn
        contMDiffOn_invFun := by rw [modelWithCornersSelf_prod (E := E)]; exact d.symm.contMDiffOn }
    exact ⟨d', hdx, hslice⟩
  obtain ⟨c, hc, hm, he⟩ := embeddedSliceAtlas O cover
  exact ⟨A, K, c, rfl, hc, hm, by rwa [← show 𝓘(ℝ, E × (E →L[ℝ] E)) = frameModel E from modelWithCornersSelf_prod]⟩


end

end GeoEleven.IsometryOrbitCharts
