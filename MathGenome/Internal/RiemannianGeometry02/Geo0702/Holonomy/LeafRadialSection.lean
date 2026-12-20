import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafRadialSection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ImmersedGroup
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.ODE.ExistUnique
import MathGenome.Internal.ODEDynamics.D13Unified.Ch11.Flow
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Holonomy.LeafRadialSection

attribute [local instance] LieRing.ofAssociativeRing

open Set Bundle Filter
open SmoothManifolds (differential tangent_dimension)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.LieBracketData SmoothManifolds.PathIntegrationData
open P202.ConnectionData
open P202.CurveConnectionData (HasVelocityWithinAt)
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O Skew dim)
open Specs.Geo0702.Core.TransportData
open Specs.Geo0702.Holonomy.OrbitData Specs.Geo0702.Holonomy.HorizontalPaths
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.ImmersedGroup Specs.Geo0702.Holonomy.LeafBundle
open Geo0702.Holonomy.Accessible (horizontalSpace_le_distribution horizontalOn_mem_orbit)
open Geo0702.Holonomy.FrameConnectionForm (withinVelocity_comp)
open SmoothManifolds.PathIntegration (piecewiseSmoothOn_of_smoothPieces)
open scoped Matrix Matrix.Norms.Elementwise Topology BigOperators

open private localFieldOfSection localFieldOfSection_projects
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible
open private curveSmoothAt_of_chart_extension frame_eq_of_common_base
  castMetricFrame castMetricFrame_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible
open private fiberCastValue_trans from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.HorizontalPaths
open private cayleyMap_smooth liftCayleyGroup from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private pullSmoothGerm tangentMapAcrossUniverses scalarGerm_value linearEquivOfFinrankEq
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm

universe u v

private def unitSubdivision : Subdivision (0 : ℝ) 1 :=
  ⟨1, fun j => j, by simp, by simp, by
    intro i _ j _ hij
    exact Nat.cast_lt.mpr hij⟩

section Radial

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

theorem coordinateBall_isOpen (c : ModelChart n .euclidean M) (p : M) (ε : ℝ) :
    IsOpen (coordinateBall c p ε) :=
  (continuous_subtype_val.comp_continuousOn c.continuousOn).isOpen_inter_preimage
    c.open_source Metric.isOpen_ball

theorem chart_has_small_ball (c : ModelChart n .euclidean M) {p : M} (hp : p ∈ c.source) :
    ∃ ε > 0, ∀ z ∈ Metric.ball (c p).val ε,
      (⟨z, mem_univ z⟩ : ModelSpace n .euclidean) ∈ c.target := by
  let embed (z : Euclidean n) : ModelSpace n .euclidean := ⟨z, mem_univ z⟩
  have he : Continuous embed := continuous_id.subtype_mk _
  exact Metric.mem_nhds_iff.mp
    ((c.open_target.preimage he).mem_nhds (c.map_source hp))

/-- The straight coordinate segment on an entire admissible coordinate ball
gives a path smooth up to both endpoints. -/
theorem exists_radialPath (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val)
    {p x : M} {ε : ℝ} (hp : p ∈ coordinateBall c p ε) (hx : x ∈ coordinateBall c p ε)
    (hball : ∀ z ∈ Metric.ball (c p).val ε,
      (⟨z, mem_univ z⟩ : ModelSpace n .euclidean) ∈ c.target) :
    ∃ γ : PiecewiseSmoothPath S 0 1,
      IsRadialPath c p x γ ∧ γ.start = p ∧ γ.finish = x ∧
      SmoothOnInterval S (IccExtend γ.ordered γ.toFun) 0 1 := by
  let y (t : ℝ) := (1 - t) • (c p).val + t • (c x).val
  let embed (z : Euclidean n) : ModelSpace n .euclidean := ⟨z, mem_univ z⟩
  let f (t : ℝ) : M := c.symm (embed (y t))
  have hy : ContDiff ℝ (⊤ : ℕ∞) y :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have ht (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : embed (y t) ∈ c.target := by
    apply hball
    simpa only [y, AffineMap.lineMap_apply_module] using
      (convex_ball _ _).lineMap_mem hp.2 hx.2 h
  have hfe : EqOn (fun t => (c (f t)).val) y (Icc (0 : ℝ) 1) :=
    fun t hh => congrArg Subtype.val (c.right_inv (ht t hh))
  have hcont (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : ContinuousAt f t :=
    (c.symm.continuousAt (ht t h)).comp (f := embed ∘ y)
      ((continuous_id.subtype_mk (p := fun z : Euclidean n => z ∈ modelSet n .euclidean)
        (fun z => mem_univ z)).comp hy.continuous).continuousAt
  have hs : SmoothOnInterval S f 0 1 := by
    refine ⟨zero_le_one, fun t hh => (hcont t hh).continuousWithinAt, fun t hh _ => ?_⟩
    exact curveSmoothAt_of_chart_extension zero_lt_one hh (hcont t hh).continuousWithinAt
      c hc (c.map_target (ht t hh)) univ y isOpen_univ (mem_univ _) hy.contDiffOn
      (hfe.eventuallyEq_nhdsWithin)
  have hpieces : PiecewiseSmoothOn S f 0 1 :=
    piecewiseSmoothOn_of_smoothPieces S f unitSubdivision (by
      intro i hi
      have hzero : i = 0 := Nat.lt_one_iff.mp hi
      subst i
      simpa only [unitSubdivision, zero_add, Nat.cast_zero, Nat.cast_one] using hs)
  have hagree : EqOn (IccExtend zero_le_one fun t : Icc (0 : ℝ) 1 => f t.val)
      f (Icc (0 : ℝ) 1) :=
    fun t ht => IccExtend_val zero_le_one (fun t : Icc (0 : ℝ) 1 => f t.val) ⟨t, ht⟩
  let γ : PiecewiseSmoothPath S 0 1 :=
    ⟨zero_le_one, fun t => f t.val, Geo0702.piecewiseSmoothOn_congr hpieces hagree⟩
  refine ⟨γ, fun _ => rfl, ?_, ?_, ?_⟩
  · change c.symm (embed (y 0)) = p
    rw [show y 0 = (c p).val by simp [y]]
    exact c.left_inv hp.1
  · change c.symm (embed (y 1)) = x
    rw [show y 1 = (c x).val by simp [y]]
    exact c.left_inv hx.1
  · exact SmoothManifolds.PathIntegration.smoothOnInterval_congr S _ _ hs hagree

end Radial

/-- A smooth identity between two Euclidean atlases with a bijective
differential at a point is smooth in the reverse direction there. -/
private theorem reverseIdentity_smoothAt
    {k : ℕ} {N : Type u} [TopologicalSpace N]
    (R T : SmoothManifold k .euclidean N) (h : IsSmoothMap R T id) (p : N)
    (hbij : Function.Bijective (differential R T id h p)) :
    ManifoldSmoothAt T.smoothStructure.val R.smoothStructure.val id p := by
  obtain ⟨e, he, hp⟩ := R.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hdp⟩ := T.smoothStructure.property.1.1 p
  obtain ⟨W, hW, heW, G, hG, heq⟩ := (h p).2 e he d hd hp hdp
  let E := SmoothManifolds.coordinateDerivationEquiv R p e he hp
  let D := SmoothManifolds.coordinateDerivationEquiv T p d hd hdp
  have hjac := SmoothManifolds.differential_jacobian R T id h p _
    (SmoothManifolds.differential_spec R T id h p) e d he hd hp hdp E D
    (SmoothManifolds.coordinateDerivationEquiv_isChartCoordinates R p e he hp)
    (SmoothManifolds.coordinateDerivationEquiv_isChartCoordinates T p d hd hdp)
    W G hW heW hG heq
  let J := fderiv ℝ G (e p).val
  have hJ : Function.Bijective J := by
    have hfun : (fun x => J x) = (fun x => D (differential R T id h p (E.symm x))) := by
      funext x
      have hx := (hjac (E.symm x)).symm
      change J (E (E.symm x)) = _ at hx
      rwa [E.apply_symm_apply] at hx
    change Function.Bijective (fun x => J x)
    rw [hfun]
    exact D.bijective.comp (hbij.comp E.symm.bijective)
  obtain ⟨v, hve, hvG, hv⟩ := SmoothManifolds.InteriorInverse.euclidean_inverse (⊤ : ℕ∞)
    (by simp) G W hW hG (e p).val heW J
    ((hG.contDiffAt (hW.mem_nhds heW)).differentiableAt (by simp)).hasFDerivAt hJ
  have heqd := heq.eq_of_nhds
  have hdpv : (d p).val ∈ v.target := by
    have himg := v.map_source hve
    simpa only [hvG, heqd, id_eq] using himg
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    T.smoothStructure.property.1 R.smoothStructure.property.1 id p).mpr
  refine ⟨continuousAt_id, d, hd, e, he, hdp, hp, v.target, v.open_target, hdpv, v.symm, hv, ?_⟩
  filter_upwards [heq, (continuous_subtype_val.continuousAt.comp (e.continuousAt hp)).eventually
    (v.open_source.mem_nhds hve)] with x hx hxv
  have hw := v.left_inv hxv
  change G (e x).val = (d x).val at hx
  change v.symm (v (e x).val) = (e x).val at hw
  rw [congrFun hvG (e x).val, hx] at hw
  exact hw

/-- The local solution of a smooth linear combination of plaque fields
depends smoothly on the time, its constant coefficients, and the initial point. -/
private theorem exists_parameter_flow {k n : ℕ} {U : Set (Euclidean k)}
    (hU : IsOpen U) (V : Fin n → Euclidean k → Euclidean k)
    (hV : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (V j) U) (b₀ : Euclidean n) {y₀ : Euclidean k}
    (hy₀ : y₀ ∈ U) :
    ∃ (δ : ℝ) (W : Set (Euclidean n × Euclidean k))
      (φ : ℝ × (Euclidean n × Euclidean k) → Euclidean k),
      0 < δ ∧ IsOpen W ∧ (b₀, y₀) ∈ W ∧
      ContDiffOn ℝ (⊤ : ℕ∞) φ (Ioo (-δ) δ ×ˢ W) ∧
      (∀ z ∈ W, φ (0, z) = z.2) ∧
      ∀ z ∈ W, ∀ t ∈ Ioo (-δ) δ, φ (t, z) ∈ U ∧
        HasDerivAt (fun t' => φ (t', z)) (∑ j, z.1 j • V j (φ (t, z))) t := by
  let E := Euclidean n × Euclidean k
  let O : Set E := Prod.snd ⁻¹' U
  have hO : IsOpen O := hU.preimage continuous_snd
  let F (z : E) : E := (0, ∑ j, z.1 j • V j z.2)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F O := by
    apply ContDiffOn.prodMk contDiffOn_const
    apply ContDiffOn.sum
    intro j _
    let e : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun z : E => z.1 j) :=
      e.contDiff.comp contDiff_fst
    exact hc.contDiffOn.smul ((hV j).comp contDiff_snd.contDiffOn (fun _ hz => hz))
  let A : D13Unified.AutonomousODE E :=
    ⟨O, hO, fun z => F z.val, hF.continuousOn.domRestrict⟩
  have heval {z : E} (hz : z ∈ O) : A.eval z = F z := by
    simp [A, D13Unified.AutonomousODE.eval,
      Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue, hz]
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) A.eval A.domain :=
    hF.congr (fun _ hz => heval hz)
  have hA1 : ContDiffOn ℝ 1 A.eval A.domain := hA.of_le (by simp)
  let S := D13Unified.Ch06.StateDerivative.flowDomain A
  let ψ (w : ℝ × E) := D13Unified.Ch06.StateDerivative.flow A w.1 w.2
  have hS : IsOpen S := D13Unified.Ch06.C1Dependence.isOpen_flowDomain A hA1
  have hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ S := by
    apply contDiffOn_infty.mpr
    intro k
    cases k with
    | zero =>
      exact (D13Unified.Ch06.CkDependence.autonomous_joint_ck 1 le_rfl A hA1).of_le (by simp)
    | succ k =>
      exact D13Unified.Ch06.CkDependence.autonomous_joint_ck (k + 1) (by omega)
        A (hA.of_le (by simp))
  have hzero : (0, (b₀, y₀)) ∈ S := (D13Unified.Ch11.Flow.flow_zero A hA1 _ hy₀).1
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hzero)
  let W := Metric.ball (b₀, y₀) δ
  let J := Ioo (-δ) δ
  have hJS : J ×ˢ W ⊆ S := by
    apply Subset.trans _ hδS
    rw [← ball_prod_same]
    exact prod_mono (by simp [J, Real.ball_eq_Ioo]) Subset.rfl
  have h0J : 0 ∈ J := ⟨neg_neg_of_pos hδ, hδ⟩
  have hWO : W ⊆ O := fun z hz => (hJS (a := (0, z)) ⟨h0J, hz⟩).1
  have hinitial : ∀ z ∈ W, ψ (0, z) = z :=
    fun z hz => (D13Unified.Ch11.Flow.flow_zero A hA1 z (hWO hz)).2
  have hder (z : E) (hz : z ∈ W) (t : ℝ) (ht : t ∈ J) :
      ψ (t, z) ∈ O ∧ HasDerivAt (fun s => ψ (s, z)) (F (ψ (t, z))) t := by
    have hIVP := D13Unified.Ch06.StateDerivative.flow_ivp A hA1 (hWO hz)
    have htI := (hJS (a := (t,z)) ⟨ht, hz⟩).2
    have hstate : ψ (t, z) ∈ O := hIVP.1.2.1 t htI
    have hd := hIVP.1.2.2 t htI
    rw [D13Unified.AutonomousODE.toODE_eval] at hd
    change HasDerivAt (fun s => ψ (s, z)) (A.eval (ψ (t,z))) t at hd
    exact ⟨hstate, heval hstate ▸ hd⟩
  let φ (w : ℝ × E) := (ψ w).2
  refine ⟨δ, W, φ, hδ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
    contDiff_snd.comp_contDiffOn (hψ.mono hJS), fun z hz => congrArg Prod.snd (hinitial z hz), ?_⟩
  intro z hz t ht
  have hfirst : EqOn (fun s => (ψ (s, z)).1) (fun _ => z.1) J := by
    have hd (s : ℝ) (hs : s ∈ J) : HasDerivAt (fun w => (ψ (w, z)).1) 0 s :=
      (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean k)).hasFDerivAt.comp_hasDerivAt
        s (hder z hz s hs).2
    exact isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (differentiableOn_const z.1)
      (fun s hs => (hd s hs).deriv.trans (hasDerivAt_const s z.1).deriv.symm)
      h0J (congrArg Prod.fst (hinitial z hz))
  obtain ⟨htO, htD⟩ := hder z hz t ht
  refine ⟨htO, ?_⟩
  have hsnd := (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean k)).hasFDerivAt.comp_hasDerivAt
    t htD
  change HasDerivAt (fun s => φ (s, z))
    (∑ j, (ψ (t, z)).1 j • V j (φ (t, z))) t at hsnd
  have htfirst : (ψ (t, z)).1 = z.1 := hfirst ht
  rw [htfirst] at hsnd
  exact hsnd


section Leaf

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}

local notation "P" => {p : FrameTotal g // True}

variable {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L H}
  {ω : FrameConnection F C}

open SmoothManifolds (scalarContDiffAt_iff ScalarContDiffAt)
open SmoothManifolds.FrameData (VectorSmoothAt)

private abbrev matrixEntry (i j : Fin r) (a : ULift.{u} (O r)) : ℝ :=
  (a.down : Mat r) i j

include ω in
/-- The off-diagonal matrix entries are smooth at the identity in the
orthogonal Lie group structure supplied by the fibre-group interface. -/
theorem matrixEntry_smoothAt_one_of_ne {i j : Fin r} (hij : i ≠ j) :
    ScalarContDiffAt (⊤ : ℕ∞) L.smoothStructure.val (matrixEntry i j) 1 := by
  classical
  by_contra hn
  let A : Mat r := Matrix.single i j 1 - Matrix.single j i 1
  have hA : Aᵀ = -A := by
    simp [A, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
  let a : Skew r := ⟨A, (LieAlgebra.Orthogonal.mem_so _ ℝ _).mpr hA⟩
  have h := ω.lieMatrix_apply (ω.lieMatrix.symm a) i j
  rw [LinearEquiv.apply_symm_apply] at h
  have hzero : scalarGerm L (matrixEntry i j) 1 = 0 := dite_eq_right hn
  have hz : scalarDerivative L (matrixEntry i j) 1 (ω.lieMatrix.symm a) = 0 := by
    unfold scalarDerivative
    rw [hzero]
    exact map_zero (ω.lieMatrix.symm a).val
  have hone : (a : Mat r) i j = 1 := by
    change A i j = 1
    simp [A, hij, Ne.symm hij]
  exact one_ne_zero (hone.symm.trans (h.trans hz))

private theorem scalar_sqrt_smoothAt {n' : ℕ} {N : Type u} [TopologicalSpace N]
    {S' : SmoothManifold n' .euclidean N} {f : N → ℝ} {x : N}
    (hf : ScalarContDiffAt (⊤ : ℕ∞) S'.smoothStructure.val f x) (hx : f x ≠ 0) :
    ScalarContDiffAt (⊤ : ℕ∞) S'.smoothStructure.val (fun z => Real.sqrt (f z)) x := by
  obtain ⟨hc, he⟩ := (scalarContDiffAt_iff _ _ _ _).mp hf
  refine (scalarContDiffAt_iff _ _ _ _).mpr
    ⟨Real.continuous_sqrt.continuousAt.comp hc, fun c hca hxc => ?_⟩
  obtain ⟨U, hU, hu, F, hF, heq⟩ := he c hca hxc
  let V := U ∩ F ⁻¹' ({0}ᶜ)
  have hV : IsOpen V := hF.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hv : (c x).val ∈ V := ⟨hu, by change F (c x).val ≠ 0; rwa [heq.eq_of_nhds]⟩
  refine ⟨V, hV, hv, Real.sqrt ∘ F, ?_, heq.fun_comp Real.sqrt⟩
  intro z hz
  exact ((hF.contDiffAt (hU.mem_nhds hz.1)).sqrt hz.2).contDiffWithinAt

include ω in
/-- Orthogonality recovers the positive diagonal entries near the identity
from the smooth off-diagonal entries. -/
theorem matrixEntry_smoothAt_one (i j : Fin r) :
    ScalarContDiffAt (⊤ : ℕ∞) L.smoothStructure.val (matrixEntry i j) 1 := by
  classical
  by_cases h : i = j
  · subst j
    let f (k : ULift.{u} (O r)) := 1 - ∑ j ∈ Finset.univ.erase i, matrixEntry j i k ^ 2
    have hsum : ScalarContDiffAt (⊤ : ℕ∞) L.smoothStructure.val
        (fun k => ∑ j ∈ Finset.univ.erase i, matrixEntry j i k ^ 2) 1 := by
      apply ScalarContDiffAt.sum
      intro j hj
      have ht := matrixEntry_smoothAt_one_of_ne (ω := ω) (Finset.ne_of_mem_erase hj)
      simpa only [pow_two] using ht.mul ht
    have hf : ScalarContDiffAt (⊤ : ℕ∞) L.smoothStructure.val f 1 := by
      simpa only [f, sub_eq_add_neg] using
        (ScalarContDiffAt.const (⊤ : ℕ∞) L.smoothStructure.val 1 1).add hsum.neg
    have hf_one : f 1 = 1 := by
      dsimp [f]
      rw [Finset.sum_eq_zero]
      · simp
      · intro j hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [matrixEntry, hji]
    have hval : Continuous (fun k : ULift.{u} (O r) => (k.down : Mat r)) :=
      continuous_subtype_val.comp Homeomorph.ulift.continuous
    have hcont : Continuous (matrixEntry i i : ULift.{u} (O r) → ℝ) :=
      (continuous_apply i).comp ((continuous_apply i).comp hval)
    have hpos : ∀ᶠ k : ULift.{u} (O r) in 𝓝 1, 0 < matrixEntry i i k :=
      hcont.continuousAt.eventually (Ioi_mem_nhds (show 0 < matrixEntry i i (1 : ULift.{u} (O r)) by simp [matrixEntry]))
    apply (scalar_sqrt_smoothAt (S' := L) hf (by rw [hf_one]; exact one_ne_zero)).congr
    filter_upwards [hpos] with k hk
    have horth := (Matrix.mem_orthogonalGroup_iff' _ _).mp k.down.property
    have hrow : ∑ j : Fin r, matrixEntry j i k ^ 2 = 1 := by
      have hh := congrArg (fun M : Mat r => M i i) horth
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two, Matrix.one_apply,
        ite_true] using hh
    have hsplit := Finset.sum_erase_add (s := Finset.univ)
      (fun j => matrixEntry j i k ^ 2) (Finset.mem_univ i)
    rw [hrow] at hsplit
    have hsquare : f k = matrixEntry i i k ^ 2 := by
      dsimp [f]
      linarith
    rw [hsquare, Real.sqrt_sq hk.le]
  · exact matrixEntry_smoothAt_one_of_ne (ω := ω) h

include ω in
/-- Translation transfers matrix-entry smoothness from the identity to the
whole orthogonal group. -/
theorem matrixEntry_smooth (k : ULift.{u} (O r)) (i j : Fin r) :
    VectorSmoothAt L.smoothStructure.val (matrixEntry i j) k := by
  have ht : IsSmoothMap L L (fun a => k⁻¹ * a) :=
    SmoothManifolds.LieBrackets.left_translation_smooth H k⁻¹
  have hs (l : Fin r) : ScalarContDiffAt (⊤ : ℕ∞) L.smoothStructure.val
      (fun a => matrixEntry l j (k⁻¹ * a)) k := by
    have h₁ : VectorSmoothAt L.smoothStructure.val (matrixEntry l j) (k⁻¹ * k) := by
      rw [inv_mul_cancel]
      exact (scalarContDiffAt_iff _ _ _ _).mp (matrixEntry_smoothAt_one (ω := ω) l j)
    exact (scalarContDiffAt_iff _ _ _ _).mpr
      (VectorSmoothAt.comp L.smoothStructure.property.1.1 h₁ (ht k))
  apply (scalarContDiffAt_iff _ _ _ _).mp
  have hg : ScalarContDiffAt (⊤ : ℕ∞) L.smoothStructure.val
      (fun a => ∑ l : Fin r, matrixEntry i l k * matrixEntry l j (k⁻¹ * a)) k :=
    ScalarContDiffAt.sum Finset.univ fun l _ =>
      (ScalarContDiffAt.const (⊤ : ℕ∞) L.smoothStructure.val (matrixEntry i l k) k).mul (hs l)
  apply hg.congr
  exact Eventually.of_forall fun a => by
    have hh : k * (k⁻¹ * a) = a := mul_inv_cancel_left k a
    change (∑ l : Fin r, (k.down : Mat r) i l * ((k⁻¹ * a).down : Mat r) l j) = _
    exact Matrix.mul_apply.symm.trans (congrArg (matrixEntry i j) hh)

include ω in
/-- The ambient group model in the given frame connection maps smoothly
to the standard Cayley atlas. -/
theorem matrixGroup_down_smooth :
    IsSmoothMap L (Geo0702.OrthogonalGroup.orthogonalAtlas r).manifold ULift.down := by
  have ha := L.smoothStructure.property.1
  have he := L.smoothStructure.property.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas ha)
    (SmoothManifolds.subset_maximalExtension ha)
  have hm (k : ULift.{u} (O r)) :
      VectorSmoothAt L.smoothStructure.val (fun z : ULift.{u} (O r) => (z.down : Mat r)) k :=
    VectorSmoothAt.pi fun i => VectorSmoothAt.pi fun j => matrixEntry_smooth (ω := ω) k i j
  have hs := cayleyMap_smooth L.smoothStructure.val ha
    (Geo0702.OrthogonalGroup.orthogonalAtlas r) ULift.down hm
  exact Eq.mp (congrArg (fun U => ManifoldContDiff (⊤ : ℕ∞) U
    (Geo0702.OrthogonalGroup.orthogonalAtlas r).manifold.smoothStructure.val
    (ULift.down : ULift.{u} (O r) → O r)) he) hs

include ω in
theorem matrixGroup_down_tangent :
    let A := Geo0702.OrthogonalGroup.orthogonalAtlas r
    let hd := matrixGroup_down_smooth (ω := ω)
    ∀ ξ : TangentSpace L (1 : ULift.{u} (O r)),
      A.tangent (tangentMapAcrossUniverses ULift.down hd 1 ξ) = ω.lieMatrix ξ := by
  let A := Geo0702.OrthogonalGroup.orthogonalAtlas r
  let hd := matrixGroup_down_smooth (ω := ω)
  dsimp only
  intro ξ
  apply Subtype.ext
  ext i j
  obtain ⟨g₁, hg₁, he⟩ := A.tangent_entries i j
  rw [he, ω.lieMatrix_apply]
  change ξ.val (pullSmoothGerm ULift.down hd 1 g₁) =
    ξ.val (scalarGerm L (matrixEntry i j) 1)
  congr 1
  apply Subtype.ext
  change g₁.val.compTendsto ULift.down (hd 1).1 = _
  rw [hg₁]
  exact (scalarGerm_value _ (matrixEntry_smooth (ω := ω) 1 i j)).symm

include ω in
/-- The standard Cayley atlas gives the same smooth structure as the ambient
orthogonal group in the chosen frame connection. -/
theorem matrixGroup_up_smooth :
    IsSmoothMap (Geo0702.OrthogonalGroup.orthogonalAtlas r).manifold L ULift.up := by
  let A := Geo0702.OrthogonalGroup.orthogonalAtlas r
  let Y := liftCayleyGroup A (fun _ _ => rfl)
  let T := Y.1
  let HT := Y.2.val
  have hdown := matrixGroup_down_smooth (ω := ω)
  have h : IsSmoothMap L T id :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ A.manifold.smoothStructure.property.1.1
      ULift.down ULift.up hdown Y.2.property.2
  let d : TangentSpace L (1 : ULift.{u} (O r)) →ₗ[ℝ] TangentSpace T (1 : ULift.{u} (O r)) :=
    differential L T id h 1
  have hdinj : Function.Injective d := by
    intro v w hvw
    apply ω.lieMatrix.injective
    apply Subtype.ext
    ext i j
    let f := matrixEntry i j
    have hL : (scalarGerm L f 1).val = Germ.ofFun f :=
      scalarGerm_value _ (matrixEntry_smooth (ω := ω) 1 i j)
    have hT : (scalarGerm T f 1).val = Germ.ofFun f :=
      scalarGerm_value _ (Geo0702.Holonomy.FrameConnectionForm.cayleyLiftedMatrix_smoothAt
        A Y.2.property.1 1 i j)
    have hspec := SmoothManifolds.differential_spec L T id h (1 : ULift.{u} (O r))
    have htest (z : TangentSpace L (1 : ULift.{u} (O r))) :
        (d z).val (scalarGerm T f 1) = scalarDerivative L f 1 z :=
      hspec z (scalarGerm T f 1) (scalarGerm L f 1) f hT.symm hL.symm
    rw [ω.lieMatrix_apply, ω.lieMatrix_apply, ← htest v, ← htest w, hvw]
  have hdimL := tangent_dimension L (1 : ULift.{u} (O r))
  have hdimT := tangent_dimension T (1 : ULift.{u} (O r))
  letI : FiniteDimensional ℝ (TangentSpace L (1 : ULift.{u} (O r))) := hdimL.1
  letI : FiniteDimensional ℝ (TangentSpace T (1 : ULift.{u} (O r))) := hdimT.1
  have hfin : Module.finrank ℝ (TangentSpace L (1 : ULift.{u} (O r))) =
      Module.finrank ℝ (TangentSpace T (1 : ULift.{u} (O r))) := hdimL.2.trans hdimT.2.symm
  let dEquiv := linearEquivOfFinrankEq (V := TangentSpace L (1 : ULift.{u} (O r)))
    (W := TangentSpace T (1 : ULift.{u} (O r))) d hdinj hfin
  have hd : Function.Bijective d := dEquiv.bijective
  have hi : ManifoldSmoothAt T.smoothStructure.val L.smoothStructure.val id
      (1 : ULift.{u} (O r)) := reverseIdentity_smoothAt L T h 1 hd
  have hLT : IsSmoothMap T L id := by
    intro k
    have ht := SmoothManifolds.LieBrackets.left_translation_smooth HT k⁻¹ k
    have ht₁ : ManifoldSmoothAt T.smoothStructure.val T.smoothStructure.val
        (fun q => k⁻¹ * q) k := ht
    have h2 := SmoothManifolds.manifoldContDiffAt_comp T.smoothStructure.property.1.1 ht₁
      (show ManifoldSmoothAt T.smoothStructure.val L.smoothStructure.val id (k⁻¹ * k) by
        rw [inv_mul_cancel]
        exact hi)
    have h3 := SmoothManifolds.manifoldContDiffAt_comp L.smoothStructure.property.1.1 h2
      (SmoothManifolds.LieBrackets.left_translation_smooth H k _)
    apply SmoothManifolds.manifoldContDiffAt_congr h3
    exact Eventually.of_forall fun q => mul_inv_cancel_left k q
  exact SmoothManifolds.manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1
    ULift.up id Y.2.property.2 hLT

/-- Add the prescribed chart to the auxiliary coordinate-lift family. -/
private def coordinateLiftFamilyWithChart (X : CoordinateLiftFamily F ω)
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val) :
    CoordinateLiftFamily F ω := by
  letI := F.topology
  let U : TopologicalSpace.Opens P :=
    ⟨F.bundle.proj ⁻¹' c.source, c.open_source.preimage F.bundle.continuous_proj⟩
  let baseField (j : Fin n) := Geo0702.Holonomy.Accessible.chartCoordinateSection c hc j
  let lifted (j : Fin n) :
      LocalSection (tangentBundle F.bundle.totalManifold) U U.isOpen :=
    ⟨fun p => (ω.horizontalLift p.val
      ((baseField j).val ⟨F.bundle.proj p.val, p.property⟩)).val,
      ω.horizontalLift_smooth (baseField j)⟩
  let chart : ℕ → ModelChart n .euclidean M := fun i =>
    match i with
    | 0 => c
    | i + 1 => X.charts i
  let field : ℕ × Fin n → LocalField F.bundle.totalManifold := fun
    | (0, j) => localFieldOfSection F.bundle.totalManifold U (lifted j)
    | (i + 1, j) => X.field (i, j)
  refine ⟨chart, ?_, ?_, field, ?_, ?_⟩
  · rintro (_ | i)
    · exact hc
    · exact X.charts_mem i
  · intro x
    obtain ⟨i, hi⟩ := X.covers x
    exact ⟨i + 1, hi⟩
  · rintro (_ | i) j
    · rfl
    · exact X.domain i j
  · rintro (_ | i) j p T hT
    · change differential _ F.bundle.totalManifold Subtype.val _ p
        ((localFieldOfSection F.bundle.totalManifold U (lifted j)).field.val p) =
          (ω.horizontalLift p.val (T.symm (Pi.single j 1))).val
      refine (localFieldOfSection_projects F.bundle.totalManifold U (lifted j) p).trans ?_
      have hcoord : (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
          c hc (F.bundle.proj p.val) p.property = T :=
        SmoothManifolds.TangentBundle.chartCoordinates_unique
          ((P202.MetricData.tangentStructure S).fiberCoordinates.isCoordinates
            c hc _ p.property) hT
      change (ω.horizontalLift p.val
        (((P202.MetricData.tangentStructure S).fiberCoordinates.equiv c hc
          (F.bundle.proj p.val) p.property).symm (Pi.single j 1))).val = _
      rw [hcoord]
    · exact X.lifts i j p T hT


/-- Coordinate coefficients of the horizontal lift on a common smooth
neighborhood in the ambient chart. -/
private theorem ambient_horizontal_coefficients (X : CoordinateLiftFamily F ω)
    (i : ℕ) (p : P) :
    letI := F.topology
    ∀ (d : ModelChart (n + dim r) .euclidean P)
      (hd : d ∈ F.bundle.totalManifold.smoothStructure.val)
      (_ : p ∈ d.source) (_ : F.bundle.proj p ∈ (X.charts i).source),
    ∃ (U : Set (Euclidean (n + dim r))) (V : Fin n → Euclidean (n + dim r) → Euclidean (n + dim r)),
      IsOpen U ∧ (d p).val ∈ U ∧ (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (V j) U) ∧
      ∀ᶠ q in 𝓝 p, ∃ hqd : q ∈ d.source, ∃ hqb : F.bundle.proj q ∈ (X.charts i).source,
        ∀ b : Euclidean n,
          let e := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
            (X.charts i) (X.charts_mem i) (F.bundle.proj q) hqb
          let D := (P202.MetricData.tangentStructure F.bundle.totalManifold).fiberCoordinates.equiv
            d hd q hqd
          D ((ω.horizontalLift q (e.symm b)).val) = ∑ j, b j • V j (d q).val := by
  letI := F.topology
  intro d hd hp hbase
  let Y (j : Fin n) := X.field (i, j)
  have hpY (j : Fin n) : p ∈ (Y j).domain := by
    change p ∈ ((Y j).domain : Set P)
    rw [show ((Y j).domain : Set P) = _ from X.domain i j]
    exact hbase
  choose U V hU hpU hV he using
    (fun j => Geo0702.Holonomy.Accessible.localField_coordinate_extension
      (Y j) ⟨p, hpY j⟩ d hd hp)
  refine ⟨⋂ j, U j, V, isOpen_iInter_of_finite hU, mem_iInter.mpr hpU,
    fun j => (hV j).mono (iInter_subset _ j), ?_⟩
  have hb : ∀ᶠ q in 𝓝 p, F.bundle.proj q ∈ (X.charts i).source :=
    F.bundle.continuous_proj.continuousAt.preimage_mem_nhds ((X.charts i).open_source.mem_nhds hbase)
  filter_upwards [d.open_source.mem_nhds hp, hb, Filter.eventually_all.mpr he]
    with q hqd hqb hqV
  refine ⟨hqd, hqb, ?_⟩
  intro b
  let e := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
    (X.charts i) (X.charts_mem i) (F.bundle.proj q) hqb
  let D := (P202.MetricData.tangentStructure F.bundle.totalManifold).fiberCoordinates.equiv d hd q hqd
  let J : Euclidean n →ₗ[ℝ] Euclidean (n + dim r) :=
    D.toLinearMap.comp ((horizontalSpace F.bundle ω.connection q).subtype.comp
      ((ω.horizontalLift q).toLinearMap.comp e.symm.toLinearMap))
  change J b = _
  have hsum : (∑ j, b j • Pi.single j 1) = b := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin n)).sum_repr b
  calc
    J b = J (∑ j, b j • Pi.single j 1) := congrArg J hsum.symm
    _ = ∑ j, b j • V j (d q).val := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      congr 1
      obtain ⟨hqj, _, hv⟩ := hqV j
      let z : (Y j).domain := ⟨q, hqj⟩
      have hL : Geo0702.Holonomy.OrbitPlaques.ambientFieldValue (Y j) z =
          (ω.horizontalLift q (e.symm (Pi.single j 1))).val :=
        X.lifts i j z e ((P202.MetricData.tangentStructure S).fiberCoordinates.isCoordinates
          (X.charts i) (X.charts_mem i) (F.bundle.proj q) hqb)
      exact (congrArg D hL).symm.trans hv.symm

private theorem eqOn_of_local_eq {N : Type*} [TopologicalSpace N] [T2Space N]
    {J : Set ℝ} (hJ : IsPreconnected J) {f g : ℝ → N}
    (hf : ContinuousOn f J) (hg : ContinuousOn g J)
    (hloc : ∀ t ∈ J, f t = g t → f =ᶠ[𝓝[J] t] g)
    {s : ℝ} (hs : s ∈ J) (he : f s = g s) : EqOn f g J := by
  letI := isPreconnected_iff_preconnectedSpace.mp hJ
  let A : Set J := {t | f t.val = g t.val}
  have hAclosed : IsClosed A := isClosed_eq hf.domRestrict hg.domRestrict
  have hAopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact (hloc t.val t.property ht).comap Subtype.val
  have hA : A = univ := IsClopen.eq_univ ⟨hAclosed, hAopen⟩ ⟨⟨s, hs⟩, he⟩
  intro t ht
  have : (⟨t, ht⟩ : J) ∈ A := by rw [hA]; trivial
  exact this

private theorem ode_unique_of_local_chart {m : ℕ} {J : Set ℝ} (hJ : OrdConnected J)
    {f g : ℝ → Euclidean m} {V : Euclidean m → Euclidean m} {Y : Set (Euclidean m)}
    {K : NNReal} (hV : LipschitzOnWith K V Y)
    (hf : ∀ t ∈ J, f t ∈ Y ∧ HasDerivWithinAt f (V (f t)) J t)
    (hg : ∀ t ∈ J, g t ∈ Y ∧ HasDerivWithinAt g (V (g t)) J t)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (he : f s = g s) : f t = g t := by
  have hfc : ContinuousOn f J := fun a ha => (hf a ha).2.continuousWithinAt
  have hgc : ContinuousOn g J := fun a ha => (hg a ha).2.continuousWithinAt
  rcases le_total s t with h | h
  · have hj := hJ.out hs ht
    have hnear (a : ℝ) (ha : a ∈ Ico s t) : J ∈ 𝓝[Ici a] a := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha.2)]
        with b hb hb'
      exact hj ⟨ha.1.trans hb, hb'.le⟩
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => Y)
      (fun _ _ => hV) (hfc.mono hj)
      (fun a ha => (hf a (hj (Ico_subset_Icc_self ha))).2.mono_of_mem_nhdsWithin (hnear a ha))
      (fun a ha => (hf a (hj (Ico_subset_Icc_self ha))).1) (hgc.mono hj)
      (fun a ha => (hg a (hj (Ico_subset_Icc_self ha))).2.mono_of_mem_nhdsWithin (hnear a ha))
      (fun a ha => (hg a (hj (Ico_subset_Icc_self ha))).1) he ⟨h, le_rfl⟩
  · have hj := hJ.out ht hs
    have hnear (a : ℝ) (ha : a ∈ Ioc t s) : J ∈ 𝓝[Iic a] a := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ha.1)]
        with b hb hb'
      exact hj ⟨hb'.le, hb.trans ha.2⟩
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => V) (s := fun _ => Y)
      (fun _ _ => hV) (hfc.mono hj)
      (fun a ha => (hf a (hj (Ioc_subset_Icc_self ha))).2.mono_of_mem_nhdsWithin (hnear a ha))
      (fun a ha => (hf a (hj (Ioc_subset_Icc_self ha))).1) (hgc.mono hj)
      (fun a ha => (hg a (hj (Ioc_subset_Icc_self ha))).2.mono_of_mem_nhdsWithin (hnear a ha))
      (fun a ha => (hg a (hj (Ioc_subset_Icc_self ha))).1) he ⟨le_rfl, h⟩

/-- Two curves solving the same horizontal equation agree throughout their
common time interval if they agree at a single time. -/
private theorem horizontal_equation_unique
    (X : CoordinateLiftFamily F ω) (c : ModelChart n .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (b : Euclidean n) {J : Set ℝ} (hJ : OrdConnected J) :
    letI := F.topology
    ∀ (f g : ℝ → P),
      (∀ t ∈ J, ∃ hp : F.bundle.proj (f t) ∈ c.source,
        let e := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
          c hc (F.bundle.proj (f t)) hp
        HasVelocityWithinAt F.bundle.totalManifold f J t ((ω.horizontalLift (f t) (e.symm b)).val)) →
      (∀ t ∈ J, ∃ hp : F.bundle.proj (g t) ∈ c.source,
        let e := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
          c hc (F.bundle.proj (g t)) hp
        HasVelocityWithinAt F.bundle.totalManifold g J t ((ω.horizontalLift (g t) (e.symm b)).val)) →
      ∀ s ∈ J, f s = g s → EqOn f g J := by
  letI := F.topology
  letI := F.bundle.totalManifold.topologicalManifold.hausdorff
  intro f g hf hg s hs he
  have hfc : ContinuousOn f J := fun t ht => (hf t ht).choose_spec.1
  have hgc : ContinuousOn g J := fun t ht => (hg t ht).choose_spec.1
  apply eqOn_of_local_eq (hJ.convex.isPreconnected) hfc hgc _ hs he
  intro t ht heq
  obtain ⟨d, hd, hfd⟩ := F.bundle.totalManifold.smoothStructure.property.1.1 (f t)
  let X' := coordinateLiftFamilyWithChart X c hc
  obtain ⟨U, V, hU, hpU, hV, hcoeff⟩ :=
    ambient_horizontal_coefficients X' 0 (f t) d hd hfd (hf t ht).choose
  let W (y : Euclidean (n + dim r)) := ∑ j, b j • V j y
  have hW : ContDiffOn ℝ (⊤ : ℕ∞) W U :=
    ContDiffOn.sum fun j _ => (hV j).const_smul (b j)
  obtain ⟨K, Y, hY, hLip⟩ :=
    ((hW.contDiffAt (hU.mem_nhds hpU)).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_lipschitzOnWith
  let data (p : P) := p ∈ d.source ∧ (d p).val ∈ Y ∧
    ∃ hpd : p ∈ d.source, ∃ hp : F.bundle.proj p ∈ c.source,
      let e := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
        c hc (F.bundle.proj p) hp
      let D := (P202.MetricData.tangentStructure F.bundle.totalManifold).fiberCoordinates.equiv
        d hd p hpd
      D ((ω.horizontalLift p (e.symm b)).val) = W (d p).val
  have hdata : ∀ᶠ p in 𝓝 (f t), data p := by
    filter_upwards [hcoeff, (continuous_subtype_val.continuousAt.comp
      (d.continuousAt hfd)).preimage_mem_nhds hY] with p hp hpY
    obtain ⟨hpd, hp, h⟩ := hp
    exact ⟨hpd, hpY, hpd, hp, h b⟩
  have hclose : ∀ᶠ a in 𝓝[J] t, data (f a) ∧ data (g a) :=
    ((hfc t ht).eventually hdata).and ((hgc t ht).eventually (heq ▸ hdata))
  obtain ⟨ε, hε, hnear⟩ := Metric.mem_nhdsWithin_iff.mp hclose
  have hclose (a : ℝ) (ha : a ∈ Metric.ball t ε) (ha' : a ∈ J) := hnear ⟨ha, ha'⟩
  let I := J ∩ Metric.ball t ε
  have hI : OrdConnected I := hJ.inter (convex_ball t ε).ordConnected
  let f' (a : ℝ) := (d (f a)).val
  let g' (a : ℝ) := (d (g a)).val
  have hEqn (k : ℝ → P) (hk : ∀ a ∈ J, ∃ hp : F.bundle.proj (k a) ∈ c.source,
      let e := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
        c hc (F.bundle.proj (k a)) hp
      HasVelocityWithinAt F.bundle.totalManifold k J a ((ω.horizontalLift (k a) (e.symm b)).val))
      (hdata' : ∀ a ∈ I, data (k a)) :
      ∀ a ∈ I, (d (k a)).val ∈ Y ∧
        HasDerivWithinAt (fun y => (d (k y)).val) (W (d (k a)).val) I a := by
    intro a ha
    obtain ⟨_, hy, hpd, hp, hd'⟩ := hdata' a ha
    have hv := (hk a ha.1).choose_spec
    refine ⟨hy, ?_⟩
    rw [← hd']
    exact (P202.Geometry.CurveCovariantDerivative.velocity_coordinates hv ha.1 d hd hpd).mono
      inter_subset_left
  have hf' := hEqn f hf (fun a ha => (hclose a ha.2 ha.1).1)
  have hg' := hEqn g hg (fun a ha => (hclose a ha.2 ha.1).2)
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds t hε))]
    with a ha
  have hcoord := ode_unique_of_local_chart hI hLip hf' hg' ⟨ht, Metric.mem_ball_self hε⟩ ha
    (congrArg (fun p => (d p).val) heq)
  obtain ⟨hfad, _, _⟩ := (hclose a ha.2 ha.1).1
  obtain ⟨hgad, _, _⟩ := (hclose a ha.2 ha.1).2
  exact d.injOn hfad hgad (Subtype.ext hcoord)

/-- In graph coordinates the horizontal equation with prescribed constant
base-coordinate velocity is an ordinary smooth ODE on the plaque. -/
theorem plaque_horizontal_equation
    (X : CoordinateLiftFamily F ω) (c : ModelChart n .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (q : P) (hqc : letI := F.topology; F.bundle.proj q ∈ c.source)
    {k : ℕ} :
    letI := F.topology
    ∀ (A : Specs.Geo0702.Holonomy.OrbitPlaques.Plaque X.field q k),
    ∃ (e : OpenPartialHomeomorph (Euclidean k) (Euclidean k))
      (U : Set (Euclidean k)) (V : Fin n → Euclidean k → Euclidean k),
      0 ∈ e.source ∧ e.source ⊆ A.domain ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e e.source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target ∧
      IsOpen U ∧ e 0 ∈ U ∧ (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (V j) U) ∧
      ∀ᶠ y in 𝓝 (e 0),
        ∃ (_hY : y ∈ e.target)
          (hD : A.param X.field (e.symm y) ∈ A.chart.source)
          (hC : F.bundle.proj (A.param X.field (e.symm y)) ∈ c.source),
          ∀ b : Euclidean n,
            let p := A.param X.field (e.symm y)
            let eBase := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
              c hc (F.bundle.proj p) hC
            let eAmbient := (P202.MetricData.tangentStructure F.bundle.totalManifold).fiberCoordinates.equiv
              A.chart A.chart_mem p hD
            fderiv ℝ (fun y => (A.chart (A.param X.field (e.symm y))).val) y
              (∑ j, b j • V j y) = eAmbient ((ω.horizontalLift p (eBase.symm b)).val) := by
  letI := F.topology
  intro A
  let f (y : Euclidean k) := (A.chart (A.param X.field y)).val
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f A.domain := A.smooth_coordinates
  have hq0 : A.param X.field 0 = q := A.center
  have hqD : q ∈ A.chart.source :=
    Eq.mp (congrArg (fun p : P => p ∈ A.chart.source) hq0) (A.mapsTo_chart 0 A.zero_mem)
  obtain ⟨_, _, hdf, _⟩ := A.tangent_image 0 A.zero_mem
  obtain ⟨L₀, e, he₀, heSub, he, hei⟩ :=
    Geo0702.Holonomy.Accessible.localImmersion_graph A.isOpen_domain f hf A.zero_mem hdf
  let G := f ∘ e.symm
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G e.target := hf.comp hei (fun _ hy => heSub (e.map_target hy))
  have he0t := e.map_source he₀
  have hG0 : G (e 0) = (A.chart q).val := by
    change f (e.symm (e 0)) = _
    rw [e.left_inv he₀]
    exact congrArg (fun p => (A.chart p).val) hq0
  let X' := coordinateLiftFamilyWithChart X c hc
  obtain ⟨Uₐ, W, hUₐ, hqUₐ, hW, hWeq⟩ := ambient_horizontal_coefficients X' 0 q
    A.chart A.chart_mem hqD hqc
  let V (j : Fin n) (y : Euclidean k) := L₀ (W j (G y))
  let U := e.target ∩ G ⁻¹' Uₐ
  have hU : IsOpen U := hG.continuousOn.isOpen_inter_preimage e.open_target hUₐ
  have h0U : e 0 ∈ U :=
    ⟨he0t, (show G (e 0) ∈ Uₐ by rwa [hG0])⟩
  have hV (j : Fin n) : ContDiffOn ℝ (⊤ : ℕ∞) (V j) U :=
    L₀.contDiff.comp_contDiffOn ((hW j).comp (hG.mono inter_subset_left) (fun _ hy => hy.2))
  let p (y : Euclidean k) := A.param X.field (e.symm y)
  have hp0 : p (e 0) = q := by
    change A.param X.field (e.symm (e 0)) = q
    rwa [e.left_inv he₀]
  have hpA : ContinuousAt (A.param X.field) (0 : Euclidean k) := by
    apply ContinuousWithinAt.continuousAt _ (A.isOpen_domain.mem_nhds A.zero_mem)
    exact (continuousWithinAt_iff_continuousAt_domRestrict _ A.zero_mem).mpr
      A.embedded.continuous.continuousAt
  have hpcont : ContinuousAt p (e 0) :=
    (show ContinuousAt (A.param X.field) (e.symm (e 0)) from
      (e.left_inv he₀).symm ▸ hpA).comp (e.symm.continuousAt he0t)
  have hes : ContDiffOn ℝ (⊤ : ℕ∞) e e.source :=
    (L₀.contDiff.comp_contDiffOn (hf.mono heSub)).congr fun y _ => he y
  refine ⟨e, U, V, he₀, heSub, hes, hei, hU, h0U, hV, ?_⟩
  have htend : Tendsto p (𝓝 (e 0)) (𝓝 q) :=
    Eq.mp (congrArg (fun p' : P => Tendsto p (𝓝 (e 0)) (𝓝 p')) hp0) hpcont
  have hWp := htend.eventually hWeq
  filter_upwards [hWp, e.open_target.mem_nhds he0t] with y hy hyt
  obtain ⟨hD, hC, hWsum⟩ := hy
  refine ⟨hyt, hD, hC, fun b => ?_⟩
  let z := e.symm y
  have hz : z ∈ e.source := e.map_target hyt
  have hzy : e z = y := e.right_inv hyt
  have hzD := heSub hz
  let eBase := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
    c hc (F.bundle.proj (p y)) hC
  let eAmbient := (P202.MetricData.tangentStructure F.bundle.totalManifold).fiberCoordinates.equiv
    A.chart A.chart_mem (p y) hD
  let w := ω.horizontalLift (p y) (eBase.symm b)
  have hsum : eAmbient w.val = ∑ j, b j • W j (G y) := hWsum b
  have hv : (∑ j, b j • V j y) = L₀ (eAmbient w.val) := by
    rw [hsum, map_sum]
    simp only [V, map_smul]
  obtain ⟨D₀, hD₀, _, hRange⟩ := A.tangent_image z hzD
  have hcoord : D₀ = eAmbient :=
    SmoothManifolds.TangentBundle.chartCoordinates_unique hD₀
      ((P202.MetricData.tangentStructure F.bundle.totalManifold).fiberCoordinates.isCoordinates
        A.chart A.chart_mem (p y) hD)
  have hRange' : LinearMap.range (fderiv ℝ f z).toLinearMap =
      Submodule.map eAmbient.toLinearMap (distribution X.field (p y)) := by
    exact hcoord ▸ hRange
  have hwr : eAmbient w.val ∈ LinearMap.range (fderiv ℝ f z).toLinearMap :=
    hRange'.symm ▸ ⟨w.val, horizontalSpace_le_distribution X (p y) w.property, rfl⟩
  obtain ⟨v, hvw⟩ := LinearMap.mem_range.mp hwr
  have hdfz := ((hf.contDiffAt (A.isOpen_domain.mem_nhds hzD)).differentiableAt
    (by simp)).hasFDerivAt
  have hdG := ((hG.contDiffAt (e.open_target.mem_nhds hyt)).differentiableAt
    (by simp)).hasFDerivAt
  have hdG' : HasFDerivAt G (fderiv ℝ G y) ((L₀ ∘ f) z) := by
    rwa [Function.comp_apply, ← he, hzy]
  have heq : G ∘ (L₀ ∘ f) =ᶠ[𝓝 z] f := by
    filter_upwards [e.open_source.mem_nhds hz] with z' hz'
    change f (e.symm (L₀ (f z'))) = f z'
    rw [← he, e.left_inv hz']
  have hcomp := hdG'.comp z (L₀.hasFDerivAt.comp z hdfz)
  have hder := (hcomp.congr_of_eventuallyEq heq.symm).unique hdfz
  change fderiv ℝ G y (∑ j, b j • V j y) = eAmbient w.val
  rw [hv, ← hvw]
  exact congrArg (fun L => (L : Euclidean k →L[ℝ] Euclidean (n + dim r)) v) hder


/-- A horizontal trace with constant velocity in the base chart projects
to the affine line with that velocity. -/
private theorem horizontal_trace_projects_affinely
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val)
    {δ : ℝ} (hδ : 0 < δ) (b : Euclidean n) :
    letI := F.topology
    ∀ (p : ℝ → P), (∀ t ∈ Ioo (-δ) δ, ∃ hp : F.bundle.proj (p t) ∈ c.source,
      let E := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
        c hc (F.bundle.proj (p t)) hp
      HasVelocityWithinAt F.bundle.totalManifold p (Ioo (-δ) δ) t
        ((ω.horizontalLift (p t) (E.symm b)).val)) →
    ∀ t ∈ Ioo (-δ) δ, (c (F.bundle.proj (p t))).val =
      (c (F.bundle.proj (p 0))).val + t • b := by
  letI := F.topology
  intro p hp
  let f (t : ℝ) := (c (F.bundle.proj (p t))).val
  let g (t : ℝ) := f 0 + t • b
  have hf (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : HasDerivAt f b t := by
    obtain ⟨hpc, hv⟩ := hp t ht
    have hv' := P202.Geometry.GaussLemma.velocity_smooth_postcomposition F.bundle.proj
      F.bundle.smooth_proj ht hv
    have hcoord := P202.Geometry.CurveCovariantDerivative.velocity_coordinates hv' ht c hc hpc
    let E := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
      c hc (F.bundle.proj (p t)) hpc
    change HasDerivWithinAt f (E (projectionDifferential F (p t)
      (ω.horizontalLift (p t) (E.symm b)).val)) (Ioo (-δ) δ) t at hcoord
    rw [ω.horizontalLift_projects, E.apply_symm_apply] at hcoord
    exact hcoord.hasDerivAt (isOpen_Ioo.mem_nhds ht)
  have hg (t : ℝ) : HasDerivAt g b t := by
    simpa [g] using ((hasDerivAt_id t).smul_const b).const_add (f 0)
  exact isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).deriv.trans (hg t).deriv.symm)
    ⟨neg_neg_of_pos hδ, hδ⟩ (by simp)

/-- A short horizontal flow in a single plaque, with the base coordinate
velocity and the initial plaque coordinate as independent parameters. -/
theorem exists_plaque_horizontal_flow
    (X : CoordinateLiftFamily F ω) (c : ModelChart n .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (q : P) (hqc : letI := F.topology; F.bundle.proj q ∈ c.source)
    {k : ℕ} :
    letI := F.topology
    ∀ (A : Specs.Geo0702.Holonomy.OrbitPlaques.Plaque X.field q k) (b₀ : Euclidean n),
    ∃ (e : OpenPartialHomeomorph (Euclidean k) (Euclidean k))
      (δ : ℝ) (W : Set (Euclidean n × Euclidean k))
      (φ : ℝ × (Euclidean n × Euclidean k) → Euclidean k),
      0 ∈ e.source ∧ e.source ⊆ A.domain ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e e.source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target ∧
      0 < δ ∧ IsOpen W ∧ (b₀, e 0) ∈ W ∧
      ContDiffOn ℝ (⊤ : ℕ∞) φ (Ioo (-δ) δ ×ˢ W) ∧
      (∀ z ∈ W, φ (0, z) = z.2) ∧
      ∀ z ∈ W, ∀ t ∈ Ioo (-δ) δ,
        let p := A.param X.field (e.symm (φ (t, z)))
        φ (t, z) ∈ e.target ∧
        (c (F.bundle.proj p)).val =
          (c (F.bundle.proj (A.param X.field (e.symm z.2)))).val + t • z.1 ∧
        ∃ hC : F.bundle.proj p ∈ c.source,
          let eBase := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
            c hc (F.bundle.proj p) hC
          HasVelocityWithinAt F.bundle.totalManifold
            (fun s => A.param X.field (e.symm (φ (s, z)))) (Ioo (-δ) δ) t
            ((ω.horizontalLift p (eBase.symm z.1)).val) := by
  letI := F.topology
  intro A b₀
  obtain ⟨e, U, V, h0, heA, heD, heS, hU, h0U, hV, heq⟩ :=
    plaque_horizontal_equation X c hc q hqc A
  obtain ⟨O, hOE, hO, h0O⟩ := mem_nhds_iff.mp (heq.and (hU.mem_nhds h0U))
  obtain ⟨δ, W, φ, hδ, hW, hbW, hφS, hφ0, hφD⟩ :=
    exists_parameter_flow hO V (fun j => (hV j).mono (fun _ hz => (hOE hz).2)) b₀ h0O
  refine ⟨e, δ, W, φ, h0, heA, heD, heS, hδ, hW, hbW, hφS, hφ0, ?_⟩
  intro z hz
  let J := Ioo (-δ) δ
  let f (t : ℝ) := φ (t, z)
  let p (t : ℝ) := A.param X.field (e.symm (f t))
  have htarget (t : ℝ) (ht : t ∈ J) : f t ∈ e.target :=
    ((hOE (hφD z hz t ht).1).1).choose
  have hf : ContinuousOn f J :=
    hφS.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, hz⟩)
  have he' : ContinuousOn (fun t => e.symm (f t)) J :=
    e.symm.continuousOn.comp hf htarget
  have hparam : ContinuousOn (A.param X.field) A.domain :=
    continuousOn_iff_continuous_domRestrict.mpr A.embedded.continuous
  have hp : ContinuousOn p J :=
    hparam.comp he' (fun t ht => heA (e.map_target (htarget t ht)))
  have hvel (t : ℝ) (ht : t ∈ J) : ∃ hC : F.bundle.proj (p t) ∈ c.source,
      let eBase := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
        c hc (F.bundle.proj (p t)) hC
      HasVelocityWithinAt F.bundle.totalManifold p J t
        ((ω.horizontalLift (p t) (eBase.symm z.1)).val) := by
    obtain ⟨htO, htD⟩ := hφD z hz t ht
    obtain ⟨hy, hd, hc', hder⟩ := (hOE htO).1
    refine ⟨hc', hp t ht, A.chart, A.chart_mem, hd, ?_⟩
    let G (y : Euclidean k) := (A.chart (A.param X.field (e.symm y))).val
    have hG : ContDiffOn ℝ (⊤ : ℕ∞) G e.target :=
      A.smooth_coordinates.comp heS (fun _ hy' => heA (e.map_target hy'))
    have hdG := ((hG.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hD := hdG.comp_hasDerivAt t htD
    have heq := hder z.1
    dsimp only at heq
    rw [← heq]
    exact hD.hasDerivWithinAt
  intro t ht
  refine ⟨htarget t ht, ?_, hvel t ht⟩
  have hproj := horizontal_trace_projects_affinely c hc hδ z.1 p hvel t ht
  have hp0 : p 0 = A.param X.field (e.symm z.2) := by
    change A.param X.field (e.symm (φ (0, z))) = _
    rw [hφ0 z hz]
  exact hproj.trans (congrArg (fun q : P => (c (F.bundle.proj q)).val + t • z.1) hp0)

theorem FrameTransport.reverse (γ : PiecewiseSmoothPath S 0 1)
    {s t : Icc (0 : ℝ) 1} {p q : P} (h : FrameTransport C γ s t p q) :
    FrameTransport C γ t s q p := by
  obtain ⟨hp, hq, heq⟩ := h
  refine ⟨hq, hp, fun z => ?_⟩
  rw [heq]
  change _ = fiberCastValue (representative_apply γ s)
    (P202.ParallelData.transport C (representative γ) t s
      (fiberCastValue (representative_apply γ t).symm
        (fiberCastValue (representative_apply γ t)
          (P202.ParallelData.transport C (representative γ) s t
            (fiberCastValue (representative_apply γ s).symm
              (fiberCastValue hp (p.val.2.val z)))))))
  have cast_cancel {x y : M} (hxy : x = y) (w : E x) :
      fiberCastValue hxy.symm (fiberCastValue hxy w) = w := by
    cases hxy
    rfl
  rw [cast_cancel, (Geo0701.C0104.transport_inverse C (representative γ) s t).1, cast_cancel]

/-- Parallel transport defines a unique orthonormal frame at the target parameter. -/
theorem existsUnique_frameTransport
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (γ : PiecewiseSmoothPath S 0 1) (s t : Icc (0 : ℝ) 1) (p : P)
    (hp : p.val.1 = γ s) : ∃! q : P, FrameTransport C γ s t p q := by
  let e : MetricFrame (r := r) (g.form (γ s)) := castMetricFrame g hp p.val.2
  have he (z : Euclidean r) : e.val z = fiberCastValue hp (p.val.2.val z) :=
    castMetricFrame_apply g hp p.val.2 z
  obtain ⟨c, hc, _⟩ := Geo0702.Holonomy.HorizontalPaths.exists_transportMetricFrame g C hC γ s e
  let q : P := ⟨⟨γ t, c t⟩, trivial⟩
  have hq (z : Euclidean r) : q.val.2.val z =
      transportAtValue C γ s t (fiberCastValue hp (p.val.2.val z)) := by
    rw [← he]
    exact hc t z
  refine ⟨q, ⟨hp, rfl, hq⟩, ?_⟩
  rintro q' ⟨_, hq', heq'⟩
  exact frame_eq_of_common_base hq' (show q.val.1 = γ t from rfl)
    (fun z => (heq' z).trans (hq z).symm)

/-- The endpoint of a smooth path lifted from a reachable frame remains
in the orbit, and agrees with the connection's transport. -/
private theorem exists_ambientTransportPath
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (γ : PiecewiseSmoothPath S 0 1)
    (hγ : SmoothOnInterval S (IccExtend γ.ordered γ.toFun) 0 1)
    (p : P) (hp : p.val.1 = γ.start) :
    letI := F.topology
    ∃ c : Icc (0 : ℝ) 1 → P,
      HorizontalOn F ω γ.ordered unitSubdivision c ∧
      c ⟨0, by norm_num⟩ = p ∧
      ∀ t, FrameTransport C γ ⟨0, by norm_num⟩ t p (c t) := by
  letI := F.topology
  let A := Geo0702.OrthogonalGroup.orthogonalAtlas r
  let s : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr γ.ordered⟩
  let e : MetricFrame (r := r) (g.form (γ s)) := castMetricFrame g hp p.val.2
  have hs (i : ℕ) (hi : i < unitSubdivision.count) :
      SmoothOnInterval S (IccExtend γ.ordered γ.toFun)
        (unitSubdivision.point i) (unitSubdivision.point (i + 1)) := by
    have hzero : i = 0 := Nat.lt_one_iff.mp hi
    subst i
    simpa only [unitSubdivision, zero_add, Nat.cast_zero, Nat.cast_one] using hγ
  obtain ⟨c, hc, hbase, hval, _⟩ := Geo0702.Holonomy.HorizontalPaths.horizontalPathLift g C
    A F ω (matrixGroup_down_smooth (ω := ω)) (matrixGroup_up_smooth (ω := ω)) hC
    γ unitSubdivision hs s e
  have hstart : c s = p := by
    apply frame_eq_of_common_base (hbase s) hp
    intro z
    exact (hval s z).trans ((parallelTransportAt_self C γ s (e.val z)).trans
      (castMetricFrame_apply g hp p.val.2 z))
  refine ⟨c, hc, hstart, fun t => ⟨hp, hbase t, ?_⟩⟩
  intro z
  exact (hval t z).trans (congrArg (transportAtValue C γ s t)
    (castMetricFrame_apply g hp p.val.2 z))

/-- The transported frame curve lifts to the chosen intrinsic orbit atlas,
with its horizontal equation and its endpoint transport identities. -/
theorem exists_orbitTransportPath
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (X : CoordinateLiftFamily F ω) (u₀ : P)
    (D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀)
    (hD : LiftsHorizontalPaths X u₀ D)
    (γ : PiecewiseSmoothPath S 0 1)
    (hγ : SmoothOnInterval S (IccExtend γ.ordered γ.toFun) 0 1)
    (p : OrbitPoints X u₀) (hp : p.val.val.1 = γ.start) :
    letI := F.topology
    letI := D.topology
    ∃ c : Icc (0 : ℝ) 1 → OrbitPoints X u₀,
      Continuous c ∧ SmoothOnInterval D.manifold (IccExtend γ.ordered c) 0 1 ∧
      HorizontalOn F ω γ.ordered unitSubdivision (fun t => (c t).val) ∧
      c ⟨0, by norm_num⟩ = p ∧
      ∀ t, FrameTransport C γ ⟨0, by norm_num⟩ t p.val (c t).val := by
  letI := F.topology
  letI := D.topology
  obtain ⟨c, hc, h0, hT⟩ := exists_ambientTransportPath (ω := ω) hC γ hγ p.val hp
  obtain ⟨cQ, he, hcont, hsm⟩ := hD γ.ordered unitSubdivision c hc (h0.symm ▸ p.property)
  have hval : (fun t => (cQ t).val) = c := funext he
  refine ⟨cQ, hcont, ?_, hval.symm ▸ hc, Subtype.ext ((he _).trans h0), ?_⟩
  · simpa only [unitSubdivision, zero_add, Nat.cast_zero, Nat.cast_one]
      using (hsm 0 (by decide : 0 < unitSubdivision.count))
  · intro t
    rw [he t]
    exact hT t

theorem orbit_transportEndpoint
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (X : CoordinateLiftFamily F ω) (u₀ : P)
    (γ : PiecewiseSmoothPath S 0 1)
    (hγ : SmoothOnInterval S (IccExtend γ.ordered γ.toFun) 0 1)
    (p : OrbitPoints X u₀) (hp : p.val.val.1 = γ.start) :
    ∃ q : OrbitPoints X u₀,
      FrameTransport C γ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ p.val q.val := by
  letI := F.topology
  obtain ⟨c, hc, h0, hT⟩ := exists_ambientTransportPath (ω := ω) hC γ hγ p.val hp
  let t : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr γ.ordered⟩
  have hq : c t ∈ orbit X.field u₀ := horizontalOn_mem_orbit X γ.ordered unitSubdivision
    c hc u₀ (h0.symm ▸ p.property) t
  exact ⟨⟨c t, hq⟩, hT t⟩

private theorem withinVelocity_mono {J I : Set ℝ} {t : ℝ} :
    letI := F.topology
    ∀ {f : ℝ → P} {v : TangentSpace F.bundle.totalManifold (f t)},
    HasVelocityWithinAt F.bundle.totalManifold f I t v → J ⊆ I →
    HasVelocityWithinAt F.bundle.totalManifold f J t v := by
  letI := F.topology
  rintro f v ⟨hc, d, hd, hp, hv⟩ hJI
  exact ⟨hc.mono hJI, d, hd, hp, hv.mono hJI⟩

private theorem velocity_shift {J I : Set ℝ} {a t : ℝ}
    (hJI : MapsTo (fun s : ℝ => s - a) J I) :
    letI := F.topology
    ∀ (f : ℝ → P) {v : TangentSpace F.bundle.totalManifold (f (t - a))},
    HasVelocityWithinAt F.bundle.totalManifold f I (t - a) v →
    HasVelocityWithinAt F.bundle.totalManifold (fun s => f (s - a)) J t v := by
  letI := F.topology
  intro f v hv
  obtain ⟨h, d, hd, hp, hder⟩ := hv
  have hshift : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
  refine ⟨h.comp (f := fun s : ℝ => s - a) hshift.continuousAt.continuousWithinAt hJI,
    d, hd, hp, ?_⟩
  have hv' := hder.scomp t hshift.hasDerivWithinAt hJI
  rw [one_smul] at hv'
  exact hv'

private theorem radial_curve_equation
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val)
    {p x : M} {ε : ℝ} (hp : p ∈ coordinateBall c p ε) (hx : x ∈ coordinateBall c p ε)
    (hball : ∀ z ∈ Metric.ball (c p).val ε,
      (⟨z, mem_univ z⟩ : ModelSpace n .euclidean) ∈ c.target)
    (γ : PiecewiseSmoothPath S 0 1) (hγ : IsRadialPath c p x γ) :
    letI := F.topology
    ∀ (q : Icc (0 : ℝ) 1 → P),
      HorizontalOn F ω γ.ordered unitSubdivision q →
      (∀ t, F.bundle.proj (q t) = γ t) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ hbase : F.bundle.proj (IccExtend γ.ordered q t) ∈ c.source,
        let e := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
          c hc (F.bundle.proj (IccExtend γ.ordered q t)) hbase
        HasVelocityWithinAt F.bundle.totalManifold (IccExtend γ.ordered q) (Icc 0 1) t
          ((ω.horizontalLift (IccExtend γ.ordered q t) (e.symm ((c x).val - (c p).val))).val) := by
  letI := F.topology
  intro q hq hproj t ht
  let f := IccExtend γ.ordered q
  let b := (c x).val - (c p).val
  let y (s : ℝ) := (1 - s) • (c p).val + s • (c x).val
  have hcoord (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      F.bundle.proj (f s) ∈ c.source ∧ (c (F.bundle.proj (f s))).val = y s := by
    have htarget : (⟨y s, mem_univ _⟩ : ModelSpace n .euclidean) ∈ c.target := by
      apply hball
      simpa only [y, AffineMap.lineMap_apply_module] using
        (convex_ball _ _).lineMap_mem hp.2 hx.2 hs
    have hpr : F.bundle.proj (f s) = c.symm ⟨y s, mem_univ _⟩ :=
      (congrArg F.bundle.proj (IccExtend_val γ.ordered q ⟨s, hs⟩)).trans
        ((hproj ⟨s, hs⟩).trans (hγ ⟨s, hs⟩))
    rw [hpr]
    exact ⟨c.map_target htarget, congrArg Subtype.val (c.right_inv htarget)⟩
  have hpiece := (hq.2 0 (by decide)).2
  have hpiece' : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : TangentSpace F.bundle.totalManifold (f t),
      HasVelocityWithinAt F.bundle.totalManifold f (Icc 0 1) t w ∧
        w ∈ horizontalSpace F.bundle ω.connection (f t) := by
    simpa only [unitSubdivision, zero_add, Nat.cast_zero, Nat.cast_one] using hpiece
  obtain ⟨w, hw, hwh⟩ := hpiece' t ht
  let e := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
    c hc (F.bundle.proj (f t)) (hcoord t ht).1
  have hder := P202.Geometry.CurveCovariantDerivative.velocity_coordinates
    (withinVelocity_comp F.bundle.smooth_proj ht hw) ht c hc (hcoord t ht).1
  have hyDer : HasDerivAt y b t := by
    have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const
      (c p).val).add ((hasDerivAt_id t).smul_const (c x).val)
    have hb : ((0 : ℝ) - 1) • (c p).val + (1 : ℝ) • (c x).val = b := by
      simp [b, sub_eq_add_neg, add_comm]
    rw [hb] at hd
    exact hd
  have hDy := hyDer.hasDerivWithinAt.congr
    (fun s hs => (hcoord s hs).2) (hcoord t ht).2
  have he : e (projectionDifferential F (f t) w) = b :=
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ hder hDy
  have he' : e.symm b = projectionDifferential F (f t) w := by
    rw [← he, LinearEquiv.symm_apply_apply]
  refine ⟨(hcoord t ht).1, ?_⟩
  change HasVelocityWithinAt _ f _ t ((ω.horizontalLift (f t) (e.symm b)).val)
  rw [he']
  have hi : ω.horizontalLift (f t) (projectionDifferential F (f t) w) =
      ⟨w, hwh⟩ := by
    apply (ω.horizontalLift (f t)).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply e.injective
    rw [← ω.horizontalLift_projects (f t) ((ω.horizontalLift (f t)).symm ⟨w, hwh⟩)]
    simp
  rw [hi]
  exact hw

private theorem all_times_of_local_continuation
    {good : Icc (0 : ℝ) 1 → Prop} (hzero : good ⟨0, by norm_num⟩)
    (hlocal : ∀ t, ∃ V ∈ 𝓝 t, ∀ s ∈ V, good s → ∀ w ∈ V, good w) :
    ∀ t, good t := by
  let J := Icc (0 : ℝ) 1
  letI := isPreconnected_iff_preconnectedSpace.mp (convex_Icc (0 : ℝ) 1).isPreconnected
  let A : Set J := {t | good t}
  have hopen : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht => by
    obtain ⟨V, hV, hprop⟩ := hlocal t
    exact mem_of_superset hV (hprop t (mem_of_mem_nhds hV) ht)
  have hclosed : IsClosed A := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht => by
    obtain ⟨V, hV, hprop⟩ := hlocal t
    apply mem_of_superset hV
    intro s hs hgood
    exact ht (hprop s hs hgood t (mem_of_mem_nhds hV)))
  have hfull : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, hzero⟩
  intro t
  change t ∈ A
  rw [hfull]
  trivial

set_option maxHeartbeats 2000000 in
/-- Smoothness of radial transport in the given intrinsic orbit atlas. -/
theorem exists_smooth_radial_section : Specs.Geo0702.Holonomy.LeafRadialSection.SmoothRadialSection.{u,v} := by
  classical
  intro n r M _ S ι E _ _ _ B g C L H F ω hC X u₀ D hD c hc p ε hp hball q₀ hq₀
  letI := F.topology
  letI := D.topology
  let U := coordinateBall c p ε
  let hU := coordinateBall_isOpen c p ε
  let T := Specs.Geo0702.Holonomy.OrbitData.openManifold S (⟨U, hU⟩ : TopologicalSpace.Opens M)
  let I := Icc (0 : ℝ) 1
  let t₀ : I := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let t₁ : I := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have paths (x : U) := exists_radialPath c hc hp x.property hball
  choose γ hγ hγ₀ hγ₁ hγsmooth using paths
  have lifts (x : U) := exists_orbitTransportPath hC X u₀ D hD (γ x) (hγsmooth x) q₀
    ((F.projection q₀.val).symm.trans (hq₀.trans (hγ₀ x).symm))
  choose Q hQcont _ hQhorizontal hQzero hQtrans using lifts
  have hproj (x : U) (t : I) : F.bundle.proj (Q x t).val = γ x t :=
    (F.projection _).trans (hQtrans x t).choose_spec.choose
  let b (x : U) := (c x.val).val - (c p).val
  let f (x : U) := IccExtend (γ x).ordered (fun t => (Q x t).val)
  have hf (x : U) (t : ℝ) (ht : t ∈ I) :
      ∃ hp : F.bundle.proj (f x t) ∈ c.source,
        let e := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv
          c hc (F.bundle.proj (f x t)) hp
        HasVelocityWithinAt F.bundle.totalManifold (f x) I t
          ((ω.horizontalLift (f x t) (e.symm (b x))).val) :=
    radial_curve_equation c hc hp x.property hball (γ x) (hγ x)
      _ (hQhorizontal x) (hproj x) t ht
  have hfval (x : U) (t : I) : f x t.val = (Q x t).val :=
    IccExtend_val (γ x).ordered (fun t => (Q x t).val) t
  refine ⟨hU, fun x => Q x t₁, ?_, ?_⟩
  · intro x₀
    let cU : ModelChart n .euclidean U := c.subtypeRestr (s := ⟨U, hU⟩) ⟨x₀⟩
    have hcU : cU ∈ T.smoothStructure.val := by
      dsimp only [T]
      rw [Specs.Geo0702.Holonomy.OrbitData.openManifold_atlas]
      exact SmoothManifolds.subset_maximalExtension
        (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U hU)
        ⟨⟨x₀⟩, c, hc, rfl⟩
    have hxU (x : U) : x ∈ cU.source := by
      simpa only [cU, OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using x.property.1
    have hbchart : Continuous (fun x : U => (c x.val).val) :=
      ((continuous_subtype_val.comp_continuousOn c.continuousOn).mono
        (show U ⊆ c.source from inter_subset_left)).domRestrict
    have hbcont : Continuous b := hbchart.sub continuous_const
    -- For the fixed endpoint parameter, propagate the smooth germ in time.
    let good (t : I) := ManifoldSmoothAt T.smoothStructure.val D.manifold.smoothStructure.val
      (fun x => Q x t) x₀
    suffices hgood : ∀ t, good t from hgood t₁
    apply all_times_of_local_continuation (good := good)
    · have hzero : (fun x => Q x t₀) = fun _ => q₀ := funext hQzero
      change ManifoldSmoothAt _ _ (fun x => Q x t₀) x₀
      rw [hzero]
      exact ⟨continuousAt_const, fun e _ d _ _ _ =>
        ⟨univ, isOpen_univ, trivial, fun _ => (d q₀).val, contDiffOn_const, EventuallyEq.rfl⟩⟩
    intro t
    obtain ⟨A, hA⟩ := D.centered_chart (Q x₀ t)
    obtain ⟨d, hd, hdtarget, hdParam⟩ := D.plaque_chart (Q x₀ t) A
    let embed (y : Euclidean (orbitDimension X u₀)) :
        ModelSpace (orbitDimension X u₀) .euclidean := ⟨y, mem_univ y⟩
    have hpar (y : Euclidean (orbitDimension X u₀)) (hy : y ∈ A.domain) :
        (d.symm (embed y)).val = A.param X.field y :=
      hdParam _ (by rw [hdtarget]; exact hy)
    have ht0 : d.symm (embed 0) = Q x₀ t :=
      Subtype.ext ((hpar 0 A.zero_mem).trans hA)
    have htD : embed 0 ∈ d.target := by rw [hdtarget]; exact A.zero_mem
    have htS : Q x₀ t ∈ d.source := ht0 ▸ d.map_target htD
    have hdt : (d (Q x₀ t)).val = 0 :=
      congrArg Subtype.val (ht0 ▸ d.right_inv htD)
    have hbase : F.bundle.proj (Q x₀ t).val ∈ c.source :=
      hfval x₀ t ▸ (hf x₀ t.val t.property).choose
    obtain ⟨e, δ, W, φ, hzero, heA, heD, heInv, hδ, hW, hW₀, hφ, hφ₀, hφvel⟩ :=
      exists_plaque_horizontal_flow X c hc (Q x₀ t).val hbase A (b x₀)
    let V : Set I := {s | |s.val - t.val| < δ / 2 ∧ Q x₀ s ∈ d.source ∧
      (d (Q x₀ s)).val ∈ e.source ∧ (b x₀, e (d (Q x₀ s)).val) ∈ W}
    have hct : ContinuousAt (fun s : I => (d (Q x₀ s)).val) t :=
      (continuous_subtype_val.continuousAt.comp (d.continuousAt htS)).comp (hQcont x₀).continuousAt
    have hV : V ∈ 𝓝 t := by
      have h1 : ∀ᶠ s : I in 𝓝 t, |s.val - t.val| < δ / 2 :=
        ((continuous_subtype_val.sub continuous_const).abs.continuousAt).eventually_lt
          continuousAt_const (by simpa using half_pos hδ)
      have h2 : ∀ᶠ s : I in 𝓝 t, Q x₀ s ∈ d.source :=
        (hQcont x₀).continuousAt.preimage_mem_nhds (d.open_source.mem_nhds htS)
      have h3 : ∀ᶠ s : I in 𝓝 t, (d (Q x₀ s)).val ∈ e.source :=
        hct.preimage_mem_nhds (e.open_source.mem_nhds (hdt.symm ▸ hzero))
      have hc4 : ContinuousAt (fun s : I => (b x₀, e (d (Q x₀ s)).val)) t :=
        continuousAt_const.prodMk ((e.continuousAt (hdt.symm ▸ hzero)).comp hct)
      have h4 : ∀ᶠ s : I in 𝓝 t, (b x₀, e (d (Q x₀ s)).val) ∈ W :=
        hc4.preimage_mem_nhds (hW.mem_nhds
        (show (b x₀, e (d (Q x₀ t)).val) ∈ W by rwa [hdt]))
      exact h1.and (h2.and (h3.and h4))
    refine ⟨V, hV, ?_⟩
    intro s hs hgood w hw
    have hdiff : w.val - s.val ∈ Ioo (-δ) δ := by
      have hws := abs_lt.mp hw.1
      have hss := abs_lt.mp hs.1
      exact ⟨by linarith [hws.1, hss.2], by linarith [hws.2, hss.1]⟩
    let z (x : U) : Euclidean n × Euclidean (orbitDimension X u₀) :=
      (b x, e (d (Q x s)).val)
    have hcs : ContinuousAt (fun x => Q x s) x₀ := hgood.1
    have hcds : ContinuousAt (fun x => (d (Q x s)).val) x₀ :=
      (continuous_subtype_val.continuousAt.comp (d.continuousAt hs.2.1)).comp
        (f := fun x => Q x s) hcs
    have hcz : ContinuousAt z x₀ :=
      hbcont.continuousAt.prodMk ((e.continuousAt hs.2.2.1).comp
        (f := fun x => (d (Q x s)).val) hcds)
    have hzs : ∀ᶠ x in 𝓝 x₀, Q x s ∈ d.source :=
      hcs.preimage_mem_nhds (d.open_source.mem_nhds hs.2.1)
    have hze : ∀ᶠ x in 𝓝 x₀, (d (Q x s)).val ∈ e.source :=
      hcds.preimage_mem_nhds (e.open_source.mem_nhds hs.2.2.1)
    have hzw : ∀ᶠ x in 𝓝 x₀, z x ∈ W := hcz.preimage_mem_nhds (hW.mem_nhds hs.2.2.2)
    have hz := hzs.and (hze.and hzw)
    let R (x : U) := e.symm (φ (w.val - s.val, z x))
    -- Compare the restarted plaque flow and the actual lift on their common interval.
    have hRestart : ∀ᶠ x in 𝓝 x₀, R x ∈ A.domain ∧ d.symm (embed (R x)) = Q x w := by
      filter_upwards [hz] with x hx
      let J := I ∩ (fun a : ℝ => a - s.val) ⁻¹' Ioo (-δ) δ
      have hJ : OrdConnected J :=
        (convex_Icc (0 : ℝ) 1).ordConnected.inter
          (show OrdConnected ((fun a : ℝ => a - s.val) ⁻¹' Ioo (-δ) δ) by
            rw [show ((fun a : ℝ => a - s.val) ⁻¹' Ioo (-δ) δ) = Ioo (s.val - δ) (s.val + δ) by
              ext a
              change _ ∧ _ ↔ _
              constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith, by linarith⟩]
            exact (convex_Ioo _ _).ordConnected)
      let k (a : ℝ) := A.param X.field (e.symm (φ (a - s.val, z x)))
      have hin : s.val ∈ J := ⟨s.property, by simpa using
        (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨neg_neg_of_pos hδ, hδ⟩)⟩
      have hout : w.val ∈ J := ⟨w.property, hdiff⟩
      have hinit : f x s.val = k s.val := by
        rw [hfval]
        change _ = A.param X.field (e.symm (φ (s.val - s.val, z x)))
        rw [sub_self, hφ₀ _ hx.2.2]
        change _ = A.param X.field (e.symm (e (d (Q x s)).val))
        rw [e.left_inv hx.2.1, ← hpar _ (heA hx.2.1)]
        exact congrArg Subtype.val (d.left_inv hx.1).symm
      have hEq := horizontal_equation_unique X c hc (b x) hJ (f x) k
        (fun a ha => ⟨(hf x a ha.1).choose,
          withinVelocity_mono (hf x a ha.1).choose_spec inter_subset_left⟩)
        (fun a ha => by
          obtain ⟨_, _, hbase, hv⟩ := hφvel _ hx.2.2 _ ha.2
          exact ⟨hbase, velocity_shift (fun _ hy => hy.2) _ hv⟩)
        s.val hin hinit hout
      have hy : R x ∈ A.domain := heA (e.map_target (hφvel _ hx.2.2 _ hdiff).1)
      refine ⟨hy, Subtype.ext ?_⟩
      rw [hpar _ hy]
      exact hEq.symm.trans (hfval x w)
    have hR₀ := hRestart.self_of_nhds
    have hRtarget : embed (R x₀) ∈ d.target := by rw [hdtarget]; exact hR₀.1
    have hRsource : Q x₀ w ∈ d.source := hR₀.2 ▸ d.map_target hRtarget
    have hφT : φ (w.val - s.val, z x₀) ∈ e.target := (hφvel _ hs.2.2.2 _ hdiff).1
    have hztc : ContinuousAt (fun x => (w.val - s.val, z x)) x₀ :=
      continuousAt_const.prodMk hcz
    have hφc : ContinuousAt φ (w.val - s.val, z x₀) :=
      hφ.continuousOn.continuousAt ((isOpen_Ioo.prod hW).mem_nhds ⟨hdiff, hs.2.2.2⟩)
    have hRcont : ContinuousAt R x₀ :=
      (e.symm.continuousAt hφT).comp (f := fun x => φ (w.val - s.val, z x))
        (hφc.comp (f := fun x => (w.val - s.val, z x)) hztc)
    have hEmb : Continuous embed := continuous_id.subtype_mk _
    have hRemb : ContinuousAt (fun x => embed (R x)) x₀ :=
      hEmb.continuousAt.comp (f := R) hRcont
    have hcont : ContinuousAt (fun x => Q x w) x₀ :=
      ((d.symm.continuousAt hRtarget).comp (f := fun x => embed (R x)) hRemb).congr
        (hRestart.mono fun _ h => h.2)
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
      T.smoothStructure.property.1 D.manifold.smoothStructure.property.1 _ _).mpr
    refine ⟨hcont, cU, hcU, d, hd, hxU x₀, hRsource, ?_⟩
    obtain ⟨T₀, hT₀, hx₀, G, hG, hGeq⟩ := hgood.2 cU hcU d hd (hxU x₀) hs.2.1
    let Z (y : Euclidean n) := (y - (c p).val, e (G y))
    have hZ₀ : Z (cU x₀).val = z x₀ := by
      change (_, _) = (_, _)
      rw [hGeq.eq_of_nhds]
      rfl
    let N₀ := T₀ ∩ G ⁻¹' e.source
    have hN₀ : IsOpen N₀ := hG.continuousOn.isOpen_inter_preimage hT₀ e.open_source
    have hxN₀ : (cU x₀).val ∈ N₀ := ⟨hx₀, by
      change G (cU x₀).val ∈ e.source
      exact hGeq.eq_of_nhds.symm ▸ hs.2.2.1⟩
    have hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z N₀ :=
      (contDiff_id.sub contDiff_const).contDiffOn.prodMk
        (heD.comp (hG.mono inter_subset_left) inter_subset_right)
    let zt (y : Euclidean n) := (w.val - s.val, Z y)
    have hzt : ContDiffOn ℝ (⊤ : ℕ∞) zt N₀ := contDiffOn_const.prodMk hZ
    let N₁ := N₀ ∩ zt ⁻¹' (Ioo (-δ) δ ×ˢ W)
    have hN₁ : IsOpen N₁ := hzt.continuousOn.isOpen_inter_preimage hN₀ (isOpen_Ioo.prod hW)
    have hxN₁ : (cU x₀).val ∈ N₁ :=
      ⟨hxN₀, show (w.val - s.val, Z (cU x₀).val) ∈ Ioo (-δ) δ ×ˢ W by
        rw [hZ₀]
        exact ⟨hdiff, hs.2.2.2⟩⟩
    have hφZ : ContDiffOn ℝ (⊤ : ℕ∞) (φ ∘ zt) N₁ :=
      hφ.comp (hzt.mono inter_subset_left) inter_subset_right
    let N := N₁ ∩ (φ ∘ zt) ⁻¹' e.target
    let K (y : Euclidean n) := e.symm (φ (zt y))
    have hN : IsOpen N := hφZ.continuousOn.isOpen_inter_preimage hN₁ e.open_target
    have hxN : (cU x₀).val ∈ N :=
      ⟨hxN₁, show φ (w.val - s.val, Z (cU x₀).val) ∈ e.target from hZ₀.symm ▸ hφT⟩
    have hKN : ContDiffOn ℝ (⊤ : ℕ∞) K N :=
      heInv.comp (hφZ.mono inter_subset_left) inter_subset_right
    refine ⟨N, hN, hxN, K, hKN, ?_⟩
    filter_upwards [hGeq, hRestart] with x hx hr
    have hKx : K (cU x).val = R x := by
      change e.symm (φ (_, (_, e (G (cU x).val)))) = _
      rw [hx]
      rfl
    change K (cU x).val = (d (Q x w)).val
    rw [hKx, ← hr.2, d.right_inv (by rw [hdtarget]; exact hr.1)]
  · intro x
    exact ⟨(hproj x t₁).trans (hγ₁ x), γ x, hγ x,
      hQtrans x t₁, FrameTransport.reverse (γ x) (hQtrans x t₁)⟩

end Leaf

/-- Transport to another fibre commutes with applying the same matrix to both frames. -/
theorem frameTransport_right :
    Specs.Geo0702.Holonomy.LeafRadialSection.FrameTransportRight.{u,v} := by
  intro n r M _ S ι E _ _ _ B g C _ L H F γ s t p q h k
  letI := F.topology
  obtain ⟨hp, hq, heq⟩ := h
  have cast_eq {x y : M} (hxy : x = y) (v : E x) :
      fiberCastValue hxy v = cast (congrArg E hxy) v := by
    cases hxy
    rfl
  have action_cast (q : {p : FrameTotal g // True}) :
      ∃ hq : (F.bundle.action.act q k).val.1 = q.val.1, ∀ z,
        fiberCastValue hq ((F.bundle.action.act q k).val.2.val z) =
          q.val.2.val ((k.down : Mat r) *ᵥ z) := by
    let q' := F.bundle.action.act q k
    have hq : q'.val.1 = q.val.1 :=
      (F.projection q').symm.trans ((F.bundle.proj_act q k).trans (F.projection q))
    exact ⟨hq, fun z => (cast_eq hq _).trans (F.action q k z)⟩
  obtain ⟨ha, ha'⟩ := action_cast p
  obtain ⟨hb, hb'⟩ := action_cast q
  refine ⟨ha.trans hp, hb.trans hq, fun z => ?_⟩
  let y := (k.down : Mat r) *ᵥ z
  have Hq : fiberCastValue (hb.trans hq) ((F.bundle.action.act q k).val.2.val z) =
      fiberCastValue hq (q.val.2.val y) :=
    (fiberCastValue_trans hb hq _).symm.trans (congrArg (fiberCastValue hq) (hb' z))
  have Hp : fiberCastValue (ha.trans hp) ((F.bundle.action.act p k).val.2.val z) =
      fiberCastValue hp (p.val.2.val y) :=
    (fiberCastValue_trans ha hp _).symm.trans (congrArg (fiberCastValue hp) (ha' z))
  exact Hq.trans ((heq y).trans (congrArg (transportAtValue C γ s t) Hp.symm))

end Geo0702.Holonomy.LeafRadialSection
