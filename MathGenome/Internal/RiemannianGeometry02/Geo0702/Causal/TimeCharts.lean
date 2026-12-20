import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeCharts
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeTopology
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SliceStructures
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.Frobenius
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics
import Mathlib.Topology.Maps.Proper.Basic

set_option autoImplicit false

namespace Geo0702.Causal.TimeCharts

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
open _root_.P202.MetricData
open _root_.Geo0701.PseudoMetricData.Specs (ofRiemannian)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.TimeCharts
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {g : LorentzMetric S}

/-- Put the time component of the adapted Lorentz frame in slot zero. -/
private def joinCoordinates (m : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] Euclidean (m + 1) :=
  (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (WithLp.linearEquiv 2 ℝ (Fin m → ℝ))).trans
    ((LinearEquiv.piOptionEquivProd ℝ (M := fun _ : Option (Fin m) => ℝ)).symm.trans
      (LinearEquiv.piCongrLeft ℝ (fun _ : Option (Fin m) => ℝ) (finSuccEquiv m)).symm)

private theorem existsPositiveChart (o : TimeOrientation g) (p : M) :
    ∃ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source),
      ∀ v : TangentSpace S p, v ∈ o.closedFuture p → v ≠ 0 →
        0 < (tangentStructure S).fiberCoordinates.equiv e he p hp v
          ⟨0, lt_of_lt_of_le (by decide : 0 < 2) g.dimension⟩ := by
  classical
  cases n with
  | zero => have := g.dimension; omega
  | succ m =>
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
    obtain ⟨E, _, _, _, hclosed, _⟩ := ConeAlgebra.adaptedCoordinates o p
    let K := (tangentStructure S).fiberCoordinates
    let L : Euclidean (m + 1) ≃L[ℝ] Euclidean (m + 1) :=
      ((K.equiv c hc p hp).symm.trans (E.trans (joinCoordinates m))).toContinuousLinearEquiv
    let e : ModelChart (m + 1) .euclidean M :=
      c.transHomeomorph (((Homeomorph.Set.univ (Euclidean (m + 1))).trans L.toHomeomorph).trans
        (Homeomorph.Set.univ (Euclidean (m + 1))).symm)
    have hcompat : SmoothManifolds.SliceData.CompatibleChart S e :=
      SmoothManifolds.SliceStructures.compatibleChart_of_change S c hc e
        L.toHomeomorph.toOpenPartialHomeomorph L.toContinuousLinearMap.contDiff.contDiffOn
        L.symm.toContinuousLinearMap.contDiff.contDiffOn (fun _ hx => hx)
        (fun _ _ => ⟨mem_univ _, rfl⟩)
    have he : e ∈ S.smoothStructure.val := by
      let A := S.smoothStructure.val
      have hmax : maximalExtension (⊤ : ℕ∞) A = A :=
        S.smoothStructure.property.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas S.smoothStructure.property.1)
          (SmoothManifolds.subset_maximalExtension S.smoothStructure.property.1)
      change e ∈ A
      rw [← hmax]
      intro d hd
      exact SmoothManifolds.contDiffCompatible_of_germs
        (fun q hqe hqd => (hcompat d hd q hqe hqd).1)
        (fun q hqd hqe => (hcompat d hd q hqe hqd).2)
    have hep : p ∈ e.source := hp
    refine ⟨e, he, hep, ?_⟩
    intro v hv hv0
    have hcoord := SmoothManifolds.TangentBundle.transition_jacobian S K c e hc he p hp hep
      univ L isOpen_univ (mem_univ _) L.toContinuousLinearMap.contDiff.contDiffOn
      (Eventually.of_forall (fun _ => rfl)) v
    change K.equiv e he p hep v =
      fderiv ℝ (L.toContinuousLinearMap : _ → _) (c p).val (K.equiv c hc p hp v) at hcoord
    rw [L.toContinuousLinearMap.fderiv] at hcoord
    change K.equiv e he p hep v = L (K.equiv c hc p hp v) at hcoord
    change 0 < K.equiv e he p hep v _
    rw [hcoord]
    have hL : L (K.equiv c hc p hp v) = joinCoordinates m (E v) := by
      change joinCoordinates m (E ((K.equiv c hc p hp).symm (K.equiv c hc p hp v))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [hL]
    change 0 < (joinCoordinates m (E v)) (0 : Fin (m + 1))
    change 0 < (E v).1
    have h := (hclosed v).mp hv
    apply lt_of_le_of_ne ((norm_nonneg _).trans h)
    intro hz
    have hs : (E v).2 = 0 := norm_eq_zero.mp (le_antisymm (hz ▸ h) (norm_nonneg _))
    apply hv0
    apply E.injective
    simpa only [map_zero] using Prod.ext hz.symm hs

noncomputable local instance totalTopology : TopologicalSpace (TotalSpace S) :=
  (tangentStructure S).topology

private theorem continuousTangentNorm (h : RiemannianMetric S) :
    Continuous (fun z : TotalSpace S => tangentNorm h z.1 z.2) := by
  apply Real.continuous_sqrt.comp
  exact continuous_iff_continuousAt.mpr (fun _ =>
    ConeTopology.continuousAt_pairing (ofRiemannian h) Sigma.fst Sigma.snd Sigma.snd
      continuousAt_id continuousAt_id)

/-- A closed cone and continuous norm in a product chart give a uniform bound
near the central fiber, by projecting the closed set of failures on the unit sphere. -/
private theorem uniformOnSphere {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [ProperSpace F] (p : X) (C : Set (X × F)) (hC : IsClosed C)
    (N : X × F → ℝ) (hN : Continuous N) (t : F → ℝ) (ht : Continuous t)
    (hpos : ∀ w : F, ‖w‖ = 1 → (p, w) ∈ C → 0 < t w) :
    ∃ b > (0 : ℝ), ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      ∀ q ∈ V, ∀ w : F, ‖w‖ = 1 → (q, w) ∈ C → b * N (q, w) ≤ t w := by
  let W := Metric.sphere (0 : F) 1
  let : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let Z (z : (X × ℝ) × W) : X × F := (z.1.1, z.2.val)
  have hZ : Continuous Z := continuous_fst.fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let B : Set ((X × ℝ) × W) :=
    Z ⁻¹' C ∩ {z | t z.2.val ≤ z.1.2 * N (Z z)}
  have hB : IsClosed B := (hC.preimage hZ).inter
    (isClosed_le (ht.comp (continuous_subtype_val.comp continuous_snd))
      (continuous_fst.snd.mul (hN.comp hZ)))
  let U := (Prod.fst '' B)ᶜ
  have hU : IsOpen U := (isClosedMap_fst_of_compactSpace B hB).isOpen_compl
  have hpU : (p, (0 : ℝ)) ∈ U := by
    rintro ⟨⟨z, w⟩, ⟨hw, hle⟩, rfl⟩
    have hwunit : ‖(w : F)‖ = 1 := by
      have hmem : (w : F) ∈ Metric.sphere (0 : F) 1 := w.property
      rwa [Metric.mem_sphere, dist_zero_right] at hmem
    change t w ≤ 0 * N (Z ((p, 0), w)) at hle
    exact (hpos w hwunit hw).not_ge (by simpa only [zero_mul] using hle)
  have hbmem : ∀ᶠ b : ℝ in 𝓝 (0 : ℝ), (p, b) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt (hU.mem_nhds hpU)
  obtain ⟨b, hb, hbU⟩ := (Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
    ((show ∀ᶠ b : ℝ in 𝓝[>] (0 : ℝ), 0 < b from self_mem_nhdsWithin).and
      (hbmem.filter_mono nhdsWithin_le_nhds)))
  let V := (fun q => (q, b)) ⁻¹' U
  refine ⟨b, hb, V, hU.preimage (continuous_id.prodMk continuous_const), hbU, ?_⟩
  intro q hq w hw hc
  by_contra! hbad
  exact hq ⟨((q, b), ⟨w, by simpa [W, Metric.mem_sphere, dist_zero_right] using hw⟩),
    ⟨hc, hbad.le⟩, rfl⟩

theorem existsTimeChart : TimeChartType.{u} := by
  intro n M _ S g o h p
  let : T2Space M := S.topologicalManifold.hausdorff
  let : LocallyCompactSpace M := SmoothManifolds.TopologicalManifold.locallyCompactSpace S.topologicalManifold
  obtain ⟨e, he, hp, hpositive⟩ := existsPositiveChart o p
  let i : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) g.dimension⟩
  let K := (tangentStructure S).fiberCoordinates
  obtain ⟨T, hT⟩ := SmoothManifolds.TangentBundle.locallyTrivial S (tangentStructure S) e he
  let F (z : e.source × Euclidean n) : TotalSpace S := (T.symm z).val
  have hF : Continuous F := continuous_subtype_val.comp T.symm.continuous
  let C : Set (e.source × Euclidean n) := {z | (F z).2 ∈ o.closedFuture (F z).1}
  have hC : IsClosed C := (ConeTopology.closedTimeCones o).1.preimage hF
  let N (z : e.source × Euclidean n) := tangentNorm h (F z).1 (F z).2
  have hN : Continuous N := (continuousTangentNorm h).comp hF
  have hdecode (q : e.source) (v : TangentSpace S q.val) :
      F (q, K.equiv e he q.val q.property v) = ⟨q.val, v⟩ := by
    let z : projection S ⁻¹' e.source := ⟨⟨q.val, v⟩, q.property⟩
    have hz : T z = (q, K.equiv e he q.val q.property v) :=
      Prod.ext (Subtype.ext (hT z).1) (hT z).2
    change (T.symm _).val = z.val
    rw [← hz, T.symm_apply_apply]
  have hpos (w : Euclidean n) (hw : ‖w‖ = 1) (hwC : (⟨p, hp⟩, w) ∈ C) :
      0 < w i := by
    let v := (K.equiv e he p hp).symm w
    have hv : K.equiv e he p hp v = w := LinearEquiv.apply_symm_apply _ _
    change (F (⟨p, hp⟩, w)).2 ∈ o.closedFuture (F (⟨p, hp⟩, w)).1 at hwC
    rw [← hv, hdecode ⟨p, hp⟩ v] at hwC
    rw [← hv]
    apply hpositive v hwC
    intro hv0
    rw [hv0, map_zero] at hv
    simp [← hv] at hw
  obtain ⟨b, hb, V, hV, hpV, hVbound⟩ :=
    uniformOnSphere (⟨p, hp⟩ : e.source) C hC N hN (fun w => w i) (continuous_apply i) hpos
  have hbound (q : e.source) (hq : q ∈ V) (v : TangentSpace S q.val)
      (hv : v ∈ o.closedFuture q.val) :
      b * tangentNorm h q.val v ≤ K.equiv e he q.val q.property v i := by
    by_cases hv0 : v = 0
    · simp [hv0]
    let r := ‖K.equiv e he q.val q.property v‖
    have hr : 0 < r := norm_pos_iff.mpr (fun h0 => hv0 ((K.equiv e he q.val q.property).injective
      (h0.trans (map_zero _).symm)))
    let w := r⁻¹ • v
    have hw : w ∈ o.closedFuture q.val := by
      obtain ⟨E, _, _, _, hclosed, _⟩ := ConeAlgebra.adaptedCoordinates o q.val
      have hinv := inv_nonneg.mpr hr.le
      apply (hclosed w).mpr
      simpa only [w, map_smul, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hinv, smul_eq_mul] using mul_le_mul_of_nonneg_left ((hclosed v).mp hv) hinv
    have hwunit : ‖K.equiv e he q.val q.property w‖ = 1 := by
      rw [show w = r⁻¹ • v from rfl, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      exact inv_mul_cancel₀ hr.ne'
    have hwC : (q, K.equiv e he q.val q.property w) ∈ C := by
      change (F _).2 ∈ o.closedFuture (F _).1
      rw [hdecode]
      exact hw
    have hl := hVbound q hq _ hwunit hwC
    change b * tangentNorm h (F _).1 (F _).2 ≤ _ at hl
    rw [hdecode] at hl
    change b * tangentNorm h q.val w ≤ K.equiv e he q.val q.property w i at hl
    rw [show w = r⁻¹ • v from rfl, P202.Geometry.SmoothMetrics.tangentNorm_smul,
      abs_of_pos (inv_pos.mpr hr), map_smul] at hl
    change b * (r⁻¹ * tangentNorm h q.val v) ≤ r⁻¹ * K.equiv e he q.val q.property v i at hl
    rw [mul_left_comm b] at hl
    exact le_of_mul_le_mul_left hl (inv_pos.mpr hr)
  let U : Set M := Subtype.val '' V
  have hU : IsOpen U := e.open_source.isOpenMap_subtype_val V hV
  have hpU : p ∈ U := ⟨⟨p, hp⟩, hpV, rfl⟩
  obtain ⟨D, hD, hpD, hDU⟩ := exists_compact_subset hU hpU
  let d := e.restr (interior D)
  have hd := SmoothManifolds.Frobenius.chart_restr_mem S e he (interior D)
  have hsource : d.source = e.source ∩ interior D :=
    e.restr_source' _ isOpen_interior
  have hsD : d.source ⊆ D := fun q hq => interior_subset ((hsource ▸ hq).2)
  have hDs : D ⊆ e.source := fun q hq => by
    obtain ⟨x, _, rfl⟩ := hDU hq
    exact x.property
  have hclosure : IsCompact (closure d.source) :=
    hD.of_isClosed_subset isClosed_closure (hD.isClosed.closure_subset_iff.mpr hsD)
  have hbounded : Bornology.IsBounded ((fun q => (d q).val) '' d.source) :=
    ((hD.image_of_continuousOn
      (continuous_subtype_val.comp_continuousOn (e.continuousOn.mono hDs))).isBounded).subset
      (image_mono hsD)
  refine ⟨d, hd, hsource.symm ▸ ⟨hp, hpD⟩, hclosure, hbounded, b, hb, ?_⟩
  intro q hq v hv
  rw [SmoothManifolds.Frobenius.fiberCoordinates_restr (tangentStructure S) e he (interior D) q hq]
  have hqV : (⟨q, hq.1⟩ : e.source) ∈ V := by
    obtain ⟨x, hx, hxe⟩ := hDU (hsD hq)
    have heq : x = ⟨q, hq.1⟩ := Subtype.ext hxe
    exact heq ▸ hx
  exact hbound ⟨q, hq.1⟩ hqV v hv

end Geo0702.Causal.TimeCharts
