import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AffineCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AffineFrames
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0201

open Set Filter
open scoped Topology
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.FrameData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.CurvatureData P202.TorsionMetricData
open Specs.GeoEleven.AffineCurvature

namespace GeoEleven.AffineCurvature

open P202.Geometry

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false

theorem torsionTensor : torsionTensorType.{u} :=
  TorsionAndMetric.torsion_tensor_exists_unique

theorem curvatureTensor : curvatureTensorType.{u} :=
  Geo0701.C0201.curvature_and_commutators.{u}.2.1

private theorem rearrange_torsion (a b c d e : ℝ) :
    (a + d) - (b + e) - c = a - b - c + d - e := by ring

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifolds.AtlasData.SmoothManifold n a M}

private def frameCoefficient {U : Set M} {hU : IsOpen U}
    (b : LocalFrame (tangentBundle S) U hU) (Y : Field S) (i : Fin n) : M → ℝ :=
  totalize fun q : U => coframe b i q (Y.val q.val)

private theorem cov_coframe (C : Connection (tangentBundle S))
    {U : Set M} {hU : IsOpen U} (b : LocalFrame (tangentBundle S) U hU)
    (X Y : Field S) (p : U) (i : Fin n) :
    coframe b i p ((C.cov X Y).val p.val) =
      scalarDerivative S (frameCoefficient b Y i) p.val (X.val p.val) +
      ∑ j, connectionForm C b p i j (X.val p.val) * coframe b j p (Y.val p.val) := by
  have hcov := ConnectionForms.covOn_global (tangentBundle S) C U hU X Y p
  rw [ConnectionForms.covOn_pointDerivative] at hcov
  exact (congrArg (coframe b i p) hcov.symm).trans
    (ConnectionForms.local_frame_formula (tangentBundle S) C b
      (restrictGlobalSection Y U hU) p (X.val p.val) i)

theorem torsionFrame : torsionFrameType.{u} := by
  intro n a M _ S C T hT U hU b X Y p i
  rw [hT, TorsionAndMetric.torsion_apply]
  have hm (x y : TangentSpace S p.val) := (coframe b i p).map_sub x y
  rw [hm, hm, cov_coframe C b X Y, cov_coframe C b Y X]
  exact rearrange_torsion _ _ _ _ _

theorem curvatureFrame : curvatureFrameType.{u} := by
  intro n a M _ S C R hR U hU b X Y p i j
  obtain ⟨s, hs⟩ := ConnectionForms.local_frame_representative (tangentBundle S) b p
  have hsp : (s j).val p.val = b.section_ j p := by
    simpa only [SmoothManifolds.SectionExtension.totalSection_of_mem _ p.val p.property]
      using (hs j).self_of_nhds
  have hentry (Z : Field S) (k : Fin n) (q : U)
      (h : ∀ᶠ z in 𝓝 q.val,
        (s j).val z = SmoothManifolds.SectionExtension.totalSection (b.section_ j) z) :
      coframe b k q ((C.cov Z (s j)).val q.val) =
        connectionForm C b q k j (Z.val q.val) := by
    have he := ConnectionForms.pointDerivative_congr (tangentBundle S) C
      (s j).val (SmoothManifolds.SectionExtension.totalSection (b.section_ j)) q.val
      ⟨s j, Filter.Eventually.of_forall (fun _ => rfl)⟩ h
    have hv := LinearMap.congr_fun he (Z.val q.val)
    rw [ConnectionForms.pointDerivative_global (tangentBundle S) C (s j) q.val Z] at hv
    exact congrArg (coframe b k q) hv
  have hd (Z : Field S) :
      scalarDerivative S (frameCoefficient b (C.cov Z (s j)) i) p.val =
        scalarDerivative S (totalize fun q : U => connectionForm C b q i j (Z.val q.val)) p.val := by
    let t := restrictGlobalSection (C.cov Z (s j)) U hU
    obtain ⟨g, hg⟩ := ConnectionForms.local_coefficients_representative (tangentBundle S) b
      t.val t.property p
    have h₁ : (g i).val =ᶠ[𝓝 p.val] frameCoefficient b (C.cov Z (s j)) i := hg i
    obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.mp (hs j)
    have h₂ : (g i).val =ᶠ[𝓝 p.val]
        (totalize fun q : U => connectionForm C b q i j (Z.val q.val)) := by
      filter_upwards [h₁, hVo.mem_nhds hpV, hU.mem_nhds p.property] with q hq hqV hqU
      rw [hq, frameCoefficient, totalize_of_mem _ q hqU, totalize_of_mem _ q hqU]
      exact hentry Z i ⟨q, hqU⟩ (Filter.eventually_of_mem (hVo.mem_nhds hqV) hV)
    ext v
    exact (ConnectionForms.scalarDerivative_representative _ (g i) _ h₁ v).trans
      (ConnectionForms.scalarDerivative_representative _ (g i) _ h₂ v).symm
  rw [← hsp, hR, CurvatureAlgebra.curvature_apply]
  have hm (x y : TangentSpace S p.val) := (coframe b i p).map_sub x y
  rw [hm, hm, cov_coframe C b X (C.cov Y (s j)), cov_coframe C b Y (C.cov X (s j)),
    hd X, hd Y, hentry (bracket X Y) i p (hs j)]
  have hc (Z : Field S) (k : Fin n) := hentry Z k p (hs j)
  simp_rw [hc]
  exact rearrange_torsion _ _ _ _ _

private theorem coframe_representative {U : Set M} {hU : IsOpen U}
    (b : LocalFrame (tangentBundle S) U hU) (i : Fin n) (p : U) :
    ∃ lam : Section (cotangentBundle S),
      ∀ᶠ q : M in 𝓝 p.val, ∀ hq : q ∈ U, lam.val q = coframe b i ⟨q, hq⟩ := by
  let B := tangentBundle S
  let α := SmoothManifolds.SectionExtension.totalSection
    (E := fun p => Module.Dual ℝ (TangentSpace S p)) (coframe b i)
  have hα := ConnectionForms.covector_smoothOn_of_evaluations U α (by
    intro X z hz
    let s := restrictGlobalSection X U hU
    obtain ⟨g, hg⟩ := ConnectionForms.local_coefficients_representative B b s.val s.property ⟨z, hz⟩
    have hs : VectorSmoothAt S.smoothStructure.val (g i).val z :=
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
        ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (g i).property z)
    apply hs.congr
    filter_upwards [hU.mem_nhds hz, hg i] with q hq hqg
    rw [totalize_of_mem _ q hq] at hqg
    dsimp only [α]
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq]
    exact hqg)
  obtain ⟨l, hl⟩ := ConnectionForms.exists_section_representative (cotangentBundle S)
    U hU α hα p.val p.property
  refine ⟨l, ?_⟩
  filter_upwards [hl] with q hq hqU
  simpa only [α, SmoothManifolds.SectionExtension.totalSection_of_mem _ q hqU] using hq

private theorem connectionForm_representative (C : Connection (tangentBundle S))
    {U : Set M} {hU : IsOpen U} (b : LocalFrame (tangentBundle S) U hU)
    (i j : Fin n) (p : U) :
    ∃ lam : Section (cotangentBundle S),
      ∀ᶠ q : M in 𝓝 p.val, ∀ hq : q ∈ U, lam.val q = connectionForm C b ⟨q, hq⟩ i j := by
  obtain ⟨Ω, hΩ, _⟩ := GeoEleven.AffineFrames.connectionForms C b
  have hs := Ω.smooth i j
  rw [hΩ] at hs
  obtain ⟨l, hl⟩ := ConnectionForms.exists_section_representative (cotangentBundle S) U hU
    (SmoothManifolds.SectionExtension.totalSection (fun q : U => connectionForm C b q i j))
    hs p.val p.property
  refine ⟨l, ?_⟩
  filter_upwards [hl] with q hq hqU
  simpa only [SmoothManifolds.SectionExtension.totalSection_of_mem _ q hqU] using hq


private def exteriorGlobal (lam : Section (cotangentBundle S))
    (X Y : Field S) (p : M) : ℝ :=
  scalarDerivative S (fun q => lam.val q (Y.val q)) p (X.val p) -
  scalarDerivative S (fun q => lam.val q (X.val q)) p (Y.val p) -
  lam.val p ((bracket X Y).val p)

private theorem exteriorGlobal_eq_cov (C : Connection (tangentBundle S))
    (lam : Section (cotangentBundle S)) (X Y : Field S) (p : M) :
    let K := InducedConnections.dualConnection (tangentBundle S) (cotangentDual S) C
    exteriorGlobal lam X Y p =
      (pointDerivative K lam.val p (X.val p)) (Y.val p) -
      (pointDerivative K lam.val p (Y.val p)) (X.val p) +
      lam.val p (TorsionAndMetric.torsionFiber C p (X.val p) (Y.val p)) := by
  dsimp only
  have hx := InducedConnections.pointDerivative_dual (tangentBundle S) (cotangentDual S)
    C lam Y p (X.val p)
  have hy := InducedConnections.pointDerivative_dual (tangentBundle S) (cotangentDual S)
    C lam X p (Y.val p)
  let K := InducedConnections.dualConnection (tangentBundle S) (cotangentDual S) C
  rw [ConnectionForms.pointDerivative_global (tangentBundle S) C Y p X] at hx
  rw [ConnectionForms.pointDerivative_global (tangentBundle S) C X p Y] at hy
  unfold exteriorGlobal
  change _ = (pointDerivative K lam.val p (X.val p)) (Y.val p) -
    (pointDerivative K lam.val p (Y.val p)) (X.val p) + _
  rw [TorsionAndMetric.torsionFiber_apply, TorsionAndMetric.torsion_apply]
  have hm (x y : TangentSpace S p) := (lam.val p).map_sub x y
  rw [hm, hm]
  dsimp only [K]
  linarith only [hx, hy]

private theorem exteriorOnFields_eq_global {U : Set M} (hU : IsOpen U)
    (α : ∀ p : U, TangentSpace S p.val →ₗ[ℝ] ℝ)
    (X Y : Field S) (p : U) (lam : Section (cotangentBundle S))
    (h : ∀ᶠ q : M in 𝓝 p.val, ∀ hq : q ∈ U, lam.val q = α ⟨q, hq⟩) :
    exteriorOnFields α X Y p = exteriorGlobal lam X Y p.val := by
  have hd (Z : Field S) :
      scalarDerivative S (totalize fun q : U => α q (Z.val q.val)) p.val =
        scalarDerivative S (fun q => lam.val q (Z.val q)) p.val := by
    let g := InducedConnections.pairing (tangentBundle S) (cotangentDual S) lam Z
    have he : g.val =ᶠ[𝓝 p.val] (totalize fun q : U => α q (Z.val q.val)) := by
      filter_upwards [h, hU.mem_nhds p.property] with q hl hq
      rw [totalize_of_mem _ q hq]
      exact LinearMap.congr_fun (hl hq) _
    ext v
    exact (ConnectionForms.scalarDerivative_representative _ g _ he v).trans
      (ConnectionForms.scalarDerivative_representative g.val g _ Filter.EventuallyEq.rfl v).symm
  unfold exteriorOnFields exteriorGlobal
  rw [hd X, hd Y, ← h.self_of_nhds p.property]

variable {m : ℕ} {c : ModelKind} {N : Type u} [TopologicalSpace N]
  {Q : SmoothManifolds.AtlasData.SmoothManifold m c N}

local notation "dF" => SmoothManifolds.differential

private theorem exterior_pullback_eq_cov (C : Connection (tangentBundle S))
    {U : Set M} (hU : IsOpen U) (α : ∀ p : U, TangentSpace S p.val →ₗ[ℝ] ℝ)
    {f : N → M} (hf : IsSmoothMap Q S f) (X Y : Field Q) (q : f ⁻¹' U)
    (lam : Section (cotangentBundle S))
    (h : ∀ᶠ z : M in 𝓝 (f q.val), ∀ hz : z ∈ U, lam.val z = α ⟨z,hz⟩) :
    let K := InducedConnections.dualConnection (tangentBundle S) (cotangentDual S) C
    let u := dF Q S f hf q.val (X.val q.val)
    let v := dF Q S f hf q.val (Y.val q.val)
    exteriorOnFields (pullbackOne hf α) X Y q =
      (pointDerivative K lam.val (f q.val) u) v -
      (pointDerivative K lam.val (f q.val) v) u +
      lam.val (f q.val) (TorsionAndMetric.torsionFiber C (f q.val) u v) := by
  dsimp only
  let B := tangentBundle S
  let D := cotangentDual S
  letI := D.space.topology
  let P := P202.PullbackData.bundle B Q f hf
  letI := P.space.topology
  let L := P202.PullbackData.bundle D.space.bundle Q f hf
  letI := L.space.topology
  let K := InducedConnections.dualConnection B D C
  let CP := PullbackConnections.pullback B f hf P C
  let KL := PullbackConnections.pullback D.space.bundle f hf L K
  let l := PullbackConnections.pullSection D.space.bundle f hf L lam
  let DP := InducedConnections.pullbackDualBundle B f P D L
  let Z (V : Field Q) := TorsionAndMetric.differentialAlong f hf P V
  have hCP := PullbackConnections.pullback_isPullback B f hf P C
  have hKL := PullbackConnections.pullback_isPullback D.space.bundle f hf L K
  have hdual := (InducedConnections.dual_pullback_compatibility B C D f hf P L CP K KL
    hCP (InducedConnections.dualConnection_rule B D C) hKL).2
  have hd (V W : Field Q) :
      scalarDerivative Q (totalize fun z : f ⁻¹' U => pullbackOne hf α z (W.val z.val))
        q.val (V.val q.val) =
      (pointDerivative K lam.val (f q.val) (dF Q S f hf q.val (V.val q.val)))
        (dF Q S f hf q.val (W.val q.val)) + lam.val (f q.val) ((CP.cov V (Z W)).val q.val) := by
    let g := InducedConnections.pairing P.space.bundle DP l (Z W)
    have hopen : IsOpen (f ⁻¹' U) :=
      hU.preimage (continuous_iff_continuousAt.mpr fun z => (hf z).1)
    have hg : g.val =ᶠ[𝓝 q.val]
        (totalize fun z : f ⁻¹' U => pullbackOne hf α z (W.val z.val)) := by
      filter_upwards [(hf q.val).1.tendsto.eventually h, hopen.mem_nhds q.property] with z hz hzU
      rw [totalize_of_mem _ z hzU]
      change lam.val (f z) (dF Q S f hf z (W.val z)) =
        α ⟨f z, hzU⟩ (dF Q S f hf z (W.val z))
      rw [hz hzU]
    have hh := hdual V l (Z W) q.val
    have hp := hKL V lam l (fun _ => rfl) q.val
    have hg' := ConnectionForms.scalarDerivative_representative _ g q.val hg (V.val q.val)
    have hg'' := ConnectionForms.scalarDerivative_representative g.val g q.val
      Filter.EventuallyEq.rfl (V.val q.val)
    rw [hg'.trans hg''.symm]
    rw [hp] at hh
    change _ = scalarDerivative Q g.val q.val (V.val q.val) -
      lam.val (f q.val) ((CP.cov V (Z W)).val q.val) at hh
    change (pointDerivative K lam.val (f q.val) (dF Q S f hf q.val (V.val q.val)))
      (dF Q S f hf q.val (W.val q.val)) = _ at hh
    linarith only [hh]
  have ht := TorsionAndMetric.differential_naturality_fiber f hf P C CP hCP X Y (Z X) (Z Y)
    (fun _ => rfl) (fun _ => rfl) q.val
  have hpair := congrArg (lam.val (f q.val)) ht
  change lam.val (f q.val) ((CP.cov X (Z Y)).val q.val - (CP.cov Y (Z X)).val q.val -
    dF Q S f hf q.val ((bracket X Y).val q.val)) =
      lam.val (f q.val) (TorsionAndMetric.torsionFiber C (f q.val)
        (dF Q S f hf q.val (X.val q.val)) (dF Q S f hf q.val (Y.val q.val))) at hpair
  rw [(lam.val (f q.val)).map_sub, (lam.val (f q.val)).map_sub] at hpair
  unfold exteriorOnFields
  rw [hd X Y, hd Y X]
  change _ + _ - (_ + _) - α ⟨f q.val,q.property⟩ (dF Q S f hf q.val ((bracket X Y).val q.val)) = _
  rw [← h.self_of_nhds q.property]
  change _ =
    (pointDerivative K lam.val (f q.val) (dF Q S f hf q.val (X.val q.val)))
      (dF Q S f hf q.val (Y.val q.val)) -
    (pointDerivative K lam.val (f q.val) (dF Q S f hf q.val (Y.val q.val)))
      (dF Q S f hf q.val (X.val q.val)) + _
  linarith only [hpair]

private theorem exteriorOnFields_pullback {U : Set M} (hU : IsOpen U)
    (C : Connection (tangentBundle S)) (α : ∀ p : U, TangentSpace S p.val →ₗ[ℝ] ℝ)
    {f : N → M} (hf : IsSmoothMap Q S f) (X Y : Field Q) (q : f ⁻¹' U)
    (A B : Field S)
    (hA : A.val (f q.val) = dF Q S f hf q.val (X.val q.val))
    (hB : B.val (f q.val) = dF Q S f hf q.val (Y.val q.val))
    (lam : Section (cotangentBundle S))
    (h : ∀ᶠ z : M in 𝓝 (f q.val), ∀ hz : z ∈ U, lam.val z = α ⟨z,hz⟩) :
    exteriorOnFields (pullbackOne hf α) X Y q = exteriorOnFields α A B ⟨f q.val,q.property⟩ := by
  rw [exteriorOnFields_eq_global hU α A B ⟨f q.val,q.property⟩ lam h,
    exteriorGlobal_eq_cov C, exterior_pullback_eq_cov C hU α hf X Y q lam h, hA, hB]

theorem torsionPullback : torsionPullbackType.{u} := by
  intro n m a c M N _ _ S Q C T hT U hU b f hf X Y q i
  dsimp only
  let p : U := ⟨f q.val,q.property⟩
  let u := dF Q S f hf q.val (X.val q.val)
  let v := dF Q S f hf q.val (Y.val q.val)
  let A := TorsionAndMetric.liftField p.val u
  let B := TorsionAndMetric.liftField p.val v
  have hA : A.val p.val = u := TorsionAndMetric.liftField_value p.val u
  have hB : B.val p.val = v := TorsionAndMetric.liftField_value p.val v
  obtain ⟨lam, hl⟩ := coframe_representative b i p
  rw [exteriorOnFields_pullback hU C (coframe b i) hf X Y q A B hA hB lam hl]
  simpa only [hA, hB] using torsionFrame C T hT b A B p i

theorem curvaturePullback : curvaturePullbackType.{u} := by
  intro n m a c M N _ _ S Q C R hR U hU b f hf X Y q i j
  dsimp only
  let p : U := ⟨f q.val,q.property⟩
  let u := dF Q S f hf q.val (X.val q.val)
  let v := dF Q S f hf q.val (Y.val q.val)
  let A := TorsionAndMetric.liftField p.val u
  let B := TorsionAndMetric.liftField p.val v
  have hA : A.val p.val = u := TorsionAndMetric.liftField_value p.val u
  have hB : B.val p.val = v := TorsionAndMetric.liftField_value p.val v
  obtain ⟨lam, hl⟩ := connectionForm_representative C b i j p
  rw [exteriorOnFields_pullback hU C (fun z => connectionForm C b z i j) hf X Y q A B hA hB lam hl]
  simpa only [hA, hB] using curvatureFrame C R hR b A B p i j

end
end GeoEleven.AffineCurvature
