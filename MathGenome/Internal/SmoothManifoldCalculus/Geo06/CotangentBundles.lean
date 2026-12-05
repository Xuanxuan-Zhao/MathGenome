import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CotangentBundles
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleRealization
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDifferential
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiniteRegularityTangent
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Covectors
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleOperations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.FiniteRegularity

/-! The cotangent pullback on the actual duals of the tangent derivation fibers. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

namespace Geo06.CotangentBundles

open SmoothManifolds (ModelKind manifoldContDiff_comp manifoldContDiff_id)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.BundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.CovectorData
  SmoothManifolds.ConstantRankData SmoothManifolds.FiniteRegularityData
  SmoothManifolds.PartitionData SmoothManifolds.FrameData
open Specs.Geo06.CotangentBundles
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferentialValue IsSmoothFiberComparison)
open Set Filter
open scoped Topology

universe u

theorem exists_cotangent : exists_cotangentType.{u} := by
  intro n a M _ S
  obtain ⟨B⟩ := Geo06.TangentBundleStructure.exists_bundle S
  obtain ⟨R⟩ := Geo06.TangentBundleRealization.exists_tangentRealization S B
  letI := R.space.topology
  obtain ⟨D⟩ := Geo06.SmoothBundleOperations.exists_dual R.space.bundle
  exact ⟨⟨B, R, D⟩⟩

theorem coordinate_dual_frame : coordinate_dual_frameType.{u} :=
  SmoothManifolds.Covectors.coordinate_dual_frame

theorem differential_smooth : differential_smoothType.{u} :=
  SmoothManifolds.Covectors.differential_smooth

theorem differential_coordinates : differential_coordinatesType.{u} :=
  SmoothManifolds.Covectors.differential_coordinates

theorem zero_dimension : zero_dimensionType.{u} :=
  SmoothManifolds.Covectors.zero_dimension

def dualDifferential : dualDifferentialType.{u} := @dualDifferentialValue

noncomputable def finiteDifferential : finiteDifferentialType.{u} :=
  @finiteDifferentialValue

theorem pullback_smooth : pullback_smoothType.{u} := by
  intro n m a b M P _ _ S T C D f hf α
  exact SmoothManifolds.Covectors.pullback_smooth S T C D f hf _
    (Geo06.TangentDifferential.differential_spec T S f hf) α.field α.smooth

theorem pullback_apply : pullback_applyType.{u} := by
  unfold pullback_applyType
  intros
  rfl

theorem pullback_differential : pullback_differentialType.{u} := by
  intro n m a b M P _ _ S T f hf g hg
  exact SmoothManifolds.Covectors.pullback_differential S T f hf _
    (Geo06.TangentDifferential.differential_spec T S f hf) g hg

theorem pullback_id : pullback_idType.{u} := by
  intro n a M _ S h p
  obtain ⟨h', hL⟩ := Geo06.TangentDifferential.differential_id_eq S p
  have hdf : differentialValue S S id h p = LinearMap.id := hL
  ext lam v
  change lam (differentialValue S S id h p v) = lam v
  rw [hdf]
  rfl

theorem pullback_comp : pullback_compType.{u} := by
  intro n m a b M P _ _ S T k c Q _ R C f g hf hg hfg F H G
  letI := (cotangentSpace C).topology
  obtain ⟨h₁, h₂⟩ := Geo06.SmoothBundleOperations.pullback_comp
    (cotangentSpace C).bundle T R f g hf hg F H G
  refine ⟨h₁, h₂, fun q => ?_⟩
  obtain ⟨h', hL⟩ := Geo06.TangentDifferential.differential_comp_eq R T S g f hg hf q
  have hdf : differentialValue R S (f ∘ g) hfg q =
      (differentialValue T S f hf (g q)).comp (differentialValue R T g hg q) := hL
  ext lam v
  change lam (differentialValue R S (f ∘ g) hfg q v) = _
  rw [hdf]
  rfl

section Coordinates

variable {m n : ℕ}

private theorem transpose_contDiffOn {U : Set (Euclidean m)} {G : Euclidean m → Euclidean n}
    (hU : IsOpen U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Euclidean m × Euclidean n => transposeCoordinates (fderiv ℝ G z.1) z.2)
      (U ×ˢ univ) := by
  have hA : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Euclidean m × Euclidean n => fderiv ℝ G z.1) (U ×ˢ univ) :=
    (hG.fderiv_of_isOpen hU (by simp)).comp contDiffOn_fst (fun _ hz => hz.1)
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun z : Euclidean m × Euclidean n => ∑ k : Fin n, z.2 k * fderiv ℝ G z.1 (Pi.single j 1) k)
    (U ×ˢ univ)
  apply ContDiffOn.sum
  intro k _
  have hk := contDiff_apply (n := (⊤ : ℕ∞)) ℝ (fun _ : Fin n => ℝ) k
  exact (hk.comp_contDiffOn contDiffOn_snd).mul
    (hk.comp_contDiffOn (hA.clm_apply contDiffOn_const))

variable {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
  {S : SmoothManifold n a M} {T : SmoothManifold m b P}

private theorem cotangentBaseSet (C : CotangentBundle S) (d : TangentIndex S) :
    letI := (cotangentSpace C).topology
    (cotangentSpace C).bundle.baseSet d = d.val.source := by
  exact SmoothManifolds.Covectors.cotangent_baseSet C d.val d.property

private theorem coordinates_precomp (C : CotangentBundle S) (D : CotangentBundle T)
    (f : P → M) (e : TangentIndex T) (d : TangentIndex S) (p : P)
    (hp : p ∈ e.val.source) (hfp : f p ∈ d.val.source)
    (L : TangentSpace T p →ₗ[ℝ] TangentSpace S (f p)) (A : Euclidean m →L[ℝ] Euclidean n)
    (hA : ∀ v, C.tangent.fiberCoordinates.equiv d.val d.property (f p) hfp (L v) =
      A (D.tangent.fiberCoordinates.equiv e.val e.property p hp v))
    (lam : CotangentFiber S (f p)) :
    letI := (cotangentSpace C).topology
    letI := (cotangentSpace D).topology
    (((cotangentSpace D).bundle.trivialization e) ⟨p, lam.comp L⟩).2 =
      transposeCoordinates A (((cotangentSpace C).bundle.trivialization d) ⟨f p, lam⟩).2 := by
  letI := (cotangentSpace C).topology
  letI := (cotangentSpace D).topology
  funext j
  rw [SmoothManifolds.Covectors.cotangent_coordinates D e.val e.property p hp]
  let v := coordinateVector D.tangent.fiberCoordinates e.val e.property p hp j
  change lam (L v) = ∑ k : Fin n,
    (((cotangentSpace C).bundle.trivialization d) ⟨f p, lam⟩).2 k * A (Pi.single j 1) k
  have hv : C.tangent.fiberCoordinates.equiv d.val d.property (f p) hfp (L v) =
      A (Pi.single j 1) := (hA v).trans (congrArg A (LinearEquiv.apply_symm_apply _ _))
  have hexpand := congrArg (fun l : CotangentFiber S (f p) => l (L v))
    (SmoothManifolds.Covectors.covector_expansion C.tangent.fiberCoordinates
      d.val d.property (f p) hfp lam)
  rw [hexpand]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [SmoothManifolds.Covectors.cotangent_coordinates C d.val d.property (f p) hfp]
  exact congrArg (fun x : Euclidean n => _ * x k) hv

theorem pullback_chart_formula : pullback_chart_formulaType.{u} := by
  intro n m a b M P _ _ S T C D f hf F e d p hp hfp U G hU hpU hG heG
  letI := (cotangentSpace C).topology
  letI := (cotangentSpace D).topology
  letI := F.space.topology
  refine ⟨contDiffOn_fst.prodMk (transpose_contDiffOn hU hG), fun lam => ?_⟩
  have hJ := Geo06.TangentDifferential.differential_jacobian T S f hf p
      (differentialValue T S f hf p) (Geo06.TangentDifferential.differential_spec T S f hf p)
      e.val d.val e.property d.property hp hfp
      (D.tangent.fiberCoordinates.equiv e.val e.property p hp)
      (C.tangent.fiberCoordinates.equiv d.val d.property (f p) hfp)
      (D.tangent.fiberCoordinates.isCoordinates e.val e.property p hp)
      (C.tangent.fiberCoordinates.isCoordinates d.val d.property (f p) hfp)
      U G hU hpU hG heG
  rw [F.coordinates d p (by rw [cotangentBaseSet C d]; exact hfp)]
  exact coordinates_precomp C D f e d p hp hfp _ _ hJ lam

theorem pullback_morphism : pullback_morphismType.{u} := by
  intro n m a b M P _ _ S T C D f hf F
  letI := (cotangentSpace C).topology
  letI := (cotangentSpace D).topology
  letI := F.space.topology
  let B := F.space.bundle
  let A := (cotangentSpace D).bundle
  let df := dualDifferential S T f hf
  refine ⟨⟨df, ?_⟩, fun _ => rfl⟩
  intro z
  obtain ⟨e, he, hp⟩ := T.smoothStructure.property.1.1 z.proj
  obtain ⟨d, hd, hfp⟩ := S.smoothStructure.property.1.1 (f z.proj)
  let i : TangentIndex T := ⟨e, he⟩
  let j : TangentIndex S := ⟨d, hd⟩
  obtain ⟨U, hU, hpU, G, hG, heG⟩ := (hf z.proj).2 e he d hd hp hfp
  have hj : z.proj ∈ B.baseSet j := by
    change z.proj ∈ F.space.bundle.baseSet j
    rw [F.baseSet, cotangentBaseSet C j]
    exact hfp
  have hi : z.proj ∈ A.baseSet i := by
    rw [cotangentBaseSet D i]
    exact hp
  let x (y : Bundle.TotalSpace (Euclidean n) (fun p => CotangentFiber S (f p))) :=
    (e y.proj).val
  let v (y : Bundle.TotalSpace (Euclidean n) (fun p => CotangentFiber S (f p))) :=
    ((B.trivialization j) y).2
  have hx : VectorSmoothAt B.totalManifold.smoothStructure.val x z := by
    refine ⟨(continuous_subtype_val.continuousAt.comp (e.continuousAt hp)).comp
      (B.projection_smooth z).1, ?_⟩
    intro c hc hzc
    exact (B.projection_smooth z).2 c hc e he hzc hp
  have hv : VectorSmoothAt B.totalManifold.smoothStructure.val v z :=
    Geo06.SmoothBundleOperations.trivializationCoordinates_smoothAt B j z hj
  have htrans := Geo06.SmoothBundleOperations.VectorSmoothAt.postcompOn
    (Geo06.SmoothBundleOperations.VectorSmoothAt.prod hx hv)
    (hU.prod isOpen_univ) ⟨hpU, mem_univ _⟩ (transpose_contDiffOn hU hG)
  apply Geo06.SmoothBundleOperations.smoothAt_from_trivialization A
    B.totalManifold.smoothStructure.property.1 i hi (B.projection_smooth z) htrans
    (fun _ => rfl)
  obtain ⟨V, hVrep, hV, hpV⟩ := mem_nhds_iff.mp heG
  have hproj := (B.projection_smooth z).1
  filter_upwards [hproj.preimage_mem_nhds (hV.mem_nhds hpV),
    hproj.preimage_mem_nhds (e.open_source.mem_nhds hp),
    hproj.preimage_mem_nhds ((hf z.proj).1.preimage_mem_nhds (d.open_source.mem_nhds hfp)),
    hx.1.preimage_mem_nhds (hU.mem_nhds hpU)] with y hyV hye hyd hyU
  have hrepy : (fun q => G (e q).val) =ᶠ[𝓝 y.proj] (fun q => (d (f q)).val) :=
    Filter.mem_of_superset (hV.mem_nhds hyV) hVrep
  exact (pullback_chart_formula S T C D f hf F i j y.proj
    hye hyd U G hU hyU hG hrepy).2 y.snd

end Coordinates

section FiniteRegularity

private theorem atlas_one {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) : IsContDiffAtlas 1 S.smoothStructure.val := by
  refine ⟨S.smoothStructure.property.1.1, ?_⟩
  intro e he d hd
  have h := S.smoothStructure.property.1.2 e he d hd
  constructor
  · intro x hx
    obtain ⟨U, hU, hxU, g, hg, heq⟩ := h.1 x hx
    exact ⟨U, hU, hxU, g, hg.of_le (by decide), heq⟩
  · intro x hx
    obtain ⟨U, hU, hxU, g, hg, heq⟩ := h.2 x hx
    exact ⟨U, hU, hxU, g, hg.of_le (by decide), heq⟩

theorem finiteComparison_exists : finiteComparison_existsType.{u} := by
  intro n a M _ S p
  obtain ⟨F⟩ := Geo06.FiniteRegularityTangent.fiberModel_exists 1 le_rfl S.smoothStructure.val (atlas_one S) p
  obtain ⟨K, hK, _⟩ := Geo06.FiniteRegularityTangent.smoothFiberComparison_exists S S.smoothStructure.property.1.1 Subset.rfl p F
  exact ⟨F, K, hK⟩

theorem finiteDifferential_agrees_smooth : finiteDifferential_agrees_smoothType.{u} := by
  intro n m a b M P _ _ S T f hf p E F K L hK hL
  letI := E.group
  letI := E.module
  letI := F.group
  letI := F.module
  obtain ⟨K', L', hK', hL', hdf⟩ :=
    Geo06.ManifoldMapClasses.smooth_differential_comparison T S (atlas_one T) (atlas_one S) Subset.rfl Subset.rfl f hf p E F
  have h₁ : K' = K :=
    (Geo06.FiniteRegularityTangent.smoothFiberComparison_exists T T.smoothStructure.property.1.1 Subset.rfl p E).unique hK' hK
  have h₂ : L' = L :=
    (Geo06.FiniteRegularityTangent.smoothFiberComparison_exists S S.smoothStructure.property.1.1 Subset.rfl (f p) F).unique hL' hL
  subst K'
  subst L'
  apply LinearMap.ext
  intro v
  exact (hdf (K.symm v)).trans (congrArg (differentialValue T S f hf p) (K.apply_symm_apply v))

variable {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
  {S : SmoothManifold n a M} {T : SmoothManifold m b P}

private theorem finite_coordinates
    (C : CotangentBundle S) (D : CotangentBundle T) (f : P → M)
    (hf : ManifoldContDiff 1 T.smoothStructure.val S.smoothStructure.val f)
    (p : P) (E : FiberModel T.smoothStructure.val p) (F : FiberModel S.smoothStructure.val (f p))
    (K : letI := E.group; letI := E.module
      CoordinateTangent T.smoothStructure.val p ≃ₗ[ℝ] TangentSpace T p)
    (L : letI := F.group; letI := F.module
      CoordinateTangent S.smoothStructure.val (f p) ≃ₗ[ℝ] TangentSpace S (f p))
    (hK : IsSmoothFiberComparison T p E K) (hL : IsSmoothFiberComparison S (f p) F L)
    (e : TangentIndex T) (d : TangentIndex S) (hp : p ∈ e.val.source) (hfp : f p ∈ d.val.source)
    (v : TangentSpace T p) :
    C.tangent.fiberCoordinates.equiv d.val d.property (f p) hfp
      (finiteDifferential S T f T.smoothStructure.property.1.1
        S.smoothStructure.property.1.1 p E F K L v) =
      chartDerivative e.val d.val f p (D.tangent.fiberCoordinates.equiv e.val e.property p hp v) := by
  letI := E.group
  letI := E.module
  letI := F.group
  letI := F.module
  let X := D.tangent.fiberCoordinates.equiv e.val e.property p hp
  let Y := C.tangent.fiberCoordinates.equiv d.val d.property (f p) hfp
  let A := coordinateDifferentialValue T.smoothStructure.property.1.1
    S.smoothStructure.property.1.1 f p E F
  have hcoord := (Geo06.FiniteRegularityTangent.coordinateDifferential_spec (atlas_one T) (atlas_one S) f p (hf p) E F).1
    e.val d.val e.property d.property hp hfp (K.symm v)
  change Y (L (A (K.symm v))) = chartDerivative e.val d.val f p (X v)
  rw [hL d.val d.property hfp Y (C.tangent.fiberCoordinates.isCoordinates d.val d.property _ _)]
  refine hcoord.trans (congrArg (chartDerivative e.val d.val f p) ?_)
  rw [← hK e.val e.property hp X (D.tangent.fiberCoordinates.isCoordinates e.val e.property _ _),
    K.apply_symm_apply]

private theorem chartDerivative_eventually_eq (f : P → M) (p : P)
    (e : TangentIndex T) (d : TangentIndex S) (hp : p ∈ e.val.source)
    (h : ChartContDiffAt 1 e.val d.val f p) :
    ∃ U : Set (Euclidean m), IsOpen U ∧ (e.val p).val ∈ U ∧
      ∃ G : Euclidean m → Euclidean n, ContDiffOn ℝ 1 G U ∧
        (fun q => chartDerivative e.val d.val f q) =ᶠ[𝓝 p]
          (fun q => fderiv ℝ G (e.val q).val) := by
  obtain ⟨U, hU, hpU, G, hG, heG⟩ := h
  obtain ⟨V, hVeq, hV, hpV⟩ := mem_nhds_iff.mp heG
  refine ⟨U, hU, hpU, G, hG, ?_⟩
  have hecont := continuous_subtype_val.continuousAt.comp (e.val.continuousAt hp)
  filter_upwards [hV.mem_nhds hpV, e.val.open_source.mem_nhds hp,
    hecont.preimage_mem_nhds (hU.mem_nhds hpU)] with q hqV hqe hqU
  have hdif := (hG.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by decide)
  exact SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e.val _ q hqe _
    ⟨G, hdif.hasFDerivAt, Filter.mem_of_superset (hV.mem_nhds hqV) hVeq⟩

theorem continuous_restriction : continuous_restrictionType.{u} := by
  intro n m a b M P _ _ S T C D f hf E F K L hK hL α hα
  letI := (cotangentSpace C).topology
  letI := (cotangentSpace D).topology
  let B := (cotangentSpace C).bundle
  let A := (cotangentSpace D).bundle
  let sec (q : P) : CotangentTotal T :=
    ⟨q, (ambientRestriction S f α q).comp
      (finiteDifferential S T f T.smoothStructure.property.1.1
        S.smoothStructure.property.1.1 q (E q) (F (f q)) (K q) (L (f q)))⟩
  change Continuous sec
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨e, he, hp⟩ := T.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hfp⟩ := S.smoothStructure.property.1.1 (f p)
  let i : TangentIndex T := ⟨e, he⟩
  let j : TangentIndex S := ⟨d, hd⟩
  let bc (q : P) := ((B.trivialization j) ⟨f q, α (f q)⟩).2
  obtain ⟨U, hU, hpU, G, hG, heG⟩ :=
    chartDerivative_eventually_eq f p i j hp ((hf p).2 e he d hd hp hfp)
  have hderiv : ContinuousAt (fun q => fderiv ℝ G (e q).val) p := by
    exact ((ContDiffOn.continuousOn (n := 0)
      (hG.fderiv_of_isOpen hU (by decide))).continuousAt (hU.mem_nhds hpU)).comp
      (f := fun q : P => (e q).val) (x := p)
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hp))
  have hbc : ContinuousAt bc p := by
    have hj : f p ∈ (B.trivialization j).baseSet := by
      rw [B.trivialization_baseSet j, cotangentBaseSet C j]
      exact hfp
    exact ((B.trivialization j).toOpenPartialHomeomorph.continuousAt
      ((B.trivialization j).mem_source.mpr hj)).snd.comp
      (hα.continuousAt.comp (hf p).1)
  let v (q : P) := transposeCoordinates (fderiv ℝ G (e q).val) (bc q)
  have hv : ContinuousAt v p := by
    apply continuousAt_pi.mpr
    intro j'
    unfold v transposeCoordinates
    apply tendsto_finsetSum
    intro k _
    exact ((continuous_apply k).continuousAt.comp hbc).mul
      ((continuous_apply k).continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (Euclidean n) (Pi.single j' 1)).continuous.continuousAt.comp
          hderiv))
  let t := A.trivialization i
  have hi : p ∈ t.baseSet := by
    rw [A.trivialization_baseSet i, cotangentBaseSet D i]
    exact hp
  apply ((t.toOpenPartialHomeomorph.continuousAt_symm
    (t.mem_target.mpr hi : (p, v p) ∈ t.target)).comp
      (f := fun q : P => (q, v q)) (x := p)
      (continuousAt_id.prodMk hv)).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hi, e.open_source.mem_nhds hp,
    (hf p).1.preimage_mem_nhds (d.open_source.mem_nhds hfp), heG] with q hqt hqe hqd hdq
  have hsource : sec q ∈ t.source := t.mem_source.mpr hqt
  have hpair : t (sec q) = (q, v q) := by
    apply Prod.ext (t.coe_fst hsource)
    change (t (sec q)).2 = v q
    unfold v
    rw [← hdq]
    exact coordinates_precomp C D f i j q hqe hqd _ _
      (finite_coordinates C D f hf q (E q) (F (f q)) (K q) (L (f q))
        (hK q) (hL (f q)) i j hqe hqd) (α (f q))
  change sec q = t.toOpenPartialHomeomorph.symm (q, v q)
  rw [← hpair]
  exact (t.toOpenPartialHomeomorph.left_inv hsource).symm

theorem inclusion_restriction : inclusion_restrictionType.{u} := by
  intro n m a b M _ s t S T C D
  letI : TopologicalSpace s := t
  intro h α
  letI := (cotangentSpace C).topology
  letI := (cotangentSpace D).topology
  intro hα
  let i : s → M := Subtype.val
  have hi : ManifoldContDiff 1 T.smoothStructure.val S.smoothStructure.val i :=
    h.elim (fun hImm => hImm.2) (fun hEmb => hEmb.2)
  classical
  choose E K hK using fun p => finiteComparison_exists T p
  choose F L hL using fun q => finiteComparison_exists S q
  let β : CovectorField T := fun p => (ambientRestriction S i α p).comp
    (finiteDifferential S T i T.smoothStructure.property.1.1
      S.smoothStructure.property.1.1 p (E p) (F (i p)) (K p) (L (i p)))
  refine ⟨β, ⟨continuous_restriction S T C D i hi E F K L hK hL α hα, ?_, ?_⟩, ?_⟩
  · intro p E' F' K' L' hK' hL'
    obtain ⟨e, he, hp⟩ := T.smoothStructure.property.1.1 p
    obtain ⟨d, hd, hdp⟩ := S.smoothStructure.property.1.1 (i p)
    have hdf : finiteDifferential S T i T.smoothStructure.property.1.1
          S.smoothStructure.property.1.1 p (E p) (F (i p)) (K p) (L (i p)) =
        finiteDifferential S T i T.smoothStructure.property.1.1
          S.smoothStructure.property.1.1 p E' F' K' L' := by
      apply LinearMap.ext
      intro v
      apply (C.tangent.fiberCoordinates.equiv d hd (i p) hdp).injective
      exact (finite_coordinates C D i hi p (E p) (F (i p)) (K p) (L (i p))
        (hK p) (hL (i p)) ⟨e, he⟩ ⟨d, hd⟩ hp hdp v).trans
        (finite_coordinates C D i hi p E' F' K' L' hK' hL'
          ⟨e, he⟩ ⟨d, hd⟩ hp hdp v).symm
    exact congrArg ((ambientRestriction S i α p).comp) hdf
  · intro hs
    funext p
    exact congrArg ((ambientRestriction S i α p).comp)
      (finiteDifferential_agrees_smooth S T i hs p (E p) (F (i p)) (K p) (L (i p))
        (hK p) (hL (i p)))
  · intro γ hγ
    funext p
    exact hγ.2.1 p (E p) (F (i p)) (K p) (L (i p)) (hK p) (hL (i p))

end FiniteRegularity

section Diffeomorphisms

variable {n m : ℕ} {a b : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
  (S : SmoothManifold n a M) (T : SmoothManifold m b P)

private def symmDiffeomorph (f : Diffeomorph T.smoothStructure.val S.smoothStructure.val) :
    Diffeomorph S.smoothStructure.val T.smoothStructure.val :=
  ⟨f.toEquiv.symm, f.contDiff_invFun, f.contDiff_toFun⟩

private def inverseBasePullback (f : Diffeomorph T.smoothStructure.val S.smoothStructure.val)
    (z : CotangentTotal S) : CotangentTotal T :=
  ⟨f.toEquiv.symm z.proj, dualDifferential S T f.toEquiv f.contDiff_toFun
    (f.toEquiv.symm z.proj) ((f.toEquiv.apply_symm_apply z.proj).symm ▸ z.snd)⟩

private theorem totalSpace_cast {X : Type u} {E : X → Type u} {V : Type}
    {x y : X} (h : x = y) (v : E y) :
    (⟨x, h.symm ▸ v⟩ : Bundle.TotalSpace V E) = ⟨y, v⟩ := by
  cases h
  rfl

private theorem inverseBasePullback_at_image
    (f : Diffeomorph T.smoothStructure.val S.smoothStructure.val)
    (p : P) (lam : CotangentFiber S (f.toEquiv p)) :
    inverseBasePullback S T f ⟨f.toEquiv p, lam⟩ =
      ⟨p, dualDifferential S T f.toEquiv f.contDiff_toFun p lam⟩ := by
  have aux (p' : P) (h : f.toEquiv.symm (f.toEquiv p) = p') :
      inverseBasePullback S T f ⟨f.toEquiv p, lam⟩ =
        ⟨p', dualDifferential S T f.toEquiv f.contDiff_toFun p'
          (((congrArg f.toEquiv h).symm.trans (f.toEquiv.apply_symm_apply (f.toEquiv p))).symm ▸
            lam)⟩ := by
    subst p'
    rfl
  exact aux p (f.toEquiv.symm_apply_apply p)

private theorem dualDifferential_of_id {h : M → M} (heq : h = id)
    (hh : IsSmoothMap S S h) (q : M) (lam : CotangentFiber S q) :
    dualDifferential S S h hh q ((congrFun heq q).symm ▸ lam) = lam := by
  subst h
  exact congrArg (fun L : CotangentFiber S q →ₗ[ℝ] CotangentFiber S q => L lam)
    (pullback_id S hh q)

private theorem inverseBasePullback_leftInverse
    (f : Diffeomorph T.smoothStructure.val S.smoothStructure.val) :
    Function.LeftInverse (inverseBasePullback T S (symmDiffeomorph S T f))
      (inverseBasePullback S T f) := by
  rintro ⟨q, lam⟩
  let f' := f.toEquiv
  let g' := f.toEquiv.symm
  let e := symmDiffeomorph S T f
  let lam' : CotangentFiber S (f' (g' q)) := (f'.apply_symm_apply q).symm ▸ lam
  change inverseBasePullback T S e
    ⟨e.toEquiv q, dualDifferential S T f' f.contDiff_toFun (g' q) lam'⟩ = ⟨q, lam⟩
  rw [inverseBasePullback_at_image T S e q (dualDifferential S T f' f.contDiff_toFun (g' q) lam')]
  apply congrArg (fun l : CotangentFiber S q => (⟨q, l⟩ : CotangentTotal S))
  obtain ⟨hfg, hL⟩ := Geo06.TangentDifferential.differential_comp_eq
    S T S g' f' f.contDiff_invFun f.contDiff_toFun q
  have hid : f' ∘ g' = id := funext f'.apply_symm_apply
  have h := dualDifferential_of_id S hid hfg q lam
  change dualDifferential S S (f' ∘ g') hfg q lam' = lam at h
  rw [← h]
  ext v
  change lam' (differentialValue T S f' f.contDiff_toFun (g' q)
    (differentialValue S T g' f.contDiff_invFun q v)) =
      lam' (differentialValue S S (f' ∘ g') hfg q v)
  rw [hL]
  rfl

private theorem inverseBasePullback_smooth (C : CotangentBundle S) (D : CotangentBundle T)
    (f : Diffeomorph T.smoothStructure.val S.smoothStructure.val) :
    letI := (cotangentSpace C).topology
    letI := (cotangentSpace D).topology
    IsSmoothMap (cotangentSpace C).bundle.totalManifold
      (cotangentSpace D).bundle.totalManifold (inverseBasePullback S T f) := by
  letI := (cotangentSpace C).topology
  letI := (cotangentSpace D).topology
  let B := (cotangentSpace C).bundle
  obtain ⟨F⟩ := Geo06.SmoothBundleOperations.exists_pullback B T f.toEquiv f.contDiff_toFun
  letI := F.space.topology
  obtain ⟨L, hL⟩ := pullback_morphism S T C D f.toEquiv f.contDiff_toFun F
  let g (z : CotangentTotal S) := f.toEquiv.symm z.proj
  let v (z : CotangentTotal S) : CotangentFiber S (f.toEquiv (g z)) :=
    (f.toEquiv.apply_symm_apply z.proj).symm ▸ z.snd
  have hg : IsSmoothMap B.totalManifold T g :=
    manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _
      B.projection_smooth f.contDiff_invFun
  have hv : IsSmoothMap B.totalManifold B.totalManifold
      (fun z => (⟨f.toEquiv (g z), v z⟩ : CotangentTotal S)) := by
    have heq : (fun z => (⟨f.toEquiv (g z), v z⟩ : CotangentTotal S)) = id := by
      funext z
      exact (totalSpace_cast (f.toEquiv.apply_symm_apply z.proj) z.snd).trans (by cases z; rfl)
    rw [heq]
    exact manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1
  have hlift := SmoothManifolds.BundleOperations.pullback_smooth_lift B F B.totalManifold g v hg hv
  have h := manifoldContDiff_comp _ _ _ _ F.space.bundle.totalManifold.smoothStructure.property.1.1
    _ _ hlift L.smooth
  have heq : inverseBasePullback S T f =
      fun z => (⟨g z, L.linearMap (g z) (v z)⟩ : CotangentTotal T) := by
    funext z
    change (⟨g z, dualDifferential S T f.toEquiv f.contDiff_toFun (g z) (v z)⟩ :
      CotangentTotal T) = ⟨g z, L.linearMap (g z) (v z)⟩
    rw [hL]
    rfl
  rw [heq]
  exact h

theorem diffeomorph : diffeomorphType.{u} := by
  intro n m a b M P _ _ S T C D f
  letI := (cotangentSpace C).topology
  letI := (cotangentSpace D).topology
  let e : CotangentTotal S ≃ CotangentTotal T :=
    ⟨inverseBasePullback S T f, inverseBasePullback T S (symmDiffeomorph S T f),
      inverseBasePullback_leftInverse S T f,
      inverseBasePullback_leftInverse T S (symmDiffeomorph S T f)⟩
  exact ⟨⟨e, inverseBasePullback_smooth S T C D f,
    inverseBasePullback_smooth T S D C (symmDiffeomorph S T f)⟩, fun _ => rfl, fun _ => rfl⟩

end Diffeomorphisms

end Geo06.CotangentBundles
