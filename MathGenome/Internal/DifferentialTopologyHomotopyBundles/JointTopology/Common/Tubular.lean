import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Tubular
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.AbstractTubular
import Mathlib.Analysis.Convex.PartitionOfUnity

namespace JointTopology.Tubular
open SmoothManifolds hiding Euclidean ModelChart SmoothVectorBundle ManifoldSmoothOn
open ModelData AtlasData MapData BundleData BundleOperationsData
  TangentData AbstractTubularData BundleMetricData TubularLocalGeometry
  TubeContracts Set Filter Topology
universe u v w
set_option maxHeartbeats 1200000
attribute [local instance] normalTopology

private theorem inverseAtZero {m n r : ℕ} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    {T : Manifold m .euclidean P} (S : Manifold n .euclidean M)
    {E : P → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle T r P E) (i : P → M)
    (F : Bundle.TotalSpace (Euclidean r) E → M) (h0 : ∀ p, F ⟨p,0⟩ = i p)
    (U : Set (Bundle.TotalSpace (Euclidean r) E)) (hu : IsOpen U)
    (hs : ManifoldSmoothOn B.totalManifold.smoothStructure.val S.smoothStructure.val F U)
    (p : P) (hz : ⟨p,0⟩ ∈ U) (k : P) (hk : p ∈ B.baseSet k)
    (c : ModelChart m .euclidean P) (d : ModelChart n .euclidean M)
    (hc : c ∈ T.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (hp : p ∈ c.source) (hi : i p ∈ d.source)
    (K : Euclidean r →L[ℝ] Euclidean n)
    (hK : HasFDerivAt (fun v => (d (F ⟨p,(B.fiberCoordinates k p hk).symm v⟩)).val) K 0)
    (hb : Function.Bijective ((FiniteRegularityData.chartDerivative c d i p).coprod K)) :
    ∃ e : OpenPartialHomeomorph (Bundle.TotalSpace (Euclidean r) E) M,
      ⟨p,0⟩ ∈ e.source ∧ e.source ⊆ U ∧ EqOn e F e.source ∧
      ManifoldSmoothOn S.smoothStructure.val B.totalManifold.smoothStructure.val e.symm e.target := by
  let b := bundleChart B.coordinates (B.trivialization k) c
  have hz' : (⟨p,0⟩ : Bundle.TotalSpace (Euclidean r) E) ∈ b.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨(B.trivialization_baseSet k).symm ▸ hk,hp⟩
  have hi' : F ⟨p,0⟩ ∈ d.source := by rwa [h0]
  apply local_inverse_on_open_of_bijective_chartDerivative B.totalManifold S F U hu hs
    _ hz b d (B.chart_mem k c hc) hd hz' hi'
  obtain ⟨L,hL,blocks⟩ := bundle_derivative_at_zero B (fun z => (d (F z)).val)
    (fun x => (d (i x)).val) p k hk c hc hp
    (smoothAt_target_chart _ _ F _ (hs _ hz) d hd hi')
    (fun x => congrArg (fun y => (d y).val) (h0 x)) K hK
  have eq : FiniteRegularityData.chartDerivative b d F ⟨p,0⟩ = L :=
    FiniteRegularity.coordinateDerivative_eq b _ _ hz' L hL
  change Function.Bijective (FiniteRegularityData.chartDerivative b d F ⟨p,0⟩)
  rw [eq]
  apply (Function.Bijective.of_comp_iff L B.coordinates.linearEquiv.bijective).mp
  change Function.Bijective (L.comp B.coordinates.linearEquiv.toContinuousLinearMap)
  rw [blocks]
  exact hb

theorem tubular : tubularType.{u} := by
  intro m n P M _ _ T S i hi
  obtain ⟨N⟩ := BundleOperations.exists_normal T S i hi
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let B := normalBundle N
  obtain ⟨t,ht⟩ := normal_lift_exists N
  obtain ⟨j,R,W,hW,r,hj,hR,hw,hr,hfix⟩ := exists_euclidean_retraction S
  obtain ⟨D,hD,hcoord⟩ := exists_smooth_euclidean_differential S N.ambientTangent j hj.1
  let A := fun z : NormalTotal N => j (i z.proj) + D (i z.proj) (t.linearMap z.proj z.snd)
  obtain ⟨F,hU,hz,h0,hs,he⟩ :=
    normal_retraction_candidate N hi.1 j hj.1 D hD R hR W hW r hw hr hfix t
  have tests (p : P) : ∃ (k : P) (hk : p ∈ B.baseSet k)
      (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
      (hip : i p ∈ d.source) (K : Euclidean (n-m) →L[ℝ] Euclidean n),
      HasFDerivAt (fun v => (d (F ⟨p,(B.fiberCoordinates k p hk).symm v⟩)).val) K 0 ∧
      ∀ v, K v = N.ambientTangent.fiberCoordinates.equiv d hd (i p) hip
        (t.linearMap p ((B.fiberCoordinates k p hk).symm v)) := by
    obtain ⟨k,hk⟩ := B.covers p
    obtain ⟨d,hd,hip⟩ := S.smoothStructure.property.1.1 (i p)
    refine ⟨k,hk,d,hd,hip,?_⟩
    exact retraction_vertical_derivative S j hj.1 R hR W hW r hw hr hfix (i p) d hd hip
      (N.ambientTangent.fiberCoordinates.equiv d hd (i p) hip) (D (i p))
      (hcoord _ d hd hip _ (N.ambientTangent.fiberCoordinates.isCoordinates d hd (i p) hip))
      (B.fiberCoordinates k p hk) (t.linearMap p) A F he
      (fun v => ⟨p,(B.fiberCoordinates k p hk).symm v⟩) (fun _ => rfl)
  have loc : ∀ x ∈ range (normalZero N), ∃ e : OpenPartialHomeomorph (NormalTotal N) M,
      x ∈ e.source ∧ e.source ⊆ A ⁻¹' W ∧ EqOn e F e.source ∧
      ManifoldSmoothOn S.smoothStructure.val B.totalManifold.smoothStructure.val e.symm e.target := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨k,hk,d,hd,hip,K,hK,hv⟩ := tests p
    obtain ⟨c,hc,hp⟩ := T.smoothStructure.property.1.1 p
    exact inverseAtZero S B i F h0 _ hU hs p (hz p) k hk c d hc hd hp hip K hK
      (normal_coprod_bijective_coordinates N hi.1 t ht p c d hc hd hp hip k hk K hv)
  obtain ⟨O,ho,hzo,_,hso,hlo⟩ := local_inverse_locus _ _ F _ _ hs loc
  obtain ⟨e,he'⟩ := hi.2.2.2
  have emb : IsEmbedding i := by
    rw [show i = (Subtype.val : range i → M) ∘ e from funext fun p => (he' p).symm]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  obtain ⟨V,Y,hV,hY,f,_,hv,hy,hf,hsm,hinv,hstar⟩ :=
    BundleTubularGlobalization.bundle_tubular_globalization T S B i O F emb ho
      (fun p => hzo ⟨p,rfl⟩) h0 hso hlo
  refine ⟨N,⟨V,Y,hV,hY,hv,hstar,hy,f,fun p => (hf ⟨_,hv p⟩).trans (h0 p),hsm,hinv⟩,
    ⟨F,hf,?_⟩,BundleMetrics.exists_smoothFiberMetric B⟩
  intro p
  obtain ⟨k,hk,d,hd,hip,K,hK,hv'⟩ := tests p
  refine ⟨k,hk,d,hd,hip,K,hK,fun v => ?_⟩
  rw [hv', LinearEquiv.symm_apply_apply]
  exact ht _ _

section Disks
variable {m r : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {T : Manifold m a P} {ι : Type v} {E : P → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle T r ι E) (g : SmoothFiberMetric B)

theorem continuousSquaredNorm :
    Continuous (fun z : Bundle.TotalSpace (Euclidean r) E => g.form z.proj z.snd z.snd) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨i,hi⟩ := B.covers z.proj
  let e := B.trivialization i
  have he : z.proj ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  have hc := (e.toOpenPartialHomeomorph.continuousAt (e.mem_source.mpr he)).snd
  have hp : ContinuousAt Bundle.TotalSpace.proj z := (B.projection_smooth z).1
  let f := fun y : Bundle.TotalSpace (Euclidean r) E =>
    ∑ j, (e y).2 j * ∑ k, (e y).2 k *
      g.form y.proj (e.symm y.proj (Pi.single k 1)) (e.symm y.proj (Pi.single j 1))
  have hf : ContinuousAt f z := by
    refine tendsto_finsetSum _ fun j _ => ContinuousAt.mul
      ((continuous_apply j).continuousAt.comp hc) (tendsto_finsetSum _ fun k _ => ?_)
    exact ((continuous_apply k).continuousAt.comp hc).mul ((g.smooth i k j _ hi).1.comp hp)
  apply hf.congr_of_eventuallyEq
  filter_upwards [hp.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
  have h : y.proj ∈ B.baseSet i := (B.trivialization_baseSet i) ▸ (show y.proj ∈ e.baseSet from hy)
  let C := B.fiberCoordinates i y.proj h
  have exp : y.snd = ∑ j, (e y).2 j • e.symm y.proj (Pi.single j 1) := by
    have eq := congrArg C.symm ((Pi.basisFun ℝ (Fin r)).sum_repr (C y.snd))
    rw [LinearEquiv.symm_apply_apply] at eq
    simp only [map_sum, map_smul, Pi.basisFun_apply, Pi.basisFun_repr] at eq
    exact eq.symm
  change g.form y.proj y.snd y.snd = f y
  rw [exp]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, f]

private theorem localRadius (U : Set (Bundle.TotalSpace (Euclidean r) E))
    (hu : IsOpen U) (hz : ∀ p, ⟨p,0⟩ ∈ U) (p : P) :
    ∃ c : ℝ, ∀ᶠ q in 𝓝 p, 0 < c ∧ ∀ v, g.form q v v ≤ c^2 → ⟨q,v⟩ ∈ U := by
  obtain ⟨i,hi⟩ := B.covers p
  let e := B.trivialization i
  let φ := fun z : P × Euclidean r =>
    (⟨z.1,e.symm z.1 z.2⟩ : Bundle.TotalSpace (Euclidean r) E)
  have he : p ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  have hc (x : Euclidean r) : ContinuousAt φ (p,x) :=
    e.continuousOn_symm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds
      ⟨he,mem_univ x⟩)
  have hφ : φ (p,0) ∈ U := by
    change (⟨p,(B.fiberCoordinates i p hi).symm 0⟩ : Bundle.TotalSpace (Euclidean r) E) ∈ U
    rw [map_zero]
    exact hz p
  obtain ⟨V,hV,W,hW,hsub⟩ := mem_nhds_prod_iff.mp
    ((hc 0).preimage_mem_nhds (hu.mem_nhds hφ))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hW
  let Q := fun z : Bundle.TotalSpace (Euclidean r) E => g.form z.proj z.snd z.snd
  let D := {z : (P × ℝ) × Euclidean r | z.1.2 ^ 2 < Q (φ (z.1.1,z.2))}
  have hD : {(p,(0:ℝ))} ×ˢ Metric.sphere (0 : Euclidean r) ε ⊆ interior D := by
    rintro ⟨⟨q,b⟩,x⟩ ⟨h,hx⟩
    obtain ⟨hq,hb⟩ := Prod.mk.inj (show (q,b) = (p,(0:ℝ)) from h)
    subst b
    subst p
    have hne : x ≠ 0 := by
      intro eq
      rw [Metric.mem_sphere,eq,dist_self] at hx
      exact hε.ne hx
    have hpos : (0:ℝ)^2 < Q (φ (q,x)) := by
      rw [zero_pow (by decide : 2 ≠ 0)]
      exact g.positive q ((B.fiberCoordinates i q hi).symm x)
        ((map_ne_zero_iff _ (LinearEquiv.injective _)).mpr hne)
    apply mem_interior_iff_mem_nhds.mpr
    have hproj : ContinuousAt (fun z : (P × ℝ) × Euclidean r => (z.1.1,z.2)) ((q,0),x) :=
      continuousAt_fst.fst.prodMk continuousAt_snd
    have hcomp := (hc x).comp (f := fun z : (P × ℝ) × Euclidean r => (z.1.1,z.2)) (x := ((q,0),x)) hproj
    exact ContinuousAt.eventually_lt (continuousAt_fst.snd.pow 2)
      ((continuousSquaredNorm B g).continuousAt.comp hcomp) hpos
  obtain ⟨G,H,hG,_,hg,hh,hgh⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior hD
  obtain ⟨L,hL,J,hJ,hLJ⟩ := mem_nhds_prod_iff.mp (hG.mem_nhds (hg (mem_singleton _)))
  obtain ⟨c,hcJ,hcpos⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hJ) self_mem_nhdsWithin :
      J ∩ Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))
  refine ⟨c,?_⟩
  filter_upwards [hV,hL,e.open_baseSet.mem_nhds he] with q hq hl hqe
  refine ⟨hcpos,fun v hv => ?_⟩
  have hqi : q ∈ B.baseSet i := (B.trivialization_baseSet i) ▸ hqe
  let C := B.fiberCoordinates i q hqi
  by_cases small : ‖C v‖ < ε
  · have hmem : φ (q,C v) ∈ U :=
      hsub (show (q,C v) ∈ V ×ˢ W from ⟨hq,hball (by simpa using small)⟩)
    change (⟨q,C.symm (C v)⟩ : Bundle.TotalSpace (Euclidean r) E) ∈ U at hmem
    rwa [LinearEquiv.symm_apply_apply] at hmem
  have hn := hε.trans_le (le_of_not_gt small)
  let t := ε / ‖C v‖
  have ht : 0 ≤ t := (div_pos hε hn).le
  have ht' : t ≤ 1 := (div_le_one hn).mpr (le_of_not_gt small)
  have hx : t • C v ∈ Metric.sphere (0 : Euclidean r) ε := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg ht]
    exact div_mul_cancel₀ _ hn.ne'
  have hlt : ((q,c),t • C v) ∈ D := interior_subset (hgh ⟨hLJ ⟨hl,hcJ⟩,hh hx⟩)
  change c^2 < g.form q (C.symm (t • C v)) (C.symm (t • C v)) at hlt
  simp only [map_smul, LinearEquiv.symm_apply_apply, LinearMap.smul_apply, smul_eq_mul] at hlt
  have bound : t * c^2 ≤ c^2 := mul_le_of_le_one_left (sq_nonneg _) ht'
  exact False.elim (hlt.not_ge ((mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hv ht).trans bound) ht).trans bound))
end Disks

theorem shrink : shrinkType.{u,v,w} := by
  intro m r a P _ T ι E _ _ _ B g U hu hz
  let : T2Space P := T.topologicalManifold.hausdorff
  let : SecondCountableTopology P := T.topologicalManifold.secondCountable
  let : LocallyCompactSpace P := TopologicalManifold.locallyCompactSpace T.topologicalManifold
  let radii := fun p : P => {c : ℝ | 0 < c ∧ ∀ v, g.form p v v ≤ c^2 → ⟨p,v⟩ ∈ U}
  have convex (p : P) : Convex ℝ (radii p) := by
    apply convex_iff_ordConnected.mpr
    constructor
    intro x hx y hy z hz'
    have hpos := lt_of_lt_of_le hx.1 hz'.1
    exact ⟨hpos,fun v hv => hy.2 v (hv.trans (pow_le_pow_left₀ hpos.le hz'.2 2))⟩
  obtain ⟨R,hR⟩ := exists_continuous_forall_mem_convex_of_local_const convex
    (localRadius B g U hu hz)
  have hp : Continuous (Bundle.TotalSpace.proj : Bundle.TotalSpace (Euclidean r) E → P) :=
    continuous_iff_continuousAt.mpr fun z => (B.projection_smooth z).1
  refine ⟨R,R.continuous,fun p => (hR p).1,
    isOpen_lt (continuousSquaredNorm B g) ((R.continuous.comp hp).pow 2),
    fun p => (hR p).2,?_⟩
  intro K hK
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,∅,isOpen_empty,h.subset,fun _ hp => hp.elim⟩
  obtain ⟨p,hp',hmin⟩ := hK.exists_isMinOn h R.continuous.continuousOn
  obtain ⟨c,hc,hcp⟩ := exists_between (hR p).1
  exact ⟨c,hc,{x | c < R x},isOpen_lt continuous_const R.continuous,
    fun _ hx => hcp.trans_le (hmin hx),fun _ hx => hx⟩

end JointTopology.Tubular
