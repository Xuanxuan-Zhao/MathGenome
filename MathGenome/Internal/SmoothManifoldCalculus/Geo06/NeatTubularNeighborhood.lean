import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.NeatTubularNeighborhood
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatNormalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularParametrizations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BundleDiscShrinking
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InjectiveShrinking
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EquivariantTubularRetraction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryInverseFunction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleTubularGlobalization
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.TubularLocalGeometry
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

namespace Geo06.NeatTubularNeighborhood

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.EmbeddedData
  _root_.SmoothManifolds.FiniteRegularityData _root_.SmoothManifolds.GoodProjectionData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.ConstantRankData
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.NeatNormalBundle Specs.Geo06.TubularParametrizations
open Specs.Geo06.NeatTubularNeighborhood
open Specs.Geo06.CollarDouble Specs.Geo06.EquivariantTubularRetraction
open _root_.SmoothManifolds.BundleTubularGlobalization
open _root_.SmoothManifolds.TubularLocalGeometry
open Bundle Set Filter Topology

universe u v

/-- Apply injective shrinking on an open domain on which the map is defined
continuously. The embedding of the zero section is given by its projection. -/
private theorem injective_neighborhood
    {P X M : Type u} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} (T : SmoothManifold n b M)
    (zero : P → X) (proj : X → P) (i : P → M)
    (hz : Continuous zero) (hp : Continuous proj) (hpz : Function.LeftInverse proj zero)
    (hi : IsEmbedding i) (hc : IsLocallyClosed (range i))
    (F : X → M) (O : Set X) (hO : IsOpen O) (hzO : ∀ p, zero p ∈ O)
    (hzero : ∀ p, F (zero p) = i p)
    (hF : Continuous (fun x : O => F x.val))
    (hl : ∀ x ∈ O, ∃ e : OpenPartialHomeomorph X M,
      x ∈ e.source ∧ EqOn e F e.source) :
    ∃ V : Set X, IsOpen V ∧ V ⊆ O ∧ (∀ p, zero p ∈ V) ∧ InjOn F V := by
  let z : P → O := fun p => ⟨zero p, hzO p⟩
  let f : O → M := fun x => F x.val
  have hze : IsEmbedding z :=
    Function.LeftInverse.isEmbedding (show Function.LeftInverse (fun x : O => proj x.val) z
      from hpz) (hp.comp continuous_subtype_val) (hz.subtype_mk _)
  have hfe : IsEmbedding (fun x : range z => f x.val) := by
    have heq : (fun x : range z => f x.val) = i ∘ hze.toHomeomorph.symm := by
      funext x
      rcases x with ⟨x, p, rfl⟩
      simpa [f, z] using hzero p
    rw [heq]
    exact hi.comp hze.toHomeomorph.symm.isEmbedding
  have him : f '' range z = range i := by
    ext y
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, (hzero p).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨z p, ⟨p, rfl⟩, hzero p⟩
  have hlocal : ∀ x ∈ range z, ∃ U : Set O, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
    intro x _
    obtain ⟨e, hxe, he⟩ := hl x.val x.property
    refine ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val, hxe, ?_⟩
    intro y hy w hw hyw
    exact Subtype.ext (e.injOn hy hw ((he hy).trans (hyw.trans (he hw).symm)))
  obtain ⟨U, hU, hzU, hUi⟩ := Geo06.InjectiveShrinking.injective_shrinking
    T.topologicalManifold f (range z) hF hfe (him ▸ hc) hlocal
  refine ⟨Subtype.val '' U, hO.isOpenMap_subtype_val U hU, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact x.property
  · intro p
    exact ⟨z p, hzU ⟨p, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩ hyw
    exact congrArg Subtype.val (hUi hy hw hyw)

section Tubes

variable {m n r : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
  {s : Set M} {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  {ι : Type v} {E : s → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E)

/-- A vector bundle over an ordinary manifold has boundary exactly over
the boundary of its base, including the empty-boundary cases. -/
private theorem bundle_boundary (z : TotalSpace (Euclidean r) E) :
    z ∈ intrinsicBoundary B.totalManifold ↔ z.proj ∈ intrinsicBoundary S := by
  obtain ⟨k, hk⟩ := B.covers z.proj
  obtain ⟨c, hc, hz⟩ := S.smoothStructure.property.1.1 z.proj
  let e := B.trivialization k
  let d := bundleChart B.coordinates e c
  have he : z.proj ∈ e.baseSet := (B.trivialization_baseSet k).symm ▸ hk
  have hd : z ∈ d.source := (mem_bundleChart_source _ _ _ _).mpr ⟨he, hz⟩
  rw [Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart B.totalManifold d
      (B.chart_mem k c hc) z hd,
    Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S c hc z.proj hz,
    bundleChart_val B.coordinates e c z he]
  let C := B.coordinates
  let x := (c z.proj).val
  let v := (e z).2
  have hmodel : C.linearEquiv ⁻¹' modelSet (m + r) (productKind m a r .euclidean) =
      modelSet m a ×ˢ (univ : Set (Euclidean r)) := by
    ext w
    exact C.mem_model w
  have hmem : C.linearEquiv (x, v) ∈ modelSet (m + r) (productKind m a r .euclidean) :=
    (C.mem_model _).mpr ⟨(c z.proj).property, mem_univ _⟩
  rw [_root_.SmoothManifolds.mem_modelFace_iff_not_mem_interior ⟨_, hmem⟩,
    _root_.SmoothManifolds.mem_modelFace_iff_not_mem_interior (c z.proj)]
  have hi := C.linearEquiv.toHomeomorph.preimage_interior
    (modelSet (m + r) (productKind m a r .euclidean))
  change C.linearEquiv ⁻¹' interior (modelSet (m + r) (productKind m a r .euclidean)) =
    interior (C.linearEquiv ⁻¹' modelSet (m + r) (productKind m a r .euclidean)) at hi
  rw [hmodel, interior_prod_eq, interior_univ] at hi
  change ¬ C.linearEquiv (x, v) ∈ interior (modelSet (m + r)
      (productKind m a r .euclidean)) ↔ _
  change ¬ (x, v) ∈ C.linearEquiv ⁻¹' interior (modelSet (m + r)
      (productKind m a r .euclidean)) ↔ _
  rw [hi]
  simp [x, _root_.SmoothManifolds.modelSet]

/-- Gluing smooth local inverses on any open injectivity neighborhood. The
forward map is only required to be smooth on its open domain. -/
private theorem tube_of_injOn
    (F : TotalSpace (Euclidean r) E → M)
    (O : Set (TotalSpace (Euclidean r) E))
    (hF : ManifoldSmoothOn B.totalManifold.smoothStructure.val T.smoothStructure.val F O)
    (hl : ∀ x ∈ O, ∃ e : OpenPartialHomeomorph (TotalSpace (Euclidean r) E) M,
      x ∈ e.source ∧ EqOn e F e.source ∧
      ManifoldSmoothOn T.smoothStructure.val B.totalManifold.smoothStructure.val e.symm e.target)
    (V : Set (TotalSpace (Euclidean r) E)) (hV : IsOpen V) (hVO : V ⊆ O)
    (hi : InjOn F V) (hz : ∀ p : s, (⟨p, 0⟩ : TotalSpace (Euclidean r) E) ∈ V)
    (hzero : ∀ p : s, F ⟨p, 0⟩ = p.val) :
    ∃ θ : Tube B T, θ.source = V ∧ θ.target = F '' V ∧ θ.map = F := by
  let W := F '' V
  have hW : IsOpen W := open_image_of_local_inverses F O
    (fun x hx => by
      obtain ⟨e, he, heF, _⟩ := hl x hx
      exact ⟨e, he, heF⟩) hV hVO
  let hj : BijOn F V W := ⟨mapsTo_image _ _, hi, surjOn_image _ _⟩
  let g : W → V := (hj.equiv F).symm
  have hg (y : W) : F (g y).val = y.val :=
    congrArg Subtype.val ((hj.equiv F).apply_symm_apply y)
  refine ⟨⟨V, W, hV, hW, F, hj, fun x hx => hF x (hVO hx), ?_, hz, hzero⟩, rfl, rfl, rfl⟩
  intro y
  obtain ⟨e, he, heF, hInv⟩ := hl (g y).val (hVO (g y).property)
  have hey : e (g y).val = y.val := (heF he).trans (hg y)
  have hyt : y.val ∈ e.target := hey ▸ e.map_source he
  have hev : e.symm y.val ∈ V := by rw [← hey, e.left_inv he]; exact (g y).property
  have hcont := e.symm.continuousAt hyt
  have ht := continuous_subtype_val.continuousAt (x := y)
  apply _root_.SmoothManifolds.manifoldContDiffAt_congr
    (smoothAt_domRestrict hW (hInv y.val hyt))
  filter_upwards [ht.preimage_mem_nhds (e.open_target.mem_nhds hyt),
    (hcont.comp ht).preimage_mem_nhds (hV.mem_nhds hev)] with w hwt hwV
  apply hi hwV (g w).property
  change F (e.symm w.val) = F (g w).val
  rw [hg w, ← heF (e.map_target hwt), e.right_inv hwt]

end Tubes

section Offset

variable {m n d : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
  {s : Set M} {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  (N : NormalBundle S T Subtype.val)

/-- Smoothness of the offset by a bundle lift holds also on half-space
charts. Here the Euclidean-valued base map will be the embedding of one half
of the double. -/
private theorem normal_offset_smooth
    (hi : IsSmoothMap S T Subtype.val) (g : M → Euclidean d) (hg : IsSmoothEuclidean T g)
    (D : (p : M) → TangentSpace T p →ₗ[ℝ] Euclidean d)
    (hD : letI := N.ambientTangent.topology
      IsSmoothEuclidean N.ambientTangent.manifold (fun z => D z.1 z.2)) :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := normalTopology N
    ∀ j : SmoothBundleMorphism (normalBundle N) N.pullback.space.bundle,
      IsSmoothEuclidean (normalBundle N).totalManifold
        (fun z => g z.proj.val + D z.proj.val (j.linearMap z.proj z.snd)) := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  letI := normalTopology N
  letI := N.ambientTangent.topology
  intro j
  let B := normalBundle N
  let Z := B.totalManifold
  have hproj : IsSmoothMap Z S (fun z => z.proj) := B.projection_smooth
  have hbase : IsSmoothMap Z T (fun z => z.proj.val) :=
    _root_.SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      S.smoothStructure.property.1.1 _ _ hproj hi
  have hpull := _root_.SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    N.pullback.space.bundle.totalManifold.smoothStructure.property.1.1
    _ _ j.smooth N.pullback.canonical_smooth
  have ht : IsSmoothMap Z N.ambientTangent.manifold
      (fun z => ⟨z.proj.val, j.linearMap z.proj z.snd⟩) :=
    _root_.SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      N.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1
      _ _ hpull N.ambientRealization.smooth_to_original
  apply smoothEuclidean_add Z
  · exact smoothEuclidean_comp Z T _ g hbase hg
  · exact smoothEuclidean_comp Z N.ambientTangent.manifold _ (fun z => D z.1 z.2) ht hD

end Offset

/-- If a smooth Euclidean-valued map is fixed by a continuous linear map,
its full chart derivative is fixed as well. The extension need only agree
with the original map on the manifold. -/
private theorem coordinateDerivative_fixed
    {m q : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {S : SmoothManifold m a X} (G : X → Euclidean q)
    (A : Euclidean q →L[ℝ] Euclidean q) (hA : ∀ x, A (G x) = G x)
    (hG : IsSmoothEuclidean S G)
    (p : X) (c : ModelChart m a X) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source)
    (v : Euclidean m) : A (coordinateDerivative c G p v) = coordinateDerivative c G p v := by
  obtain ⟨U, hU, hpU, F, hF, he⟩ := (hG p).2 c hc hp
  have hFd := ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  have hL : coordinateDerivative c G p = fderiv ℝ F (c p).val :=
    _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c G p hp _
      ⟨F, hFd, he⟩
  have hAL : coordinateDerivative c G p = A.comp (fderiv ℝ F (c p).val) :=
    _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c G p hp _
      ⟨A ∘ F, A.hasFDerivAt.comp _ hFd,
        (he.fun_comp A).trans (Eventually.of_forall hA)⟩
  rw [hL]
  exact (DFunLike.congr_fun (hAL.symm.trans hL) v)

/-- An equivariant retraction fixes symmetry on its domain. Passing through
the inverse of the paired embedding then takes fixed vectors to the seam. -/
private theorem retract_to_seam
    {n q : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M]
    (T : SmoothManifold n b M) {J : Double T → Euclidean (q + q)}
    (H : Double T ≃ₜ range J) (hH : ∀ x, (H x).val = J x)
    (hJ : ∀ x, J (reflect T x) = swapBlocks q (J x))
    {U : Set (Euclidean (q + q))} {r : U → range J}
    (hr : ∀ (z : U) (hz : swapBlocks q z.val ∈ U),
      (r ⟨swapBlocks q z.val, hz⟩).val = swapBlocks q (r z).val)
    (z : U) (hz : swapBlocks q z.val = z.val) :
    H.symm (r z) ∈ seam T := by
  let x := H.symm (r z)
  have hx : H x = r z := H.apply_symm_apply _
  have hzU : swapBlocks q z.val ∈ U := hz.symm ▸ z.property
  have hrz := hr z hzU
  rw [show (⟨swapBlocks q z.val, hzU⟩ : U) = z from Subtype.ext hz] at hrz
  have hfix : reflect T x = x := by
    apply H.injective
    apply Subtype.ext
    rw [hH, hJ, ← hH, hx, ← hrz]
  have hf := (Geo06.CollarDouble.double_topology T).2.2.2.2.2.2
  exact hf ▸ (show x ∈ {p | reflect T p = p} from hfix)

/-- The smooth map into the double, before restricting it to a half. The
offset is allowed to be defined on the whole total space while the retraction
only has its open Euclidean domain. -/
private theorem smooth_retracted_offset
    {k n q : ℕ} {a b : ModelKind} {M X : Type u}
    [TopologicalSpace M] [TopologicalSpace X]
    (T : SmoothManifold n b M) (B : SmoothManifold k a X)
    (D : SmoothManifold n .euclidean (Double T))
    {J : Double T → Euclidean q}
    (E : SmoothManifold q .euclidean (Euclidean q))
    (hE : euclideanChart q ∈ E.smoothStructure.val)
    (Q : SmoothManifold n .euclidean (range J)) (H : Double T ≃ₜ range J)
    (hH : ∀ x, (H x).val = J x) (hHs : IsSmoothMap Q D H.symm)
    {U : Set (Euclidean q)} (hU : IsOpen U) (r : U → range J)
    (hr : ManifoldSmooth (openSubsetAtlas E.smoothStructure.val U hU)
      Q.smoothStructure.val r)
    (hJU : range J ⊆ U) (hrJ : ∀ (y : range J) (hy : y.val ∈ U), r ⟨y.val, hy⟩ = y)
    (G : X → Euclidean q) (hG : IsSmoothEuclidean B G) (fallback : X → Double T) :
    ∃ F : X → Double T, IsOpen (G ⁻¹' U) ∧
      ManifoldSmoothOn B.smoothStructure.val D.smoothStructure.val F (G ⁻¹' U) ∧
      (∀ x (hx : G x ∈ U), F x = H.symm (r ⟨G x, hx⟩)) ∧
      ∀ x p, G x = J p → G x ∈ U ∧ F x = p := by
  have hGs := smoothEuclidean_to_smoothMap B G E hE hG
  have hcomp : ManifoldSmooth (openSubsetAtlas E.smoothStructure.val U hU)
      D.smoothStructure.val (H.symm ∘ r) :=
    _root_.SmoothManifolds.manifoldContDiff_comp _ _ _ _
      Q.smoothStructure.property.1.1 _ _ hr hHs
  obtain ⟨F, hF, hFeq⟩ := smooth_open_composition_totalization B E D G hGs U hU
    (H.symm ∘ r) hcomp fallback
  refine ⟨F, hU.preimage (continuous_iff_continuousAt.mpr fun x => (hG x).1),
    hF, hFeq, ?_⟩
  intro x p hp
  have hx : G x ∈ U := hJU ⟨p, hp.symm⟩
  have hxp : (⟨G x, hx⟩ : U) = ⟨(H p).val, hJU (H p).property⟩ :=
    Subtype.ext (hp.trans (hH p).symm)
  refine ⟨hx, ?_⟩
  rw [hFeq x hx, hxp]
  change H.symm (r ⟨(H p).val, _⟩) = p
  rw [hrJ, H.symm_apply_apply]

/-- Compose the Euclidean differential with a manifold differential in
any pair of the given charts. -/
private theorem euclidean_derivative_comp
    {m n q : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y}
    (f : X → Y) (hf : IsSmoothMap S T f) (G : Y → Euclidean q)
    (hG : IsSmoothEuclidean T G)
    (p : X) (c : ModelChart m a X) (d : ModelChart n b Y)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hp : p ∈ c.source) (hfp : f p ∈ d.source) :
    coordinateDerivative c (G ∘ f) p =
      (coordinateDerivative d G (f p)).comp (chartDerivative c d f p) := by
  obtain ⟨F, hF, heF⟩ :=
    _root_.SmoothManifolds.FiniteRegularity.chartDerivative_exists (⊤ : ℕ∞) (by simp)
      c d f p ((hf p).2 c hc d hd hp hfp)
  obtain ⟨U, hU, hxU, K, hK, heK⟩ := (hG (f p)).2 d hd hfp
  have hKd := ((hK.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  rw [_root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq d G (f p) hfp _
    ⟨K, hKd, heK⟩]
  apply _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c _ p hp
  have hbase : F (c p).val = (d (f p)).val := heF.eq_of_nhds
  have hKd' : HasFDerivAt K (fderiv ℝ K (d (f p)).val) (F (c p).val) := by
    rw [hbase]
    exact hKd
  exact ⟨K ∘ F, hKd'.comp (c p).val hF, (heF.fun_comp K).trans (heK.comp_tendsto (hf p).1)⟩

/-- The derivative of a map fixed along a smooth submanifold sends its
tangent image into the same fixed linear space. -/
private theorem pushed_tangent_fixed
    {m n q : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y}
    (f : X → Y) (hf : IsSmoothMap S T f) (G : Y → Euclidean q)
    (hG : IsSmoothEuclidean T G)
    (A : Euclidean q →L[ℝ] Euclidean q) (hfix : ∀ x, A (G (f x)) = G (f x))
    (L : (y : Y) → TangentSpace T y →ₗ[ℝ] Euclidean q)
    (hL : ∀ (p : Y) (e : ModelChart n b Y) (_he : e ∈ T.smoothStructure.val)
      (_hp : p ∈ e.source) (E : TangentSpace T p ≃ₗ[ℝ] Euclidean n),
      IsChartCoordinates T p e E → ∀ v, L p v = coordinateDerivative e G p (E v))
    (p : X) (K : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
    (hK : IsDifferential S T f p K) (v : TangentSpace S p) :
    A (L (f p) (K v)) = L (f p) (K v) := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hfp⟩ := T.smoothStructure.property.1.1 (f p)
  obtain ⟨C, hC⟩ := _root_.SmoothManifolds.FiniteRegularity.exists_smooth_chart_coordinates S p c hc hp
  obtain ⟨D, hD⟩ := _root_.SmoothManifolds.FiniteRegularity.exists_smooth_chart_coordinates T (f p) d hd hfp
  have hJ := _root_.SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative
    S T f hf p K hK c d hc hd hp hfp C D hC hD v
  have hcomp := euclidean_derivative_comp f hf G hG p c d hc hd hp hfp
  have hval := DFunLike.congr_fun hcomp (C v)
  rw [ContinuousLinearMap.comp_apply] at hval
  rw [hL (f p) d hd hfp D hD, hJ, ← hval]
  exact coordinateDerivative_fixed (G ∘ f) A hfix
    (smoothEuclidean_comp S T f G hf hG) p c hc hp (C v)

/-- The differential of the composition with the inclusion of one half,
expressed using chart derivatives of the Euclidean embedding of the double. -/
private theorem euclidean_derivative_comp_apply
    {m n q : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold m a X} {T : SmoothManifold n b Y}
    (f : X → Y) (hf : IsSmoothMap S T f) (G : Y → Euclidean q)
    (hG : IsSmoothEuclidean T G) (p : X)
    (d : ModelChart n b Y) (hd : d ∈ T.smoothStructure.val) (hfp : f p ∈ d.source)
    (D : TangentSpace T (f p) ≃ₗ[ℝ] Euclidean n) (hD : IsChartCoordinates T (f p) d D)
    (L : TangentSpace S p →ₗ[ℝ] Euclidean q)
    (hL : ∀ (e : ModelChart m a X) (_he : e ∈ S.smoothStructure.val) (_hp : p ∈ e.source)
      (C : TangentSpace S p ≃ₗ[ℝ] Euclidean m), IsChartCoordinates S p e C →
        ∀ v, L v = coordinateDerivative e (G ∘ f) p (C v))
    (K : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
    (hK : IsDifferential S T f p K) (v : TangentSpace S p) :
    L v = coordinateDerivative d G (f p) (D (K v)) := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨C, hC⟩ := _root_.SmoothManifolds.FiniteRegularity.exists_smooth_chart_coordinates S p c hc hp
  have hJ := _root_.SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative
    S T f hf p K hK c d hc hd hp hfp C D hC hD v
  rw [hL c hc hp C hC, euclidean_derivative_comp f hf G hG p c d hc hd hp hfp,
    ContinuousLinearMap.comp_apply, ← hJ]

/-- The retracted affine fiber has the same first derivative at zero as
its tangent lift into the doubled manifold. -/
private theorem retracted_fiber_coordinates
    {n q r : ℕ} {D X : Type u} [TopologicalSpace D]
    (S : SmoothManifold n .euclidean D) (J : D → Euclidean q)
    (hJ : IsSmoothEuclidean S J)
    (E : SmoothManifold q .euclidean (Euclidean q))
    (hE : euclideanChart q ∈ E.smoothStructure.val)
    (U : Set (Euclidean q)) (hU : IsOpen U) (R : U → D)
    (hJU : range J ⊆ U)
    (hR : ManifoldSmooth (openSubsetAtlas E.smoothStructure.val U hU) S.smoothStructure.val R)
    (hRzero : ∀ x (hx : J x ∈ U), R ⟨J x, hx⟩ = x)
    (p : D) (d : ModelChart n .euclidean D) (hd : d ∈ S.smoothStructure.val) (hp : p ∈ d.source)
    (C : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
    (K : Euclidean r →ₗ[ℝ] TangentSpace S p)
    (G : X → Euclidean q) (F : X → D) (γ : Euclidean r → X)
    (hF : ∀ z (hz : G z ∈ U), F z = R ⟨G z, hz⟩)
    (hG : ∀ v, G (γ v) = J p + coordinateDerivative d J p (C (K v))) :
    HasFDerivAt (fun v => (d (F (γ v))).val)
      (C.toLinearMap.comp K).toContinuousLinearMap 0 := by
  let L := (coordinateDerivative d J p).toLinearMap.comp C.toLinearMap
  obtain ⟨V, H, hV, hpV, hH, heH, hleft⟩ :=
    retraction_coordinate_left_inverse S J hJ E hE U hU R hJU hR hRzero p d hd hp C L
      (fun _ => rfl)
  have hHd := ((hH.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)).hasFDerivAt
  exact retraction_linear_curve_hasFDerivAt (U := TangentSpace S p)
    (E := Euclidean q) (G := Euclidean n) (K := Euclidean r) G F (fun y => (d y).val)
    U hU R hF γ (J p) (hJU ⟨p, rfl⟩) L C.toLinearMap K hG H _ hHd heH hleft

section SplitDerivative

variable {m r n : ℕ} {a b : ModelKind} {P M : Type u}
  [TopologicalSpace P] [TopologicalSpace M]
  {S : SmoothManifold m a P} {T : SmoothManifold n b M} {ι : Type v} {E : P → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E)

/-- Horizontal and vertical blocks determine the chart derivative at the
zero section, also for a half-space base. The fiber test uses two-sided
curves and the horizontal test uses uniqueness of a chart derivative. -/
private theorem bundle_chartDerivative_zero
    (F : TotalSpace (Euclidean r) E → M) (i : P → M)
    (hzero : ∀ p, F ⟨p, 0⟩ = i p)
    (p : P) (k : ι) (hk : p ∈ B.baseSet k)
    (c : ModelChart m a P) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source)
    (d : ModelChart n b M) (hd : d ∈ T.smoothStructure.val) (hip : i p ∈ d.source)
    (hF : ManifoldSmoothAt B.totalManifold.smoothStructure.val T.smoothStructure.val F ⟨p, 0⟩)
    (K : Euclidean r →L[ℝ] Euclidean n)
    (hK : HasFDerivAt (fun v => (d (F ⟨p, (B.fiberCoordinates k p hk).symm v⟩)).val) K 0) :
    let cb := bundleChart B.coordinates (B.trivialization k) c
    (chartDerivative cb d F ⟨p, 0⟩).comp B.coordinates.linearEquiv.toContinuousLinearMap =
      (chartDerivative c d i p).coprod K := by
  intro cb
  let e := B.trivialization k
  let C := B.coordinates.linearEquiv.toContinuousLinearMap
  have hpe : p ∈ e.baseSet := (B.trivialization_baseSet k).symm ▸ hk
  have hcb : (⟨p, 0⟩ : TotalSpace (Euclidean r) E) ∈ cb.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨hpe, hp⟩
  let D := chartDerivative cb d F ⟨p, 0⟩
  obtain ⟨G, hG, heG⟩ :=
    _root_.SmoothManifolds.FiniteRegularity.chartDerivative_exists (⊤ : ℕ∞) (by simp)
      cb d F ⟨p, 0⟩ (hF.2 cb (B.chart_mem k c hc) d hd hcb ((hzero p).symm ▸ hip))
  have hbc (x : P) (hx : x ∈ B.baseSet k) :
      (cb ⟨x, 0⟩).val = C ((c x).val, 0) := by
    rw [bundleChart_val B.coordinates e c _ ((B.trivialization_baseSet k).symm ▸ hx)]
    change C ((c x).val, B.fiberCoordinates k x hx 0) = _
    rw [map_zero]
  have hG' : HasFDerivAt G D (C ((c p).val, 0)) := by rw [← hbc p hk]; exact hG
  let Ch := C.comp (ContinuousLinearMap.inl ℝ (Euclidean m) (Euclidean r))
  have hhor : chartDerivative c d i p = D.comp Ch := by
    apply _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c _ p hp
    refine ⟨G ∘ Ch, hG'.comp (c p).val Ch.hasFDerivAt, ?_⟩
    have hbase := e.open_baseSet
    rw [B.trivialization_baseSet k] at hbase
    filter_upwards [heG.comp_tendsto (B.zero_smooth p).1, hbase.mem_nhds hk] with x hxG hx
    change G (cb ⟨x, 0⟩).val = (d (F ⟨x, 0⟩)).val at hxG
    rwa [hbc x hx, hzero x] at hxG
  let vmap : Euclidean r → TotalSpace (Euclidean r) E :=
    fun v => ⟨p, (B.fiberCoordinates k p hk).symm v⟩
  have hv0 : vmap 0 = ⟨p, 0⟩ := by
    change (⟨p, (B.fiberCoordinates k p hk).symm 0⟩ : TotalSpace (Euclidean r) E) = _
    rw [(B.fiberCoordinates k p hk).symm.map_zero]
  have hvc : Continuous vmap := by
    exact e.continuousOn_symm.comp_continuous
      (show Continuous (fun v : Euclidean r => (p, v)) from continuous_const.prodMk continuous_id)
      (fun _ => ⟨hpe, mem_univ _⟩)
  have hvcoord (v : Euclidean r) : (cb (vmap v)).val = C ((c p).val, v) := by
    rw [bundleChart_val B.coordinates e c (vmap v) hpe]
    change C ((c p).val, B.fiberCoordinates k p hk ((B.fiberCoordinates k p hk).symm v)) = _
    rw [LinearEquiv.apply_symm_apply]
  let Cv := C.comp (ContinuousLinearMap.inr ℝ (Euclidean m) (Euclidean r))
  have hCv : HasFDerivAt (fun v => C ((c p).val, v)) Cv 0 := by
    convert C.hasFDerivAt.comp (0 : Euclidean r)
      ((hasFDerivAt_const (c p).val (0 : Euclidean r)).prodMk (hasFDerivAt_id 0)) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      rfl
  have hve : (fun v => G (C ((c p).val, v))) =ᶠ[𝓝 (0 : Euclidean r)]
      (fun v => (d (F (vmap v))).val) := by
    have hvt := hvc.tendsto 0
    rw [hv0] at hvt
    filter_upwards [heG.comp_tendsto hvt] with v hv
    change G (cb (vmap v)).val = _ at hv
    rwa [hvcoord] at hv
  have hvert : D.comp Cv = K :=
    ((hG'.comp 0 hCv).congr_of_eventuallyEq hve.symm).unique hK
  apply ContinuousLinearMap.ext
  rintro ⟨x, v⟩
  have hsplit : C (x, v) = C (x, 0) + C (0, v) := by
    rw [← map_add]
    simp
  change D (C (x, v)) = _
  rw [hsplit, map_add, ContinuousLinearMap.coprod_apply, hhor, ← hvert]
  rfl

end SplitDerivative

/-- The coordinate extensions of the inverse of a copy give a left inverse
to its full differential, including at the seam. Since the copy is
between equal dimensions, that differential is bijective. -/
private theorem copy_chartDerivative_bijective
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (T : SmoothManifold n a M) {c : _root_.SmoothManifolds.CollarData.SmoothCollar T}
    {j : SignedCollar c} {D : SmoothManifold n .euclidean (Double T)} (hD : IsDoubleAtlas j D)
    (side : Bool) (p : M) (e : ModelChart n a M) (d : ModelChart n .euclidean (Double T))
    (he : e ∈ T.smoothStructure.val) (hd : d ∈ D.smoothStructure.val)
    (hp : p ∈ e.source) (hip : copy T side p ∈ d.source) :
    Function.Bijective (chartDerivative e d (copy T side) p) := by
  let i := copy T side
  let L := chartDerivative e d i p
  obtain ⟨F, hF, hFe⟩ :=
    _root_.SmoothManifolds.FiniteRegularity.chartDerivative_exists (⊤ : ℕ∞) (by simp)
      e d i p (((hD.smooth_copy side) p).2 e he d hd hp hip)
  obtain ⟨U, hU, hpU, G, hG, hGe⟩ := hD.smooth_copy_inverse side d e hd he p hp hip
  let K := fderiv ℝ G (d (i p)).val
  have hGd : HasFDerivAt G K (F (e p).val) := by
    have hbase : F (e p).val = (d (i p)).val := hFe.eq_of_nhds
    rw [hbase]
    exact ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  have hcomp : chartDerivative e e id p = K.comp L :=
    _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ p hp _
      ⟨G ∘ F, hGd.comp _ hF, (hFe.fun_comp G).trans hGe⟩
  rw [_root_.SmoothManifolds.FiniteRegularity.chartDerivative_id e p hp] at hcomp
  have hinj : Function.Injective L := by
    intro x y hxy
    have hK (v : Euclidean n) : K (L v) = v := (DFunLike.congr_fun hcomp v).symm
    rw [← hK x, ← hK y, hxy]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp
    (show Function.Injective L.toLinearMap from hinj)⟩

section Candidate

open private swapLinear swapLinear_apply from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EquivariantTubularRetraction

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
  {s : Set M} {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  (N : NormalBundle S T Subtype.val) (BT : InducedBoundary T)
  (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)

local notation "Z" => NormalTotal N


/-- The equivariant construction gives a smooth map to the double on an
open zero-section neighborhood, taking the fibers over the boundary
into the seam. -/
private theorem exists_map_to_double
    (hi : IsSmoothMap S T Subtype.val) (hj : HasBoundaryTangentLift BT h N) :
    letI := normalTopology N
    ∃ (c : _root_.SmoothManifolds.CollarData.SmoothCollar T) (j : SignedCollar c)
      (D : SmoothManifold n .euclidean (Double T)) (hD : IsDoubleAtlas j D)
      (O : Set Z) (F : Z → Double T)
      (lift : (p : s) → NormalFiber N p →ₗ[ℝ] TangentSpace T p.val),
        IsOpen O ∧ (∀ p : s, (⟨p, 0⟩ : Z) ∈ O) ∧
        ManifoldSmoothOn (normalBundle N).totalManifold.smoothStructure.val D.smoothStructure.val F O ∧
        (∀ p : s, F ⟨p, 0⟩ = copy T true p.val) ∧
        (∀ z ∈ O, z.proj ∈ intrinsicBoundary S → F z ∈ seam T) ∧
        (∀ p v, normalProjection N p (lift p v) = v) ∧
        let B := normalBundle N
        ∀ (p : s) (k : s) (hk : p ∈ B.baseSet k)
          (c : ModelChart m a s) (_ : c ∈ S.smoothStructure.val) (_ : p ∈ c.source)
          (d : ModelChart n .euclidean (Double T)) (_ : d ∈ D.smoothStructure.val)
          (_ : copy T true p.val ∈ d.source)
          (C : TangentSpace D (copy T true p.val) ≃ₗ[ℝ] Euclidean n),
          IsChartCoordinates D (copy T true p.val) d C →
          Function.Bijective
            (chartDerivative (bundleChart B.coordinates (B.trivialization k) c) d F ⟨p, 0⟩) ∧
          let dh := differentialValue T D (copy T true) (hD.smooth_copy true) p.val
          let L := C.toLinearMap.comp
            (dh.comp ((lift p).comp (B.fiberCoordinates k p hk).symm.toLinearMap))
          HasFDerivAt (fun v => (d (F ⟨p, (B.fiberCoordinates k p hk).symm v⟩)).val)
            L.toContinuousLinearMap 0 := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  letI := normalTopology N
  letI := N.ambientTangent.topology
  obtain ⟨t, htq, ht⟩ := hj
  obtain ⟨c, j, D, hD, _⟩ := Geo06.CollarDouble.exists_double T
  obtain ⟨e, _, _, E, Q, H, hE, hJ, hH, _, _, hHs, _, _, _, hswap, hR⟩ :=
    Geo06.EquivariantTubularRetraction.double_equivariant_retraction T D hD
  let q := 2 * n + 1
  let J : Double T → Euclidean (q + q) := fun x => Fin.append (e x) (e (reflect T x))
  let g : M → Euclidean (q + q) := J ∘ copy T true
  let A := (swapLinear q).toContinuousLinearMap
  have hig : IsSmoothMap T E g :=
    _root_.SmoothManifolds.manifoldContDiff_comp _ _ _ _
      D.smoothStructure.property.1.1 _ _ (hD.smooth_copy true) hJ.2
  have hg : IsSmoothEuclidean T g := fun x =>
    smoothAt_target_chart T.smoothStructure.val E.smoothStructure.val g x (hig x)
      (euclideanChart _) hE (mem_univ _)
  obtain ⟨L, hLs, hL⟩ := exists_smooth_euclidean_differential T N.ambientTangent g hg
  let G : Z → Euclidean (q + q) :=
    fun z => g z.proj.val + L z.proj.val (t.linearMap z.proj z.snd)
  have hG : IsSmoothEuclidean (normalBundle N).totalManifold G := normal_offset_smooth N hi g hg L hLs t
  obtain ⟨U, hU, r, hJU, _, hr, hrJ, hrA, _⟩ := hR
  obtain ⟨F, hO, hF, hFeq, hzero⟩ :=
    smooth_retracted_offset T (normalBundle N).totalManifold D E hE Q H hH hHs hU r hr hJU hrJ G hG
      (fun z => copy T true z.proj.val)
  have hFzero (p : s) : G (⟨p, 0⟩ : Z) = J (copy T true p.val) := by
    change g p.val + L p.val (t.linearMap p 0) = g p.val
    rw [map_zero, map_zero, add_zero]
  refine ⟨c, j, D, hD, G ⁻¹' U, F, t.linearMap, hO,
    (fun p => (hzero _ _ (hFzero p)).1), hF,
    (fun p => (hzero _ _ (hFzero p)).2), ?_, htq, ?_⟩
  · intro z hz hzp
    let p : intrinsicBoundary S := ⟨z.proj, hzp⟩
    have hgfixed (x : intrinsicBoundary T) : A (g x.val) = g x.val := by
      change swapBlocks q (J (copy T true x.val)) = J (copy T true x.val)
      rw [← hswap]
      have hx : copy T true x.val ∈ seam T := ⟨x.val, x.property, rfl⟩
      have hfixed := (Geo06.CollarDouble.double_topology T).2.2.2.2.2.2
      have hm : copy T true x.val ∈ {p | reflect T p = p} := hfixed.symm ▸ hx
      exact congrArg J hm
    obtain ⟨v, hv⟩ := ht p z.snd
    have hLfixed : A (L z.proj.val (t.linearMap z.proj z.snd)) =
        L z.proj.val (t.linearMap z.proj z.snd) := by
      rw [← hv]
      exact pushed_tangent_fixed (Subtype.val : intrinsicBoundary T → M) BT.smooth g hg A
        hgfixed L hL (boundaryInclusion h p) (ambientBoundaryDifferential BT h p)
        (Geo06.TangentDifferential.differential_spec BT.manifold T Subtype.val BT.smooth
          (boundaryInclusion h p)) v
    have hfixed : swapBlocks q (G z) = G z := by
      change A (g z.proj.val + L z.proj.val (t.linearMap z.proj z.snd)) = _
      rw [map_add, hgfixed (boundaryInclusion h p), hLfixed]
    rw [hFeq z hz]
    exact retract_to_seam T H hH hswap hrA ⟨G z, hz⟩ hfixed
  · intro B p k hk c₀ hc₀ hp d hd hip CD hCD
    let x := copy T true p.val
    have hFzero' (q : s) : F ⟨q, 0⟩ = copy T true q.val := (hzero _ _ (hFzero q)).2
    obtain ⟨C, hC⟩ := _root_.SmoothManifolds.FiniteRegularity.exists_smooth_chart_coordinates
      S p c₀ hc₀ hp
    obtain ⟨d₀, hd₀, hp₀⟩ := T.smoothStructure.property.1.1 p.val
    obtain ⟨E₀, hE₀⟩ := _root_.SmoothManifolds.FiniteRegularity.exists_smooth_chart_coordinates
      T p.val d₀ hd₀ hp₀
    let A₀ := normalBundle N
    let V := A₀.fiberCoordinates k p hk
    let dh := differentialValue T D (copy T true) (hD.smooth_copy true) p.val
    have hdh := Geo06.TangentDifferential.differential_spec T D (copy T true)
      (hD.smooth_copy true) p.val
    let K := dh.comp ((t.linearMap p).comp V.symm.toLinearMap)
    let Lvert := (CD.toLinearMap.comp K).toContinuousLinearMap
    have hJs : IsSmoothEuclidean D J := fun y =>
      smoothAt_target_chart D.smoothStructure.val E.smoothStructure.val J y (hJ.2 y)
        (euclideanChart _) hE (mem_univ _)
    let ρ : U → Double T := H.symm ∘ r
    have hρ : ManifoldSmooth (openSubsetAtlas E.smoothStructure.val U hU)
        D.smoothStructure.val ρ :=
      _root_.SmoothManifolds.manifoldContDiff_comp _ _ _ _
        Q.smoothStructure.property.1.1 _ _ hr hHs
    have hρzero (y : Double T) (hy : J y ∈ U) : ρ ⟨J y, hy⟩ = y := by
      change H.symm (r ⟨J y, hy⟩) = y
      have hy' : (⟨J y, hy⟩ : U) = ⟨(H y).val, hJU (H y).property⟩ :=
        Subtype.ext (hH y).symm
      rw [hy', hrJ, H.symm_apply_apply]
    have hvert : HasFDerivAt (fun v => (d (F ⟨p, V.symm v⟩)).val) Lvert 0 := by
      apply retracted_fiber_coordinates D J hJs E hE U hU ρ hJU hρ hρzero x d hd hip CD K
        G F (fun v => ⟨p, V.symm v⟩) hFeq
      intro v
      change J x + L p.val (t.linearMap p (V.symm v)) =
        J x + coordinateDerivative d J x (CD (dh (t.linearMap p (V.symm v))))
      congr 1
      exact euclidean_derivative_comp_apply (copy T true) (hD.smooth_copy true)
        J hJs p.val d hd hip CD hCD (L p.val) (hL p.val) dh hdh _
    let cb := bundleChart A₀.coordinates (A₀.trivialization k) c₀
    have hsplit := bundle_chartDerivative_zero A₀ F (copy T true ∘ Subtype.val) hFzero'
      p k hk c₀ hc₀ hp d hd hip (hF ⟨p, 0⟩ (hzero _ _ (hFzero p)).1) Lvert hvert
    have hcopy := copy_chartDerivative_bijective T hD true p.val d₀ d hd₀ hd hp₀ hip
    have hcopycoord (v : TangentSpace T p.val) :
        CD (dh v) = chartDerivative d₀ d (copy T true) p.val (E₀ v) :=
      _root_.SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative
        T D (copy T true) (hD.smooth_copy true) p.val dh hdh d₀ d hd₀ hd hp₀ hip
        E₀ CD hE₀ hCD v
    have hdhbij : Function.Bijective dh := by
      have heq : (CD ∘ dh) = (chartDerivative d₀ d (copy T true) p.val ∘ E₀) :=
        funext hcopycoord
      have hb : Function.Bijective (CD ∘ dh) := heq ▸ (hcopy.comp E₀.bijective)
      exact (CD.bijective.of_comp_iff' _).mp hb
    have hincCoord (w : TangentSpace S p) :
        E₀ (N.differential p w) = chartDerivative c₀ d₀ Subtype.val p (C w) :=
      _root_.SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative
        S T Subtype.val hi p (N.differential p) (N.isDifferential p) c₀ d₀ hc₀ hd₀ hp hp₀
        C E₀ hC hE₀ w
    have hhor (w : Euclidean m) :
        chartDerivative c₀ d (copy T true ∘ Subtype.val) p w =
          CD (dh (N.differential p (C.symm w))) := by
      rw [_root_.SmoothManifolds.FiniteRegularity.chartDerivative_comp (⊤ : ℕ∞) (by simp)
        c₀ d₀ d Subtype.val (copy T true) p hp (hi p).1
        ((hi p).2 c₀ hc₀ d₀ hd₀ hp hp₀)
        (((hD.smooth_copy true) p.val).2 d₀ hd₀ d hd hp₀ hip),
        ContinuousLinearMap.comp_apply, hcopycoord, hincCoord, C.apply_symm_apply]
    let P := C.symm.prodCongr V.symm
    have hsum : Function.Bijective ((N.differential p).coprod (t.linearMap p)) :=
      @quotient_sum_bijective s (TangentSpace S) (fun q : s => TangentSpace T q.val)
        (fun q => inferInstance) (fun q => inferInstance)
        (fun q => inferInstance) (fun q => inferInstance)
        N.differential N.injective t.linearMap htq p
    have hform : ⇑((chartDerivative c₀ d (copy T true ∘ Subtype.val) p).coprod Lvert) =
        (fun y => CD (dh (((N.differential p).coprod (t.linearMap p)) (P y)))) := by
      funext y
      rw [ContinuousLinearMap.coprod_apply, hhor, LinearMap.coprod_apply, map_add, map_add]
      rfl
    have hbij : Function.Bijective
        ((chartDerivative c₀ d (copy T true ∘ Subtype.val) p).coprod Lvert) :=
      by
        rw [hform]
        exact CD.bijective.comp (hdhbij.comp (hsum.comp P.bijective))
    refine ⟨?_, hvert⟩
    change Function.Bijective (chartDerivative cb d F ⟨p, 0⟩)
    apply (Function.Bijective.of_comp_iff _ A₀.coordinates.linearEquiv.bijective).mp
    change Function.Bijective ((chartDerivative cb d F ⟨p, 0⟩).comp
      A₀.coordinates.linearEquiv.toContinuousLinearMap)
    rwa [hsplit]

end Candidate

/-- A smooth map into one half of the double descends to the manifold
on every open subset on which it lands in that half. The inverse
coordinate extensions of the copy are used at seam points. -/
private theorem descend_to_half
    {k n : ℕ} {a b : ModelKind} {X M : Type u} [TopologicalSpace X] [TopologicalSpace M]
    (B : SmoothManifold k a X) (T : SmoothManifold n b M)
    {c : _root_.SmoothManifolds.CollarData.SmoothCollar T} {j : SignedCollar c}
    {D : SmoothManifold n .euclidean (Double T)} (hD : IsDoubleAtlas j D)
    (F : X → Double T) (W : Set X) (hW : IsOpen W)
    (hF : ManifoldSmoothOn B.smoothStructure.val D.smoothStructure.val F W)
    (hf : MapsTo F W (range (copy T true))) (fallback : X → M) :
    ∃ f : X → M, ManifoldSmoothOn B.smoothStructure.val T.smoothStructure.val f W ∧
      ∀ x ∈ W, copy T true (f x) = F x := by
  classical
  let f : X → M :=
    fun x => if hx : F x ∈ range (copy T true) then hx.choose else fallback x
  have hfeq (x : X) (hx : x ∈ W) : copy T true (f x) = F x := by
    rw [show f x = (hf hx).choose from dite_eq_left (hf hx)]
    exact (hf hx).choose_spec
  refine ⟨f, ?_, hfeq⟩
  intro x hx
  have heq : (copy T true ∘ f) =ᶠ[𝓝 x] F :=
    mem_of_superset (hW.mem_nhds hx) fun y hy => hfeq y hy
  have hcopy := ((Geo06.CollarDouble.double_topology T).2.2.1 true).isEmbedding
  have hfc : ContinuousAt f x := hcopy.isInducing.continuousAt_iff.mpr
    ((hF x hx).1.congr heq.symm)
  refine ⟨hfc, ?_⟩
  intro e he d hd heX hdX
  obtain ⟨q, hq, hxq⟩ := D.smoothStructure.property.1.1 (F x)
  have hback := hD.smooth_copy_inverse true q d hq hd (f x) hdX
    ((hfeq x hx).symm ▸ hxq)
  refine _root_.SmoothManifolds.LocalCoordinateExtension.comp
    (_root_.SmoothManifolds.LocalCoordinateExtension.precomp (h := f) hback hfc rfl) ?_
  exact _root_.SmoothManifolds.LocalCoordinateExtension.congr ((hF x hx).2 e he q hq heX hxq)
    (heq.symm.fun_comp (fun z => (q z).val))

open private openEmbedding_copy_interior from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble

/-- Near an interior value of the zero section the map stays in the
interior of the chosen copy by continuity. -/
private theorem eventually_interior_of_copy
    {X M : Type u} [TopologicalSpace X] [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} (T : SmoothManifold n b M)
    (F : X → Double T) (x : X) (p : M) (hF : ContinuousAt F x)
    (hzero : F x = copy T true p) (hp : p ∉ intrinsicBoundary T) :
    ∀ᶠ z in 𝓝 x, ∃ q ∉ intrinsicBoundary T, F z = copy T true q := by
  let i := fun q : ↥((intrinsicBoundary T)ᶜ) => copy T true q.val
  have hi : IsOpenEmbedding i := openEmbedding_copy_interior true
  have hx : F x ∈ range i := ⟨⟨p, hp⟩, hzero.symm⟩
  filter_upwards [hF.preimage_mem_nhds (hi.isOpen_range.mem_nhds hx)] with z hz
  obtain ⟨q, hq⟩ := hz
  exact ⟨q.val, q.property, hq.symm⟩

/-- Passing from the double to one copy preserves invertibility of the
actual chart derivative. The equality of maps is only required near the
point of differentiation. -/
private theorem bijective_derivative_descends
    {m n : ℕ} {a b : ModelKind} {X M : Type u} [TopologicalSpace X] [TopologicalSpace M]
    (S : SmoothManifold m a X) (T : SmoothManifold n b M)
    {c : _root_.SmoothManifolds.CollarData.SmoothCollar T} {j : SignedCollar c}
    {D : SmoothManifold n .euclidean (Double T)} (hD : IsDoubleAtlas j D)
    (f : X → M) (F : X → Double T) (p : X) (hEq : (copy T true ∘ f) =ᶠ[𝓝 p] F)
    (hf : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p)
    (e : ModelChart m a X) (d : ModelChart n b M)
    (q : ModelChart n .euclidean (Double T))
    (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source)
    (hd : d ∈ T.smoothStructure.val) (hfp : f p ∈ d.source)
    (hq : q ∈ D.smoothStructure.val) (hqp : F p ∈ q.source)
    (hb : Function.Bijective (chartDerivative e q F p)) :
    Function.Bijective (chartDerivative e d f p) := by
  have hqp' : (copy T true ∘ f) p ∈ q.source := hEq.eq_of_nhds.symm ▸ hqp
  have hcomp := _root_.SmoothManifolds.manifoldContDiffAt_comp
    T.smoothStructure.property.1.1 hf ((hD.smooth_copy true) (f p))
  obtain ⟨G, hG, heG⟩ :=
    _root_.SmoothManifolds.FiniteRegularity.chartDerivative_exists (⊤ : ℕ∞) (by simp)
      e q (copy T true ∘ f) p (hcomp.2 e he q hq hp hqp')
  have hF : chartDerivative e q F p = chartDerivative e q (copy T true ∘ f) p :=
    _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ p hp _
      ⟨G, hG, heG.trans (hEq.fun_comp (fun z => (q z).val))⟩
  rw [hF, _root_.SmoothManifolds.FiniteRegularity.chartDerivative_comp (⊤ : ℕ∞) (by simp)
    e d q f (copy T true) p hp hf.1 (hf.2 e he d hd hp hfp)
    (((hD.smooth_copy true) (f p)).2 d hd q hq hfp hqp')] at hb
  have hcopy := copy_chartDerivative_bijective T hD true (f p) d q hd hq hfp hqp'
  exact (hcopy.of_comp_iff' _).mp hb

section Globalization

open _root_.SmoothManifolds.PartitionData

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
  {s : Set M} {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  (N : NormalBundle S T Subtype.val)

local notation "Z" => NormalTotal N


/-- Any open injectivity neighborhood in the local diffeomorphism locus
gives a normalized tube. The same construction applies to every smooth
disc inside that neighborhood. -/
private theorem globalize_normalized_tube
    (hc : IsLocallyClosed s)
    (F : Z → M) (O : Set Z)
    (hO : @IsOpen Z (normalTopology N) O)
    (hzO : ∀ p : s, (⟨p, 0⟩ : Z) ∈ O)
    (hzero : ∀ p : s, F ⟨p, 0⟩ = p.val)
    (hvertical : ∀ (p : s) (v : NormalFiber N p), ∃ w,
      CurveRepresentsDerivation T p.val .twoSided (fun t => F ⟨p, t • v⟩) w ∧
        normalProjection N p w = v) :
    letI := normalTopology N
    ManifoldSmoothOn (normalBundle N).totalManifold.smoothStructure.val T.smoothStructure.val F O →
    (∀ x ∈ O, ∃ e : OpenPartialHomeomorph Z M, x ∈ e.source ∧ EqOn e F e.source ∧
      ManifoldSmoothOn T.smoothStructure.val (normalBundle N).totalManifold.smoothStructure.val
        e.symm e.target) →
    ∃ V : Set Z, IsOpen V ∧ V ⊆ O ∧ (∀ p : s, (⟨p, 0⟩ : Z) ∈ V) ∧
      ∀ W : Set Z, IsOpen W → W ⊆ V → (∀ p : s, (⟨p, 0⟩ : Z) ∈ W) →
        ∃ τ : NormalizedTube N,
          τ.tube.source = W ∧ τ.tube.target = F '' W ∧ τ.tube.map = F := by
  letI := normalTopology N
  intro hF hloc
  have hz : Continuous (fun p : s => (⟨p, 0⟩ : Z)) :=
    continuous_iff_continuousAt.mpr fun p => ((normalBundle N).zero_smooth p).1
  have hp : Continuous (fun z : Z => z.proj) :=
    continuous_iff_continuousAt.mpr fun x => ((normalBundle N).projection_smooth x).1
  have hcont : Continuous (fun z : O => F z.val) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hF z.val z.property).1.comp continuousAt_subtype_val
  have hcs : IsLocallyClosed (range (Subtype.val : s → M)) := by
    simpa only [Subtype.range_coe] using hc
  obtain ⟨V, hV, hVO, hzV, hiV⟩ := injective_neighborhood T
    (fun p : s => (⟨p, 0⟩ : Z)) (fun z : Z => z.proj) Subtype.val hz hp
    (fun _ => rfl) IsEmbedding.subtypeVal hcs F O hO hzO hzero hcont (by
      intro z hz
      obtain ⟨e, he, heF, _⟩ := hloc z hz
      exact ⟨e, he, heF⟩)
  refine ⟨V, hV, hVO, hzV, ?_⟩
  intro W hW hWV hzW
  obtain ⟨θ, hθW, hθtarget, hθF⟩ :=
    tube_of_injOn (normalBundle N) F O hF hloc W hW (hWV.trans hVO) (hiV.mono hWV) hzW hzero
  refine ⟨⟨θ, ?_⟩, hθW, hθtarget, hθF⟩
  intro p v
  obtain ⟨w, hw, heq⟩ := hvertical p v
  exact ⟨w, by simpa only [Tube.IsVerticalImage, hθF, Function.comp_def, fiberRay] using hw, heq⟩

/-- Boundary fibers give exactly the boundary of the tube's image, whenever
the two boundary tests agree on its source. -/
private theorem tube_boundary_image
    (τ : NormalizedTube N)
    (hb : letI := normalTopology N; ∀ z ∈ τ.tube.source,
      τ.tube.map z ∈ intrinsicBoundary T ↔ z.proj ∈ intrinsicBoundary S) :
    letI := normalTopology N
    τ.tube.map '' (τ.tube.source ∩ {z | z.proj ∈ intrinsicBoundary S}) =
      τ.tube.target ∩ intrinsicBoundary T := by
  letI := normalTopology N
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hp⟩, rfl⟩
    exact ⟨τ.tube.bijOn.mapsTo hz, (hb z hz).mpr hp⟩
  · rintro ⟨hy, hbdy⟩
    obtain ⟨z, hz, rfl⟩ := τ.tube.bijOn.surjOn hy
    exact ⟨z, ⟨hz, (hb z hz).mp hbdy⟩, rfl⟩

/-- A gluing construction available on every smaller open neighborhood can
be applied to the disc neighborhood for any specified smooth metric. -/
private theorem normalized_disc_tube
    (g : letI := normalTopology N; SmoothFiberMetric (normalBundle N))
    (V : Set Z) (hV : @IsOpen Z (normalTopology N) V)
    (hzV : ∀ p : s, (⟨p, 0⟩ : Z) ∈ V)
    (P : NormalizedTube N → Prop)
    (hglue : letI := normalTopology N
      ∀ W : Set Z, IsOpen W → W ⊆ V → (∀ p : s, (⟨p, 0⟩ : Z) ∈ W) →
        ∃ τ : NormalizedTube N, τ.tube.source = W ∧ P τ) :
    letI := normalTopology N
    ∃ (ε : s → ℝ) (τ : NormalizedTube N), ScalarSmooth S.smoothStructure.val ε ∧
      (∀ p, 0 < ε p) ∧
      τ.tube.source = {z | Real.sqrt (g.form z.proj z.snd z.snd) < ε z.proj} ∧ P τ := by
  letI := normalTopology N
  obtain ⟨ε, hε, hpos, hopen, hzero, hsub⟩ :=
    Geo06.BundleDiscShrinking.exists_smooth_disc_neighborhood g V hV hzV
  obtain ⟨τ, hτ, hP⟩ := hglue _ hopen hsub hzero
  exact ⟨ε, τ, hε, hpos, hτ, hP⟩

end Globalization

section Sign

/-- At a face a nonzero scalar derivative vanishing on the tangent
hyperplane has positive inward component if one inward ray stays on
the nonnegative side. Only this single ray is needed. -/
private theorem inward_derivative_pos
    {n : ℕ} (j : Fin n) {f : Euclidean n → ℝ} {p u : Euclidean n}
    (hp : p j = 0) (hu : 0 < u j)
    {L : Euclidean n →L[ℝ] ℝ} (hL : HasFDerivAt f L p) (hnz : L ≠ 0)
    (hface : ∀ᶠ x in 𝓝 p, x j = 0 → f x = 0)
    (hside : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ f (p + t • u)) :
    0 < L (Pi.single j 1) := by
  let w : Euclidean n := Pi.single j 1
  have hw : w j = 1 := by simp [w]
  have hf0 : f p = 0 := hface.self_of_nhds hp
  have hline (v : Euclidean n) : HasDerivAt (fun t : ℝ => f (p + t • v)) (L v) 0 := by
    have hv : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
    have hbase : HasFDerivAt f L (p + (0 : ℝ) • v) := by simpa using hL
    exact hbase.comp_hasDerivAt 0 hv
  have htangent (v : Euclidean n) (hv : v j = 0) : L v = 0 := by
    have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
      have hcont : Continuous (fun t : ℝ => p + t • v) := by fun_prop
      simpa using hcont.tendsto (0 : ℝ)
    have he : (fun t : ℝ => f (p + t • v)) =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [ht.eventually hface] with t ht
      exact ht (by simp [Pi.add_apply, Pi.smul_apply, hp, hv])
    exact ((hline v).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 0)
  have hform (v : Euclidean n) : L v = v j * L w := by
    have ht : (v - v j • w) j = 0 := by simp [hw]
    have hz := htangent (v - v j • w) ht
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz
    exact hz
  have hnonneg : 0 ≤ L u := by
    apply ge_of_tendsto (hline u).tendsto_slope_zero_right
    filter_upwards [hside, self_mem_nhdsWithin] with t ht hpos
    simp only [zero_add, zero_smul, add_zero, hf0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) ht
  have hwne : L w ≠ 0 := by
    intro he
    apply hnz
    ext v
    simp [hform v, he]
  change 0 < L w
  rw [hform u] at hnonneg
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hnonneg hu) (Ne.symm hwne)

/-- Near a point of the face, positivity of the inward derivative and
vanishing on the face determine the sign on both sides of the face. -/
private theorem face_sign_near
    {n : ℕ} (j : Fin n) {f : Euclidean n → ℝ} {U : Set (Euclidean n)}
    {p : Euclidean n} (hU : IsOpen U) (hpU : p ∈ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hp : p j = 0)
    (hface : ∀ᶠ x in 𝓝 p, x j = 0 → f x = 0)
    (hpos : 0 < fderiv ℝ f p (Pi.single j 1)) :
    ∀ᶠ x in 𝓝 p,
      (0 ≤ f x ↔ 0 ≤ x j) ∧ (f x = 0 ↔ x j = 0) := by
  let w : Euclidean n := Pi.single j 1
  have hc : ContinuousAt (fun x => fderiv ℝ f x w) p :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds hpU)).clm_apply continuousAt_const
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hpU) (hface.and (hc.eventually (Ioi_mem_nhds hpos))))
  filter_upwards [Metric.ball_mem_nhds p hδ] with x hx
  let q : ℝ → Euclidean n := fun t => Function.update x j t
  have hq (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : q t ∈ Metric.ball p δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro i
    by_cases hi : i = j
    · subst i
      simpa [q, hp, Real.dist_eq, abs_lt] using ht
    · simpa [q, Function.update_of_ne hi] using (dist_pi_lt_iff hδ).mp hx i
  have hqd (t : ℝ) : HasDerivAt q w t := by
    have heq : q = (fun s : ℝ => x + (s - x j) • w) := by
      funext s i
      by_cases hi : i = j
      · subst i
        simp [q, w]
      · simp [q, w, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    rw [heq]
    simpa using (((hasDerivAt_id t).sub_const (x j)).smul_const w).const_add x
  have hder (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      HasDerivAt (f ∘ q) (fderiv ℝ f (q t) w) t :=
    ((hf.contDiffAt (hU.mem_nhds (hball (hq t ht)).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hqd t)
  have hmono : StrictMonoOn (f ∘ q) (Ioo (-δ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro t ht
      exact (hder t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hder t (interior_subset ht)).deriv]
      exact (hball (hq t (interior_subset ht))).2.2
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_iff_pos.mpr hδ, hδ⟩
  have hxj : x j ∈ Ioo (-δ) δ := by
    simpa [Real.dist_eq, hp, abs_lt] using (dist_pi_lt_iff hδ).mp hx j
  have hf0 : (f ∘ q) 0 = 0 := (hball (hq 0 h0)).2.1 (by simp [q])
  have hfx : (f ∘ q) (x j) = f x := congrArg f (Function.update_eq_self j x)
  have heq : (f ∘ q) (x j) = (f ∘ q) 0 ↔ x j = 0 :=
    ⟨fun h => hmono.injOn hxj h0 h, fun h => congrArg (f ∘ q) h⟩
  exact ⟨by simpa only [hf0, hfx] using hmono.le_iff_le h0 hxj,
    by simpa only [hf0, hfx] using heq⟩

/-- Lift the seam condition from a half-space chart to its ambient extension,
and use the inward-ray test. The ray belongs to the zero section in the
application to the double. -/
private theorem boundary_chart_sign
    {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (j : Fin n) (hmodelSet : ∀ z : Euclidean n, z ∈ modelSet n a ↔ 0 ≤ z j)
    (e : ModelChart n a X) (p : X) (hp : p ∈ e.source)
    (hpface : (e p).val j = 0)
    (f : X → ℝ) (G : Euclidean n → ℝ)
    (U : Set (Euclidean n)) (hU : IsOpen U) (hpU : (e p).val ∈ U)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (heq : (fun x => G (e x).val) =ᶠ[𝓝 p] f)
    (hface : ∀ᶠ x in 𝓝 p, (e x).val j = 0 → f x = 0)
    (hnz : fderiv ℝ G (e p).val ≠ 0)
    (u : Euclidean n) (hu : 0 < u j)
    (hside : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ G ((e p).val + t • u)) :
    ∀ᶠ x in 𝓝 p, 0 ≤ f x ∧ (f x = 0 ↔ (e x).val j = 0) := by
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [ContinuousAt, e.left_inv hp] using e.symm.continuousAt (e.map_source hp)
  have hmodel : ∀ᶠ z : ModelSpace n a in 𝓝 (e p),
      z.val j = 0 → G z.val = 0 := by
    filter_upwards [heq.comp_tendsto ht, ht.eventually hface,
      e.open_target.mem_nhds (e.map_source hp)] with z hz hzface hzt
    change G (e (e.symm z)).val = f (e.symm z) at hz
    rw [e.right_inv hzt] at hz hzface
    intro hz0
    exact hz.trans (hzface hz0)
  have hamb : ∀ᶠ x in 𝓝 (e p).val, x j = 0 → G x = 0 := by
    have he : map (Subtype.val : ModelSpace n a → Euclidean n)
        (𝓝 (e p)) = 𝓝[modelSet n a] (e p).val := map_nhds_subtype_val _
    have hm : ∀ᶠ x in map (Subtype.val : ModelSpace n a → Euclidean n)
        (𝓝 (e p)), x j = 0 → G x = 0 := hmodel
    rw [he] at hm
    have he' := eventually_nhdsWithin_iff.mp hm
    exact he'.mono fun x hx hx0 => hx ((hmodelSet x).mpr hx0.ge) hx0
  have hder := ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  have hpos := inward_derivative_pos j hpface hu hder hnz hamb hside
  have hsign := face_sign_near j hU hpU hG hpface hamb hpos
  have hcont : ContinuousAt (fun x => (e x).val) p :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  filter_upwards [hcont.tendsto.eventually hsign, heq] with x hx hex
  rw [hex] at hx
  exact ⟨hx.1.mpr ((hmodelSet _).mp (e x).property), hx.2⟩

open private atlasChart_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations

/-- The inward ray in the base chart, with fiber coordinate fixed at zero,
is the inward ray used for the signed-coordinate test in a bundle chart. -/
private theorem bundle_zero_inward_ray
    {m r : ℕ} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold (m + 1) .halfSpace P} {ι : Type v} {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E)
    (p : P) (k : ι) (hk : p ∈ B.baseSet k)
    (c : ModelChart (m + 1) .halfSpace P) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source)
    (G : Euclidean ((m + 1) + r) → ℝ) (F : TotalSpace (Euclidean r) E → ℝ)
    (he : let b := bundleChart B.coordinates (B.trivialization k) c
      (fun z => G (b z).val) =ᶠ[𝓝 (⟨p, 0⟩ : TotalSpace (Euclidean r) E)] F)
    (hzero : ∀ᶠ x in 𝓝 p, 0 ≤ F ⟨x, 0⟩) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ G (B.coordinates.linearEquiv
        ((c p).val + t • Pi.single (Fin.last m) 1, 0)) := by
  let b := bundleChart B.coordinates (B.trivialization k) c
  let w : Euclidean (m + 1) := Pi.single (Fin.last m) 1
  have hline : ∀ᶠ t in 𝓝[curveParameterSet .forward] (0 : ℝ),
      (c p).val + t • w ∈ modelSet (m + 1) .halfSpace := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 ≤ t at ht
    have hp' : 0 ≤ (c p).val (Fin.last m) := (c p).property
    change 0 ≤ ((c p).val + t • w) (Fin.last m)
    simpa [w] using add_nonneg hp' ht
  obtain ⟨γ, hγ, hγcoord, _⟩ := Geo06.TangentVelocities.straight_coordinate_curve
    S p c (atlasChart_compatible S p c hc hp) .forward w hline
  have hγt := hγ.2.1.tendsto
  rw [hγ.1] at hγt
  have hbase := (B.trivialization k).open_baseSet
  rw [B.trivialization_baseSet k] at hbase
  have hst := (B.zero_smooth p).1.tendsto.comp hγt
  apply Filter.Eventually.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  filter_upwards [he.comp_tendsto hst, hγt.eventually hzero, hγcoord,
    hγt.eventually (hbase.mem_nhds hk)] with t ht hpos hcoord htk
  change G (b ⟨γ t, 0⟩).val = F ⟨γ t, 0⟩ at ht
  rw [bundleChart_val B.coordinates (B.trivialization k) c _
    ((B.trivialization_baseSet k).symm ▸ htk)] at ht
  change G (B.coordinates.linearEquiv ((c (γ t)).val, B.fiberCoordinates k (γ t) htk 0)) =
    F ⟨γ t, 0⟩ at ht
  rw [map_zero, hcoord] at ht
  rwa [ht]

end Sign

section BoundaryDerivative

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
  {s : Set M} {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  {BS : InducedBoundary S} {BT : InducedBoundary T}
  {h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S}

/-- Boundary normalization is forced by ambient normalization and the
canonical quotient square. The two curves need only agree near zero. -/
private theorem boundary_curve_normalized
    (N : NormalBundle S T Subtype.val)
    (NB : NormalBundle BS.manifold BT.manifold (boundaryInclusion h))
    (τ : NormalizedTube N) (p : intrinsicBoundary S)
    (e : BoundaryNormalFiber NB p ≃ₗ[ℝ] NormalFiber N p.val)
    (he : @QuotientSquare (TangentSpace BT.manifold (boundaryInclusion h p))
      (TangentSpace T p.val.val) inferInstance inferInstance inferInstance inferInstance
        (NB.differential p).range (N.differential p.val).range e
        (ambientBoundaryDifferential BT h p))
    (v : BoundaryNormalFiber NB p) (γ : ℝ → intrinsicBoundary T)
    (w : TangentSpace BT.manifold (boundaryInclusion h p))
    (hw : CurveRepresentsDerivation BT.manifold (boundaryInclusion h p) .twoSided γ w)
    (hγ : letI := normalTopology N
      (fun t => (γ t).val) =ᶠ[𝓝 0] fun t => τ.tube.map ⟨p.val, t • e v⟩) :
    (NB.differential p).range.mkQ w = v := by
  letI := normalTopology N
  let L := ambientBoundaryDifferential BT h p
  have hL := Geo06.TangentDifferential.differential_spec BT.manifold T
    Subtype.val BT.smooth (boundaryInclusion h p)
  have hw' := Geo06.TangentDifferential.differential_curve BT.manifold T
    Subtype.val BT.smooth (boundaryInclusion h p) L hL .twoSided γ w hw
  obtain ⟨w₀, hw₀, hv₀⟩ := τ.normalized p.val (e v)
  have heqw : L w = w₀ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro g
    obtain ⟨f, _, hf⟩ := (Geo06.TangentDerivations.mem_smoothGermAlgebra_iff T
      p.val.val g.val).mp g.property
    have hd := hw'.2 g f hf.symm
    have hd₀ := hw₀.2 g f hf.symm
    change HasDerivWithinAt (fun t => f (γ t).val) _ univ 0 at hd
    change HasDerivWithinAt (fun t => f (τ.tube.map ⟨p.val, t • e v⟩)) _ univ 0 at hd₀
    rw [hasDerivWithinAt_univ] at hd hd₀
    exact hd.unique (hd₀.congr_of_eventuallyEq (hγ.fun_comp f))
  apply e.injective
  rw [he w]
  exact heqw.symm ▸ hv₀

end BoundaryDerivative

section SignedCharts

open _root_.SmoothManifolds.CollarData
open private reflect_signed from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble

/-- In signed collar coordinates the selected copy is the nonnegative side
and the seam is the zero level of the last coordinate. -/
private theorem signed_chart_half_and_seam
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {T : SmoothManifold (n + 1) a M} {c : SmoothCollar T} (j : SignedCollar c)
    (e : ModelChart (n + 1) a M) (d : ModelChart (n + 1) .euclidean (Double T))
    (hsource : d.source = (fun x => (j.toHomeomorph x).val) '' {x | x.1.val ∈ e.source})
    (hcoord : ∀ (x : intrinsicBoundary T × Ioo (-1 : ℝ) 1), x.1.val ∈ e.source →
      (d (j.toHomeomorph x).val).val = signedCoordinates e x)
    {y : Double T} (hy : y ∈ d.source) :
    (y ∈ range (copy T true) ↔ 0 ≤ (d y).val (Fin.last n)) ∧
      (y ∈ seam T ↔ (d y).val (Fin.last n) = 0) := by
  obtain ⟨x, hx, rfl⟩ := hsource ▸ hy
  have hlast : (d (j.toHomeomorph x).val).val (Fin.last n) = x.2.val := by
    rw [hcoord x hx]
    simp [signedCoordinates]
  simp only [hlast]
  have hfix := (Geo06.CollarDouble.double_topology T).2.2.2.2.2.2
  have hseam : (j.toHomeomorph x).val ∈ seam T ↔ x.2.val = 0 := by
    rw [← hfix]
    change reflect T (j.toHomeomorph x).val = (j.toHomeomorph x).val ↔ _
    rw [reflect_signed]
    constructor
    · intro he
      have hpair := j.toHomeomorph.injective (Subtype.ext he)
      have he' := congrArg (fun z : intrinsicBoundary T × Ioo (-1 : ℝ) 1 => z.2.val) hpair
      change -x.2.val = x.2.val at he'
      linarith
    · intro hx
      have htime : reflectTime x.2 = x.2 := Subtype.ext (by
        change -x.2.val = x.2.val
        rw [hx, neg_zero])
      rw [htime]
  refine ⟨?_, hseam⟩
  constructor
  · intro hpos
    by_contra! hneg
    let t : CollarTime := ⟨-x.2.val, by linarith, by linarith [x.2.property.1]⟩
    have ht : signedTime false t = x.2 := Subtype.ext (by
      change -(-x.2.val) = x.2.val
      exact neg_neg _)
    have hfalse : (j.toHomeomorph x).val ∈ range (copy T false) := by
      rw [← show (x.1, signedTime false t) = x from Prod.ext rfl ht, j.on_copy]
      exact ⟨(c.toHomeomorph (x.1, t)).val, rfl⟩
    have hint := (Geo06.CollarDouble.double_topology T).2.2.2.2.1
    exact hneg.ne ((hseam.mp (hint ▸ ⟨hpos, hfalse⟩)))
  · intro ht
    let t : CollarTime := ⟨x.2.val, ht, x.2.property.2⟩
    have he : (x.1, signedTime true t) = x := Prod.ext rfl (Subtype.ext rfl)
    rw [← he, j.on_copy]
    exact ⟨(c.toHomeomorph (x.1, t)).val, rfl⟩

private theorem halfSpace_last_coordinate {n : ℕ} (hn : 0 < n) :
    ∃ j : Fin n, (∀ x : Euclidean n, x ∈ modelSet n .halfSpace ↔ 0 ≤ x j) ∧
      (∀ x : Euclidean n, x ∈ modelFace n .halfSpace ↔ x j = 0) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n => exact ⟨Fin.last n, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- At a boundary zero vector, the candidate stays in the chosen copy and
takes exactly the boundary fibers to the seam. The sign is oriented by
the inward zero-section ray. -/
private theorem eventually_boundary_of_copy
    {m n r : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
    {S : SmoothManifold (m + 1) .halfSpace s} (T : SmoothManifold (n + 1) b M)
    {ι : Type v} {E : s → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E)
    {c : SmoothCollar T} {j : SignedCollar c}
    {D : SmoothManifold (n + 1) .euclidean (Double T)} (hD : IsDoubleAtlas j D)
    (F : TotalSpace (Euclidean r) E → Double T) (p : s)
    (hp : p ∈ intrinsicBoundary S) (hip : p.val ∈ intrinsicBoundary T)
    (hF : ManifoldSmoothAt B.totalManifold.smoothStructure.val D.smoothStructure.val F ⟨p, 0⟩)
    (hzero : ∀ x : s, F ⟨x, 0⟩ = copy T true x.val)
    (hface : ∀ᶠ z in 𝓝 (⟨p, 0⟩ : TotalSpace (Euclidean r) E),
      z.proj ∈ intrinsicBoundary S → F z ∈ seam T)
    (hbij : ∀ (k : ι) (_ : p ∈ B.baseSet k)
      (e : ModelChart (m + 1) .halfSpace s) (_ : e ∈ S.smoothStructure.val)
      (_ : p ∈ e.source) (d : ModelChart (n + 1) .euclidean (Double T))
      (_ : d ∈ D.smoothStructure.val) (_ : F ⟨p, 0⟩ ∈ d.source),
      Function.Bijective (chartDerivative (bundleChart B.coordinates (B.trivialization k) e)
        d F ⟨p, 0⟩)) :
    ∀ᶠ z in 𝓝 (⟨p, 0⟩ : TotalSpace (Euclidean r) E),
      ∃ x : M, F z = copy T true x ∧ (x ∈ intrinsicBoundary T ↔ z.proj ∈ intrinsicBoundary S) := by
  let z₀ : TotalSpace (Euclidean r) E := ⟨p, 0⟩
  obtain ⟨k, hk⟩ := B.covers p
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
  let β := bundleChart B.coordinates (B.trivialization k) e
  have heβ : β ∈ B.totalManifold.smoothStructure.val := B.chart_mem k e he
  have hpβ : z₀ ∈ β.source := (mem_bundleChart_source _ _ _ _).mpr
    ⟨(B.trivialization_baseSet k).symm ▸ hk, hpe⟩
  obtain ⟨d, hd, hpd⟩ := T.smoothStructure.property.1.1 p.val
  obtain ⟨q, hq, hsource, hcoord⟩ := hD.signed_charts d hd
  have hpq : F z₀ ∈ q.source := by
    rw [hsource]
    let z : intrinsicBoundary T × Ioo (-1 : ℝ) 1 := (⟨p.val, hip⟩, signedTime true timeZero)
    refine ⟨z, hpd, ?_⟩
    change (j.toHomeomorph (⟨p.val, hip⟩, signedTime true timeZero)).val = F ⟨p, 0⟩
    rw [j.on_copy, c.zero_section, hzero]
  have hlocal : ∀ᶠ z in 𝓝 z₀, F z ∈ q.source :=
    hF.1.preimage_mem_nhds (q.open_source.mem_nhds hpq)
  let p₀ := (β z₀).val
  let C := B.coordinates.linearEquiv
  let w : Euclidean (m + 1) := Pi.single (Fin.last m) 1
  let u := C (w, 0)
  have hkind : productKind (m + 1) .halfSpace r .euclidean = .halfSpace := by simp [productKind]
  obtain ⟨i, hmodel, hface'⟩ := halfSpace_last_coordinate
    (n := (m + 1) + r) (by omega)
  have hmodel' (x : Euclidean ((m + 1) + r)) :
      x ∈ modelSet ((m + 1) + r) (productKind (m + 1) .halfSpace r .euclidean) ↔ 0 ≤ x i := by
    rw [hkind]
    exact hmodel x
  have hbface (z : TotalSpace (Euclidean r) E) (hzβ : z ∈ β.source) :
      z.proj ∈ intrinsicBoundary S ↔ (β z).val i = 0 := by
    rw [← bundle_boundary B,
      Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart B.totalManifold β heβ z hzβ]
    have hkind' : modelFace ((m + 1) + r) (productKind (m + 1) .halfSpace r .euclidean) =
        modelFace ((m + 1) + r) .halfSpace := congrArg (modelFace ((m + 1) + r)) hkind
    rw [hkind']
    exact hface' _
  have hpos : 0 < u i := by
    by_contra! hn
    have hnu := (hmodel' (-u)).mpr (by simpa using neg_nonneg.mpr hn)
    have heq : -u = C (-w, -(0 : Euclidean r)) := by rw [← map_neg]; rfl
    rw [heq] at hnu
    have hnbase := ((B.coordinates.mem_model (-w, -(0 : Euclidean r))).mp hnu).1
    change 0 ≤ (-w) (Fin.last m) at hnbase
    simp [w] at hnbase
    exact (not_le_of_gt zero_lt_one) hnbase
  obtain ⟨U, hU, hpU, K, hK, heK⟩ := hF.2 β heβ q hq hpβ hpq
  let ℓ : Euclidean (n + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n)
  let G := ℓ ∘ K
  let f : TotalSpace (Euclidean r) E → ℝ := fun z => (q (F z)).val (Fin.last n)
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞) G U := ℓ.contDiff.comp_contDiffOn hK
  have hGe : (fun z => G (β z).val) =ᶠ[𝓝 z₀] f := heK.fun_comp ℓ
  have hKd := ((hK.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  have hKsur : Function.Surjective (fderiv ℝ K p₀) := by
    have heq : chartDerivative β q F z₀ = fderiv ℝ K p₀ :=
      _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq β _ z₀ hpβ _
        ⟨K, hKd, heK⟩
    rw [← heq]
    exact (hbij k hk e he hpe q hq hpq).2
  have hGd := ℓ.hasFDerivAt.comp p₀ hKd
  have hnz : fderiv ℝ G p₀ ≠ 0 := by
    rw [hGd.fderiv]
    obtain ⟨x, hx⟩ := hKsur (fun _ => 1)
    intro hz
    have h := DFunLike.congr_fun hz x
    rw [ContinuousLinearMap.comp_apply, hx, zero_apply] at h
    exact one_ne_zero h
  have hzG : ∀ᶠ x in 𝓝 p, 0 ≤ f ⟨x, 0⟩ := by
    have hlocal' : ∀ᶠ x : s in 𝓝 p, F ⟨x, 0⟩ ∈ q.source :=
      (B.zero_smooth p).1.tendsto.eventually hlocal
    filter_upwards [hlocal'] with x hx
    exact ((signed_chart_half_and_seam j d q hsource hcoord hx).1).mp ⟨x, (hzero x).symm⟩
  have hside := bundle_zero_inward_ray B p k hk e he hpe G f hGe hzG
  have hb0 : p₀ = C ((e p).val, 0) := by
    rw [show p₀ = (β ⟨p, 0⟩).val from rfl, bundleChart_val B.coordinates (B.trivialization k) e _
      ((B.trivialization_baseSet k).symm ▸ hk)]
    change C ((e p).val, B.fiberCoordinates k p hk 0) = _
    rw [map_zero]
  have hs : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ G (p₀ + t • u) := by
    filter_upwards [hside] with t ht
    convert ht using 2
    rw [hb0, ← map_smul, ← map_add]
    simp [w, C]
  have hface'' : ∀ᶠ z in 𝓝 z₀, (β z).val i = 0 → f z = 0 := by
    filter_upwards [hface, hlocal, β.open_source.mem_nhds hpβ] with z hz hq Hz hzf
    apply (signed_chart_half_and_seam j d q hsource hcoord hq).2.mp
    exact hz ((hbface z Hz).mpr hzf)
  have hsign := boundary_chart_sign i hmodel' β z₀ hpβ ((hbface z₀ hpβ).mp hp)
    f G U hU hpU hGs hGe hface'' hnz u hpos hs
  filter_upwards [hsign, hlocal, β.open_source.mem_nhds hpβ] with z hz hq hzβ
  have hsigned := signed_chart_half_and_seam j d q hsource hcoord hq
  obtain ⟨x, hx⟩ := hsigned.1.mpr hz.1
  have hseam : copy T true x ∈ seam T ↔ x ∈ intrinsicBoundary T := by
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hi := ((Geo06.CollarDouble.double_topology T).2.2.1 true).isEmbedding.injective
      exact hi hxy ▸ hy
    · exact fun hy => ⟨x, hy, rfl⟩
  refine ⟨x, hx.symm, ?_⟩
  rw [← hseam, hx, hsigned.2]
  exact hz.2.trans (hbface z hzβ).symm

end SignedCharts

section HalfNeighborhood

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
  {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  (N : NormalBundle S T Subtype.val)

local notation "Z" => NormalTotal N

/-- The two local side tests give an open neighborhood of the entire zero
section on which the map descends to the selected half. -/
private theorem exists_half_neighborhood
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)
    {c : _root_.SmoothManifolds.CollarData.SmoothCollar T} {j : SignedCollar c}
    {D : SmoothManifold n .euclidean (Double T)} (hD : IsDoubleAtlas j D)
    (O : Set Z) (F : Z → Double T) :
    letI := normalTopology N
    let B := normalBundle N
    IsOpen O → (∀ p : s, (⟨p, 0⟩ : Z) ∈ O) →
    ManifoldSmoothOn B.totalManifold.smoothStructure.val D.smoothStructure.val F O →
    (∀ p : s, F ⟨p, 0⟩ = copy T true p.val) →
    (∀ z ∈ O, z.proj ∈ intrinsicBoundary S → F z ∈ seam T) →
    (∀ (p : s) (k : s) (_ : p ∈ B.baseSet k)
      (e : ModelChart m a s) (_ : e ∈ S.smoothStructure.val) (_ : p ∈ e.source)
      (d : ModelChart n .euclidean (Double T)) (_ : d ∈ D.smoothStructure.val)
      (_ : F ⟨p, 0⟩ ∈ d.source),
      Function.Bijective (chartDerivative (bundleChart B.coordinates (B.trivialization k) e) d F ⟨p, 0⟩)) →
    ∃ (W : Set Z) (f : Z → M),
      IsOpen W ∧ W ⊆ O ∧ (∀ p : s, (⟨p, 0⟩ : Z) ∈ W) ∧
      ManifoldSmoothOn B.totalManifold.smoothStructure.val T.smoothStructure.val f W ∧
      (∀ z ∈ W, copy T true (f z) = F z) ∧
      (∀ p : s, f ⟨p, 0⟩ = p.val) ∧
      ∀ z ∈ W, f z ∈ intrinsicBoundary T ↔ z.proj ∈ intrinsicBoundary S := by
  letI := normalTopology N
  intro B hO hzO hF hzero hface hbij
  let Good : Set Z := {z | ∃ x : M,
    F z = copy T true x ∧ (x ∈ intrinsicBoundary T ↔ z.proj ∈ intrinsicBoundary S)}
  have hGood : ∀ p : s, Good ∈ 𝓝 (⟨p, 0⟩ : Z) := by
    intro p
    have hfp := hF ⟨p, 0⟩ (hzO p)
    by_cases hp : p ∈ intrinsicBoundary S
    · have hip : p.val ∈ intrinsicBoundary T :=
        show p ∈ Subtype.val ⁻¹' intrinsicBoundary T from h.symm ▸ hp
      have hface' := (hO.mem_nhds (hzO p) : O ∈ 𝓝 (⟨p, 0⟩ : Z))
      have hface'' : ∀ᶠ z in 𝓝 (⟨p, 0⟩ : Z), z.proj ∈ intrinsicBoundary S → F z ∈ seam T :=
        mem_of_superset hface' fun z hz => hface z hz
      cases m with
      | zero =>
        rw [Geo06.IntrinsicBoundary.intrinsicBoundary_zero S] at hp
        exact hp.elim
      | succ m =>
        cases n with
        | zero =>
          rw [Geo06.IntrinsicBoundary.intrinsicBoundary_zero T] at hip
          exact hip.elim
        | succ n =>
          cases a with
          | euclidean =>
            rw [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean S] at hp
            exact hp.elim
          | halfSpace =>
            exact eventually_boundary_of_copy T B hD F p hp hip hfp hzero hface'' (hbij p)
    · have hip : p.val ∉ intrinsicBoundary T := by
        intro hip
        exact hp (h ▸ (show p ∈ Subtype.val ⁻¹' intrinsicBoundary T from hip))
      have hpi : IsOpen ((intrinsicBoundary S)ᶜ) :=
        (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S).isOpen_compl
      filter_upwards [eventually_interior_of_copy T F ⟨p, 0⟩ p.val hfp.1 (hzero p) hip,
        (B.projection_smooth ⟨p, 0⟩).1.preimage_mem_nhds (hpi.mem_nhds hp)] with z hz hzp
      obtain ⟨q, hq, heq⟩ := hz
      exact ⟨q, heq, ⟨fun hq' => (hq hq').elim, fun hz' => (hzp hz').elim⟩⟩
  let W := interior Good ∩ O
  have hW : IsOpen W := isOpen_interior.inter hO
  have hWGood : W ⊆ Good := fun _ hz => interior_subset hz.1
  have hzW (p : s) : (⟨p, 0⟩ : Z) ∈ W := ⟨mem_interior_iff_mem_nhds.mpr (hGood p), hzO p⟩
  obtain ⟨f, hf, hFeq⟩ := descend_to_half B.totalManifold T hD F W hW
    (fun x hx => hF x hx.2)
    (fun x hx => by
      obtain ⟨y, hy, _⟩ := hWGood hx
      exact ⟨y, hy.symm⟩) (fun z => z.proj.val)
  have hcopy := ((Geo06.CollarDouble.double_topology T).2.2.1 true).isEmbedding.injective
  refine ⟨W, f, hW, inter_subset_right, hzW, hf, hFeq,
    (fun p => hcopy ((hFeq _ (hzW p)).trans (hzero p))), ?_⟩
  intro z hz
  obtain ⟨x, hx, hbx⟩ := hWGood hz
  rw [hcopy ((hFeq z hz).trans hx)]
  exact hbx

end HalfNeighborhood



open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue)
open private mixed_atlas_of_uniform mixed_contDiffAt_iff_uniform from MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryInverseFunction

/-- Apply the ordinary inverse theorems to an open domain of smoothness,
and return the local inverse on the original carriers. -/
private theorem local_inverse_on_open
    {m n : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold n b Y)
    (V : Set X) (hV : IsOpen V) (f : X → Y)
    (hf : ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val f V)
    (hb : ∀ x ∈ V, f x ∈ intrinsicBoundary T ↔ x ∈ intrinsicBoundary S)
    (p : X) (hpV : p ∈ V)
    (c : ModelChart m a X) (d : ModelChart n b Y)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hp : p ∈ c.source) (hfp : f p ∈ d.source)
    (hbij : Function.Bijective (chartDerivative c d f p)) :
    ∃ e : OpenPartialHomeomorph X Y, p ∈ e.source ∧ e.source ⊆ V ∧ EqOn e f e.source ∧
      ManifoldSmoothOn T.smoothStructure.val S.smoothStructure.val e.symm e.target := by
  have hdim : m = n := by
    have he := (LinearEquiv.ofBijective (chartDerivative c d f p).toLinearMap hbij).finrank_eq
    change Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (Fin n → ℝ) at he
    simpa using he
  subst n
  let pV : V := ⟨p, hpV⟩
  let Ψ := (⟨V, hV⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe ⟨pV⟩
  let cV := c.subtypeRestr (s := ⟨V, hV⟩) ⟨pV⟩
  let A := openSubsetAtlas S.smoothStructure.val V hV
  let B := T.smoothStructure.val
  let A' := (fun e => (⟨a, e⟩ : MixedModelChartValue m V)) '' A
  let B' := (fun e => (⟨b, e⟩ : MixedModelChartValue m Y)) '' B
  have hA := _root_.SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _
    S.smoothStructure.property.1 V hV
  have hA' := mixed_atlas_of_uniform hA
  have hB' := mixed_atlas_of_uniform T.smoothStructure.property.1
  have hcV : cV ∈ A := ⟨⟨pV⟩, c, hc, rfl⟩
  have hpV' : pV ∈ cV.source := by
    simpa only [cV, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp
  let g : V → Y := fun x => f x.val
  have hg : ManifoldSmooth A B g :=
    (_root_.SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ f V hV).mp hf
  have hg' (x : V) : mixedManifoldContDiffAtValue (⊤ : ℕ∞) A' B' g x :=
    mixed_contDiffAt_iff_uniform.mpr (hg x)
  have hder : chartDerivative cV d g pV = chartDerivative c d f p := by
    obtain ⟨F, hF, heq⟩ := _root_.SmoothManifolds.FiniteRegularity.chartDerivative_exists
      (⊤ : ℕ∞) (by simp) c d f p ((hf p hpV).2 c hc d hd hp hfp)
    exact _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq cV _ pV hpV' _
      ⟨F, hF, heq.comp_tendsto continuousAt_subtype_val⟩
  have hAb (x : V) : x ∈ mixedIntrinsicBoundaryValue A' ↔ x.val ∈ intrinsicBoundary S := by
    constructor
    · rintro ⟨_, ⟨_, ⟨hne, e, he, rfl⟩, rfl⟩, hx, hxface⟩
      refine ⟨e, he, ?_, hxface⟩
      simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
    · rintro ⟨e, he, hx, hxface⟩
      let eV := e.subtypeRestr (s := ⟨V, hV⟩) ⟨pV⟩
      refine ⟨⟨a, eV⟩, ⟨eV, ⟨⟨pV⟩, e, he, rfl⟩, rfl⟩, ?_, hxface⟩
      simpa only [eV, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  have hBb (y : Y) : y ∈ mixedIntrinsicBoundaryValue B' ↔ y ∈ intrinsicBoundary T := by
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hx, hb⟩
      exact ⟨e, he, hx, hb⟩
    · rintro ⟨e, he, hx, hb⟩
      exact ⟨⟨b, e⟩, ⟨e, he, rfl⟩, hx, hb⟩
  have hloc : ∃ j : OpenPartialHomeomorph V Y, pV ∈ j.source ∧ EqOn j g j.source ∧
      ManifoldSmoothOn B A j.symm j.target := by
    by_cases hbp : p ∈ intrinsicBoundary S
    · have hcp := (hAb pV).mpr hbp
      have hdp := (hBb (g pV)).mpr ((hb p hpV).mpr hbp)
      have hb' : ∀ᶠ x in 𝓝 pV, x ∈ mixedIntrinsicBoundaryValue A' →
          g x ∈ mixedIntrinsicBoundaryValue B' := Eventually.of_forall fun x hx =>
        (hBb _).mpr ((hb x.val x.property).mpr ((hAb x).mp hx))
      obtain ⟨j, hj, _, heq, _, hinv⟩ :=
        Geo06.BoundaryInverseFunction.mixed_boundary_inverse (⊤ : ℕ∞) (by simp)
          hA' hB' g hg' pV hcp hdp hb' ⟨a, cV⟩ ⟨b, d⟩
          (mem_image_of_mem _ hcV) (mem_image_of_mem _ hd) hpV' hfp (hder.symm ▸ hbij)
      exact ⟨j, hj, heq, fun y hy => mixed_contDiffAt_iff_uniform.mp (hinv y hy)⟩
    · have hfi : f p ∉ intrinsicBoundary T := fun h => hbp ((hb p hpV).mp h)
      have hpc : (c p).val ∈ interior (modelSet m a) := by
        by_contra hn
        exact hbp ⟨c, hc, hp, (_root_.SmoothManifolds.mem_modelFace_iff_not_mem_interior (c p)).mpr hn⟩
      have hpd : (d (f p)).val ∈ interior (modelSet m b) := by
        by_contra hn
        exact hfi ⟨d, hd, hfp,
          (_root_.SmoothManifolds.mem_modelFace_iff_not_mem_interior (d (f p))).mpr hn⟩
      obtain ⟨j, hj, _, _, _, heq, _, hinv⟩ :=
        Geo06.InteriorInverseFunction.mixed_interior_inverse (⊤ : ℕ∞) (by simp)
          hA' hB' g hg' pV ⟨a, cV⟩ ⟨b, d⟩ (mem_image_of_mem _ hcV)
          (mem_image_of_mem _ hd) hpV' hfp hpc hpd (hder.symm ▸ hbij)
      exact ⟨j, hj, heq, fun y hy => mixed_contDiffAt_iff_uniform.mp (hinv y hy)⟩
  obtain ⟨j, hj, heq, hjinv⟩ := hloc
  let e := Ψ.symm.trans j
  have hΨp : Ψ.symm p = pV := Ψ.left_inv (mem_univ pV)
  have hΨV : Ψ.target = V := by
    simp only [Ψ, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    rfl
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · change p ∈ Ψ.target ∧ Ψ.symm p ∈ j.source
    exact ⟨by rwa [hΨV], by rwa [hΨp]⟩
  · intro x hx
    exact hΨV ▸ hx.1
  · intro x hx
    change j (Ψ.symm x) = f x
    exact (heq (x := Ψ.symm x) hx.2).trans (congrArg f (Ψ.right_inv hx.1))
  · intro y hy
    obtain ⟨R, _, hR, hinc⟩ := _root_.SmoothManifolds.exists_openSubset_smoothManifold S V hV
    have hVS (x : V) : ManifoldSmoothAt A S.smoothStructure.val Subtype.val x := by
      refine ⟨(hinc x).1, ?_⟩
      intro c hc d hd hx hxd
      apply (hinc x).2 c _ d hd hx hxd
      rw [hR]
      exact _root_.SmoothManifolds.subset_maximalExtension hA hc
    exact _root_.SmoothManifolds.manifoldContDiffAt_comp hA.1 (hjinv y hy.1) (hVS (j.symm y))

open private fiberRay_smoothAt_zero curve_smooth_comp_at from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularParametrizations

section VerticalDescent

variable {m n r : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
  {S : SmoothManifold m a s} {T : SmoothManifold n b M} {ι : Type v} {E : s → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E)

/-- The candidate's vertical jet in the double determines the intrinsic
vertical image after descent because the copy has injective differential. -/
private theorem vertical_velocity_descends
    {c : _root_.SmoothManifolds.CollarData.SmoothCollar T} {j : SignedCollar c}
    {D : SmoothManifold n .euclidean (Double T)} (hD : IsDoubleAtlas j D)
    (f : TotalSpace (Euclidean r) E → M) (F : TotalSpace (Euclidean r) E → Double T)
    (p : s) (k : ι) (hk : p ∈ B.baseSet k) (v : E p)
    (hf₀ : f ⟨p, 0⟩ = p.val)
    (hEq : (copy T true ∘ f) =ᶠ[𝓝 ⟨p, 0⟩] F)
    (hf : ManifoldSmoothAt B.totalManifold.smoothStructure.val T.smoothStructure.val f ⟨p, 0⟩)
    (d : ModelChart n .euclidean (Double T)) (hd : d ∈ D.smoothStructure.val)
    (hdp : copy T true p.val ∈ d.source)
    (CD : TangentSpace D (copy T true p.val) ≃ₗ[ℝ] Euclidean n)
    (hCD : IsChartCoordinates D (copy T true p.val) d CD)
    (J : E p →ₗ[ℝ] TangentSpace T p.val)
    (hjet : let dh := differentialValue T D (copy T true) (hD.smooth_copy true) p.val
      let L := CD.toLinearMap.comp (dh.comp (J.comp (B.fiberCoordinates k p hk).symm.toLinearMap))
      HasFDerivAt (fun v => (d (F ⟨p, (B.fiberCoordinates k p hk).symm v⟩)).val)
        L.toContinuousLinearMap 0) :
    CurveRepresentsDerivation T p.val .twoSided (fun t => f ⟨p, t • v⟩) (J v) := by
  let γ := fiberRay (r := r) p v
  have hγ := fiberRay_smoothAt_zero (r := r) B p v
  have hγf := curve_smooth_comp_at hγ hf
  rw [hf₀] at hγf
  obtain ⟨w, hw, _⟩ := _root_.SmoothManifolds.smooth_curve_defines_derivation T p.val
    .twoSided (f ∘ γ) hγf
  let dh := differentialValue T D (copy T true) (hD.smooth_copy true) p.val
  have hdh := Geo06.TangentDifferential.differential_spec T D (copy T true)
    (hD.smooth_copy true) p.val
  have hwD := Geo06.TangentDifferential.differential_curve T D (copy T true)
    (hD.smooth_copy true) p.val dh hdh .twoSided (f ∘ γ) w hw
  obtain ⟨e, he, hep⟩ := T.smoothStructure.property.1.1 p.val
  obtain ⟨C, hC⟩ := _root_.SmoothManifolds.FiniteRegularity.exists_smooth_chart_coordinates
    T p.val e he hep
  have hcopy := copy_chartDerivative_bijective T hD true p.val e d he hd hep hdp
  have hcoord (v : TangentSpace T p.val) : CD (dh v) =
      chartDerivative e d (copy T true) p.val (C v) :=
    _root_.SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative
      T D (copy T true) (hD.smooth_copy true) p.val dh hdh e d he hd hep hdp C CD hC hCD v
  have hdh_inj : Function.Injective dh := by
    intro x y hxy
    apply C.injective
    apply hcopy.1
    rw [← hcoord, ← hcoord, hxy]
  let V := B.fiberCoordinates k p hk
  let L := CD.toLinearMap.comp (dh.comp (J.comp V.symm.toLinearMap))
  have hh : HasDerivAt (fun t : ℝ => t • V v) (V v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (V v)
  have hG : HasDerivAt (fun t : ℝ => (d (F (γ t))).val) (CD (dh (J v))) 0 := by
    have hjet' : HasFDerivAt (fun u => (d (F ⟨p, V.symm u⟩)).val) L.toContinuousLinearMap
        ((0 : ℝ) • V v) := by simpa only [zero_smul] using hjet
    have hv' := hjet'.comp_hasDerivAt 0 hh
    convert hv' using 1
    · funext t
      change (d (F ⟨p, t • v⟩)).val = (d (F ⟨p, V.symm (t • V v)⟩)).val
      rw [map_smul, V.symm_apply_apply]
    · change CD (dh (J v)) = CD (dh (J (V.symm (V v))))
      rw [V.symm_apply_apply]
  have hγt := hγ.2.1.tendsto
  change Tendsto γ (𝓝[univ] 0) (𝓝 (γ 0)) at hγt
  have hγ0 : γ 0 = ⟨p, 0⟩ := hγ.1
  rw [nhdsWithin_univ, hγ0] at hγt
  have heq : (fun t => (d ((copy T true ∘ (f ∘ γ)) t)).val) =ᶠ[𝓝 0]
      (fun t => (d (F (γ t))).val) :=
    (hEq.comp_tendsto hγt).fun_comp (fun z => (d z).val)
  have hcD := (hG.congr_of_eventuallyEq heq).hasDerivWithinAt (s := curveParameterSet .twoSided)
  have hvel : CD (dh w) = CD (dh (J v)) := by
    classical
    obtain ⟨coords, hcoords, hCeq⟩ := hCD
    funext i
    rw [hCeq]
    have hc : coords i = _root_.SmoothManifolds.coordinateGerm D (copy T true p.val) d hd hdp i :=
      Subtype.ext (hcoords i)
    rw [hc]
    exact _root_.SmoothManifolds.curve_coordinate_values D (copy T true p.val)
      d hd hdp .twoSided _ (dh w) hwD _ hcD i
  have hwJ : w = J v := hdh_inj (CD.injective hvel)
  exact hwJ ▸ hw

end VerticalDescent

section AmbientAssembly

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
  {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  (N : NormalBundle S T Subtype.val)

local notation "Z" => NormalTotal N

/-- Construct the normalized tube with exact boundary image. Keeping all
smaller open zero-section neighborhoods available permits metric shrinking
after the boundary parametrization is identified. -/
private theorem exists_ambient_neat_tubes
    (BT : InducedBoundary T) (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)
    (hi : IsSmoothMap S T Subtype.val) (hc : IsLocallyClosed s)
    (hj : HasBoundaryTangentLift BT h N) :
    letI := normalTopology N
    ∃ V : Set Z, IsOpen V ∧ (∀ p : s, (⟨p, 0⟩ : Z) ∈ V) ∧
      ∀ W : Set Z, IsOpen W → W ⊆ V → (∀ p : s, (⟨p, 0⟩ : Z) ∈ W) →
        ∃ τ : NormalizedTube N, τ.tube.source = W ∧
          ∀ z ∈ τ.tube.source, τ.tube.map z ∈ intrinsicBoundary T ↔
            z.proj ∈ intrinsicBoundary S := by
  letI := normalTopology N
  let B := normalBundle N
  obtain ⟨c, j, D, hD, O, F, J, hO, hzO, hF, hFzero, hseam, hJ, hjet⟩ :=
    exists_map_to_double N BT h hi hj
  have hdF (p : s) (k : s) (hk : p ∈ B.baseSet k)
      (e : ModelChart m a s) (he : e ∈ S.smoothStructure.val) (hep : p ∈ e.source)
      (d : ModelChart n .euclidean (Double T)) (hd : d ∈ D.smoothStructure.val)
      (hdp : F ⟨p, 0⟩ ∈ d.source) :
      Function.Bijective (chartDerivative (bundleChart B.coordinates (B.trivialization k) e)
        d F ⟨p, 0⟩) := by
    rw [hFzero p] at hdp
    obtain ⟨C, hC⟩ := _root_.SmoothManifolds.FiniteRegularity.exists_smooth_chart_coordinates
      D (copy T true p.val) d hd hdp
    exact (hjet p k hk e he hep d hd hdp C hC).1
  obtain ⟨U, f, hU, _, hzU, hf, hAgree, hfzero, hb⟩ :=
    exists_half_neighborhood N h hD O F hO hzO hF hFzero hseam hdF
  have hEq (p : s) : (copy T true ∘ f) =ᶠ[𝓝 (⟨p, 0⟩ : Z)] F :=
    mem_of_superset (hU.mem_nhds (hzU p)) fun z hz => hAgree z hz
  have hloc (p : s) : ∃ e : OpenPartialHomeomorph Z M,
      (⟨p, 0⟩ : Z) ∈ e.source ∧ e.source ⊆ U ∧ EqOn e f e.source ∧
      ManifoldSmoothOn T.smoothStructure.val B.totalManifold.smoothStructure.val e.symm e.target := by
    obtain ⟨k, hk⟩ := B.covers p
    obtain ⟨e, he, hep⟩ := S.smoothStructure.property.1.1 p
    obtain ⟨d, hd, hdp⟩ := T.smoothStructure.property.1.1 (f ⟨p, 0⟩)
    obtain ⟨q, hq, hqp⟩ := D.smoothStructure.property.1.1 (F ⟨p, 0⟩)
    let b := bundleChart B.coordinates (B.trivialization k) e
    have hb' : (⟨p, 0⟩ : Z) ∈ b.source := (mem_bundleChart_source _ _ _ _).mpr
      ⟨(B.trivialization_baseSet k).symm ▸ hk, hep⟩
    have hfb := bijective_derivative_descends B.totalManifold T hD f F ⟨p, 0⟩ (hEq p)
      (hf _ (hzU p)) b d q (B.chart_mem k e he) hb' hd hdp hq hqp (hdF p k hk e he hep q hq hqp)
    exact local_inverse_on_open B.totalManifold T U hU f hf (fun z hz => (hb z hz).trans (bundle_boundary B z).symm) ⟨p, 0⟩
      (hzU p) b d (B.chart_mem k e he) hd hb' hdp hfb
  have hVertical (p : s) (v : NormalFiber N p) :
      ∃ w, CurveRepresentsDerivation T p.val .twoSided (fun t => f ⟨p, t • v⟩) w ∧
        normalProjection N p w = v := by
    obtain ⟨k, hk⟩ := B.covers p
    obtain ⟨e, he, hep⟩ := S.smoothStructure.property.1.1 p
    obtain ⟨d, hd, hdp⟩ := D.smoothStructure.property.1.1 (copy T true p.val)
    obtain ⟨C, hC⟩ := _root_.SmoothManifolds.FiniteRegularity.exists_smooth_chart_coordinates
      D (copy T true p.val) d hd hdp
    exact ⟨J p v, vertical_velocity_descends B hD f F p k hk v (hfzero p) (hEq p)
      (hf _ (hzU p)) d hd hdp C hC (J p) (hjet p k hk e he hep d hd hdp C hC).2, hJ p v⟩
  let Y : Set Z := range (fun p : s => (⟨p, 0⟩ : Z))
  obtain ⟨P, hP, hYP, hPU, hfP, hl⟩ := local_inverse_locus
    B.totalManifold.smoothStructure.val T.smoothStructure.val f U Y hf
    (by rintro _ ⟨p, rfl⟩; exact hloc p)
  have hzP (p : s) : (⟨p, 0⟩ : Z) ∈ P := hYP ⟨p, rfl⟩
  obtain ⟨V, hV, hVP, hzV, hVglue⟩ := globalize_normalized_tube N hc f P hP hzP hfzero hVertical
    hfP (by
      intro x hx
      obtain ⟨e, he, _, heq, hes⟩ := hl x hx
      exact ⟨e, he, heq, hes⟩)
  refine ⟨V, hV, hzV, ?_⟩
  intro W hW hWV hzW
  obtain ⟨τ, hτW, _, hτf⟩ := hVglue W hW hWV hzW
  refine ⟨τ, hτW, ?_⟩
  intro z hz
  rw [hτf]
  exact hb z (hPU (hVP (hWV (hτW ▸ hz))))

end AmbientAssembly

section RestrictionSmoothness

open private uniform_transition_germ contDiff_dropLast from MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary

/-- Recover induced boundary coordinates from ambient coordinates by dropping
the last coordinate in a generating face chart. -/
private theorem boundary_coordinate_recovery
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (T : SmoothManifold n a M) (BT : InducedBoundary T) (p : intrinsicBoundary T)
    (e : ModelChart n a M) (he : e ∈ T.smoothStructure.val) (hep : p.val ∈ e.source)
    (d : ModelChart (n - 1) .euclidean (intrinsicBoundary T))
    (hd : d ∈ BT.manifold.smoothStructure.val) (hdp : p ∈ d.source) :
    LocalCoordinateExtension (⊤ : ℕ∞) (fun z : intrinsicBoundary T => (e z.val).val)
      (fun z => (d z).val) p := by
  cases n with
  | zero =>
    let y : M := p.val
    have h : y ∈ intrinsicBoundary T := p.property
    rw [Geo06.IntrinsicBoundary.intrinsicBoundary_zero T] at h
    exact h.elim
  | succ n =>
    obtain ⟨d₀, hd₀, hp₀⟩ := BT.manifold.topologicalManifold.covers p
    rw [BT.atlas] at hd₀
    rw [BT.maximal] at hd
    have hlast := uniform_transition_germ
      (Geo06.SmoothAtlases.contDiffCompatible_symm (hd d₀ hd₀)) hp₀ hdp
    obtain ⟨_, e₀, he₀, hs₀, _, hco⟩ := hd₀
    have he₀p : p.val ∈ e₀.source := by simpa only [hs₀, mem_preimage] using hp₀
    have hfirst := _root_.SmoothManifolds.LocalCoordinateExtension.precomp
      (uniform_transition_germ (T.smoothStructure.property.1.2 e he e₀ he₀) hep he₀p)
      (h := (Subtype.val : intrinsicBoundary T → M)) continuousAt_subtype_val rfl
    have hdrop : LocalCoordinateExtension (⊤ : ℕ∞)
        (fun z : intrinsicBoundary T => (e₀ z.val).val) (fun z => (d₀ z).val) p := by
      refine ⟨univ, isOpen_univ, mem_univ _, Fin.init, contDiff_dropLast.contDiffOn, ?_⟩
      filter_upwards [d₀.open_source.mem_nhds hp₀] with z hz
      exact (funext (hco z hz)).symm
    exact _root_.SmoothManifolds.LocalCoordinateExtension.comp hlast
      (_root_.SmoothManifolds.LocalCoordinateExtension.comp hdrop hfirst)

/-- A map to an induced boundary is smooth at a point when its ambient
representative is smooth there. The boundary has its given face atlas. -/
private theorem boundary_target_smoothAt
    {k n : ℕ} {a b : ModelKind} {X M : Type u}
    [TopologicalSpace X] [TopologicalSpace M]
    {A : Set (ModelChart k a X)} (T : SmoothManifold n b M) (BT : InducedBoundary T)
    (f : X → intrinsicBoundary T) (x : X)
    (hf : ManifoldSmoothAt A T.smoothStructure.val (Subtype.val ∘ f) x) :
    ManifoldSmoothAt A BT.manifold.smoothStructure.val f x := by
  have hc : ContinuousAt f x := IsInducing.subtypeVal.continuousAt_iff.mpr hf.1
  refine ⟨hc, ?_⟩
  intro e he d hd hx hfx
  obtain ⟨q, hq, hp⟩ := T.smoothStructure.property.1.1 ((f x).val)
  exact _root_.SmoothManifolds.LocalCoordinateExtension.comp
    (_root_.SmoothManifolds.LocalCoordinateExtension.precomp
      (boundary_coordinate_recovery T BT (f x) q hq hp d hd hfx) (h := f) hc rfl)
    (hf.2 e he q hq hx hp)

/-- The map into the pullback total is smooth when the lifted base and
the map to the original total are smooth. This pointwise version allows
open-subset atlases on the source without a change of structure. -/
private theorem smoothAt_to_pullback
    {m n r d : ℕ} {a b c : ModelKind} {M P X : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace X]
    {S : SmoothManifold n a M} {T : SmoothManifold m b P}
    {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) {f : P → M} (R : PullbackBundle B T f)
    {A : Set (ModelChart d c X)} (hA : IsContDiffAtlas (⊤ : ℕ∞) A)
    (g : X → P) (v : ∀ x, E (f (g x))) (x : X)
    (hg : ManifoldSmoothAt A T.smoothStructure.val g x)
    (hv : ManifoldSmoothAt A B.totalManifold.smoothStructure.val
      (fun y => (⟨f (g y), v y⟩ : TotalSpace (Euclidean r) E)) x) :
    letI := R.space.topology
    ManifoldSmoothAt A R.space.bundle.totalManifold.smoothStructure.val
      (fun y => ⟨g y, v y⟩) x := by
  letI := R.space.topology
  obtain ⟨i, hi⟩ := R.space.bundle.covers (g x)
  have hiB : f (g x) ∈ B.baseSet i := by
    simpa only [R.baseSet, mem_preimage] using hi
  have hcoord := Geo06.SmoothBundleOperations.VectorSmoothAt.comp
    (g := fun y : X => (⟨f (g y), v y⟩ : TotalSpace (Euclidean r) E))
    B.totalManifold.smoothStructure.property.1.1
    (Geo06.SmoothBundleOperations.trivializationCoordinates_smoothAt B i ⟨f (g x), v x⟩ hiB) hv
  apply Geo06.SmoothBundleOperations.smoothAt_from_trivialization R.space.bundle hA i hi hg
    hcoord (fun _ => rfl)
  have hopen : IsOpen (R.space.bundle.baseSet i) :=
    R.space.bundle.trivialization_baseSet i ▸ (R.space.bundle.trivialization i).open_baseSet
  filter_upwards [hg.1.preimage_mem_nhds (hopen.mem_nhds hi)] with y hy
  exact R.coordinates i (g y) (by simpa only [R.baseSet, mem_preimage] using hy) (v y)

end RestrictionSmoothness

section BoundaryAssembly

open _root_.SmoothManifolds.MetricSplittingData

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
  {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  {BS : InducedBoundary S} {BT : InducedBoundary T}
  {h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S}

/-- Restrict the normalized ambient tube to the boundary through the
actual comparison with the pullback of the ambient normal bundle. -/
private theorem restrict_normalized_tube
    (N : NormalBundle S T Subtype.val)
    (NB : NormalBundle BS.manifold BT.manifold (boundaryInclusion h))
    (τ : NormalizedTube N) :
    letI := normalTopology N
    letI := NB.ambientRealization.space.topology
    letI := NB.pullback.space.topology
    letI := NB.quotient.topology
    ∀ (R : PullbackBundle (normalBundle N) BS.manifold Subtype.val),
      letI := R.space.topology
      ∀ (e : SmoothBundleIso NB.quotient.bundle R.space.bundle),
        (∀ p : intrinsicBoundary S,
          @QuotientSquare (TangentSpace BT.manifold (boundaryInclusion h p))
            (TangentSpace T p.val.val) inferInstance inferInstance inferInstance inferInstance
            (NB.differential p).range (N.differential p.val).range (e.equiv p)
            (ambientBoundaryDifferential BT h p)) →
        (∀ z ∈ τ.tube.source, τ.tube.map z ∈ intrinsicBoundary T ↔
          z.proj ∈ intrinsicBoundary S) →
        IsBoundaryTube N NB e.equiv τ := by
  letI := normalTopology N
  letI := NB.ambientRealization.space.topology
  letI := NB.pullback.space.topology
  letI := NB.quotient.topology
  intro R e he hb
  letI := R.space.topology
  let θ := τ.tube
  let A₀ := NB.quotient.bundle.totalManifold
  let B₀ := (normalBundle N).totalManifold
  let lift : BoundaryNormalTotal NB → NormalTotal N := fun z => ⟨z.proj.val, e.equiv z.proj z.snd⟩
  have hl : IsSmoothMap A₀ B₀ lift := _root_.SmoothManifolds.manifoldContDiff_comp _ _ _ _
    R.space.bundle.totalManifold.smoothStructure.property.1.1 _ _ e.smooth R.canonical_smooth
  have hli : Function.Injective lift := by
    rintro ⟨p, v⟩ ⟨q, w⟩ heq
    have hp : p = q := Subtype.ext (congrArg TotalSpace.proj heq)
    subst q
    exact TotalSpace.mk_inj.mpr ((e.equiv p).injective (TotalSpace.mk_inj.mp heq))
  let W := lift ⁻¹' θ.source
  let U := (Subtype.val : intrinsicBoundary T → M) ⁻¹' θ.target
  have hW : IsOpen W := θ.open_source.preimage (continuous_iff_continuousAt.mpr fun z => (hl z).1)
  have hU : IsOpen U := θ.open_target.preimage continuous_subtype_val
  let A := openSubsetAtlas A₀.smoothStructure.val W hW
  let B := openSubsetAtlas BT.manifold.smoothStructure.val U hU
  let iU : U → θ.target := fun y => ⟨y.val.val, y.property⟩
  let inv : U → θ.source := (θ.bijOn.equiv θ.map).symm ∘ iU
  have hinv (y : U) : θ.map (inv y).val = y.val.val :=
    congrArg Subtype.val ((θ.bijOn.equiv θ.map).apply_symm_apply (iU y))
  let pB (y : U) : intrinsicBoundary S := ⟨(inv y).val.proj,
    (hb _ (inv y).property).mp (hinv y ▸ y.val.property)⟩
  let k (y : U) : BoundaryNormalTotal NB := ⟨pB y, (e.equiv (pB y)).symm (inv y).val.snd⟩
  have hk (y : U) : lift (k y) = (inv y).val := by
    change (⟨(pB y).val, (e.equiv (pB y)) ((e.equiv (pB y)).symm (inv y).val.snd)⟩ :
      NormalTotal N) = _
    rw [LinearEquiv.apply_symm_apply]
  let f : W → U := fun z =>
    ⟨⟨θ.map (lift z.val), (hb _ z.property).mpr z.val.proj.property⟩,
      θ.bijOn.mapsTo z.property⟩
  let g : U → W := fun y => ⟨k y, show lift (k y) ∈ θ.source from (hk y).symm ▸ (inv y).property⟩
  have hfg (y : U) : f (g y) = y := by
    apply Subtype.ext
    apply Subtype.ext
    change θ.map (lift (k y)) = y.val.val
    rw [hk, hinv]
  have hgf (z : W) : g (f z) = z := by
    apply Subtype.ext
    apply hli
    change lift (k (f z)) = lift z.val
    rw [hk]
    exact congrArg Subtype.val ((θ.bijOn.equiv θ.map).symm_apply_apply ⟨lift z.val, z.property⟩)
  have hfs : ManifoldSmooth A B f := by
    intro z
    apply smoothAt_codRestrict hU
    apply boundary_target_smoothAt T BT (fun z : W => (f z).val) z
    exact _root_.SmoothManifolds.manifoldContDiffAt_comp B₀.smoothStructure.property.1.1
      (smoothAt_domRestrict hW (hl z.val)) (θ.smooth (lift z.val) z.property)
  have hA := _root_.SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞)
    BT.manifold.smoothStructure.val BT.manifold.smoothStructure.property.1 U hU
  have his (y : U) : ManifoldSmoothAt B
      (openSubsetAtlas T.smoothStructure.val θ.target θ.open_target) iU y :=
    smoothAt_codRestrict θ.open_target (smoothAt_domRestrict hU (BT.smooth y.val))
  have hInv : ManifoldSmooth B B₀.smoothStructure.val (fun y => (inv y).val) := by
    intro y
    have hcover := (_root_.SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞)
      T.smoothStructure.val T.smoothStructure.property.1 θ.target θ.open_target).1
    exact _root_.SmoothManifolds.manifoldContDiffAt_comp hcover
      (his y) (θ.inverse_smooth (iU y))
  have hgs : ManifoldSmooth B A g := by
    intro y
    apply smoothAt_codRestrict hW
    have hbase : ManifoldSmoothAt B BS.manifold.smoothStructure.val pB y :=
      boundary_target_smoothAt S BS pB y
        (_root_.SmoothManifolds.manifoldContDiffAt_comp B₀.smoothStructure.property.1.1
          (hInv y) ((normalBundle N).projection_smooth (inv y).val))
    have hpull := smoothAt_to_pullback (normalBundle N) R hA pB (fun y => (inv y).val.snd)
      y hbase (hInv y)
    exact _root_.SmoothManifolds.manifoldContDiffAt_comp R.space.bundle.totalManifold.smoothStructure.property.1.1
      hpull (e.inverse_smooth ⟨pB y, (inv y).val.snd⟩)
  let Ψ : W ≃ₜ U :=
    ⟨⟨f, g, hgf, hfg⟩,
      continuous_iff_continuousAt.mpr (fun x => (hfs x).1),
      continuous_iff_continuousAt.mpr (fun y => (hgs y).1)⟩
  refine ⟨tube_boundary_image N τ hb, hW, hU, Ψ, hfs, hgs, fun _ => rfl, ?_, ?_⟩
  · intro p hp
    apply Subtype.ext
    change θ.map (lift ⟨p, 0⟩) = p.val.val
    have hzero : lift ⟨p, 0⟩ = ⟨p.val, 0⟩ := by simp [lift]
    rw [hzero, θ.zero_eq]
  · intro p v
    classical
    let H : BoundaryNormalTotal NB → intrinsicBoundary T :=
      fun z => if hz : z ∈ W then (f ⟨z, hz⟩).val else boundaryInclusion h z.proj
    have hH (z : W) : H z.val = (f z).val := dite_eq_left z.property
    have hHsmooth : ManifoldSmoothOn A₀.smoothStructure.val BT.manifold.smoothStructure.val H W := by
      apply (_root_.SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞)
        _ _ H W hW).mpr
      rw [show (fun z : W => H z.val) = (fun z : W => (f z).val) from funext hH]
      intro z
      have hcover := (_root_.SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞)
        BT.manifold.smoothStructure.val BT.manifold.smoothStructure.property.1 U hU).1
      exact _root_.SmoothManifolds.manifoldContDiffAt_comp hcover (hfs z)
        (smoothAt_domRestrict hU
          (_root_.SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _
            BT.manifold.smoothStructure.property.1 (f z).val))
    have hp : (⟨p, 0⟩ : BoundaryNormalTotal NB) ∈ W := by
      change lift ⟨p, 0⟩ ∈ θ.source
      have hzero : lift ⟨p, 0⟩ = ⟨p.val, 0⟩ := by simp [lift]
      rw [hzero]
      exact θ.zero_mem p.val
    have hzero : H ⟨p, 0⟩ = boundaryInclusion h p := by
      rw [hH ⟨⟨p, 0⟩, hp⟩]
      apply Subtype.ext
      change θ.map (lift ⟨p, 0⟩) = p.val.val
      have hzero : lift ⟨p, 0⟩ = ⟨p.val, 0⟩ := by simp [lift]
      rw [hzero, θ.zero_eq]
    let γ : ℝ → BoundaryNormalTotal NB := fun t => ⟨p, t • v⟩
    have hγ : CurveSmoothAt A₀ ⟨p, 0⟩ .twoSided γ :=
      fiberRay_smoothAt_zero NB.quotient.bundle p v
    have hγH := curve_smooth_comp_at hγ (hHsmooth ⟨p, 0⟩ hp)
    rw [hzero] at hγH
    obtain ⟨w, hw, _⟩ := _root_.SmoothManifolds.smooth_curve_defines_derivation
      BT.manifold (boundaryInclusion h p) .twoSided (H ∘ γ) hγH
    have hγt := hγ.2.1.tendsto
    change Tendsto γ (𝓝[univ] 0) (𝓝 (γ 0)) at hγt
    rw [nhdsWithin_univ, hγ.1] at hγt
    have hγW : ∀ᶠ t in 𝓝 0, γ t ∈ W := hγt.eventually (hW.mem_nhds hp)
    refine ⟨H ∘ γ, w, ?_, hw, ?_⟩
    · filter_upwards [hγW] with t ht
      exact ⟨ht, hH ⟨γ t, ht⟩⟩
    · apply boundary_curve_normalized N NB τ p (e.equiv p) (he p) v (H ∘ γ) w hw
      filter_upwards [hγW] with t ht
      change (H (γ t)).val = θ.map ⟨p.val, t • e.equiv p v⟩
      rw [hH ⟨γ t, ht⟩]
      change θ.map (lift (γ t)) = _
      simp only [lift, γ, map_smul]

end BoundaryAssembly

/-- D02.07. Every neat locally closed inclusion has a normalized tubular
neighborhood with its induced boundary tube and the specified-metric
disc option. -/
theorem neat_tubular : neat_tubularType.{u} := by
  intro m n a b M _ s S T BS BT h hc hi N htrans
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  letI := normalTopology N
  obtain ⟨⟨NB, hcompare⟩, hj⟩ := Geo06.NeatNormalBundle.neat_normal S T BS BT h hc hi N htrans
  letI := NB.ambientRealization.space.topology
  letI := NB.pullback.space.topology
  letI := NB.quotient.topology
  obtain ⟨R, e, he⟩ := hcompare
  letI := R.space.topology
  obtain ⟨V, hV, hzV, hglue⟩ := exists_ambient_neat_tubes N BT h hi.2 hc hj
  have hglueBoundary (W : Set (NormalTotal N)) (hW : IsOpen W) (hWV : W ⊆ V)
      (hzW : ∀ p : s, (⟨p, 0⟩ : NormalTotal N) ∈ W) :
      ∃ τ : NormalizedTube N, τ.tube.source = W ∧ IsBoundaryTube N NB e.equiv τ := by
    obtain ⟨τ, hτ, hb⟩ := hglue W hW hWV hzW
    exact ⟨τ, hτ, restrict_normalized_tube N NB τ R e he hb⟩
  obtain ⟨τ, _, hb⟩ := hglueBoundary V hV (Subset.rfl) hzV
  refine ⟨NB, R, e, he, ⟨τ, hb⟩, ?_⟩
  intro g
  exact normalized_disc_tube N g V hV hzV (IsBoundaryTube N NB e.equiv) hglueBoundary

end Geo06.NeatTubularNeighborhood
