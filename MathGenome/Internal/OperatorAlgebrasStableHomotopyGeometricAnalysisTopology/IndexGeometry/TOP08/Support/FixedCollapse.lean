import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Algebra.Homology.Refinements
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Excision
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collapse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.StandardCoverings
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanTubular
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedCollapse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FixedThomCycles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FixedFiberCap

noncomputable section

open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped OnePoint Classical
namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {X : TopCat.{0}} {A : Oriented X}

/-! ### Stable equivalence and descent -/

open P202.Cellular in
/-- The compact base hypotheses of the construction and bordism results
hold for the paper's finite CW complexes, including the empty complex. -/
theorem finite_base_compact {X : Type} [TopologicalSpace X] [CWStructure X]
    (h : Finite (Σ k, Cell X k)) : CompactSpace X := by
  let F (c : Σ k, Cell X k) := closedCell X c.1 c.2
  have hc : ∀ c, IsCompact (F c) := fun c => isCompact_range (characteristic X c.1 c.2).continuous
  have cover : (⋃ c, F c) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by
      rw [CWStructure.cover]
      trivial
    obtain ⟨n,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c,t,rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨n,c⟩,interiorInclusion n t,rfl⟩
  exact ⟨cover ▸ isCompact_iUnion hc⟩

theorem stable_of_step {s t : Stage n A} (h : Step s t) : stable s = stable t :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

theorem stable_of_collared {s t : Stage n A} (h : Collared s t) :
    stable s = stable t := by
  obtain ⟨hd,hj,H,hinf,ε,hε,h₀,h₁⟩ := h
  apply stable_of_step
  refine Or.inr ⟨hd,hj,⟨{ toContinuousMap := H,
                           map_zero_left := h₀ 0 hε,
                           map_one_left := h₁ 1 (sub_lt_self 1 hε),
                           prop' := ?_ }⟩⟩
  rintro u _ rfl
  exact (hinf u).trans ((hinf 0).symm.trans (h₀ 0 hε ∞))

theorem stable_of_pads {s t a b : Stage n A} {p q : ℕ}
    (ha : Suspends s a p) (hb : Suspends t b q) (h : Collared a b) :
    stable s = stable t :=
  (stable_of_step (.inl ⟨p,ha⟩)).trans ((stable_of_collared h).trans
    (stable_of_step (.inl ⟨q,hb⟩)).symm)

theorem descent_of_construction (hc : constructionType) (hb : bordismType) :
    descentType := by
  intro X _ _ n A
  choose s hs using fun R : FixedClosed n A => (hc R).1
  have respects (R S : FixedClosed n A)
      (h : (bordismSetoid fun R S : FixedClosed n A =>
        {w : FixedBordism R.val S.val // w.T.side = ∅}).r R S) :
      stable (s R) = stable (s S) := by
    obtain ⟨w⟩ := h
    induction w with
    | product => rfl
    | reverse _ ih => exact ih.symm
    | glue _ _ ih jk => exact ih.trans jk
    | @single R S w =>
      obtain ⟨_,_,a,b,c⟩ := hb R S w.val w.property _ _ (hs R) (hs S)
      exact stable_of_pads a b c
  exact ⟨Quotient.lift (fun R => stable (s R)) respects,
    fun R t ht => (hc R).2 _ _ (hs R) ht⟩

theorem rank_at_stage (s : Stage n A) :
    ∃ k : ℕ, Even k ∧ (∀ x, A.bundle.rank x + s.j = k) ∧ s.d = k+n := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    obtain ⟨e,p⟩ := s.emptyStage h
    exact ⟨_,p,fun x => isEmptyElim x,e.trans (Nat.add_comm _ _)⟩
  | inr h =>
    obtain ⟨x⟩ := h
    exact ⟨_,s.evenRank x,fun y => Nat.add_left_cancel ((s.size y).symm.trans (s.size x)),
      (s.size x).trans (Nat.add_comm _ _)⟩

theorem identity_transport {s t : Stage n A} {e : StableIso A A}
    (hi : IdentityTransport e) (ht : Transported e s t) : s = t := by
  obtain ⟨l,r,i,o⟩ := e
  obtain ⟨h,he⟩ := hi
  change l = r at h
  subst r
  obtain ⟨d,j,sz,ev,em,f,hf⟩ := s
  obtain ⟨d',j',sz',ev',em',g,hg⟩ := t
  obtain ⟨h₁,h₂,h₃,h⟩ := ht
  change j = l at h₁
  change j' = l at h₂
  change d = d' at h₃
  subst j j' d'
  have inv (x : X) (v : (stabilized A l).Fiber x) : i.inv.linear x v = v := by
    have eq : i.hom.linear x v = v := eq_of_heq (he x v)
    exact (congrArg (i.inv.linear x) eq.symm).trans (i.left x v)
  have eq (y : V d) (z : (stabilized A l).Total) : f ↑y = ↑z ↔ g ↑y = ↑z := by
    obtain ⟨a,⟨⟨x,k⟩,v⟩⟩ := z
    subst a
    change f ↑y = ↑((stabilized A l).point x v) ↔ g ↑y = ↑((stabilized A l).point x v)
    have p := h y x v
    change HEq (f ↑y) (↑((stabilized A l).point x v) : Target A l) ↔
      HEq (g ↑y) (↑((stabilized A l).point x (i.inv.linear x v)) : Target A l) at p
    rwa [inv,heq_eq_eq,heq_eq_eq] at p
  have efg : f = g := by
    ext y
    cases y using OnePoint.rec with
    | infty => exact hf.trans hg.symm
    | coe y =>
      cases hfy : f ↑y using OnePoint.rec with
      | coe v => exact ((eq y v).mp hfy).symm
      | infty =>
        cases hgy : g ↑y using OnePoint.rec with
        | infty => rfl
        | coe v => exact hfy.symm.trans ((eq y v).mpr hgy)
  subst g
  rfl

theorem bordism_of_varying (hv : varyingType) : bordismType := by
  intro X _ _ A n R S w h s t hs ht
  obtain ⟨a,b,u,v,ha,hb,hu,hv,hc⟩ := hv R S w.toBordism h s t hs ht
  rw [← identity_transport w.initial hu, ← identity_transport w.terminal hv] at hc
  exact ⟨a,b,ha,hb,hc⟩

theorem cylinder : cylinderType := Transport.oriented

open Transport

/-! ### Normal coordinates from the prescribed isomorphism -/

abbrev NormalTotal (R : Representative n A) :=
  {z : R.M × V R.b.ambient // z.2 ∈ normal R.M R.b.emb z.1}

def pullToNormal (R : Representative n A) : Domain R ≃ₜ NormalTotal R :=
  let P := stabilized A R.b.extra
  let D := P.pullback R.f
  { toFun := fun z => ⟨(D.proj z, ((R.b.iso (D.proj z)).symm (D.vector z)).val),
        Subtype.property _⟩
    invFun := fun z => D.point z.val.1 (R.b.iso z.val.1 ⟨z.val.2,z.property⟩)
    left_inv := by
      intro z
      change D.point (D.proj z) (R.b.iso _ ((R.b.iso _).symm (D.vector z))) = z
      rw [LinearEquiv.apply_symm_apply, point_vector]
    right_inv := by
      intro z
      apply Subtype.ext
      refine Prod.ext rfl ?_
      exact congrArg Subtype.val ((R.b.iso z.val.1).symm_apply_apply ⟨z.val.2,z.property⟩)
    continuous_toFun := ((proj_cont D).prodMk R.b.inverse).subtype_mk _
    continuous_invFun := (pull_cont P R.f (fun z : NormalTotal R => z.val.1)
      continuous_subtype_val.fst _).mpr R.b.forward }

theorem tube_zero (R : Representative n A) (c : ℝ) (x : R.M) :
    tube R c (((stabilized A R.b.extra).pullback R.f).point x 0) = R.b.emb x := by
  change R.b.emb x + (1 + c * ‖((R.b.iso x).symm 0).val‖)⁻¹ •
    ((R.b.iso x).symm 0).val = R.b.emb x
  simp

section Scaling
variable (R : Representative n A)

def scale (r : ℝ) (z : Domain R) : Domain R :=
  let D := (stabilized A R.b.extra).pullback R.f
  D.point (D.proj z) (r • D.vector z)

local instance action : MulAction ℝ (Domain R) where
  smul := scale R
  one_smul z := by
    change scale R 1 z = z
    unfold scale
    simp only [one_smul,point_vector]
  mul_smul a b z := by
    let D := (stabilized A R.b.extra).pullback R.f
    change D.point (D.proj z) ((a*b) • D.vector z) =
      D.point (D.proj z) (a • b • D.vector z)
    rw [mul_smul]

theorem scaled (r : ℝ) (z : Domain R) :
    (pullToNormal R (r • z)).val =
      ((pullToNormal R z).val.1, r • (pullToNormal R z).val.2) := by
  let D := (stabilized A R.b.extra).pullback R.f
  refine Prod.ext rfl ?_
  exact congrArg Subtype.val (map_smul (R.b.iso (D.proj z)).symm r (D.vector z))

local instance continuousAction : ContinuousSMul ℝ (Domain R) where
  continuous_smul := by
    apply (pullToNormal R).isEmbedding.isInducing.continuous_iff.mpr
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    have h := continuous_subtype_val.comp
      ((pullToNormal R).continuous.comp (continuous_snd (X := ℝ)))
    exact (h.fst.prodMk (continuous_fst.smul h.snd)).congr fun p => (scaled R p.1 p.2).symm

theorem tube_scaled (c a : ℝ) (z : Domain R) :
    tube R c (a • z) = R.b.emb (pullToNormal R z).val.1 +
      (1 + c * ‖a • (pullToNormal R z).val.2‖)⁻¹ • (a • (pullToNormal R z).val.2) := by
  change R.b.emb (pullToNormal R (a • z)).val.1 +
    (1 + c * ‖(pullToNormal R (a • z)).val.2‖)⁻¹ • (pullToNormal R (a • z)).val.2 = _
  rw [scaled]

theorem further (c a : ℝ) (ha : 0 ≤ a) (z : Domain R) :
    tube R c ((1 + a * ‖(pullToNormal R z).val.2‖)⁻¹ • z) = tube R (c+a) z := by
  rw [tube_scaled]
  let v := (pullToNormal R z).val.2
  have h : 0 < 1 + a * ‖v‖ := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), smul_smul]
  congr 1
  change _ = (1 + (c+a) * ‖v‖)⁻¹ • v
  rw [← mul_inv]
  congr 2
  field_simp
  ring

def radius : Collapse.Radius (Domain R) where
  ρ z := ‖(pullToNormal R z).val.2‖
  cont := (continuous_subtype_val.comp (pullToNormal R).continuous).snd.norm
  nn _ := norm_nonneg _
  scale a ha z := by
    rw [scaled]
    exact (norm_smul a _).trans (by rw [Real.norm_eq_abs,abs_of_pos ha])

theorem shrink_track (c a : ℝ) (ha : 0 ≤ a) (he : Topology.IsOpenEmbedding (tube R c)) :
    Topology.IsOpenEmbedding (fun z : Time × Domain R =>
      (z.1,tube R (c + z.1.val * a) z.2)) := by
  have h := (Topology.IsOpenEmbedding.id.prodMap he).comp (Collapse.shrinking (radius R) ha)
  have e : Prod.map (id : Time → Time) (tube R c) ∘
      (fun z : Time × Domain R => (z.1,Collapse.shrink (radius R) a z.1 z.2)) =
      (fun z : Time × Domain R => (z.1,tube R (c + z.1.val * a) z.2)) := by
    funext z
    exact Prod.ext rfl (further R c _ (mul_nonneg z.1.property.1 ha) z.2)
  exact e ▸ h
end Scaling

end IndexGeometry.TOP08.FixedCollapse

open IndexGeometry.TOP05.BordismSpec IndexGeometry.GEO12
section Presentations
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.MapData SmoothManifolds.MapClassData
open SmoothManifolds.FiniteRegularityData SmoothManifolds.EmbeddedData
open SmoothManifolds.EuclideanTubularData Set Filter
open scoped ContDiff Manifold Topology
namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec GEO12.Atlas GEO12.Support.AtlasComparison
open IndexGeometry.TOP05 JointTopology.Bundles
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-! ### Comparison with the Euclidean atlas used by the tube theorem -/

theorem euclideanTarget (d : ℕ) : ∃ T : SmoothManifolds.SmoothManifold d .euclidean (V d),
    EmbeddedData.euclideanChart d ∈ T.smoothStructure.val := by
  obtain ⟨T,h⟩ := StandardCoverings.euclideanManifold d
  refine ⟨T,?_⟩
  rw [h]
  exact atlas_subset_maximalExtension (StandardCoverings.euclideanAtlas_isContDiffAtlas d)
    (Subset.rfl) (show EmbeddedData.euclideanChart d ∈ StandardCoveringData.euclideanAtlas d from rfl)

variable {M : GEO12.Manifold} {d : ℕ} {u : M → V d}

theorem chart_data (h : Embedded M u) (hb : M.model.boundary M = ∅)
    (T : SmoothManifolds.SmoothManifold d .euclidean (V d))
    (ht : EmbeddedData.euclideanChart d ∈ T.smoothStructure.val) :
    SmoothManifolds.IsSmoothMap M.presentation T u ∧
    ∀ x, chartDerivative (chart M x) (EmbeddedData.euclideanChart d) u x =
      mfderiv M.model 𝓘(ℝ,V d) u x := by
  have data (x : M) :
      ∃ U : Set (V M.dim), IsOpen U ∧ (chart M x x).val ∈ U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (writtenInExtChartAt M.model 𝓘(ℝ,V d) x u) U ∧
        (fun y => writtenInExtChartAt M.model 𝓘(ℝ,V d) x u (chart M x y).val) =ᶠ[𝓝 x] u := by
    have hi : extChartAt M.model x x ∈ interior (range M.model) :=
      (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr (show x ∉ M.model.boundary M by simp [hb])
    have hn := (h.1.continuous.continuousAt (x := x)).preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ,V d)) (u x))
    rw [← map_extChartAt_symm_nhdsWithin_range (I := M.model) x] at hn
    have hm := inter_mem (extChartAt_target_mem_nhdsWithin (I := M.model) x) hn
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at hm
    obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp hm
    refine ⟨U,ho,by rwa [← extValue],((contMDiff_iff.mp h.1).2 x (u x)).mono hs,?_⟩
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
    rw [← extValue, writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
      (extChartAt M.model x).left_inv hy, extChartAt_model_space_eq_id]
    rfl
  constructor
  · intro x
    obtain ⟨U,ho,hx,hd,he⟩ := data x
    exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ M.presentation.smoothStructure.property.1
      T.smoothStructure.property.1 u x).mpr ⟨h.1.continuous.continuousAt,chart M x,
        M.compatible (chart_mem_atlas _ x),EmbeddedData.euclideanChart d,ht,mem_chart_source _ _,
        mem_univ _,U,ho,hx,_,hd,he⟩
  intro x
  obtain ⟨U,ho,hx,hd,he⟩ := data x
  have der := ((hd.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  apply FiniteRegularity.coordinateDerivative_eq _ _ _ (mem_chart_source _ _)
  refine ⟨_,?_,he⟩
  rw [← extValue] at der ⊢
  rw [mfderiv,ite_eq_left ((h.1 x).mdifferentiableAt (by simp)),
    der.hasFDerivWithinAt.fderivWithin M.model.uniqueDiffWithinAt_image]
  exact der

theorem presentation_normal (h : Embedded M u) (hb : M.model.boundary M = ∅)
    (T : SmoothManifolds.SmoothManifold d .euclidean (V d))
    (ht : EmbeddedData.euclideanChart d ∈ T.smoothStructure.val) :
    ∃ S : SmoothManifolds.SmoothManifold M.dim .euclidean M,
      MapClassData.IsSmoothEmbedding S T u ∧
      ∀ x, normalFiber S u x = normal M u x := by
  have empty : intrinsicBoundary M.presentation = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have hf := (intrinsicBoundary_iff_chart M.presentation (chart M x)
      (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ x)).mp hx
    apply (mem_modelFace_iff_not_mem_interior _).mp hf
    apply interior_mono (modelRange M).le
    rw [← extValue]
    exact (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
      (show x ∉ M.model.boundary M by simp [hb])
  obtain ⟨S,hp,hs⟩ := exists_boundaryless_euclidean_smoothManifold M.presentation empty
  obtain ⟨hu,eq⟩ := chart_data h hb T ht
  have su : SmoothManifolds.IsSmoothMap S T u :=
    manifoldContDiff_comp ⊤ _ _ _ M.presentation.smoothStructure.property.1.1 id u hs hu
  have facts (x : M) :
      MapClassData.IsImmersionAt S T u x ∧ normalFiber S u x = normal M u x := by
    let e := tangentChart S x
    let f := chart M x
    have he := EuclideanTubular.tangentChart_mem S x
    have hx := EuclideanTubular.mem_tangentChart_source S x
    have hf := M.compatible (chart_mem_atlas _ x)
    have hy := mem_chart_source (ModelData.ModelSpace M.dim M.kind) x
    have a := (hs x).2 e he f hf hx hy
    have b := (hp x).2 f hf e he hy hx
    have inv := FiniteRegularity.chartDerivative_comp ⊤ (by simp) e f e id id x hx (hs x).1 a b
    change chartDerivative e e id x =
      (chartDerivative f e id x).comp (chartDerivative e f id x) at inv
    rw [FiniteRegularity.chartDerivative_id e x hx] at inv
    have inj : Function.Injective (chartDerivative e f id x) :=
      Function.LeftInverse.injective (g := chartDerivative f e id x)
        (fun z => (congrArg (fun L : V M.dim →L[ℝ] V M.dim => L z) inv).symm)
    have sur : Function.Surjective (chartDerivative e f id x) :=
      LinearMap.surjective_of_injective (f := (chartDerivative e f id x).toLinearMap) inj
    have comp := FiniteRegularity.chartDerivative_comp ⊤ (by simp) e f
      (EmbeddedData.euclideanChart d) id u x hx (hs x).1 a
      ((hu x).2 f hf _ ht hy (mem_univ _))
    change chartDerivative e (EmbeddedData.euclideanChart d) u x =
      (chartDerivative (chart M x) (EmbeddedData.euclideanChart d) u x).comp
        (chartDerivative e f id x) at comp
    rw [eq] at comp
    constructor
    · apply (MapClasses.chart_invariants S T u
        (manifoldContDiff_of_le ⊤ 1 _ _ u (by simp) su) x e _ he ht hx (mem_univ _)).2.1.mpr
      rw [comp]
      exact (h.2.2 x).comp inj
    · have rg : ambientTangent S u x = LinearMap.range (derivative M u x) := by
        unfold ambientTangent
        rw [comp]
        ext y
        constructor
        · rintro ⟨z,rfl⟩
          exact ⟨chartDerivative e f id x z,rfl⟩
        · rintro ⟨z,rfl⟩
          obtain ⟨v,rfl⟩ := sur z
          exact ⟨v,rfl⟩
      unfold normalFiber
      rw [rg]
      ext v
      change (∀ w ∈ LinearMap.range (derivative M u x), dotProduct v w = 0) ↔
        ∀ w ∈ LinearMap.range (derivative M u x), Frames.pairing w v = 0
      simp [Frames.pairing, dotProduct, mul_comm]
  exact ⟨S,⟨su,h.2.1.injective,fun x => (facts x).1,h.2.1.toHomeomorph,fun _ => rfl⟩,
    fun x => (facts x).2⟩
end IndexGeometry.TOP08.FixedCollapse
end Presentations

namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Topology
variable {n : ℕ} {X : TopCat.{0}} {A : Oriented X}

/-! ### Construction and independence of the compression parameter -/

theorem tube_exists_of_euclidean (eu : CollapseSpec.boundedEuclidean)
    (R : Representative n A) (hR : bd R.M = ∅) :
    ∃ c : ℝ, 0 < c ∧ IsOpenEmbedding (tube R c) := by
  have := R.compact
  obtain ⟨T,ht⟩ := euclideanTarget R.b.ambient
  obtain ⟨S,hs,h⟩ := presentation_normal R.b.regular hR T ht
  obtain ⟨c,_,hc,he,_⟩ := eu S T ht R.b.emb hs Set.univ isOpen_univ (Set.subset_univ _)
  let E : NormalTotal R ≃ₜ SmoothManifolds.EuclideanTubularData.NormalTotal S R.b.emb :=
    Homeomorph.setCongr (show {z : R.M × V R.b.ambient | z.2 ∈ normal R.M R.b.emb z.1} =
      {z | z.2 ∈ SmoothManifolds.EuclideanTubularData.normalFiber S R.b.emb z.1} by simp only [h])
  exact ⟨c,hc,he.comp (E.isOpenEmbedding.comp (pullToNormal R).isOpenEmbedding)⟩

def project [T2Space X] {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (P : PlaneBundle ℝ X) (f : C(Y,X)) : C(OnePoint (P.pullback f).Total, OnePoint P.Total) :=
  ⟨_, OnePoint.continuous_map (Thom.pullbackTotal P f).continuous
    (Transverse.Pull.pull_proper P f)⟩

def stageOf [T2Space X] (R : Representative n A) (c : ℝ)
    (h : Continuous (CollapseSpec.collapse (tube R c))) : Stage n A := by
  have := R.compact
  exact ⟨_,_,R.size,R.evenRank,R.emptyStage,
    (project (stabilized A R.b.extra) R.f).comp ⟨_, h⟩,rfl⟩

theorem represents_stageOf [T2Space X] (R : Representative n A) (c : ℝ)
    (hc : 0 < c) (he : IsOpenEmbedding (tube R c))
    (h : Continuous (CollapseSpec.collapse (tube R c))) :
    Represents R (stageOf R c h) := ⟨c,hc,he,rfl,rfl,rfl⟩

theorem eq_stageOf [T2Space X] (R : Representative n A) (s : Stage n A)
    {c : ℝ} (h : Continuous (CollapseSpec.collapse (tube R c)))
    (hd : R.b.ambient = s.d) (hj : R.b.extra = s.j)
    (hm : (show Sphere s.d → Target A s.j from hd ▸ hj ▸ raw R c) = s.map) :
    s = stageOf R c h := by
  obtain ⟨d,j,sz,ev,em,f,hf⟩ := s
  change R.b.ambient = d at hd
  change R.b.extra = j at hj
  subst d j
  have e : f = (stageOf R c h).map := ContinuousMap.ext fun x => congrFun hm.symm x
  subst f
  rfl

theorem shrink_homotopy (R : Representative n A) (c a : ℝ) (ha : 0 ≤ a)
    (he : IsOpenEmbedding (tube R c)) :
    ∃ g : C(Sphere R.b.ambient, OnePoint (Domain R)),
      ⇑g = CollapseSpec.collapse (tube R (c+a)) ∧
      (⟨_,Collapse.continuous_collapse he⟩ : C(Sphere R.b.ambient, OnePoint (Domain R))).HomotopicRel
        g {∞} := by
  let f (t : Time) := tube R (c+t.val*a)
  have h := shrink_track R c a ha he
  refine ⟨⟨_,Collapse.continuous_collapse (Collapse.openSlice f h 1)⟩,?_,
    Collapse.isotopy f h _ _ ?_ rfl⟩
  · simp [f]
  · simp [f]

theorem unique_stage [T2Space X] (R : Representative n A) (s t : Stage n A)
    (hs : Represents R s) (ht : Represents R t) : stable s = stable t := by
  obtain ⟨c,hc,he,hd,hj,hm⟩ := hs
  obtain ⟨a,ha,hf,hd',hj',hm'⟩ := ht
  rw [eq_stageOf R s (Collapse.continuous_collapse he) hd hj hm,
      eq_stageOf R t (Collapse.continuous_collapse hf) hd' hj' hm']
  obtain ⟨g,hg,h₁⟩ := shrink_homotopy R c a ha.le he
  obtain ⟨k,hk,h₂⟩ := shrink_homotopy R a c hc.le hf
  rw [add_comm a c] at hk
  have eq : k = g := ContinuousMap.ext fun x => congrFun (hk.trans hg.symm) x
  subst k
  have := R.compact
  exact stable_of_step (.inr ⟨rfl,rfl,(h₁.trans h₂.symm).comp_continuousMap
    (project (stabilized A R.b.extra) R.f)⟩)

theorem construction : constructionType := by
  intro X _ _ A n R
  obtain ⟨c,hc,he⟩ := tube_exists_of_euclidean Collapse.boundedEuclidean R.val R.property
  exact ⟨⟨_,represents_stageOf R.val c hc he (Collapse.continuous_collapse he)⟩,
    unique_stage R.val⟩

end IndexGeometry.TOP08.FixedCollapse

namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Transport Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} {X : TopCat.{0}} {A B : Oriented X}

/-- The end identification acts on the entire Thom space, fixing infinity. -/
def endAction (e : StableIso A B) : Target B e.right ≃ₜ Target A e.left :=
  let P := stabilized A e.left
  let Q := stabilized B e.right
  let L : Q.Total ≃ₜ P.Total :=
    { toFun := fun z => P.point (Q.proj z) (e.iso.inv.linear _ (Q.vector z))
      invFun := fun z => Q.point (P.proj z) (e.iso.hom.linear _ (P.vector z))
      left_inv := by
        intro z
        change Q.point (Q.proj z) (e.iso.hom.linear _ (e.iso.inv.linear _ (Q.vector z))) = z
        rw [e.iso.right,point_vector]
      right_inv := by
        intro z
        change P.point (P.proj z) (e.iso.inv.linear _ (e.iso.hom.linear _ (P.vector z))) = z
        rw [e.iso.left,point_vector]
      continuous_toFun := e.iso.inv.continuous
      continuous_invFun := e.iso.hom.continuous }
  L.onePointCongr

theorem transport_end (T : Trace n A) (s : Stage n B) (e : StableIso A B)
    (hl : e.left = T.j) (hr : s.j = e.right) (hd : s.d = T.d) :
    ∃ t, Transported e s t := by
  obtain ⟨l,r,i,o⟩ := e
  obtain ⟨d,j,sz,ev,em,f,hf⟩ := s
  change l = T.j at hl
  change j = r at hr
  change d = T.d at hd
  subst l j d
  let e : StableIso A B := ⟨T.j,r,i,o⟩
  let L := endAction e
  let g : MapAt A T.d T.j := ⟨_,L.continuous.comp f.continuous⟩
  have hg : g ∞ = ∞ := by
    change L (f ∞) = ∞
    rw [hf]
    rfl
  refine ⟨⟨T.d,T.j,T.size,T.evenRank,T.emptyStage,g,hg⟩,rfl,rfl,rfl,?_⟩
  intro y x v
  let z : Target B r := ↑((stabilized B r).point x v)
  change HEq (f ↑y) z ↔ HEq (L (f ↑y)) (L z)
  rw [heq_eq_eq,heq_eq_eq,L.injective.eq_iff]

abbrev TraceDomain (T : Trace n A) := ((stabilized A T.j).pullback T.label).Total

variable [T2Space X]
def track (T : Trace n A) (b : TraceDomain T → Time × V T.d)
    (hb : IsOpenEmbedding b) : C(Time × Sphere T.d, Target A T.j) := by
  have := isCompact_iff_compactSpace.mp T.compact
  exact ⟨_, (project (stabilized A T.j) T.label).continuous.comp
    (Collapse.inverse_continuous ((IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).comp hb))⟩

theorem track_based (T : Trace n A) (b : TraceDomain T → Time × V T.d)
    (hb : IsOpenEmbedding b) (t : Time) : track T b hb (t,∞) = ∞ := by
  let k := fun z => ((b z).1, (↑(b z).2 : Sphere T.d))
  change OnePoint.map (Thom.pullbackTotal _ T.label) (CollapseSpec.inverse k (t,∞)) = ∞
  rw [Collapse.outside (show (t,∞) ∉ Set.range k from by
    rintro ⟨z,h⟩
    exact OnePoint.coe_ne_infty (b z).2 (congrArg Prod.snd h))]
  rfl

theorem track_value (T : Trace n A) (b : TraceDomain T → Time × V T.d)
    (hb : IsOpenEmbedding b) (z : TraceDomain T) :
    track T b hb ((b z).1,↑(b z).2) =
      ↑(Thom.pullbackTotal (stabilized A T.j) T.label z) := by
  let h := (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).comp hb
  exact congrArg (OnePoint.map (Thom.pullbackTotal (stabilized A T.j) T.label))
    (Collapse.inside h.injective z)

end IndexGeometry.TOP08.FixedCollapse
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped OnePoint Classical
namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Transport Topology
open Transverse.Moving
open private join_cont from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseTransverse
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} {X : TopCat.{0}} {A : Oriented X}

/-! ### Ordered suspension on one-point compactifications -/

theorem block_cont {Z : Type} [TopologicalSpace Z] (A : Oriented X) (j : ℕ)
    (x : Z → X) (hx : Continuous x) (u : ∀ z, A.bundle.Fiber (x z)) (v : Z → V j) :
    Continuous (fun z => (stabilized A j).point (x z) (block A j (x z) (u z,v z))) ↔
    Continuous (fun z => A.bundle.point (x z) (u z)) ∧ Continuous v := by
  have h := join_cont A.bundle (PlaneBundle.trivial ℝ X j) x hx u v
  refine h.trans (and_congr_right fun _ => ?_)
  let D := PlaneBundle.trivial ℝ X j
  let b : Z → Level D.rank j := fun z => ⟨x z,rfl⟩
  have cb : Continuous b := hx.subtype_mk _
  let E := Bundle.Trivial.homeomorphProd (Level D.rank j) (V j)
  exact (level_cont D j b v).trans
    (E.isInducing.continuous_iff.trans (continuous_prodMk.trans (and_iff_right cb)))

def splitTotal (A : Oriented X) (j : ℕ) :
    (stabilized A j).Total ≃ₜ A.bundle.Total × V j :=
  let D := stabilized A j
  let w := fun z => (block A j (D.proj z)).symm (D.vector z)
  { toFun := fun z => (A.bundle.point (D.proj z) (w z).1, (w z).2)
    invFun := fun z => D.point (A.bundle.proj z.1)
      (block A j _ (A.bundle.vector z.1,z.2))
    left_inv := by
      intro z
      change D.point (D.proj z) (block A j _ ((block A j _).symm (D.vector z))) = z
      rw [LinearEquiv.apply_symm_apply,point_vector]
    right_inv := by
      rintro ⟨z,a⟩
      let x := A.bundle.proj z
      let f := fun p : A.bundle.Fiber x × V j => (A.bundle.point x p.1,p.2)
      exact (congrArg f ((block A j x).symm_apply_apply (A.bundle.vector z,a))).trans
        (Prod.ext (point_vector A.bundle z) rfl)
    continuous_toFun := by
      apply continuous_prodMk.mpr
      apply (block_cont A j D.proj (proj_cont D) (fun z => (w z).1) (fun z => (w z).2)).mp
      exact (taut D).congr fun z =>
        congrArg (D.point (D.proj z)) ((block A j _).apply_symm_apply _).symm
    continuous_invFun := (block_cont A j _ ((proj_cont A.bundle).comp continuous_fst)
      (fun z => A.bundle.vector z.1) Prod.snd).mpr
        ⟨(taut A.bundle).comp continuous_fst,continuous_snd⟩ }

def appendTotal (A : Oriented X) (j p : ℕ) :
    (stabilized A j).Total × V p ≃ₜ (stabilized A (j+p)).Total :=
  ((splitTotal A j).prodCongr (Homeomorph.refl _)).trans
    ((Homeomorph.prodAssoc _ _ _).trans
      (((Homeomorph.refl _).prodCongr (Fin.appendHomeomorph j p)).trans (splitTotal A (j+p)).symm))

theorem append_formula (A : Oriented X) (j p : ℕ) (z : (stabilized A j).Total) (a : V p) :
    appendTotal A j p (z,a) = attach A j p z a := rfl

section
variable {U W : Type} [TopologicalSpace U] [TopologicalSpace W]

def smashPair : OnePoint U × OnePoint W → OnePoint (U × W) :=
  CollapseSpec.inverse (Prod.map OnePoint.some OnePoint.some)

theorem smash_cont [T2Space U] [T2Space W] [LocallyCompactSpace U] [LocallyCompactSpace W] :
    Continuous (smashPair (U := U) (W := W)) :=
  Collapse.inverse_continuous (OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe)

@[simp] theorem smash_finite (x : U) (y : W) :
    smashPair (OnePoint.some x, OnePoint.some y) = OnePoint.some (x,y) :=
  Collapse.inside (OnePoint.isOpenEmbedding_coe.prodMap
    OnePoint.isOpenEmbedding_coe).injective (x,y)

omit [TopologicalSpace U] [TopologicalSpace W] in
@[simp] theorem smash_left (y : OnePoint W) :
    smashPair ((∞ : OnePoint U),y) = ∞ := by
  apply Collapse.outside
  rintro ⟨⟨x,z⟩,h⟩
  exact OnePoint.coe_ne_infty x (congrArg Prod.fst h)

omit [TopologicalSpace U] [TopologicalSpace W] in
@[simp] theorem smash_right (x : OnePoint U) :
    smashPair (x,(∞ : OnePoint W)) = ∞ := by
  apply Collapse.outside
  rintro ⟨⟨z,y⟩,h⟩
  exact OnePoint.coe_ne_infty y (congrArg Prod.snd h)

theorem smash_quotient [T2Space U] [T2Space W] [LocallyCompactSpace U] [LocallyCompactSpace W] :
    IsQuotientMap (smashPair (U := U) (W := W)) := by
  refine smash_cont.isClosedMap.isQuotientMap smash_cont ?_
  intro z
  cases z using OnePoint.rec with
  | infty => exact ⟨(∞,∞),smash_left _⟩
  | coe z => exact ⟨(↑z.1,↑z.2),smash_finite _ _⟩
end

def suspendMap (s : Stage n A) (p : ℕ) (y : Sphere (s.d+p)) : Target A (s.j+p) :=
  y.elim ∞ fun v =>
    let z := (Fin.appendHomeomorph s.d p).symm v
    OnePoint.map (fun w => attach A s.j p w z.2) (s.map ↑z.1)

theorem suspend_apply (s : Stage n A) (p : ℕ) (y : V s.d) (a : V p) :
    suspendMap s p ↑(Fin.append y a) = OnePoint.map (fun w => attach A s.j p w a) (s.map ↑y) := by
  let E := Fin.appendHomeomorph (X := ℝ) s.d p
  change OnePoint.map (fun w => attach A s.j p w (E.symm (E (y,a))).2)
    (s.map ↑(E.symm (E (y,a))).1) = _
  rw [E.symm_apply_apply]

theorem suspend_cont [T2Space X] [CompactSpace X] (s : Stage n A) (p : ℕ) :
    Continuous (suspendMap s p) := by
  have := Collapse.locallyCompactTotal (stabilized A s.j)
  have := Collapse.totalHausdorff (stabilized A s.j)
  let E := Fin.appendHomeomorph (X := ℝ) s.d p
  have h : IsQuotientMap (E.onePointCongr ∘ smashPair) :=
    E.onePointCongr.isQuotientMap.comp smash_quotient
  apply h.continuous_iff.mpr
  refine ((appendTotal A s.j p).onePointCongr.continuous.comp
    (smash_cont.comp ((s.map.continuous.comp continuous_fst).prodMk continuous_snd))).congr ?_
  rintro ⟨y,b⟩
  change (appendTotal A s.j p).onePointCongr (smashPair (s.map y,b)) =
    suspendMap s p (E.onePointCongr (smashPair (y,b)))
  cases b using OnePoint.rec with
  | infty => rw [smash_right,smash_right]; rfl
  | coe a =>
    cases y using OnePoint.rec with
    | infty => rw [s.based,smash_left,smash_left]; rfl
    | coe y =>
      rw [smash_finite y a]
      change _ = suspendMap s p ↑(Fin.append y a)
      rw [suspend_apply]
      cases s.map ↑y using OnePoint.rec with
      | infty => rw [smash_left]; rfl
      | coe w => rw [smash_finite]; rfl

def suspend [T2Space X] [CompactSpace X] (s : Stage n A) (p : ℕ) (hp : Even p) :
    Stage n A where
  d := s.d + p
  j := s.j + p
  size x := by rw [s.size x]; omega
  evenRank x := by rw [← Nat.add_assoc]; exact (s.evenRank x).add hp
  emptyStage h := by
    obtain ⟨e,k⟩ := s.emptyStage h
    exact ⟨by omega,k.add hp⟩
  map := ⟨_,suspend_cont s p⟩
  based := rfl

theorem suspends [T2Space X] [CompactSpace X] (s : Stage n A) {p : ℕ} (hp : Even p) :
    Suspends s (suspend s p hp) p :=
  ⟨hp,rfl,rfl,suspend_apply s p⟩
end IndexGeometry.TOP08.FixedCollapse

open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped OnePoint Classical
namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Transport Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} {X : TopCat.{0}} {A B : Oriented X} {T : Trace n A}
  {R : Representative n B} {t : ℝ}

/-! ### Restriction of the trace collapse to the two end collars -/

theorem raw_inside (R : Representative n B) {c : ℝ} (hc : IsOpenEmbedding (tube R c))
    (z : Domain R) : raw R c ↑(tube R c z) =
      ↑(Thom.pullbackTotal (stabilized B R.b.extra) R.f z) :=
  congrArg (OnePoint.map (Thom.pullbackTotal (stabilized B R.b.extra) R.f))
    (Collapse.inside hc.injective z)

theorem raw_outside (R : Representative n B) {c : ℝ} {y : V R.b.ambient}
    (hy : y ∉ Set.range (tube R c)) : raw R c ↑y = ∞ := by
  change OnePoint.map _ (CollapseSpec.inverse (tube R c) y) = ∞
  rw [Collapse.outside hy]
  rfl

/-- A parametrization of the trace tube on an end. The label equality
compares actual bundle points, with the specified inverse end action. -/
def ProductEnd (C : Collar T R t) (c : ℝ) (b : TraceDomain T → Time × V T.d) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ u : Time, |u.val - t| < ε →
    ∀ (y : V R.b.ambient) (a : V C.pad),
      let p := (u,resize C.spatial (Fin.append y a))
      (p ∈ Set.range b → y ∈ Set.range (tube R c)) ∧
      ∀ z : Domain R, tube R c z = y →
        ∃ w : TraceDomain T, b w = p ∧
          HEq (↑(Thom.pullbackTotal (stabilized A T.j) T.label w) : Target A T.j)
            (endAction C.transport
              (↑(C.endStage ▸ attach B R.b.extra C.pad
                (Thom.pullbackTotal (stabilized B R.b.extra) R.f z) a) :
                Target B C.transport.right))

variable [T2Space X] [CompactSpace X]

def sliceStage (T : Trace n A) (b : TraceDomain T → Time × V T.d)
    (hb : IsOpenEmbedding b) (u : Time) : Stage n A :=
  ⟨T.d,T.j,T.size,T.evenRank,T.emptyStage,
    ⟨_,(track T b hb).continuous.comp (continuous_const.prodMk continuous_id)⟩,track_based T b hb u⟩

omit [CompactSpace X] in
theorem track_outside (b : TraceDomain T → Time × V T.d) (hb : IsOpenEmbedding b)
    {u : Time} {y : V T.d} (hy : (u,y) ∉ Set.range b) : track T b hb (u,↑y) = ∞ := by
  let k := fun z => ((b z).1, (↑(b z).2 : Sphere T.d))
  change OnePoint.map (Thom.pullbackTotal _ T.label) (CollapseSpec.inverse k (u,↑y)) = ∞
  rw [Collapse.outside (show (u,↑y) ∉ Set.range k from by
    rintro ⟨z,h⟩
    exact hy ⟨z, Prod.ext (congrArg (fun p : Time × Sphere T.d => p.1) h) (OnePoint.coe_injective (congrArg Prod.snd h))⟩)]
  rfl

theorem cover_pad {d p e : ℕ} (h : d+p = e) (y : V e) :
    ∃ v : V d, ∃ a : V p, resize h (Fin.append v a) = y := by
  subst e
  obtain ⟨⟨v,a⟩,rfl⟩ := (Fin.appendHomeomorph d p).surjective y
  exact ⟨v,a,rfl⟩

def changeStage {j k : ℕ} (h : j = k) (v : Target B j) : Target B k := h ▸ v

omit [T2Space X] [CompactSpace X] in
theorem transport_of_eq {s : Stage n B} {q : Stage n A} (e : StableIso A B)
    (hr : s.j = e.right) (hl : q.j = e.left) (hd : s.d = q.d)
    (h : ∀ y : V s.d, HEq (q.map ↑(resize hd y)) (endAction e (changeStage hr (s.map ↑y)))) :
    Transported e s q := by
  refine ⟨hr,hl,hd,?_⟩
  intro y x v
  have he : HEq (changeStage hr (s.map ↑y)) (s.map ↑y) :=
    eqRec_heq _ _
  have k := h y
  let z := (↑((stabilized B e.right).point x v) : Target B e.right)
  change HEq (s.map ↑y) z ↔ HEq (q.map ↑(resize hd y)) (endAction e z)
  exact ⟨fun a => k.trans (heq_of_eq (congrArg (endAction e) (eq_of_heq (he.trans a)))),
    fun a => he.symm.trans (heq_of_eq ((endAction e).injective (eq_of_heq (k.symm.trans a))))⟩

omit [T2Space X] [CompactSpace X] in
theorem infinity_heq {j k : ℕ} (h : j = k) : HEq (∞ : Target A j) (∞ : Target A k) := by subst k; rfl

omit [T2Space X] [CompactSpace X] in
theorem change_infty {j k : ℕ} (h : j = k) :
    changeStage (B := B) h ∞ = ∞ := by subst k; rfl

omit [CompactSpace X] in
theorem slice_formula (C : Collar T R t) {c : ℝ} (hc : IsOpenEmbedding (tube R c))
    (b : TraceDomain T → Time × V T.d) (hb : IsOpenEmbedding b) (h : ProductEnd C c b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Time, |u.val - t| < ε →
      ∀ y : V (R.b.ambient + C.pad),
        HEq (track T b hb (u,↑(resize C.spatial y))) (endAction C.transport
          (changeStage C.endStage (suspendMap (stageOf R c (Collapse.continuous_collapse hc)) C.pad (OnePoint.some y)))) := by
  obtain ⟨ε,hε,h⟩ := h
  refine ⟨ε,hε,?_⟩
  intro u hu y
  obtain ⟨⟨v,a⟩,rfl⟩ := (Fin.appendHomeomorph R.b.ambient C.pad).surjective y
  let s := stageOf R c (Collapse.continuous_collapse hc)
  change HEq (track T b hb (u,↑(resize C.spatial (Fin.append v a))))
    (endAction C.transport (changeStage C.endStage (suspendMap s C.pad (OnePoint.some (Fin.append v a)))))
  rw [suspend_apply]
  change HEq _ (endAction C.transport (changeStage C.endStage
    (OnePoint.map (fun w => attach B R.b.extra C.pad w a) (raw R c ↑v))))
  by_cases hv : v ∈ Set.range (tube R c)
  · obtain ⟨z,rfl⟩ := hv
    obtain ⟨w,hw,hw'⟩ := (h u hu _ a).2 z rfl
    rw [raw_inside R hc z,OnePoint.map_some]
    have k := track_value T b hb w
    rw [hw] at k
    exact (heq_of_eq k).trans hw'
  · rw [track_outside b hb (mt (h u hu v a).1 hv),raw_outside R hv,OnePoint.map_infty,change_infty]
    exact infinity_heq C.sourceStage.symm

theorem product_slice (i : Time) (C : Collar T R i.val) {c : ℝ}
    (hc : IsOpenEmbedding (tube R c))
    (b : TraceDomain T → Time × V T.d) (hb : IsOpenEmbedding b) (h : ProductEnd C c b) :
    Transported C.transport
      (suspend (stageOf R c (Collapse.continuous_collapse hc)) C.pad C.evenPad)
      (sliceStage T b hb i) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Time, |u.val - i.val| < ε →
      ∀ y, track T b hb (u,y) = track T b hb (i,y) := by
  obtain ⟨ε,he,hf⟩ := slice_formula C hc b hb h
  have hi := hf i (by simpa using he)
  refine ⟨transport_of_eq _ C.endStage C.sourceStage.symm C.spatial hi,ε,he,?_⟩
  intro u hu y
  cases y using OnePoint.rec with
  | infty => rw [track_based,track_based]
  | coe y =>
    obtain ⟨v,a,rfl⟩ := cover_pad C.spatial y
    exact eq_of_heq ((hf u hu (Fin.append v a)).trans (hi (Fin.append v a)).symm)

def ProductTubes : Prop :=
  ∀ {X : TopCat.{0}} [T2Space X] [CompactSpace X] {A B : Oriented X} {n : ℕ}
    (R : FixedClosed n A) (S : FixedClosed n B) (w : Bordism R.val S.val),
    w.T.side = ∅ → ∀ c d : ℝ, 0 < c → 0 < d →
    IsOpenEmbedding (tube R.val c) → IsOpenEmbedding (tube S.val d) →
    ∃ b : TraceDomain w.T → Time × V w.T.d, IsOpenEmbedding b ∧
      ProductEnd w.bottom c b ∧ ProductEnd w.top d b

theorem varying_of_product_tubes (hp : ProductTubes) : varyingType := by
  intro X _ _ A B n R S w hw s t hs ht
  obtain ⟨c,hc,ec,dc,jc,mc⟩ := hs
  obtain ⟨d,hd,ed,dd,jd,md⟩ := ht
  obtain ⟨b,hb,h₀,h₁⟩ := hp R S w hw c d hc hd ec ed
  obtain ⟨a,ε,he,p⟩ := product_slice 0 w.bottom ec b hb h₀
  obtain ⟨z,δ,hg,q⟩ := product_slice 1 w.top ed b hb h₁
  rw [eq_stageOf R.val s (Collapse.continuous_collapse ec) dc jc mc,
    eq_stageOf S.val t (Collapse.continuous_collapse ed) dd jd md]
  refine ⟨_,_,_,_,suspends _ w.bottom.evenPad,suspends _ w.top.evenPad,a,z,
    rfl,rfl,track w.T b hb,track_based w.T b hb,min ε δ,lt_min he hg,?_,?_⟩
  · intro u hu
    apply p
    change |u.val - 0| < ε
    rw [sub_zero,abs_of_nonneg u.property.1]
    exact lt_of_lt_of_le hu (min_le_left _ _)
  · intro u hu
    apply q
    change |u.val - 1| < δ
    rw [abs_of_nonpos (sub_nonpos.mpr u.property.2)]
    linarith [min_le_right ε δ]

theorem descent_of_product_tubes (hp : ProductTubes) : descentType :=
  descent_of_construction construction (bordism_of_varying (varying_of_product_tubes hp))

end IndexGeometry.TOP08.FixedCollapse

open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped OnePoint Classical Simplicial
open CategoryTheory P202Specs.Topology P202Specs.SingularChains
open IndexGeometry.TOP08.FixedFiberCap (send)
namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Transport Topology PDSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n k : ℕ} {X Y Z : TopCat.{0}} {A : Oriented X}
open LocalSpec P202Specs.RelativeSingularChains
set_option backward.defeqAttrib.useBackward true
/-! ### Naturality on ordinary and relative singular chains -/

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (z : Chains ℤ X n) :
    push g n (push f n z) = push (f ≫ g) n z :=
  congrArg (fun m => m.f n z) (P202.SingularChains.chainMap_comp ℤ ℤ f g).symm

theorem push_single (f : X ⟶ Y) (s : Simplex X n) (r : ℤ) :
    push f n (Finsupp.single s r) =
    Finsupp.single ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌) s) r :=
  P202.SingularChains.chainMap_single ℤ ℤ f n s r

theorem cap_push (f : X ⟶ Y) (a : P202Specs.CupProduct.Cochain ℤ Y k)
    (z : Chains ℤ X (k+n)) :
    integerCap k n a (push f (k+n) z) =
      push f n (integerCap k n (a.comp (push f k)) z) := by
  rw [FixedFiberCap.integerCap_eq,FixedFiberCap.integerCap_eq]
  exact (P202.CapProducts.cap_natural ℤ f k (k+n) n rfl a z).symm

variable {D : Set X} {E : Set Y}
abbrev DCat (R : Representative n A) := TopCat.of (Domain R)
def projection (P : PlaneBundle ℝ X) : TopCat.of P.Total ⟶ X :=
  TopCat.ofHom ⟨_,proj_cont P⟩
def bundleMap (R : Representative n A) : DCat R ⟶ TotalCat A R.b.extra :=
  TopCat.ofHom (Thom.pullbackTotal _ R.f)
def baseMap (R : Representative n A) : DCat R ⟶ space R.M :=
  TopCat.ofHom ⟨_,proj_cont ((stabilized A R.b.extra).pullback R.f)⟩

theorem square (R : Representative n A) :
    bundleMap R ≫ projection (X := X) (stabilized A R.b.extra) =
      baseMap R ≫ TopCat.ofHom R.f := rfl

def puncture (R : Representative n A) : Set (DCat R) :=
  bundleMap R ⁻¹' away A R.b.extra

def complement (R : Representative n A) : Set (SCat R.b.ambient) :=
  (Set.range (fun x => OnePoint.some (R.b.emb x)))ᶜ

def intoTube (R : Representative n A) {r : ℝ} (hr : IsOpenEmbedding (tube R r)) :
    DCat R ⟶ SCat R.b.ambient := TopCat.ofHom ⟨_,OnePoint.continuous_coe.comp hr.continuous⟩

theorem tube_maps (R : Representative n A) {r : ℝ} (hr : IsOpenEmbedding (tube R r)) :
    Set.MapsTo (intoTube R hr) (puncture R) (complement R) := by
  intro z hz
  rintro ⟨x,e⟩
  have eq : ((stabilized A R.b.extra).pullback R.f).point x 0 = z :=
    hr.injective ((tube_zero R r x).trans (OnePoint.coe_injective e))
  subst z
  exact hz ⟨R.f x,rfl⟩

theorem collapse_maps (R : Representative n A) {r : ℝ} (hr : IsOpenEmbedding (tube R r)) :
    Set.MapsTo (raw R r) (complement R) (outside A R.b.extra) := by
  intro p hp
  rintro ⟨x,hx⟩
  cases p using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty _ hx
  | coe y =>
    by_cases hy : y ∈ Set.range (tube R r)
    · obtain ⟨z,rfl⟩ := hy
      rw [raw_inside R hr] at hx
      obtain ⟨a,⟨⟨w,h⟩,v⟩⟩ := z
      subst a
      have hv : (stabilized A R.b.extra).point x 0 =
          (stabilized A R.b.extra).point (R.f w) v := OnePoint.coe_injective hx
      have e : x = R.f w := congrArg (stabilized A R.b.extra).proj hv
      subst x
      have ev : v = 0 := by
        have k := congrArg (fun p => (stabilized A R.b.extra).vector p = 0) hv
        exact k.mp rfl
      subst v
      exact hp ⟨w,congrArg OnePoint.some (tube_zero R r w).symm⟩
    · rw [raw_outside R hy] at hx
      exact OnePoint.coe_ne_infty _ hx

theorem incl_maps (A : Oriented X) (j : ℕ) :
    Set.MapsTo (incl A j) (away A j) (outside A j) := by
  intro z hz
  rintro ⟨x,h⟩
  exact hz ⟨x,OnePoint.coe_injective h⟩

theorem push_cast {d e : ℕ} (h : d = e) (f : X ⟶ Y) (v : Chains ℤ X d) :
    (show Chains ℤ Y e from h ▸ push f d v) = push f e (h ▸ v) := by subst e; rfl

def relativeSphere (R : Representative n A)
    (c : cycles (X := SCat R.b.ambient) {∞} R.b.ambient) :
    cycles (X := SCat R.b.ambient) (complement R) R.b.ambient :=
  send (𝟙 _) (by
    rintro _ rfl ⟨x,h⟩
    exact OnePoint.coe_ne_infty _ h) c

theorem relativeSphere_val (R : Representative n A)
    (c : cycles (X := SCat R.b.ambient) {∞} R.b.ambient) :
    (relativeSphere R c).val = c.val :=
  congrArg (fun m => m.f R.b.ambient c.val)
    (P202.SingularChains.chainMap_id ℤ ℤ (SCat R.b.ambient))

/-- Local orientation calculation on the pullback, before any push to X. -/
def LocalImage (R : Representative n A) {r : ℝ} (hr : IsOpenEmbedding (tube R r))
    (h : R.b.ambient = k+n) (c : cycles (X := SCat R.b.ambient) {∞} R.b.ambient)
    (a : P202Specs.CupProduct.Cochain ℤ (TotalCat A R.b.extra) k) : Prop :=
  ∃ (z : cycles (X := DCat R) (puncture R) R.b.ambient)
    (b : cycles (X := space R.M) (bd R.M) n),
      cls (relativeSphere R c) = cls (send (intoTube R hr) (tube_maps R hr) z) ∧
      b.val = push (baseMap R) n
        (integerCap k n (a.comp (push (bundleMap R) k)) (h ▸ z.val)) ∧ cls b = R.z

theorem formula_of_local [T2Space X] (R : Representative n A) (hR : bd R.M = ∅)
    {r : ℝ} (hr : IsOpenEmbedding (tube R r))
    (h : R.b.ambient = k+n) (c : cycles (X := SCat R.b.ambient) {∞} R.b.ambient)
    (a : P202Specs.CupProduct.Cochain ℤ (TotalCat A R.b.extra) k)
    (hl : LocalImage R hr h c a) :
    Formula R (stageOf R r (Collapse.continuous_collapse hr)) k h c a := by
  obtain ⟨z,b,he,hb,hz⟩ := hl
  let s := stageOf R r (Collapse.continuous_collapse hr)
  let f : SCat R.b.ambient ⟶ TCat A R.b.extra := TopCat.ofHom s.map
  let g := bundleMap R
  let p : TotalCat A R.b.extra ⟶ X := projection (stabilized A R.b.extra)
  have hf : Set.MapsTo f (complement R) (outside A R.b.extra) := collapse_maps R hr
  have hg : Set.MapsTo g (puncture R) (away A R.b.extra) := fun _ h => h
  have hm : Set.MapsTo (TopCat.ofHom R.f) (bd R.M) (∅ : Set X) := by
    rw [hR]
    exact Set.mapsTo_empty _ _
  let m := send (TopCat.ofHom R.f) hm b
  refine ⟨send f hf (relativeSphere R c),
    send f hf (send (intoTube R hr) (tube_maps R hr) z),send g hg z,b,m,m,p,
    ?_,?_,FixedFiberCap.send_eq f hf he,fun _ => rfl,?_,hz,rfl,rfl⟩
  · exact congrArg (push f R.b.ambient) (relativeSphere_val R c)
  · change push f _ (push (intoTube R hr) _ z.val) = push (incl A R.b.extra) _ (push g _ z.val)
    rw [push_comp,push_comp]
    have eq : intoTube R hr ≫ f = g ≫ incl A R.b.extra := by
      ext w
      exact raw_inside R hr w
    rw [eq]
  · change push (TopCat.ofHom R.f) n b.val =
      push p n (integerCap k n a (h ▸ push (bundleMap R) R.b.ambient z.val))
    let v : Chains ℤ (DCat R) (k+n) := h ▸ z.val
    let w := integerCap k n (a.comp (push g k)) v
    refine (congrArg (push (TopCat.ofHom R.f) n) hb).trans ?_
    refine (push_comp (baseMap R) (TopCat.ofHom R.f) w).trans ?_
    refine (push_comp g p w).symm.trans ?_
    apply congrArg (push p n)
    exact (cap_push g a v).symm.trans
      (congrArg (integerCap k n a) (push_cast h g z.val).symm)

open HomologicalComplex

/-! ### Excision for the embedded normal tube -/

theorem lift_relative (f : X ⟶ Y) (h : Set.MapsTo f D E)
    (hi : IsIso (homologyMap (relativeMap (chainFunctor ℤ ℤ)
      (show (⟨X,D⟩ : Pair) ⟶ (⟨Y,E⟩ : Pair) from ⟨f,h⟩)) n))
    (c : cycles E n) : ∃ b : cycles D n, cls c = cls (send f h b) := by
  let K := nonnegative ℤ ℤ ⟨X,D⟩
  let L := nonnegative ℤ ℤ ⟨Y,E⟩
  let g : (⟨X,D⟩ : Pair) ⟶ (⟨Y,E⟩ : Pair) := ⟨f,h⟩
  let m : K ⟶ L := relativeMap (chainFunctor ℤ ℤ) g
  have cyc {W : TopCat.{0}} (S : Set W) (k : ℕ) (v : Chains ℤ W k) :
      (nonnegative ℤ ℤ ⟨W,S⟩).d k (k-1) (Singular.π W S k v) = 0 ↔ v ∈ cycles S k := by
    cases k with
    | zero =>
      rw [(nonnegative ℤ ℤ ⟨W,S⟩).shape _ _ (by simp)]
      exact iff_of_true rfl Submodule.mem_top
    | succ i =>
      have e : Singular.diff W S i (Singular.π W S (i+1) v) =
          Singular.π W S i (boundary ℤ ℤ W i v) :=
        congrArg (fun m => m v) ((P202Specs.RelativeSingularChains.projection (chainFunctor ℤ ℤ) ⟨W,S⟩).comm (i+1) i)
      change Singular.diff W S i (Singular.π W S (i+1) v) = 0 ↔ _
      rw [e]
      rfl
  have hn : (ComplexShape.down ℕ).next n = n-1 := by cases n <;> simp
  let v := L.cyclesMk (Singular.π Y E n c.val) (n-1) hn ((cyc E n c.val).mpr c.property)
  have hep : Epi (homologyMap m n) := by change IsIso (homologyMap m n) at hi; infer_instance
  obtain ⟨Q,p,hp,x,hx,y,hy⟩ :=
    (epi_homologyMap_iff_up_to_refinements m (n+1) n (n-1) (by simp) hn).mp hep
      (L.iCycles n) (L.iCycles_d n (n-1))
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective p).mp hp v
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective
    ((P202Specs.RelativeSingularChains.projection (chainFunctor ℤ ℤ) ⟨X,D⟩).f n)).mp inferInstance (x a)
  have hz' : Singular.π X D n z = x a := hz
  have hzc : z ∈ cycles D n := by
    apply (cyc D n z).mp
    rw [hz']
    exact congrArg (fun m => m a) hx
  refine ⟨⟨z,hzc⟩,(Submodule.Quotient.eq _).mpr ⟨y a,?_⟩⟩
  have e : L.iCycles n (p a) = m.f n (x a) + L.d (n+1) n (y a) :=
    congrArg (fun k => k a) hy
  rw [ha,show L.iCycles n v = Singular.π Y E n c.val from L.i_cyclesMk _ _ _ _,← hz'] at e
  have en : m.f n (Singular.π X D n z) = Singular.π Y E n (push f n z) :=
    congrArg (fun k => k.f n z) (projection_map (chainFunctor ℤ ℤ) g)
  let w : Chains ℤ Y n := push f n z
  change L.d (n+1) n (y a) = Singular.π Y E n (c.val - w)
  rw [map_sub]
  exact (add_sub_cancel_left (m.f n (Singular.π X D n z)) (L.d (n+1) n (y a))).symm.trans (congrArg₂ (· - ·) e.symm en)

theorem excise_open (f : X ⟶ Y) (hf : IsOpenEmbedding f) (h : Set.MapsTo f D E)
    (reflects : ∀ x, f x ∈ E → x ∈ D) (ho : IsOpen E) (cover : (Set.range f)ᶜ ⊆ E)
    (c : cycles E n) : ∃ b : cycles D n, cls c = cls (send f h b) := by
  let data : P202Specs.Excision.Data :=
    ⟨⟨Y,E⟩, (Set.range f)ᶜ, cover, by
      change closure (Set.range f)ᶜ ⊆ interior E
      rw [hf.isOpen_range.isClosed_compl.closure_eq,ho.interior_eq]
      exact cover⟩
  let e : X ≃ₜ data.excised.space :=
    hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (compl_compl (Set.range f)).symm)
  let i : (⟨X,D⟩ : Pair) ≅ data.excised :=
    { hom := ⟨TopCat.ofHom ⟨e,e.continuous⟩,fun _ hx => h hx⟩
      inv := ⟨TopCat.ofHom ⟨e.symm,e.symm.continuous⟩,by
        intro y hy
        apply reflects
        change (e (e.symm y)).val ∈ E
        rw [e.apply_symm_apply]
        exact hy⟩
      hom_inv_id := PairMap.ext _ _ (by ext x; exact e.symm_apply_apply x)
      inv_hom_id := PairMap.ext _ _ (by ext y; exact e.apply_symm_apply y) }
  let F := relativeFunctor (chainFunctor ℤ ℤ) ⋙ homologyFunctor _ _ n
  have : IsIso (F.map data.inclusion) := P202.Excision.isomorphism ℤ data n
  apply lift_relative
  change IsIso (F.map (i.hom ≫ data.inclusion))
  rw [F.map_comp]
  exact IsIso.comp_isIso' (F.mapIso i).isIso_hom this

theorem excise_tube (R : Representative n A) {r : ℝ} (hr : IsOpenEmbedding (tube R r))
    (c : cycles (X := SCat R.b.ambient) {∞} R.b.ambient) :
    ∃ z : cycles (X := DCat R) (puncture R) R.b.ambient,
      cls (relativeSphere R c) = cls (send (intoTube R hr) (tube_maps R hr) z) := by
  have := R.compact
  refine excise_open (intoTube R hr) (OnePoint.isOpenEmbedding_coe.comp hr) (tube_maps R hr)
    ?_ ?_ ?_ _
  · intro z hz
    have h := collapse_maps R hr hz
    change raw R r ↑(tube R r z) ∈ outside A R.b.extra at h
    rw [raw_inside R hr] at h
    exact fun ⟨x,hx⟩ => h ⟨x,congrArg OnePoint.some hx⟩
  · exact (isCompact_range (OnePoint.continuous_coe.comp R.b.regular.2.1.continuous)).isClosed.isOpen_compl
  · rintro y hy ⟨x,rfl⟩
    exact hy ⟨_,congrArg OnePoint.some (tube_zero R r x)⟩

open P202.Cellular
def SphereCycles : Prop := ∀ d, ∃ c, PositiveSphere (d := d) c

end IndexGeometry.TOP08.FixedCollapse

open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped OnePoint Classical Simplicial
open CategoryTheory P202Specs.Topology P202Specs.SingularChains
namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Transport Topology PDSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {n k : ℕ} {X Y Z : TopCat.{0}} {A : Oriented X}
open LocalSpec P202Specs.RelativeSingularChains
set_option backward.defeqAttrib.useBackward true
/-! ### The oriented sphere cycle via radial compression -/

theorem single_cycle {D : Set X} (s : Simplex X (n+1))
    (h : ∀ i, inside D (face i s)) : Finsupp.single s 1 ∈ cycles D (n+1) := by
  change Singular.π X D n (boundary ℤ ℤ X n (Finsupp.single s 1)) = 0
  rw [P202.SingularChains.boundary_single,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  let t := (simplexEquiv (TopCat.of D) n).symm
    ⟨fun x => ⟨simplexEquiv X n (face i s) x,h i x⟩,
      (simplexEquiv X n (face i s)).continuous.subtype_mk _⟩
  have he : push (inclusion D) n (Finsupp.single t 1) = Finsupp.single (face i s) 1 := by
    rw [push_single]
    congr 1
  rw [map_zsmul,← he]
  have hz := CategoryTheory.Limits.cokernel.condition
    (P202Specs.RelativeSingularChains.inclusion (chainFunctor ℤ ℤ) ⟨X,D⟩)
  have hz' : Singular.π X D n (push (inclusion D) n (Finsupp.single t 1)) = 0 :=
    congrArg (fun m => m.f n (Finsupp.single t 1)) hz
  rw [hz']
  exact zsmul_zero _

abbrev Delta (d : ℕ) := Convexity.StdSimplex ℝ (Fin (d+1))

theorem center_ne (i : Fin (n+2)) (x : Delta n) :
    center (n+1) (faceInclusion i x) ≠ 0 := by
  apply FixedFiberCap.rim_ne_zero
  refine ⟨i,?_⟩
  rw [P202.SingularChains.faceInclusion_weights]
  exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j,h⟩ => Fin.succAbove_ne i j h)

def normRadius (d : ℕ) : Collapse.Radius (V d) where
  ρ := norm
  cont := continuous_norm
  nn := norm_nonneg
  scale a ha x := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]

def puncturedSphere (d : ℕ) : Set (SCat d) := {OnePoint.some (0 : V d)}ᶜ

theorem pinch (d : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ (q : SCat d ⟶ SCat d) (H : TopCat.Homotopy (𝟙 _) q),
      (∀ t, ∀ x ∈ puncturedSphere d, H (t,x) ∈ puncturedSphere d) ∧
      ∀ y : V d, r ≤ ‖y‖ → q ↑y = ∞ := by
  let b := Collapse.shrink (normRadius d) r⁻¹
  have hb : IsOpenEmbedding (fun z : Time × V d => (z.1,b z.1 z.2)) :=
    Collapse.shrinking (normRadius d) (inv_nonneg.mpr hr.le)
  have hc := Collapse.familyContinuous b hb
  let q : SCat d ⟶ SCat d := TopCat.ofHom ⟨CollapseSpec.collapse (b 1),
    hc.comp (continuous_const.prodMk continuous_id)⟩
  have h0 (y : Sphere d) : CollapseSpec.family b (0,y) = y := by
    have eq : b 0 = id := by funext x; simp [b,Collapse.shrink]
    unfold CollapseSpec.family
    rw [eq]
    cases y using OnePoint.rec with
    | infty => rfl
    | coe v => exact Collapse.inside Function.injective_id v
  refine ⟨q,⟨⟨_,hc⟩,h0,fun _ => rfl⟩,?_,?_⟩
  · intro t x hx
    change CollapseSpec.collapse (b t) x ≠ OnePoint.some (0 : V d)
    cases x using OnePoint.rec with
    | infty => exact OnePoint.infty_ne_coe _
    | coe y =>
      intro e
      have hy := (Collapse.finite_iff (Collapse.openSlice b hb t).injective y 0).mp e
      have hz : b t 0 = 0 := by simp [b,Collapse.shrink]
      exact hx (congrArg OnePoint.some (hy.symm.trans hz))
  intro y hy
  apply Collapse.outside (e := b 1) (y := y)
  rintro ⟨z,rfl⟩
  change r ≤ ‖(1 + (1:ℝ) * r⁻¹ * ‖z‖)⁻¹ • z‖ at hy
  have hp : 0 < 1 + r⁻¹ * ‖z‖ := by positivity
  rw [one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div,
    le_div_iff₀ hp,mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at hy
  exact (lt_add_of_pos_left _ hr).not_ge hy

def central (d : ℕ) : Simplex (SCat d) d :=
  (simplexEquiv _ _).symm ⟨_,OnePoint.continuous_coe.comp (FixedFiberCap.center_continuous d)⟩

theorem central_eval (d : ℕ) (x : Delta d) :
    simplexEquiv _ _ (central d) x = OnePoint.some (center d x) := by
  rw [central,Equiv.apply_symm_apply]
  rfl

private theorem bound {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (f : Z → ℝ) (cf : Continuous f) (pos : ∀ z, 0 < f z) :
    ∃ r, 0 < r ∧ ∀ z, r ≤ f z := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cf.continuousOn
  exact ⟨f p,pos p,fun z => hp (Set.mem_univ z)⟩

theorem face_radius (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i : Fin (n+2)) (x : Delta n), r ≤ ‖center (n+1) (faceInclusion i x)‖ := by
  let f := fun p : Fin (n+2) × Delta n => ‖center (n+1) (faceInclusion p.1 p.2)‖
  have cf : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    exact fun i => ((FixedFiberCap.center_continuous (n+1)).comp (faceInclusion i).continuous).norm
  have : Nonempty (Fin (n+2) × Delta n) := ⟨(0,Convexity.StdSimplex.single 0)⟩
  obtain ⟨r,hr,h⟩ := bound f cf (fun p => norm_pos_iff.mpr (center_ne p.1 p.2))
  exact ⟨r,hr,fun i x => h (i,x)⟩

theorem sphereCycles : SphereCycles := by
  intro d
  cases d with
  | zero =>
    let c := Finsupp.single (central 0) (1 : ℤ)
    exact ⟨⟨c,Submodule.mem_top⟩,⟨c,Submodule.mem_top⟩,⟨c,Submodule.mem_top⟩,
      central 0,central_eval 0,rfl,rfl,rfl⟩
  | succ d =>
    let D := puncturedSphere (d+1)
    let s := central (d+1)
    have fs (i : Fin (d+2)) (x : Delta d) : simplexEquiv _ _ (face i s) x =
        OnePoint.some (center (d+1) (faceInclusion i x)) := by
      rw [P202.SingularChains.simplexEquiv_face]
      exact central_eval _ _
    have hs (i : Fin (d+2)) : inside D (face i s) := by
      intro x
      rw [fs]
      exact fun h => center_ne i x (OnePoint.coe_injective h)
    let b : cycles D (d+1) := ⟨_,single_cycle s hs⟩
    obtain ⟨r,hr,small⟩ := face_radius d
    obtain ⟨q,H,hH,hq⟩ := pinch (d+1) r hr
    have maps : Set.MapsTo q D D := by
      intro x hx
      simpa using hH 1 x hx
    let a := send q maps b
    have ha : a.val ∈ cycles (X := SCat (d+1)) {∞} (d+1) := by
      change push q (d+1) (Finsupp.single s 1) ∈ _
      rw [push_single]
      apply single_cycle
      intro i x
      change q (simplexEquiv _ _ (face i s) x) = ∞
      rw [fs]
      exact hq _ (small i x)
    have eq : send (𝟙 _) (Set.mapsTo_id (s := D)) b = b :=
      Subtype.ext (congrArg (fun m => m.f (d+1) b.val)
        (P202.SingularChains.chainMap_id ℤ ℤ (SCat (d+1))))
    refine ⟨⟨a.val,ha⟩,a,b,s,central_eval _,rfl,rfl,?_⟩
    exact (FixedFiberCap.homotopy_class (f := 𝟙 (SCat (d+1)))
      (Set.mapsTo_id D) maps H hH b).symm.trans (congrArg cls eq)

/-- Excise the actual normal tube, apply the oriented front-cap calculation
on the pullback, then use naturality to project to the fixed base. -/
theorem image : imageType := by
  intro X _ fin A n R s hs
  obtain ⟨r,hpos,hr,hd,hj,hm⟩ := hs
  obtain ⟨k,hk,hsize,h⟩ := rank_at_stage s
  refine ⟨k,hk,hsize,h,sphereCycles s.d,FixedThomCycles.exists_cocycle fin A _ _ hsize,?_⟩
  have eq := eq_stageOf R.val s (Collapse.continuous_collapse hr) hd hj hm
  subst s
  intro c a hc ha
  obtain ⟨z,he⟩ := excise_tube R.val hr c
  obtain ⟨b,hb,hz⟩ := FixedFiberCap.local_cap fin R.val R.property r hpos hr hk hsize h
    (bundleMap R.val) (baseMap R.val) (intoTube R.val hr)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) c a hc ha z
    (relativeSphere R.val c) (send (intoTube R.val hr) (tube_maps R.val hr) z) rfl rfl he
  exact formula_of_local R.val R.property hr h c a ⟨z,b,he,hb,hz⟩

end IndexGeometry.TOP08.FixedCollapse

open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped OnePoint Classical Simplicial
open CategoryTheory P202Specs.Topology P202Specs.SingularChains
namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Transport Topology PDSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n k : ℕ} {X Y Z : TopCat.{0}} {A : Oriented X}
variable {B : Oriented X} {R : Representative n B} {T : Trace n A} {t : ℝ}

theorem point_heq {j l : ℕ} (h : j = l) {x y : X} (e : x = y)
    {v : (stabilized A j).Fiber x} {w : (stabilized A l).Fiber y} (hv : HEq v w) :
    HEq (OnePoint.some ((stabilized A j).point x v))
      (OnePoint.some ((stabilized A l).point y w)) := by
  subst l y
  rw [eq_of_heq hv]

theorem attach_change {l j p : ℕ} (e : l+p = j) (x : X) (v : B.bundle.Fiber x)
    (a : V l) (c : V p) :
    changeStage (B := B) e (OnePoint.some (attach B l p
      ((stabilized B l).point x (block B l x (v,a))) c)) =
    OnePoint.some ((stabilized B j).point x (block B j x (v,resize e (Fin.append a c)))) := by
  subst j
  let g (w : B.bundle.Fiber x × V l) :=
    OnePoint.some ((stabilized B (l+p)).point x (block B (l+p) x (w.1,Fin.append w.2 c)))
  exact congrArg g ((block B l x).symm_apply_apply (v,a))

/-- Geometric condition at an end. The first block of the normal vector
is compressed by the prescribed radius and the new coordinates are free. -/
def EndGeometry (C : Collar T R t) (r : ℝ) (b : TraceDomain T → Time × V T.d) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ C.width ∧
    (∀ z : TraceDomain T, |(b z).1.val - t| < ε →
      (((stabilized A T.j).pullback T.label).proj z).val.1 = (b z).1.val) ∧
    ∀ (h : Time), |h.val - t| < ε → ∀ (x : R.M) (w : T.W),
      w.val = (h.val,resize C.spatial (Fin.append (R.b.emb x) (0 : V C.pad))) →
      ∀ (u : (stabilized A T.j).Fiber (T.label w))
        (v : V R.b.ambient) (a : V C.pad),
        T.lift w u = (0,resize C.spatial (Fin.append v a)) →
        b (((stabilized A T.j).pullback T.label).point w u) =
          (h,resize C.spatial (Fin.append (R.b.emb x + (1+r*‖v‖)⁻¹ • v) a))

theorem end_point (C : Collar T R t) (r : ℝ) (b : TraceDomain T → Time × V T.d)
    (h : Time) (hh : |h.val - t| < C.width)
    (act : ∀ (x : R.M) (w : T.W),
      w.val = (h.val,resize C.spatial (Fin.append (R.b.emb x) (0 : V C.pad))) →
      ∀ (u : (stabilized A T.j).Fiber (T.label w)) (v : V R.b.ambient) (a : V C.pad),
        T.lift w u = (0,resize C.spatial (Fin.append v a)) →
        b (((stabilized A T.j).pullback T.label).point w u) =
          (h,resize C.spatial (Fin.append (R.b.emb x + (1+r*‖v‖)⁻¹ • v) a)))
    (z : Domain R) (a : V C.pad) :
    ∃ w : TraceDomain T, b w = (h,resize C.spatial (Fin.append (tube R r z) a)) ∧
      HEq (OnePoint.some (Thom.pullbackTotal (stabilized A T.j) T.label w))
        (endAction C.transport (changeStage C.endStage (OnePoint.some
          (attach B R.b.extra C.pad (Thom.pullbackTotal (stabilized B R.b.extra) R.f z) a)))) := by
  let D := (stabilized B R.b.extra).pullback R.f
  obtain ⟨x,u,rfl⟩ : ∃ x v, z = D.point x v := ⟨_,_,(point_vector D z).symm⟩
  obtain ⟨⟨v,p⟩,rfl⟩ := (block B R.b.extra (R.f x)).surjective u
  obtain ⟨w,hw,hl,_,he⟩ := C.product h.val h.property hh x
  obtain ⟨u,hu,ht⟩ := he v p a
  refine ⟨_,act x w hw u _ a ht,?_⟩
  change HEq (OnePoint.some ((stabilized A T.j).point (T.label w) u))
    (endAction C.transport (changeStage C.endStage (OnePoint.some (attach B R.b.extra C.pad
      ((stabilized B R.b.extra).point (R.f x) (block B R.b.extra (R.f x) (v,p))) a))))
  rw [attach_change]
  exact point_heq C.sourceStage.symm hl hu

theorem end_coordinates (e : StableIso A B) {j l p : ℕ} (hs : e.left = j) (he : l+p = e.right)
    {x y : X} (h : x = y) (u : (stabilized A j).Fiber x) :
    ∃ (v : B.bundle.Fiber y) (a : V l) (c : V p),
      HEq u (e.iso.inv.linear y
        (block B e.right y (v,resize he (Fin.append a c)))) := by
  subst y j
  obtain ⟨⟨v,z⟩,hz⟩ := (block B e.right x).surjective (e.iso.hom.linear x u)
  obtain ⟨a,c,hac⟩ := cover_pad he z
  refine ⟨v,a,c,?_⟩
  rw [hac,hz,e.iso.left]

theorem end_full (C : Collar T R t) (h : Time) (hh : |h.val - t| < C.width)
    (w : T.W) (hw : w.val.1 = h.val) (u : (stabilized A T.j).Fiber (T.label w)) :
    ∃ (x : R.M) (v : (stabilized B R.b.extra).Fiber (R.f x)) (a : V C.pad),
      w.val = (h.val,resize C.spatial (Fin.append (R.b.emb x) (0 : V C.pad))) ∧
      T.lift w u = (0,resize C.spatial (Fin.append ((R.b.iso x).symm v).val a)) := by
  obtain ⟨x,hx⟩ := C.full w (by rwa [hw])
  have eq : w.val = (h.val,resize C.spatial (Fin.append (R.b.emb x) (0 : V C.pad))) :=
    Prod.ext hw hx
  obtain ⟨z,hz,hl,_,he⟩ := C.product h.val h.property hh x
  have e : z = w := Subtype.ext (hz.trans eq.symm)
  subst z
  obtain ⟨v,a,c,hu⟩ := end_coordinates C.transport C.sourceStage C.endStage hl u
  obtain ⟨q,hq,hv⟩ := he v a c
  exact ⟨x,_,c,eq,(congrArg (T.lift w) (eq_of_heq (hu.trans hq.symm))).trans hv⟩

theorem resize_first {d p e : ℕ} (h : d+p = e) {x y : V d} {a b : V p}
    (hx : resize h (Fin.append x a) = resize h (Fin.append y b)) : x = y := by
  subst e
  exact congrArg Prod.fst ((Fin.appendHomeomorph (X := ℝ) d p).injective
    (a₁ := (x,a)) (a₂ := (y,b)) hx)

theorem product_of_geometry (C : Collar T R t) {r : ℝ} {b : TraceDomain T → Time × V T.d}
    (hb : EndGeometry C r b) : ProductEnd C r b := by
  obtain ⟨ε,hp,hw,hs,ha⟩ := hb
  refine ⟨ε,hp,?_⟩
  intro u hu y a
  have he := hu.trans_le hw
  constructor
  · rintro ⟨z,hz⟩
    let D := (stabilized A T.j).pullback T.label
    obtain ⟨w,v,rfl⟩ : ∃ w v, z = D.point w v := ⟨_,_,(point_vector D z).symm⟩
    have ht := hs (D.point w v) (by rw [hz]; exact hu)
    rw [hz] at ht
    obtain ⟨x,v',a',hx,hl⟩ := end_full C u he w ht v
    have eq := (ha u hu x w hx v _ a' hl).symm.trans hz
    exact ⟨((stabilized B R.b.extra).pullback R.f).point x v',
      resize_first C.spatial (a := a') (b := a) (congrArg Prod.snd eq)⟩
  · rintro z rfl
    exact end_point C r b u he (ha u hu) z a

end IndexGeometry.TOP08.FixedCollapse
end

noncomputable section

namespace IndexGeometry.TOP08.FixedCollapse
open Topology Filter
open scoped ContDiff
set_option maxHeartbeats 800000
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def normalEquations (B : E →L[ℝ] E →L[ℝ] ℝ) (g : D → E) (z : D × E) :
    (D →L[ℝ] ℝ) × E :=
  ((B.flip z.2).comp (fderiv ℝ g z.1), g z.1 + z.2)

theorem normalEquations_local (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, B v v = 0 → v = 0)
    {g : D → E} (hg : ContDiffAt ℝ ∞ g 0) (hi : Function.Injective (fderiv ℝ g 0)) :
    ∃ e : OpenPartialHomeomorph (D × E) ((D →L[ℝ] ℝ) × E),
      (e : _ → _) = normalEquations B g ∧ (0,0) ∈ e.source ∧
      ContDiffAt ℝ 1 e.symm (0,g 0) := by
  let a : D × E := (0,0)
  let L := fderiv ℝ g 0
  let P : D × E →L[ℝ] D := .fst ..
  let Q : D × E →L[ℝ] E := .snd ..
  let H := (ContinuousLinearMap.compL ℝ D E ℝ).flip
  let K (z : D × E) := ((H (fderiv ℝ g z.1)).comp B.flip)
  have hk : ContDiffAt ℝ 1 K a :=
    ((H.contDiff.contDiffAt.comp a ((hg.fderiv_right (m := 1) (by simp)).comp a
      contDiffAt_fst))).clm_comp contDiffAt_const
  have hg' : ContDiffAt ℝ 1 g 0 := hg.of_le (by simp)
  have hf : ContDiffAt ℝ 1 (normalEquations B g) a :=
    (hk.clm_apply contDiffAt_snd).prodMk ((hg'.comp a contDiffAt_fst).add contDiffAt_snd)
  let J := ((K a).comp Q).prod ((L.comp P) + Q)
  have hj : HasFDerivAt (normalEquations B g) J a := by
    have h := (hk.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (Q.hasFDerivAt (x := a))
    rw [show Q a = 0 from rfl, map_zero, add_zero] at h
    exact h.prodMk ((((hg'.differentiableAt one_ne_zero).hasFDerivAt).comp a P.hasFDerivAt).add
      Q.hasFDerivAt)
  have inj : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    rintro ⟨x,v⟩ h
    have h₁ : (B.flip v).comp L = 0 := congrArg Prod.fst h
    have h₂ : L x + v = 0 := congrArg Prod.snd h
    have hv : v = 0 := by
      apply hB
      have hx : B (L x) v = 0 := DFunLike.congr_fun h₁ x
      rw [eq_neg_of_add_eq_zero_left h₂,map_neg,neg_apply,neg_eq_zero] at hx
      exact hx
    rw [hv, add_zero] at h₂
    exact Prod.ext (hi (h₂.trans (map_zero L).symm)) hv
  have fd : Module.finrank ℝ D = Module.finrank ℝ (D →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := D) (F' := ℝ)).finrank_eq]
    simp
  have sur : Function.Surjective J := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := J.toLinearMap) (by rw [Module.finrank_prod,Module.finrank_prod,fd])).mp inj
  let l := ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have he : HasFDerivAt (normalEquations B g) (l : _ →L[ℝ] _) a := hj
  refine ⟨hf.toOpenPartialHomeomorph _ he one_ne_zero,rfl,
    hf.mem_toOpenPartialHomeomorph_source he one_ne_zero,?_⟩
  have eq : normalEquations B g a = (0,g 0) := by simp [normalEquations,a]
  rw [← eq]
  exact hf.to_localInverse he one_ne_zero

omit [FiniteDimensional ℝ E] in
/-- A parametrization detects the whole tangent space when it has a differentiable
coordinate inverse on the subset and all the given tangents have full dimension. -/
theorem chart_tangent {g : D → E} {ψ : E → D} {S : Set E} {q : E}
    (hc : ∀ᶠ y in 𝓝 q, y ∈ S → g (ψ y) = y)
    (hg : DifferentiableAt ℝ g (ψ q)) (hp : DifferentiableAt ℝ ψ q)
    {k : D → E} (hk : DifferentiableAt ℝ k 0) (hkq : k 0 = q)
    (hki : Function.Injective (fderiv ℝ k 0)) (hks : ∀ᶠ x in 𝓝 0, k x ∈ S) :
    LinearMap.range (fderiv ℝ k 0).toLinearMap =
      LinearMap.range (fderiv ℝ g (ψ q)).toLinearMap := by
  subst q
  have eq : g ∘ (ψ ∘ k) =ᶠ[𝓝 0] k := by
    filter_upwards [hk.continuousAt.eventually hc,hks] with x hx h using hx h
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← eq.fderiv_eq (𝕜 := ℝ), fderiv_comp (f := ψ ∘ k) 0 hg (hp.comp 0 hk)]
    rintro _ ⟨v,rfl⟩
    exact ⟨fderiv ℝ (ψ ∘ k) 0 v,rfl⟩
  · rw [LinearMap.finrank_range_of_inj hki]
    exact LinearMap.finrank_range_le _

omit [NormedSpace ℝ D] [FiniteDimensional ℝ D] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem chart_recover {g : D → E} {ψ : E → D} {S : Set E} {U : Set D}
    (hu : U ∈ 𝓝 0) (he : IsEmbedding (U.domRestrict g))
    (hs : ∀ᶠ y in 𝓝 (g 0), y ∈ S → y ∈ g '' U)
    (hl : ∀ᶠ x in 𝓝 0, ψ (g x) = x) :
    ∀ᶠ y in 𝓝 (g 0), y ∈ S → g (ψ y) = y := by
  let u : U := ⟨0,mem_of_mem_nhds hu⟩
  have hh : {y | g (ψ y) = y} ∈ 𝓝[Set.range (U.domRestrict g)] (U.domRestrict g u) := by
    rw [← he.map_nhds_eq]
    change ∀ᶠ x in 𝓝 u, g (ψ (g x.val)) = g x.val
    exact ((continuous_subtype_val.tendsto u).eventually hl).mono fun x hx => congrArg g hx
  obtain ⟨O,hO,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hh
  filter_upwards [hs,hO] with y hy yo ys
  obtain ⟨x,hx,rfl⟩ := hy ys
  exact h ⟨yo,⟨⟨x,hx⟩,rfl⟩⟩

/-- An inverse for addition near a point of the zero section. The base and
normal incidence are subsets with ambient topology. -/
def NormalInverse (N : Set (E × E)) (p : E) : Prop :=
  ∃ r : E → E × E, r p = (p,0) ∧
    (∀ᶠ y in 𝓝 p, ContinuousAt r y ∧ r y ∈ N ∧ (r y).1 + (r y).2 = y) ∧
    ∀ᶠ z in 𝓝 (p,(0 : E)), z ∈ N → r (z.1 + z.2) = z

theorem normalInverse_of_patch (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, B v v = 0 → v = 0)
    {S : Set E} {N : Set (E × E)} (base : ∀ z ∈ N, z.1 ∈ S)
    {g : D → E} {U : Set D} (hu : U ∈ 𝓝 0) (he : IsEmbedding (U.domRestrict g))
    (hg : ContDiffAt ℝ ∞ g 0) (hi : Function.Injective (fderiv ℝ g 0))
    (hs : ∀ᶠ y in 𝓝 (g 0), y ∈ S → y ∈ g '' U)
    (hm : ∀ᶠ x in 𝓝 0, g x ∈ S)
    (ht : ∀ᶠ y in 𝓝 (g 0), y ∈ S → ∃ k : D → E, DifferentiableAt ℝ k 0 ∧
      k 0 = y ∧ Function.Injective (fderiv ℝ k 0) ∧ (∀ᶠ x in 𝓝 0, k x ∈ S) ∧
      ∀ v, (y,v) ∈ N ↔ ∀ a ∈ LinearMap.range (fderiv ℝ k 0).toLinearMap, B a v = 0) :
    NormalInverse N (g 0) := by
  obtain ⟨e,ef,es,ed⟩ := normalEquations_local B hB hg hi
  let b (y : E) := ((0 : D →L[ℝ] ℝ),y)
  let u (y : E) := e.symm (b y)
  let ψ (y : E) := (u y).1
  let r (y : E) := (g (ψ y),(u y).2)
  have eq (x : D) : e (x,0) = b (g x) := by simp [ef,normalEquations,b]
  have left (x : D) (h : (x,(0 : E)) ∈ e.source) : u (g x) = (x,0) := by
    unfold u
    rw [← eq,e.left_inv h]
  have zp : ψ (g 0) = 0 := congrArg Prod.fst (left 0 es)
  have dx : ContDiffAt ℝ 1 u (g 0) :=
    ed.comp (g 0) (contDiffAt_const.prodMk contDiffAt_id)
  have dp : ContDiffAt ℝ 1 ψ (g 0) := dx.fst
  have cp : Tendsto ψ (𝓝 (g 0)) (𝓝 0) := by
    have h := dp.continuousAt.tendsto
    rw [zp] at h
    exact h
  have sl : ∀ᶠ x in 𝓝 (0 : D), (x,(0 : E)) ∈ e.source :=
    (continuous_id.prodMk continuous_const).continuousAt (e.open_source.mem_nhds es)
  have hl : ∀ᶠ x in 𝓝 (0 : D), ψ (g x) = x :=
    sl.mono fun x hx => congrArg Prod.fst (left x hx)
  have recov := chart_recover hu he hs hl
  have dg := (hg.of_le (m := 1) (by simp)).eventually (by simp)
  have test : ∀ᶠ y in 𝓝 (g 0), y ∈ S → ∀ v,
      (y,v) ∈ N ↔ (B.flip v).comp (fderiv ℝ g (ψ y)) = 0 := by
    filter_upwards [ht,recov.eventually_nhds,cp.eventually dg,dp.eventually (by simp)]
      with y hy hr hd hd' hys v
    obtain ⟨k,hk,hky,hki,hks,hkv⟩ := hy hys
    rw [hkv,chart_tangent hr (hd.differentiableAt one_ne_zero)
      (hd'.differentiableAt one_ne_zero) hk hky hki hks]
    constructor
    · intro hv
      exact ContinuousLinearMap.ext fun x => hv _ ⟨x,rfl⟩
    · rintro hv _ ⟨x,rfl⟩
      exact DFunLike.congr_fun hv x
  have cg : Tendsto g (𝓝 0) (𝓝 (g 0)) := hg.continuousAt
  have rt : ∀ᶠ y in 𝓝 (g 0), b y ∈ e.target := by
    have h := e.map_source es
    rw [eq] at h
    exact (continuous_const.prodMk continuous_id).continuousAt (e.open_target.mem_nhds h)
  refine ⟨r,?_,?_,?_⟩
  · simp [r,zp,left 0 es]
  · filter_upwards [rt,cp.eventually hm,cp.eventually sl,(cg.comp cp).eventually test,
      cp.eventually dg,dx.eventually (by simp)] with y hy my sy ty gy uy
    have h : normalEquations B g (u y) = b y := by
      rw [← ef]
      exact e.right_inv hy
    have c : ContinuousAt r y := (gy.continuousAt.comp uy.continuousAt.fst).prodMk uy.continuousAt.snd
    refine ⟨c,(ty my _).mpr ?_,congrArg Prod.snd h⟩
    rw [Function.comp_apply,show ψ (g (ψ y)) = ψ y from (congrArg Prod.fst (left _ sy) : _ = (ψ y,(0 : E)).1)]
    exact congrArg Prod.fst h
  · have a : ContinuousAt (fun z : E × E => (ψ z.1,z.2)) (g 0,0) :=
      (dp.continuousAt.comp (f := Prod.fst) (x := (g 0,(0 : E))) continuousAt_fst).prodMk continuousAt_snd
    have so : ∀ᶠ z in 𝓝 (g 0,(0 : E)), (ψ z.1,z.2) ∈ e.source :=
      a (e.open_source.mem_nhds (by simpa [zp] using es))
    have ft : Tendsto Prod.fst (𝓝 (g 0,(0 : E))) (𝓝 (g 0)) := continuousAt_fst
    filter_upwards [so,ft.eventually recov,ft.eventually test] with z hz hq ht' zn
    have q := hq (base z zn)
    have p : e (ψ z.1,z.2) = b (z.1 + z.2) := by
      rw [ef]
      exact Prod.ext ((ht' (base z zn) _).mp zn) (congrArg (· + z.2) q)
    have uz : u (z.1 + z.2) = (ψ z.1,z.2) := by unfold u; rw [← p,e.left_inv hz]
    exact Prod.ext ((congrArg g (congrArg Prod.fst uz)).trans q) ((congrArg Prod.snd uz) : (u _).2 = (ψ z.1,z.2).2)

def normalOpen (N : Set (E × E)) (z : E × E) : Prop :=
  ∀ U ∈ 𝓝 z, (fun a : E × E => a.1 + a.2) '' (U ∩ N) ∈ 𝓝 (z.1 + z.2)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem normalOpen_near {N : Set (E × E)} {p : E} (h : NormalInverse N p) :
    ∀ᶠ z in 𝓝 (p,(0 : E)), z ∈ N → normalOpen N z := by
  obtain ⟨r,_,hr,hl⟩ := h
  have c : Tendsto (fun z : E × E => z.1 + z.2) (𝓝 (p,0)) (𝓝 p) := by
    simpa using! (continuous_fst.add continuous_snd).tendsto (p,(0 : E))
  filter_upwards [hl,c.eventually hr.eventually_nhds] with z hz he zn U hU
  have hU' : U ∈ 𝓝 (r (z.1 + z.2)) := by rw [hz zn]; exact hU
  filter_upwards [he,he.self_of_nhds.1 hU'] with y hy h
  exact ⟨r y,⟨h,hy.2.1⟩,hy.2.2⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem uniformNormal {N : Set (E × E)} {K : Set E} (hK : IsCompact K)
    (h : ∀ p ∈ K, NormalInverse N p) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ z ∈ N, z.1 ∈ K → ‖z.2‖ < ε → normalOpen N z) ∧
      Set.InjOn (fun z : E × E => z.1 + z.2) {z ∈ N | z.1 ∈ K ∧ ‖z.2‖ < ε} := by
  let a (x : (E × E) × E × E) := (x.1.1,x.2.1)
  let b (x : (E × E) × E × E) := (x.1.2,x.2.2)
  have ca : Continuous a := continuous_fst.fst.prodMk continuous_snd.fst
  have cb : Continuous b := continuous_fst.snd.prodMk continuous_snd.snd
  let s (z : E × E) := z.1 + z.2
  have cs : Continuous s := continuous_fst.add continuous_snd
  let P (x : (E × E) × E × E) := a x ∈ N → normalOpen N (a x) ∧
    (b x ∈ N → s (a x) = s (b x) → a x = b x)
  have sub : (K ×ˢ K) ×ˢ {(0 : E × E)} ⊆ {x | ∀ᶠ y in 𝓝 x, P y} := by
    rintro ⟨⟨p,q⟩,v⟩ ⟨⟨hp,hq⟩,hv⟩
    change v = 0 at hv
    subst v
    let x := ((p,q),(0 : E × E))
    have ho := (ca.tendsto x).eventually (normalOpen_near (h p hp))
    by_cases e : p = q
    · subst q
      obtain ⟨r,_,_,l⟩ := h p hp
      filter_upwards [ho,(ca.tendsto x).eventually l,(cb.tendsto x).eventually l]
        with y hy la lb ha
      exact ⟨hy ha,fun hb eq => (la ha).symm.trans ((congrArg r eq).trans (lb hb))⟩
    · have ne : s (a x) - s (b x) ≠ 0 := by simpa [a,b,s,x,sub_eq_zero]
      have cn : Continuous (fun y => s (a y) - s (b y)) := (cs.comp ca).sub (cs.comp cb)
      filter_upwards [ho,(cn.tendsto x).eventually_ne ne] with y hy hn ha
      exact ⟨hy ha,fun _ eq => (hn (sub_eq_zero.mpr eq)).elim⟩
  obtain ⟨U,V,_,hv,hu,hv₀,sub'⟩ := generalized_tube_lemma (hK.prod hK) isCompact_singleton
    isOpen_setOfPred_eventually_nhds sub
  obtain ⟨ε,hε,hvε⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hv₀ (Set.mem_singleton _)))
  have aux (z w : E × E) (hz : z.1 ∈ K) (hw : w.1 ∈ K) (hz' : ‖z.2‖ < ε)
      (hw' : ‖w.2‖ < ε) : P ((z.1,w.1),(z.2,w.2)) := by
    apply Filter.Eventually.self_of_nhds
    apply sub'
    refine ⟨hu ⟨hz,hw⟩,hvε ?_⟩
    simpa [Metric.mem_ball,dist_zero_right,Prod.norm_def] using And.intro hz' hw'
  exact ⟨ε,hε,fun z hn hz hz' => (aux z z hz hz hz' hz' hn).1,
    fun z hz w hw => (aux z w hz.2.1 hw.2.1 hz.2.2 hw.2.2 hz.1).2 hw.1⟩
end IndexGeometry.TOP08.FixedCollapse

namespace IndexGeometry.TOP08.FixedCollapse
open Topology Filter
set_option maxHeartbeats 800000
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]

theorem continuousLeftInverse (L : W → D →ₗ[ℝ] E)
    (hc : Continuous (fun z : W × D => L z.1 z.2)) (w : W)
    (hi : Function.Injective (L w)) :
    ∃ R : W → E →L[ℝ] D, ContinuousAt R w ∧ ∀ᶠ y in 𝓝 w, ∀ v, R y (L y v) = v := by
  let M (y : W) := (L y).toContinuousLinearMap
  have cm : Continuous M := by
    rw [← continuousOn_univ,continuousOn_clm_apply]
    exact fun v => (hc.comp (continuous_id.prodMk (continuous_const (y := v)))).continuousOn
  obtain ⟨l,hl⟩ := (L w).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let A := l.toContinuousLinearMap
  let K (y : W) := A.comp (M y)
  have ck : Continuous K := continuous_const.clm_comp cm
  have hw : (K w).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ D, ContinuousLinearMap.ext fun x => ?_⟩
    exact (DFunLike.congr_fun hl x).symm
  have ci := (hw.contDiffAt_map_inverse (n := 1)).continuousAt.comp (ck.continuousAt (x := w))
  refine ⟨fun y => (K y).inverse.comp A,ci.clm_comp continuousAt_const,?_⟩
  filter_upwards [ck.continuousAt (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hw)]
    with y hy v
  change (K y).inverse (K y v) = v
  obtain ⟨e,he⟩ := hy
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply v

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem embedding_of_recovery (p : Z → W) (v : Z → E) (cp : Continuous p) (cv : Continuous v)
    (inj : Function.Injective fun z => (p z,v z))
    (localRec : ∀ z : Z, ∃ (U : Set W) (_ : IsOpen U) (hz : p z ∈ U)
      (r : U × E → Z), ContinuousAt r (⟨p z,hz⟩,v z) ∧
      ∀ᶠ w in 𝓝 (⟨p z,hz⟩ : U), ∀ y : Z, p y = w.val → r (w,v y) = y) :
    IsEmbedding (fun z => (p z,v z)) := by
  refine ⟨isInducing_iff_nhds.mpr fun z => le_antisymm
    (tendsto_iff_comap.mp ((cp.prodMk cv).tendsto z)) ?_,inj⟩
  obtain ⟨U,ho,hz,r,cr,hr⟩ := localRec z
  intro s hs
  let a : U × E := (⟨p z,hz⟩,v z)
  let f : U × E → W × E := fun x => (x.1.val,x.2)
  have ef : IsOpenEmbedding f := ho.isOpenEmbedding_subtypeVal.prodMap .id
  have h : ∀ᶠ x in 𝓝 a, r x ∈ s ∧ ∀ y, p y = x.1.val → r (x.1,v y) = y := by
    have hh : s ∈ 𝓝 (r a) := by rw [show r a = z from hr.self_of_nhds z rfl]; exact hs
    exact Filter.Eventually.and (show ∀ᶠ x in 𝓝 a, r x ∈ s from cr hh) ((continuous_fst.tendsto a).eventually hr)
  apply mem_comap.mpr
  refine ⟨_,ef.isOpenMap.image_mem_nhds h,?_⟩
  rintro y ⟨x,⟨hx,hx'⟩,eq⟩
  have h₁ : p y = x.1.val := (congrArg Prod.fst eq).symm
  have h₂ : v y = x.2 := (congrArg Prod.snd eq).symm
  have hy := hx' y h₁
  rw [h₂] at hy
  exact (show r x = y from hy) ▸ hx

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem normalAddition_open {N : Set (E × E)} {K : Set E} {ε : ℝ}
    (ho : ∀ z ∈ N, z.1 ∈ K → ‖z.2‖ < ε → normalOpen N z)
    (hi : Set.InjOn (fun z : E × E => z.1 + z.2) {z ∈ N | z.1 ∈ K ∧ ‖z.2‖ < ε})
    (f : Z → N) (hf : IsOpenEmbedding f) (hK : ∀ z, (f z).val.1 ∈ K)
    (hε : ∀ z, ‖(f z).val.2‖ < ε) :
    IsOpenEmbedding (fun z => (f z).val.1 + (f z).val.2) := by
  have c := continuous_subtype_val.comp hf.continuous
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (c.fst.add c.snd)
    (fun x y e => hf.injective (Subtype.ext (hi ⟨(f x).property,hK x,hε x⟩
      ⟨(f y).property,hK y,hε y⟩ e))) ?_
  intro U hu
  obtain ⟨V,hv,eq⟩ := isOpen_induced_iff.mp (hf.isOpenMap U hu)
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hm : (f x).val ∈ V := show f x ∈ Subtype.val ⁻¹' V by rw [eq]; exact ⟨x,hx,rfl⟩
  apply mem_of_superset (ho _ (f x).property (hK x) (hε x) V (hv.mem_nhds hm))
  rintro _ ⟨z,⟨hz,hn⟩,rfl⟩
  have hz' : (⟨z,hn⟩ : N) ∈ f '' U := eq ▸ (show (⟨z,hn⟩ : N) ∈ Subtype.val ⁻¹' V from hz)
  obtain ⟨y,hy,ey⟩ := hz'
  exact ⟨y,hy,by dsimp only; rw [ey]⟩
end IndexGeometry.TOP08.FixedCollapse

namespace IndexGeometry.TOP08.FixedCollapse
open IndexGeometry.TOP05 Transport Topology Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type} [TopologicalSpace W]

theorem embeddingLift (P : PlaneBundle ℝ W) (L : ∀ w, P.Fiber w →ₗ[ℝ] E)
    (hi : ∀ w, Function.Injective (L w))
    (hc : Continuous (fun z : P.Total => L (P.proj z) (P.vector z))) :
    IsEmbedding (fun z : P.Total => (P.proj z,L (P.proj z) (P.vector z))) := by
  apply embedding_of_recovery _ _ (proj_cont P) hc
  · intro z y
    obtain ⟨x,v,rfl⟩ : ∃ x v, z = P.point x v := ⟨_,_,(point_vector P z).symm⟩
    obtain ⟨b,u,rfl⟩ : ∃ b u, y = P.point b u := ⟨_,_,(point_vector P y).symm⟩
    change (x,L x v) = (b,L b u) → _
    intro h
    have e := congrArg Prod.fst h
    change x = b at e
    subst b
    exact congrArg (P.point x) (hi x (congrArg Prod.snd h))
  intro z
  obtain ⟨U,ho,hu,k,l,cl,_⟩ := Transverse.Moving.local_coordinates P (P.proj z)
  let M (x : U) := (L x.val).comp (l x).symm.toLinearMap
  obtain ⟨R,cr,hr⟩ := continuousLeftInverse M (hc.comp cl) ⟨P.proj z,hu⟩
    ((hi _).comp (l _).symm.injective)
  refine ⟨U,ho,hu,fun x => P.point x.1.val ((l x.1).symm (R x.1 x.2)),?_,?_⟩
  · exact cl.continuousAt.comp (continuousAt_fst.prodMk
      ((cr.comp continuousAt_fst).clm_apply continuousAt_snd))
  filter_upwards [hr] with x hx y hy
  obtain ⟨b,u,rfl⟩ : ∃ b u, y = P.point b u := ⟨_,_,(point_vector P y).symm⟩
  change b = x.val at hy
  subst b
  have h := hx (l x u)
  change R x (L x.val ((l x).symm (l x u))) = _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  change P.point x.val ((l x).symm (R x (L x.val u))) = P.point _ _
  rw [h,LinearEquiv.symm_apply_apply]

end IndexGeometry.TOP08.FixedCollapse

namespace IndexGeometry.TOP08.FixedCollapse
open Topology Filter
variable {d : ℕ}

abbrev Spacetime (d : ℕ) := ℝ × (Fin d → ℝ)

def spacetimePair (d : ℕ) : Spacetime d →L[ℝ] Spacetime d →L[ℝ] ℝ :=
  let B (a : Spacetime d) : Spacetime d →ₗ[ℝ] ℝ :=
    { toFun := fun b => a.1 * b.1 + ∑ i, a.2 i * b.2 i
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c x
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_add,Finset.mul_sum, mul_left_comm] }
  let A : Spacetime d →ₗ[ℝ] Spacetime d →L[ℝ] ℝ :=
    { toFun := fun a => (B a).toContinuousLinearMap
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        change (x.1+y.1)*z.1 + ∑ i, (x.2 i + y.2 i)*z.2 i =
          (x.1*z.1 + ∑ i, x.2 i*z.2 i) + (y.1*z.1 + ∑ i, y.2 i*z.2 i)
        simp only [add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c x
        apply ContinuousLinearMap.ext
        intro z
        change c*x.1*z.1 + ∑ i, c*x.2 i*z.2 i = c*(x.1*z.1 + ∑ i, x.2 i*z.2 i)
        simp only [mul_add,Finset.mul_sum,mul_assoc] }
  A.toContinuousLinearMap

theorem spacetimePair_definite (a : Spacetime d) (h : spacetimePair d a a = 0) : a = 0 := by
  change a.1 * a.1 + ∑ i, a.2 i * a.2 i = 0 at h
  have hp := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (a.2 i)
  apply Prod.ext
  · change a.1 = 0
    nlinarith
  · funext i
    change a.2 i = 0
    have e := Finset.single_le_sum (f := fun i => a.2 i * a.2 i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    nlinarith [mul_self_nonneg a.1]
end IndexGeometry.TOP08.FixedCollapse

open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Transport Topology Filter
open scoped ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} {X : TopCat.{0}} {A : Oriented X} (T : Trace n A)

def incidence (z : TraceDomain T) : Ambient T.d × Ambient T.d :=
  let P := (stabilized A T.j).pullback T.label
  ((P.proj z).val,T.lift (P.proj z) (P.vector z))

theorem incidence_embedding : IsEmbedding (incidence T) :=
  (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp
    (embeddingLift ((stabilized A T.j).pullback T.label) T.lift T.injective T.continuous)

theorem incidence_fiber (q : T.W) (v : Ambient T.d) :
    (q.val,v) ∈ Set.range (incidence T) ↔ ∀ a ∈ T.tangent q, dot a v = 0 := by
  rw [← T.normal]
  let P := (stabilized A T.j).pullback T.label
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,u,rfl⟩ : ∃ y u, z = P.point y u := ⟨_,_,(point_vector P z).symm⟩
    have eq : y = q := Subtype.ext (congrArg Prod.fst hz)
    subst y
    exact ⟨u,congrArg Prod.snd hz⟩
  · rintro ⟨u,rfl⟩
    exact ⟨P.point q u,rfl⟩

theorem interior_patch (hs : T.side = ∅) (w : T.W) (hw : w.val.1 ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (g : V (n+1) → Ambient T.d) (U : Set (V (n+1))), U ∈ 𝓝 0 ∧
      IsEmbedding (U.domRestrict g) ∧ ContDiffAt ℝ ∞ g 0 ∧ g 0 = w.val ∧
      Function.Injective (fderiv ℝ g 0) ∧
      T.tangent w = LinearMap.range (fderiv ℝ g 0).toLinearMap ∧
      (∀ᶠ y in 𝓝 w.val, y ∈ T.W → y ∈ g '' U) ∧ (∀ᶠ x in 𝓝 0, g x ∈ T.W) := by
  have p := T.smooth w
  simp only [hs,Set.notMem_empty,ite_false,hw.1.ne',hw.2.ne,or_self,zero_add] at p
  obtain ⟨_,g,U,O,hu,hu₀,ho,hw',hg,hd,he,hi,ht,eq⟩ := p
  simp only [Nat.not_lt_zero,false_implies,implies_true,Set.sep_true] at eq
  refine ⟨g,U,hu.mem_nhds hu₀,he,hd.contDiffAt (hu.mem_nhds hu₀),hg,hi,ht,?_,?_⟩
  · filter_upwards [ho.mem_nhds hw'] with y hy ys
    rw [← eq]
    exact ⟨ys,hy⟩
  · filter_upwards [hu.mem_nhds hu₀] with x hx
    have h : g x ∈ T.W ∩ O := eq.symm ▸ (show g x ∈ g '' U from ⟨x,hx,rfl⟩)
    exact h.1

theorem incidence_inverse (hs : T.side = ∅) (w : T.W) (hw : w.val.1 ∈ Set.Ioo (0 : ℝ) 1) :
    NormalInverse (Set.range (incidence T)) w.val := by
  obtain ⟨g,U,hu,he,hg,eq,hi,_,hc,hm⟩ := interior_patch T hs w hw
  rw [← eq] at hc ⊢
  refine normalInverse_of_patch (spacetimePair T.d) spacetimePair_definite
    (S := T.W) ?_ hu he hg hi hc hm ?_
  · rintro _ ⟨z,rfl⟩
    exact (((stabilized A T.j).pullback T.label).proj z).property
  rw [eq]
  filter_upwards [continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hw)] with y hy ys
  let q : T.W := ⟨y,ys⟩
  obtain ⟨k,_,_,_,hk,hky,hki,ht,_,hks⟩ := interior_patch T hs q hy
  refine ⟨k,hk.differentiableAt (by simp),hky,hki,hks,fun v => ?_⟩
  rw [← ht,incidence_fiber T q]
  simp [dot,JointTopology.Bundles.Frames.pairing,spacetimePair]

def middle (δ : ℝ) : Set (Ambient T.d) := T.W ∩ Prod.fst ⁻¹' Set.Icc δ (1-δ)

theorem middle_radius (hs : T.side = ∅) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ z ∈ Set.range (incidence T), z.1 ∈ middle T δ → ‖z.2‖ < ε →
        normalOpen (Set.range (incidence T)) z) ∧
      Set.InjOn (fun z : Ambient T.d × Ambient T.d => z.1 + z.2)
        {z ∈ Set.range (incidence T) | z.1 ∈ middle T δ ∧ ‖z.2‖ < ε} := by
  apply uniformNormal (T.compact.inter_right (isClosed_Icc.preimage continuous_fst))
  rintro y ⟨hy,hl,hr⟩
  exact incidence_inverse T hs ⟨y,hy⟩ ⟨hd.trans_le hl,hr.trans_lt (sub_lt_self _ hd)⟩

section InteriorTube
attribute [local instance] Collapse.totalAction Collapse.totalActionCont

theorem incidence_scale (z : TraceDomain T) (r : ℝ) :
    incidence T (r • z) = ((incidence T z).1,r • (incidence T z).2) := by
  let P := (stabilized A T.j).pullback T.label
  obtain ⟨x,u,rfl⟩ : ∃ x u, z = P.point x u := ⟨_,_,(point_vector P z).symm⟩
  exact Prod.ext rfl (map_smul (T.lift x) r u)

def traceRadius : Collapse.Radius (TraceDomain T) where
  ρ z := ‖(incidence T z).2‖
  cont := (incidence_embedding T).continuous.snd.norm
  nn _ := norm_nonneg _
  scale a ha z := by
    rw [incidence_scale]
    exact (norm_smul a _).trans (by rw [Real.norm_eq_abs,abs_of_pos ha])

def baseHeight (z : TraceDomain T) : ℝ := (incidence T z).1.1

def strip (δ : ℝ) := {z : TraceDomain T | baseHeight T z ∈ Set.Ioo δ (1-δ)}

theorem strip_open (δ : ℝ) : IsOpen (strip T δ) :=
  isOpen_Ioo.preimage (incidence_embedding T).continuous.fst.fst

def centerTube (C : ℝ) (z : TraceDomain T) : Ambient T.d :=
  (incidence T z).1 + (1 + C * ‖(incidence T z).2‖)⁻¹ • (incidence T z).2

theorem radial_bound {C ε : ℝ} (he : 0 < ε) (hc : ε⁻¹ ≤ C) (v : Ambient T.d) :
    ‖(1+C*‖v‖)⁻¹ • v‖ < ε := by
  have h : 0 < C := lt_of_lt_of_le (by positivity) hc
  have hp : 0 < 1+C*‖v‖ := by positivity
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_lt_iff₀ hp]
  have hh := mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ he).mp hc) (norm_nonneg v)
  nlinarith

theorem centerTube_open (hs : T.side = ∅) {δ : ℝ} (hd : 0 < δ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀,
      IsOpenEmbedding ((strip T δ).domRestrict (centerTube T C)) ∧
      ∀ z : TraceDomain T, |(centerTube T C z).1 - baseHeight T z| < δ/2 := by
  obtain ⟨ε,he,ho,hi⟩ := middle_radius T hs hd
  refine ⟨max ε⁻¹ (δ/2)⁻¹,lt_max_of_lt_left (by positivity),?_⟩
  intro C hc
  obtain ⟨hε,hδ⟩ := max_le_iff.mp hc
  have hp : 0 < C := lt_of_lt_of_le (by positivity) hε
  let f := Collapse.shrink (traceRadius T) C 1
  have hf : IsOpenEmbedding f := Collapse.openSlice _ (Collapse.shrinking (traceRadius T) hp.le) 1
  have eq (z : TraceDomain T) : incidence T (f z) =
      ((incidence T z).1,(1 + C * ‖(incidence T z).2‖)⁻¹ • (incidence T z).2) := by
    unfold f Collapse.shrink
    rw [incidence_scale,show (↑(1 : unitInterval) : ℝ) = 1 from rfl,one_mul]
    rfl
  constructor
  · let a := (incidence_embedding T).toHomeomorph ∘ f ∘
      (Subtype.val : strip T δ → TraceDomain T)
    have ha : IsOpenEmbedding a := (incidence_embedding T).toHomeomorph.isOpenEmbedding.comp
      (hf.comp (strip_open T δ).isOpenEmbedding_subtypeVal)
    have hk (z : strip T δ) : (a z).val.1 ∈ middle T δ := by
      change (incidence T (f z.val)).1 ∈ _
      rw [eq]
      exact ⟨(((stabilized A T.j).pullback T.label).proj z.val).property,z.property.1.le,
        z.property.2.le⟩
    have hb (z : strip T δ) : ‖(a z).val.2‖ < ε := by
      change ‖(incidence T (f z.val)).2‖ < ε
      rw [eq]
      exact radial_bound T he hε _
    have hm := normalAddition_open ho hi a ha hk hb
    have same : (fun z => (a z).val.1 + (a z).val.2) =
        (strip T δ).domRestrict (centerTube T C) := by
      funext z
      change (incidence T (f z.val)).1 + (incidence T (f z.val)).2 = _
      rw [eq]
      rfl
    exact same ▸ hm
  · intro z
    unfold centerTube baseHeight
    rw [Prod.fst_add,add_sub_cancel_left,← Real.norm_eq_abs]
    exact (norm_fst_le _).trans_lt (radial_bound T (half_pos hd) hδ _)

end InteriorTube
end IndexGeometry.TOP08.FixedCollapse

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Transport Topology Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n p : ℕ} {X : TopCat.{0}} {A : Oriented X} (R : Representative n A)

theorem reparametrize_open {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    (g : Time → D → E) (hg : IsOpenEmbedding (fun x : Time × D => (x.1,g x.1 x.2)))
    (s : C(Time,Time)) :
    IsOpenEmbedding (fun x : Time × D => (x.1,g (s x.1) x.2)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_fst.prodMk
    (hg.continuous.comp (s.continuous.prodMap continuous_id)).snd) ?_ ?_
  · rintro ⟨u,x⟩ ⟨v,y⟩ e
    have eq : u = v := congrArg Prod.fst e
    subst v
    have ey : g (s u) x = g (s u) y := congrArg Prod.snd e
    have ex := hg.injective (a₁ := (s u,x)) (a₂ := (s u,y)) (Prod.ext rfl ey)
    have ex' : x = y := congrArg Prod.snd ex
    exact Prod.ext rfl ex'
  intro U hU
  let f (x : Time × D) := (x.1,g x.1 x.2)
  let a (x : Time × E) := (x.1,s x.1,x.2)
  let b (x : Time × Time × D) := (x.1,x.2.2)
  have eq : (fun x : Time × D => (x.1,g (s x.1) x.2)) '' U =
      a ⁻¹' (Prod.map id f '' (b ⁻¹' U)) := by
    ext x
    constructor
    · rintro ⟨⟨u,y⟩,hy,rfl⟩
      exact ⟨(u,s u,y),hy,rfl⟩
    · rintro ⟨⟨u,t,y⟩,hy,h⟩
      change (u,t,g t y) = (x.1,s x.1,x.2) at h
      obtain ⟨rfl,rfl,he⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
      exact ⟨(x.1,y),hy,Prod.ext rfl he⟩
  rw [eq]
  exact ((IsOpenEmbedding.id.prodMap hg).isOpenMap _
    (hU.preimage (continuous_fst.prodMk continuous_snd.snd))).preimage
      (continuous_fst.prodMk ((s.continuous.comp continuous_fst).prodMk continuous_snd))

section Interpolate
attribute [local instance] action continuousAction

def extraRadius (p : ℕ) (c C : ℝ) (hc : 0 < c) (hC : c ≤ C) :
    Collapse.Radius (Domain R × V p) where
  ρ z := C * max ((radius R).ρ z.1) ‖z.2‖ - c * (radius R).ρ z.1
  cont := (continuous_const.mul (((radius R).cont.comp continuous_fst).max
    continuous_snd.norm)).sub (continuous_const.mul ((radius R).cont.comp continuous_fst))
  nn z := sub_nonneg.mpr (mul_le_mul hC (le_max_left _ _) ((radius R).nn z.1) (hc.le.trans hC))
  scale a ha z := by
    change C * max ((radius R).ρ (a • z.1)) ‖a • z.2‖ - c * (radius R).ρ (a • z.1) = _
    rw [(radius R).scale a ha,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
      ← mul_max_of_nonneg _ _ ha.le]
    ring

def padWeight (s : C(Time,Time)) (c : ℝ) (x : Time × Domain R) : ℝ :=
  1 + (s x.1).val * c * (radius R).ρ x.2

def padScale (p : ℕ) (s : C(Time,Time)) {c : ℝ} (hc : 0 < c) :
    (Time × Domain R × V p) ≃ₜ (Time × Domain R × V p) :=
  let f (x : Time × Domain R × V p) := padWeight R s c (x.1,x.2.1)
  have pos (x) : 0 < f x := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (mul_nonneg (s x.1).property.1 hc.le) ((radius R).nn _))
  have cf : Continuous f := continuous_const.add
    ((((s.continuous.comp continuous_fst).subtype_val).mul continuous_const).mul
      ((radius R).cont.comp continuous_snd.fst))
  { toFun := fun x => (x.1,x.2.1,(f x)⁻¹ • x.2.2)
    invFun := fun x => (x.1,x.2.1,f x • x.2.2)
    left_inv := fun x => Prod.ext rfl (Prod.ext rfl (smul_inv_smul₀ (pos x).ne' _))
    right_inv := fun x => Prod.ext rfl (Prod.ext rfl (inv_smul_smul₀ (pos x).ne' _))
    continuous_toFun := continuous_fst.prodMk (continuous_snd.fst.prodMk
      ((cf.inv₀ fun x => (pos x).ne').smul continuous_snd.snd))
    continuous_invFun := continuous_fst.prodMk (continuous_snd.fst.prodMk
      (cf.smul continuous_snd.snd)) }

def mix (c C t : ℝ) (v : V R.b.ambient) (a : V p) : V R.b.ambient × V p :=
  let q := t * (C * max ‖v‖ ‖a‖ - c * ‖v‖)
  ((1 + q + c * ‖v‖)⁻¹ • v, (1 + q + t * c * ‖v‖)⁻¹ • a)

theorem mix_zero (c C : ℝ) (v : V R.b.ambient) (a : V p) :
    mix R c C 0 v a = ((1+c*‖v‖)⁻¹ • v,a) := by simp [mix]

theorem mix_one (c C : ℝ) (v : V R.b.ambient) (a : V p) :
    mix R c C 1 v a = (1 + C * max ‖v‖ ‖a‖)⁻¹ • (v,a) := by
  simp only [mix,one_mul,add_assoc,sub_add_cancel]
  rfl

def blendTube (p : ℕ) (s : C(Time,Time)) (c C : ℝ) (x : Time × Domain R × V p) :
    Time × V R.b.ambient × V p :=
  let z := (pullToNormal R x.2.1).val
  let m := mix R c C (s x.1).val z.2 x.2.2
  (x.1,R.b.emb z.1 + m.1,m.2)

theorem mix_coeff {q : ℝ} (hq : 0 ≤ q) (c r : ℝ) :
    (1+c*((1+q)⁻¹*r))⁻¹ * (1+q)⁻¹ = (1+q+c*r)⁻¹ := by
  rw [← mul_inv]
  congr 1
  have : 0 < 1+q := by positivity
  field_simp

theorem blendTube_open (p : ℕ) (s : C(Time,Time)) {c C : ℝ} (hc : 0 < c)
    (hC : c ≤ C) (he : IsOpenEmbedding (tube R c)) :
    IsOpenEmbedding (blendTube R p s c C) := by
  let D := extraRadius R p c C hc hC
  have op := reparametrize_open _ (Collapse.shrinking D (c := 1) zero_le_one) s
  have op' := (IsOpenEmbedding.id.prodMap (he.prodMap (IsOpenEmbedding.id (X := V p)))).comp
    ((padScale R p s hc).isOpenEmbedding.comp op)
  refine (show _ = blendTube R p s c C from ?_) ▸ op'
  funext x
  let z := x.2.1
  let v := (pullToNormal R z).val.2
  let a := x.2.2
  let t := (s x.1).val
  let q := t * D.ρ x.2
  have hq : 0 ≤ q := mul_nonneg (s x.1).property.1 (D.nn _)
  have hp : 0 < 1+q := by positivity
  change (x.1,tube R c ((1+t*1*D.ρ x.2)⁻¹ • z),
    (1 + t*c*‖(pullToNormal R ((1+t*1*D.ρ x.2)⁻¹ • z)).val.2‖)⁻¹ •
      ((1+t*1*D.ρ x.2)⁻¹ • a)) = _
  rw [mul_one,tube_scaled,scaled]
  change (x.1,R.b.emb (pullToNormal R z).val.1 +
    (1+c*‖(1+q)⁻¹ • v‖)⁻¹ • ((1+q)⁻¹ • v),
    (1+t*c*‖(1+q)⁻¹ • v‖)⁻¹ • ((1+q)⁻¹ • a)) = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),smul_smul,smul_smul,
    mix_coeff hq,mix_coeff hq]
  rfl
end Interpolate
end IndexGeometry.TOP08.FixedCollapse

namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Transport Topology Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n p d e : ℕ} {X : TopCat.{0}} {A B : Oriented X} {T : Trace n A}
  {R : Representative n B} {t : ℝ}

def joinBlocks (h : d+p = e) : (V d × V p) ≃ₜ V e :=
  (Fin.appendHomeomorph d p).trans (by subst e; exact Homeomorph.refl _)

theorem join_eq (h : d+p = e) (v : V d) (a : V p) :
    joinBlocks h (v,a) = resize h (Fin.append v a) := by subst e; rfl

theorem join_smul (h : d+p = e) (r : ℝ) (x : V d × V p) :
    joinBlocks h (r • x) = r • joinBlocks h x := by
  subst e
  funext i
  refine Fin.addCases (motive := fun i => Fin.append (r • x.1) (r • x.2) i =
    r * Fin.append x.1 x.2 i) ?_ ?_ i <;> intro j <;> simp

theorem join_add (h : d+p = e) (x y : V d × V p) :
    joinBlocks h (x+y) = joinBlocks h x + joinBlocks h y := by
  subst e
  funext i
  refine Fin.addCases (motive := fun i => Fin.append (x.1+y.1) (x.2+y.2) i =
    Fin.append x.1 x.2 i + Fin.append y.1 y.2 i) ?_ ?_ i <;> intro j <;> simp

theorem join_norm (h : d+p = e) (x : V d × V p) :
    ‖joinBlocks h x‖ = max ‖x.1‖ ‖x.2‖ := by
  subst e
  change ‖Fin.append x.1 x.2‖ = _
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    refine Fin.addCases (motive := fun j => ‖Fin.append x.1 x.2 j‖ ≤ max ‖x.1‖ ‖x.2‖)
      ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact le_max_of_le_left (norm_le_pi_norm _ _)
    · intro j
      rw [Fin.append_right]
      exact le_max_of_le_right (norm_le_pi_norm _ _)
  · apply max_le
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      simpa using norm_le_pi_norm (Fin.append x.1 x.2) (Fin.castAdd p i)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      simpa using norm_le_pi_norm (Fin.append x.1 x.2) (Fin.natAdd d i)

variable (C : Collar T R t)
abbrev Params (C : Collar T R t) := Time × Domain R × V C.pad

def sheet (x : Params C) : Ambient T.d × Ambient T.d :=
  let z := (pullToNormal R x.2.1).val
  ((x.1.val,joinBlocks C.spatial (R.b.emb z.1,0)),(0,joinBlocks C.spatial (z.2,x.2.2)))

theorem sheet_embedding : IsEmbedding (sheet C) := by
  have e := (IsEmbedding.subtypeVal (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1)).prodMap
    ((((R.b.regular.2.1.prodMap (IsEmbedding.id (X := V R.b.ambient))).comp
      (IsEmbedding.subtypeVal.comp (pullToNormal R).isEmbedding))).prodMap
        (IsEmbedding.id (X := V C.pad)))
  let f (x : Ambient T.d × Ambient T.d) :=
    (x.1.1,(((joinBlocks C.spatial).symm x.1.2).1,
      ((joinBlocks C.spatial).symm x.2.2).1),((joinBlocks C.spatial).symm x.2.2).2)
  have cf : Continuous f := by unfold f; fun_prop
  have cs : Continuous (sheet C) := by
    have cc := continuous_subtype_val.comp (pullToNormal R).continuous
    exact (continuous_fst.subtype_val.prodMk ((joinBlocks C.spatial).continuous.comp
      (((R.b.regular.2.1.continuous.comp cc.fst).comp continuous_snd.fst).prodMk
        continuous_const))).prodMk (continuous_const.prodMk ((joinBlocks C.spatial).continuous.comp
          ((cc.snd.comp continuous_snd.fst).prodMk continuous_snd.snd)))
  have eq : f ∘ sheet C = (fun x : Params C => (x.1.val,
      (R.b.emb (pullToNormal R x.2.1).val.1,(pullToNormal R x.2.1).val.2),x.2.2)) := by
    funext x
    simp [f,sheet]
  apply IsEmbedding.of_comp cs cf
  rw [eq]
  exact e

theorem sheet_mem (x : Params C) (hx : |x.1.val-t| < C.width) :
    sheet C x ∈ Set.range (incidence T) := by
  rcases x with ⟨h,z,a⟩
  let D := (stabilized B R.b.extra).pullback R.f
  obtain ⟨y,v,rfl⟩ : ∃ y v, z = D.point y v := ⟨_,_,(point_vector D z).symm⟩
  obtain ⟨⟨b,u⟩,rfl⟩ := (block B R.b.extra (R.f y)).surjective v
  obtain ⟨w,hw,_,_,he⟩ := C.product h.val h.property hx y
  obtain ⟨q,_,hq⟩ := he b u a
  refine ⟨((stabilized A T.j).pullback T.label).point w q,Prod.ext ?_ ?_⟩
  · exact hw.trans (Prod.ext rfl (join_eq C.spatial _ _).symm)
  · exact hq.trans (Prod.ext rfl (join_eq C.spatial _ _).symm)

theorem sheet_cover (z : TraceDomain T) (hz : |baseHeight T z-t| < C.width) :
    ∃ x : Params C, sheet C x = incidence T z := by
  let D := (stabilized A T.j).pullback T.label
  obtain ⟨w,u,rfl⟩ : ∃ w u, z = D.point w u := ⟨_,_,(point_vector D z).symm⟩
  let h : Time := ⟨w.val.1,T.slab w⟩
  obtain ⟨y,v,a,hw,hv⟩ := end_full C h hz w rfl u
  refine ⟨(h,((stabilized B R.b.extra).pullback R.f).point y v,a),Prod.ext ?_ ?_⟩
  · change (h.val,joinBlocks C.spatial (R.b.emb y,0)) = w.val
    rw [join_eq]
    exact hw.symm
  · change ((0 : ℝ),joinBlocks C.spatial (((R.b.iso y).symm v).val,a)) = T.lift w u
    rw [join_eq]
    exact hv.symm

def endZone : Set (TraceDomain T) := {z | |baseHeight T z-t| < C.width}

theorem endZone_open : IsOpen (endZone C) :=
  isOpen_lt (((incidence_embedding T).continuous.fst.fst.sub continuous_const).abs)
    continuous_const

def coord (z : endZone C) := (sheet_cover C z.val z.property).choose

theorem coord_eq (z : endZone C) : sheet C (coord C z) = incidence T z.val :=
  (sheet_cover C z.val z.property).choose_spec

theorem coord_height (z : endZone C) : (coord C z).1.val = baseHeight T z.val :=
  congrArg (fun x => x.1.1) (coord_eq C z)

theorem coord_open : IsOpenEmbedding (coord C) := by
  have he : IsEmbedding (coord C) := by
    apply (sheet_embedding C).of_comp_iff.mp
    rw [show sheet C ∘ coord C = incidence T ∘ Subtype.val from funext (coord_eq C)]
    exact (incidence_embedding T).comp IsEmbedding.subtypeVal
  refine ⟨he,?_⟩
  have eq : Set.range (coord C) = {x : Params C | |x.1.val-t| < C.width} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      change |(coord C z).1.val-t| < _
      rw [coord_height]
      exact z.property
    · intro hx
      obtain ⟨z,hz⟩ := sheet_mem C x hx
      have herr : baseHeight T z = x.1.val := congrArg (fun y => y.1.1) hz
      have h : z ∈ endZone C := by change |baseHeight T z-t| < _; rw [herr]; exact hx
      exact ⟨⟨z,h⟩,(sheet_embedding C).injective ((coord_eq C _).trans hz)⟩
  rw [eq]
  exact isOpen_lt ((continuous_fst.subtype_val.sub continuous_const).abs) continuous_const

def edge (s : C(Time,Time)) (c D : ℝ) (z : endZone C) : Time × V T.d :=
  Prod.map id (joinBlocks C.spatial) (blendTube R C.pad s c D (coord C z))

theorem edge_open (s : C(Time,Time)) {c D : ℝ} (hc : 0 < c) (hd : c ≤ D)
    (he : IsOpenEmbedding (tube R c)) : IsOpenEmbedding (edge C s c D) :=
  (IsOpenEmbedding.id.prodMap (joinBlocks C.spatial).isOpenEmbedding).comp
    ((blendTube_open R C.pad s hc hd he).comp (coord_open C))

def ambient {d : ℕ} (x : Time × V d) : Ambient d := (x.1.val,x.2)

theorem ambient_embedding {d : ℕ} : IsEmbedding (ambient (d := d)) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.id

theorem edge_height (s : C(Time,Time)) (c D : ℝ) (z : endZone C) :
    (edge C s c D z).1.val = baseHeight T z.val := coord_height C z

theorem join_normal_norm (h : d+p = e) (x : V d × V p) :
    ‖((0 : ℝ),joinBlocks h x)‖ = max ‖x.1‖ ‖x.2‖ := by
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),join_norm]

theorem join_shift (h : d+p = e) (u : V d) (v : V d × V p) (a : ℝ) :
    joinBlocks h (u + (a • v).1, (a • v).2) =
    joinBlocks h (u,0) + a • joinBlocks h v := by
  rw [← join_smul,← join_add]
  apply congrArg (joinBlocks h)
  exact Prod.ext rfl (zero_add (a • v).2).symm

theorem edge_one (s : C(Time,Time)) (c D : ℝ) (z : endZone C)
    (hs : (s (coord C z).1).val = 1) :
    ambient (edge C s c D z) = centerTube T D z.val := by
  unfold centerTube
  rw [← coord_eq]
  unfold edge
  generalize coord C z = x at hs ⊢
  simp only [ambient,Prod.map_apply,id_eq,blendTube,hs,mix_one,sheet,join_normal_norm]
  apply Prod.ext
  · simp
  · exact join_shift C.spatial _ _ _

end IndexGeometry.TOP08.FixedCollapse

namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Transport Topology Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n d : ℕ} {X : TopCat.{0}} {A B : Oriented X} {T : Trace n A}
  {R : Representative n B} {t : ℝ}

/-- The interpolation is constant near the end and agrees with radial
compression of the full normal vector beyond twice that distance. -/
def ramp (t α : ℝ) : C(Time,Time) :=
  ⟨fun h => Set.projIcc 0 1 zero_le_one ((|h.val-t| - α) / α),
    continuous_projIcc.comp (((continuous_subtype_val.sub continuous_const).abs.sub
      continuous_const).div_const _)⟩

theorem ramp_zero {α : ℝ} (ha : 0 < α) {h : Time} (hh : |h.val - t| < α) :
    (ramp t α h).val = 0 := by
  change (Set.projIcc 0 1 zero_le_one ((|h.val-t| - α) / α)).val = 0
  rw [Set.projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hh.le) ha.le)]

theorem ramp_one {α : ℝ} (ha : 0 < α) {h : Time} (hh : 2*α ≤ |h.val - t|) :
    (ramp t α h).val = 1 := by
  change (Set.projIcc 0 1 zero_le_one ((|h.val-t| - α) / α)).val = 1
  rw [Set.projIcc_of_right_le zero_le_one ((le_div_iff₀ ha).mpr (by linarith))]

variable (C : Collar T R t)

/-- Recover the end embedding and both normal blocks from the lift.
No regularity of the marking beyond the given comparison is needed. -/
theorem edge_zero (s : C(Time,Time)) (c D : ℝ) (z : endZone C)
    (h : Time) (y v : V R.b.ambient) (a : V C.pad)
    (hp : (incidence T z.val).1 = (h.val,resize C.spatial (Fin.append y (0 : V C.pad))))
    (hn : (incidence T z.val).2 = (0,resize C.spatial (Fin.append v a)))
    (hs : (s h).val = 0) :
    edge C s c D z = (h,resize C.spatial (Fin.append (y + (1+c*‖v‖)⁻¹ • v) a)) := by
  rw [← coord_eq] at hp hn
  unfold edge
  generalize coord C z = x at hp hn ⊢
  let w := (pullToNormal R x.2.1).val
  have he : x.1 = h := Subtype.ext (congrArg Prod.fst hp)
  have hy : R.b.emb w.1 = y := by
    apply congrArg Prod.fst (a₁ := (R.b.emb w.1,(0 : V C.pad))) (a₂ := (y,0))
    apply (joinBlocks C.spatial).injective
    rw [join_eq C.spatial y]
    exact congrArg Prod.snd hp
  have hv : (w.2,x.2.2) = (v,a) := by
    apply (joinBlocks C.spatial).injective
    rw [join_eq C.spatial v]
    exact congrArg Prod.snd hn
  obtain ⟨ev,ea⟩ := Prod.mk.inj hv
  change (x.1,joinBlocks C.spatial (R.b.emb w.1 +
    (mix R c D (s x.1).val w.2 x.2.2).1,(mix R c D (s x.1).val w.2 x.2.2).2)) = _
  rw [he,hs,hy,ev,ea,mix_zero,join_eq]

theorem edge_overlap {α : ℝ} (ha : 0 < α) (c D : ℝ) (z : endZone C)
    (hz : 2*α ≤ |baseHeight T z.val - t|) :
    ambient (edge C (ramp t α) c D z) = centerTube T D z.val := by
  apply edge_one
  apply ramp_one ha
  rwa [coord_height]

theorem near_end {α : ℝ} (hw : 4*α ≤ C.width) (z : TraceDomain T) (y : ℝ)
    (hb : |y-baseHeight T z| < α) (hy : |y-t| ≤ 3*α) : z ∈ endZone C := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hb
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  change |baseHeight T z - t| < C.width
  apply abs_lt.mpr
  constructor
  · linarith only [hw,h₂,h₃]
  · linarith only [hw,h₁,h₄]

theorem geometry_of_edge {α c D : ℝ} (ha : 0 < α) (hw : 4*α ≤ C.width)
    (b : TraceDomain T → Time × V T.d) (hb : ∀ z, |(b z).1.val - baseHeight T z| < α)
    (he : (endZone C).domRestrict b = edge C (ramp t α) c D) : EndGeometry C c b := by
  have hw' : α ≤ C.width := by linarith
  refine ⟨α,ha,hw',?_,?_⟩
  · intro z hz
    let q : endZone C := ⟨z,near_end C hw z _ (hb z) (by linarith)⟩
    have eq : b z = edge C (ramp t α) c D q := congrFun he q
    rw [eq]
    exact (edge_height C _ _ _ q).symm
  intro h hh x w hw u v a hv
  let z := ((stabilized A T.j).pullback T.label).point w u
  have ht : baseHeight T z = h.val := congrArg Prod.fst hw
  have hz : z ∈ endZone C := by
    change |baseHeight T z - t| < C.width
    rw [ht]
    exact hh.trans_le hw'
  exact (congrFun he ⟨z,hz⟩).trans
    (edge_zero C _ c D ⟨z,hz⟩ h (R.b.emb x) v a hw hv (ramp_zero ha hh))

end IndexGeometry.TOP08.FixedCollapse

namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Topology Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {d : ℕ} {Z : Type} [TopologicalSpace Z]

theorem open_in_slab {f : Z → Time × V d} (hf : IsOpenEmbedding (ambient ∘ f)) :
    IsOpenEmbedding f := by
  refine ⟨ambient_embedding.of_comp_iff.mp hf.isEmbedding,?_⟩
  have eq : Set.range f = ambient ⁻¹' Set.range (ambient ∘ f) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,rfl⟩
    · rintro ⟨z,h⟩
      exact ⟨z,ambient_embedding.injective h⟩
  rw [eq]
  exact hf.isOpen_range.preimage ambient_embedding.continuous

variable {n : ℕ} {X : TopCat.{0}} {A B : Oriented X} {T : Trace n A}
    {R : Representative n A} {S : Representative n B}
    (L : Collar T R 0) (U : Collar T S 1) {α : ℝ}

theorem height_mem (T : Trace n A) (z : TraceDomain T) :
    baseHeight T z ∈ Set.Icc (0 : ℝ) 1 :=
  T.slab (((stabilized A T.j).pullback T.label).proj z)

/-- With displacement less than α the output height decides a common
open set on which two putative preimages can be compared. -/
theorem trace_open (hl : 4*α ≤ L.width) (hu : 4*α ≤ U.width)
    (b : TraceDomain T → Time × V T.d) (hb : ∀ z, |(b z).1.val - baseHeight T z| < α)
    (el : IsOpenEmbedding ((endZone L).domRestrict b))
    (eu : IsOpenEmbedding ((endZone U).domRestrict b))
    (em : IsOpenEmbedding ((strip T (2*α)).domRestrict b)) : IsOpenEmbedding b := by
  have cover (h : Time) :
      ∃ O : Set (TraceDomain T), IsOpen O ∧ IsOpenEmbedding (O.domRestrict b) ∧
        ∀ z, (b z).1 = h → z ∈ O := by
    by_cases h₀ : h.val ≤ 3*α
    · refine ⟨_,endZone_open L,el,?_⟩
      intro z hz
      apply near_end L hl z _ (hb z)
      rw [hz,sub_zero,abs_of_nonneg h.property.1]
      exact h₀
    by_cases h₁ : 1 - 3*α ≤ h.val
    · refine ⟨_,endZone_open U,eu,?_⟩
      intro z hz
      apply near_end U hu z _ (hb z)
      rw [hz,abs_of_nonpos (sub_nonpos.mpr h.property.2)]
      linarith only [h₁]
    refine ⟨_,strip_open T _,em,?_⟩
    intro z hz
    have hd := hb z
    rw [hz] at hd
    obtain ⟨h₁',h₂'⟩ := abs_lt.mp hd
    exact ⟨by linarith only [h₀,h₂'],by linarith only [h₁,h₁']⟩
  have localHomeo : IsLocalHomeomorph b := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro z
    obtain ⟨O,ho,he,hm⟩ := cover (b z).1
    exact ⟨O,ho.mem_nhds (hm z rfl),he⟩
  apply localHomeo.isOpenEmbedding_of_injective
  intro z w eq
  obtain ⟨O,_,he,hm⟩ := cover (b w).1
  have ez := hm z (congrArg Prod.fst eq)
  have ew := hm w rfl
  exact congrArg Subtype.val (he.injective (a₁ := ⟨z,ez⟩) (a₂ := ⟨w,ew⟩) eq)

/-- Glue two height-preserving open embeddings to an interior tube in
the ambient space. On the overlaps the actual parametrizations agree. -/
theorem glue_trace (ha : 0 < α) (hl : 4*α ≤ L.width) (hu : 4*α ≤ U.width)
    (l : endZone L → Time × V T.d) (u : endZone U → Time × V T.d)
    (m : TraceDomain T → Ambient T.d)
    (el : IsOpenEmbedding l) (eu : IsOpenEmbedding u)
    (em : IsOpenEmbedding ((strip T (2*α)).domRestrict m))
    (pl : ∀ z, (l z).1.val = baseHeight T z.val)
    (pu : ∀ z, (u z).1.val = baseHeight T z.val)
    (pm : ∀ z, |(m z).1 - baseHeight T z| < α)
    (gl : ∀ z : endZone L, 2*α ≤ |baseHeight T z.val - 0| → ambient (l z) = m z.val)
    (gu : ∀ z : endZone U, 2*α ≤ |baseHeight T z.val - 1| → ambient (u z) = m z.val) :
    ∃ b : TraceDomain T → Time × V T.d, IsOpenEmbedding b ∧
      (∀ z, |(b z).1.val - baseHeight T z| < α) ∧
      (endZone L).domRestrict b = l ∧ (endZone U).domRestrict b = u := by
  let b (z : TraceDomain T) : Time × V T.d :=
    if h : z ∈ endZone L then l ⟨z,h⟩
    else if h : z ∈ endZone U then u ⟨z,h⟩
    else (Set.projIcc 0 1 zero_le_one (m z).1,(m z).2)
  have bl : (endZone L).domRestrict b = l := by
    funext z
    change b z.val = l z
    unfold b
    rw [dite_eq_left z.property]
  have bu : (endZone U).domRestrict b = u := by
    funext z
    have out : z.val ∉ endZone L := by
      intro hz
      have a := (abs_lt.mp (show |baseHeight T z.val - 0| < L.width from hz)).2
      have c := (abs_lt.mp (show |baseHeight T z.val - 1| < U.width from z.property)).1
      linarith only [a,c,L.small.2,U.small.2]
    change b z.val = u z
    unfold b
    rw [dite_eq_right out,dite_eq_left z.property]
  have mid (z : TraceDomain T) (hz : z ∈ strip T (2*α)) : ambient (b z) = m z := by
    obtain ⟨h₀,h₁⟩ := hz
    by_cases h : z ∈ endZone L
    · rw [show b z = l ⟨z,h⟩ from congrFun bl ⟨z,h⟩]
      apply gl
      rw [sub_zero]
      exact h₀.le.trans (le_abs_self _)
    by_cases k : z ∈ endZone U
    · rw [show b z = u ⟨z,k⟩ from congrFun bu ⟨z,k⟩]
      exact gu _ (le_trans (by dsimp; linarith only [h₁]) (neg_le_abs _))
    obtain ⟨e₀,e₁⟩ := abs_lt.mp (pm z)
    have hm : (m z).1 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    unfold b
    rw [dite_eq_right h,dite_eq_right k,Set.projIcc_of_mem zero_le_one hm]
    rfl
  have bound (z : TraceDomain T) : |(b z).1.val - baseHeight T z| < α := by
    by_cases h : z ∈ endZone L
    · rw [show b z = l ⟨z,h⟩ from congrFun bl ⟨z,h⟩,pl,sub_self,abs_zero]
      exact ha
    by_cases k : z ∈ endZone U
    · rw [show b z = u ⟨z,k⟩ from congrFun bu ⟨z,k⟩,pu,sub_self,abs_zero]
      exact ha
    have hz : z ∈ strip T (2*α) := by
      obtain ⟨hz₀,hz₁⟩ := height_mem T z
      change ¬ |baseHeight T z - 0| < L.width at h
      change ¬ |baseHeight T z - 1| < U.width at k
      rw [sub_zero,abs_of_nonneg hz₀] at h
      rw [abs_of_nonpos (sub_nonpos.mpr hz₁)] at k
      exact ⟨by linarith only [ha,hl,h],by linarith only [ha,hu,k]⟩
    change |(ambient (b z)).1 - baseHeight T z| < α
    rw [mid z hz]
    exact pm z
  refine ⟨b,trace_open L U hl hu b bound (bl.symm ▸ el) (bu.symm ▸ eu) ?_,bound,bl,bu⟩
  apply open_in_slab
  rw [show ambient ∘ (strip T (2*α)).domRestrict b = (strip T (2*α)).domRestrict m from
    funext fun z => mid z.val z.property]
  exact em

end IndexGeometry.TOP08.FixedCollapse

namespace IndexGeometry.TOP08.FixedCollapse
open NormalSpec NormalMapSpec FixedCollapseSpec Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Use a common compression on the interior and both collars. Only
the overlap uses this compression on the extra suspension coordinates.
Next to either end these coordinates are unrestricted. -/
theorem product_tubes : ProductTubes := by
  intro X _ _ A B n R S w hs c d hc hd ec ed
  let α := min w.bottom.width w.top.width / 4
  have ha : 0 < α := div_pos (lt_min w.bottom.small.1 w.top.small.1) (by norm_num)
  have hl : 4*α ≤ w.bottom.width := by
    dsimp [α]
    linarith only [min_le_left w.bottom.width w.top.width]
  have hu : 4*α ≤ w.top.width := by
    dsimp [α]
    linarith only [min_le_right w.bottom.width w.top.width]
  obtain ⟨D₀,_,hD₀⟩ := centerTube_open w.T hs (δ := 2*α) (by positivity)
  let D := max D₀ (max c d)
  have h₁ : c ≤ D := le_max_of_le_right (le_max_left _ _)
  have h₂ : d ≤ D := le_max_of_le_right (le_max_right _ _)
  obtain ⟨em,pm⟩ := hD₀ D (le_max_left _ _)
  rw [show 2*α/2 = α by ring] at pm
  obtain ⟨b,eb,hb,bl,bu⟩ := glue_trace w.bottom w.top ha hl hu
    (edge w.bottom (ramp 0 α) c D) (edge w.top (ramp 1 α) d D) (centerTube w.T D)
    (edge_open w.bottom _ hc h₁ ec) (edge_open w.top _ hd h₂ ed) em
    (edge_height w.bottom _ _ _) (edge_height w.top _ _ _) pm
    (edge_overlap w.bottom ha c D) (edge_overlap w.top ha d D)
  exact ⟨b,eb,product_of_geometry w.bottom (geometry_of_edge w.bottom ha hl b hb bl),
    product_of_geometry w.top (geometry_of_edge w.top ha hu b hb bu)⟩

theorem varying : varyingType := varying_of_product_tubes product_tubes

theorem bordism : bordismType := bordism_of_varying varying

theorem descent : descentType := descent_of_construction construction bordism

end IndexGeometry.TOP08.FixedCollapse
