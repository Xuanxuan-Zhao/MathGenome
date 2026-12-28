import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Parametric
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTransversality
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.ParametricTransversality

namespace JointTopology.Parametric
open ParametricContracts SmoothManifolds SmoothManifolds.ModelData
  SmoothManifolds.ProductData SmoothManifolds.BoundaryRegularLevelData
  SmoothManifolds.ParametricTransversality SmoothManifolds.DifferentialData
  MeasureTheory
universe u v

theorem products : productsType.{u} := by
  intro r m a b P M _ _ A S hA
  obtain ⟨E,hAE,hEA,C,Q,_,hQ⟩ := exists_product_leftBoundaryless A S hA
  obtain ⟨B,hB⟩ := BoundaryRegularLevels.natural_boundary_exists S
  have h := exists_ordinaryProduct_smoothManifold E B (Or.inl rfl)
  have hk : productKind r .euclidean (m-1) .euclidean = .euclidean := by
    simp [productKind]
  rw [hk] at h
  obtain ⟨CB,QB,_,hQB⟩ := h
  exact ⟨E,B,C,Q,CB,QB,hAE,hEA,hB,hQ,hQB⟩

/-- The inclusion of B lands in the boundary, so its tangent image is contained
in that of any other natural face structure D. This suffices for surjectivity. -/
private theorem changeBoundary {m n k : ℕ} {a b c : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (B D : Manifold (m-1) .euclidean (boundary S))
    (hB : IsNaturalBoundaryStructure S B) (hD : IsNaturalBoundaryStructure S D)
    (f : M → N) (hf : IsSmooth S T f)
    (ht : TransversePreimageData.IsTransverse B T R (fun z => f z.val)) :
    TransversePreimageData.IsTransverse D T R (fun z => f z.val) := by
  intro z hz H I hH hI
  obtain ⟨L,hL,_⟩ := differential_exists S T f hf z.val
  obtain ⟨J,hJ,_⟩ := differential_exists B S Subtype.val hB.1 z
  obtain ⟨K,hK,_⟩ := differential_exists D S Subtype.val hD.1 z
  have hle := BoundaryRegularLevels.range_le_boundary_tangent S D hD B
    Subtype.val hB.1 (fun x => x.property) z K J hK hJ
  have hcomp := differential_comp D S T Subtype.val f hD.1 hf z K L hK hL
  have hd : IsSmooth D T (fun x => f x.val) :=
    manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hD.1 hf
  have eq : L.comp K = H := (differential_exists D T _ hd z).unique hcomp hH
  have ht' := ht z hz (L.comp J) I
    (differential_comp B S T Subtype.val f hB.1 hf z J L hJ hL) hI
  rw [← eq]
  apply top_unique
  rw [← ht']
  refine sup_le_sup ?_ le_rfl
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,hv⟩ := hle (LinearMap.mem_range_self J w)
  exact ⟨v,congrArg L hv⟩

theorem slices : slicesType.{u} := by
  intro r m n k a b c d q P M N _ _ _ A E S T s R B C Q CB QB F
    hA hAE hEA hB hQ hQB hT hR hi hf ht hb
  have hj := smooth_boundary_product_inclusion E S B hB C Q hQ CB QB hQB
  have hfb : IsSmooth QB T (fun z => F (z.1,z.2.val)) :=
    manifoldContDiff_comp _ _ _ _ Q.smoothStructure.property.1.1 _ _ hj hf
  obtain ⟨bad,hnull,hzero,hgood⟩ := parametric_transversality A E S T s R B C Q CB QB F
    hA hAE hEA hB hQ hQB hT hR hi hf ((DTransversality.p104 Q T R F hf hi).mp ht)
    ((DTransversality.p104 QB T R _ hfb hi).mp hb)
  refine ⟨bad,hnull,hzero,?_⟩
  intro p hp
  have hs : IsSmooth S T (fun x => F (p,x)) :=
    manifoldContDiff_comp _ _ _ _ Q.smoothStructure.property.1.1 _ _
      (smooth_slice E S C Q hQ p) hf
  obtain ⟨hm,hd⟩ := hgood p hp
  refine ⟨hs,(DTransversality.p104 S T R _ hs hi).mpr hm,
    (DTransversality.boundaryP104 S T R _ hs hi).mpr ?_⟩
  intro D hD
  exact changeBoundary S T R B D hB hD _ hs hd

theorem coordinates : coordinatesType.{u} := by
  intro r P _ A e he hs bad h
  simpa only [hs,Set.inter_univ] using h e he

theorem simultaneous : simultaneousType.{v} := by
  intro r ι _ U ho x hx good hg ε hε
  have hn := measure_iUnion_null (μ := volume) (s := fun i => {p ∈ U | ¬ good i p}) hg
  have hp := (ho.inter Metric.isOpen_ball).measure_pos (μ := volume)
    (show (U ∩ Metric.ball x ε).Nonempty from ⟨x,hx,Metric.mem_ball_self hε⟩)
  by_contra! h
  apply hp.ne'
  apply measure_mono_null _ hn
  intro p hmem
  obtain ⟨i,hi⟩ := h p hmem.1 hmem.2
  exact Set.mem_iUnion.mpr ⟨i,hmem.1,hi⟩

end JointTopology.Parametric
