import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalPiSource
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_4
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations

noncomputable section
namespace IndexGeometry.TOP08.NormalPi
open Structures P202.Cellular Set Classical Topology
set_option maxHeartbeats 1000000
variable {V : Type} (K : Structures.Complex V)

private def model : P202.Cellular.AbstractSimplicialComplex V where
  simplices := {s | s ∈ K.faces ∧ s.Nonempty}
  nonempty _ h := h.2
  face h sub ne := ⟨K.down h.1 sub, ne⟩

private lemma finiteModel [CompactSpace ↥(realization K)] : Finite (model K).Simplex := by
  let U (v : V) := {x : ↥(realization K) | x.val v ≠ 0}
  have ho (v : V) : IsOpen (U v) :=
    isOpen_ne_fun ((continuous_apply v).comp continuous_subtype_val) continuous_const
  have hc : univ ⊆ ⋃ v, U v := by
    intro x _
    obtain ⟨s, hs, _, _, hsum⟩ := mem_iUnion₂.mp x.property
    apply mem_iUnion.mpr
    by_contra! h
    have hz : ∀ v, x.val v = 0 := fun v => not_ne_iff.mp (h v)
    simp [hz] at hsum
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  apply Set.Finite.to_subtype
  apply (t.finite_toSet.biUnion (fun v _ => K.finiteStar v)).subset
  intro s hs
  obtain ⟨v,hv⟩ := hs.2
  let x : ↥(realization K) := ⟨fun w => if w = v then 1 else 0,
    mem_iUnion₂.mpr ⟨s, hs.1, by intro w; by_cases hw : w = v <;> simp [hw],
      by intro w hw; simp [show w ≠ v by rintro rfl; contradiction],
      by simp [hv]⟩⟩
  obtain ⟨w, hw, h⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  have : w = v := by simpa [U, x] using h
  subst w
  exact mem_iUnion₂.mpr ⟨v, hw, hs.1, hv⟩

private def coordinates : (model K).Realization → ↥(realization K) :=
  fun p => ⟨p.val.weights, mem_iUnion₂.mpr ⟨p.val.weights.support, p.property.1,
    p.val.nonneg, fun _ h => Finsupp.notMem_support_iff.mp h, p.val.total⟩⟩

private lemma bijective_coordinates : Function.Bijective (coordinates K) := by
  constructor
  · intro p q h
    exact Subtype.ext (Convexity.StdSimplex.ext (Finsupp.ext
      (congrFun (congrArg Subtype.val h))))
  · intro x
    obtain ⟨s, hs, hn, hz, ht⟩ := mem_iUnion₂.mp x.property
    let w := Finsupp.onFinset s x.val (fun i hi => by_contra fun h => hi (hz i h))
    have sub : w.support ⊆ s := by
      intro i hi
      exact by_contra fun h => Finsupp.mem_support_iff.mp hi (hz i h)
    have total : w.sum (fun _ r => r) = 1 := by
      rw [Finsupp.sum_of_support_subset w sub _ (by simp)]
      exact ht
    let p : Convexity.StdSimplex ℝ V := ⟨w, hn, total⟩
    exact ⟨⟨p, K.down hs sub, Convexity.StdSimplex.support_weights_nonempty p⟩, rfl⟩

private lemma continuous_coordinates : Continuous (coordinates K) := by
  apply Continuous.subtype_mk
  change Continuous[⨆ s : (model K).Simplex,
    TopologicalSpace.coinduced ((model K).simplexChart s) inferInstance, _]
    (fun p : (model K).Realization => (p.val.weights : V → ℝ))
  rw [continuous_iSup_dom]
  intro s
  rw [continuous_coinduced_dom]
  apply continuous_pi
  intro v
  exact (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) v).comp
    (Convexity.StdSimplex.continuous_map ℝ (Subtype.val : s.1 → V))

private lemma compactModel (L : P202.Cellular.AbstractSimplicialComplex V) [Finite L.Simplex] :
    CompactSpace L.Realization := by
  constructor
  have eq : (univ : Set L.Realization) = ⋃ s, range (L.simplexChart s) := by
    refine eq_univ_of_forall (fun p => mem_iUnion.mpr ?_) |>.symm
    exact ⟨⟨p.val.weights.support, p.property⟩,
      (P202.Topology.simplicialChart_range _ _ _).mpr (Finset.Subset.refl _)⟩
  rw [eq]
  exact isCompact_iUnion fun s => isCompact_range (P202.Topology.simplicialChartContinuous L s)

private lemma presentation (L : P202.Cellular.AbstractSimplicialComplex V) [Finite L.Simplex]
    (hc : ConnectedSpace L.Realization) (p : L.Realization) :
    Group.IsFinitelyPresented (P202Specs.Topology.Pi1 L.Realization p) := by
  obtain ⟨C, e, _⟩ := P202.Topology.simplicialRealizationCW L
  let : CWStructure L.Realization := C
  let f : (Σ n, Cell L.Realization n) → L.Simplex := fun a => (e a.1 a.2).val
  have : Finite (Σ n, Cell L.Realization n) := by
    apply Finite.of_injective f
    rintro ⟨n,a⟩ ⟨m,b⟩ h
    change (e n a).val = (e m b).val at h
    have eq := (e n a).property
    rw [h, (e m b).property] at eq
    have : n = m := Nat.succ.inj eq.symm
    subst m
    exact congrArg (Sigma.mk n) ((e n).injective (Subtype.ext h))
  have cells (k : ℕ) : Finite (Cell L.Realization k) :=
    Finite.of_injective (fun a : Cell L.Realization k => (⟨k,a⟩ : Σ n, Cell L.Realization n))
      (by intro a b h; simpa using h)
  obtain ⟨D,iso,_⟩ := P202.Topology.finiteCWPresentation hc p
  have := (Set.finite_range D.relator).to_subtype
  exact Group.IsFinitelyPresented.equiv iso

theorem source : NormalPiSpec.sourceType := by
  intro X Y n z ξ x B
  have := B.L.R.compact
  obtain ⟨V,K,h,_⟩ := Triangulations.compact B.L.R.M B.L.R.compact
  have : CompactSpace ↥(realization K) := h.symm.compactSpace
  have := finiteModel K
  have := compactModel (model K)
  let e := (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_coordinates K)) (continuous_coordinates K)).trans h
  have := presentation (model K) (e.connectedSpace_iff.mpr B.conn) (e.symm B.m)
  exact Group.IsFinitelyPresented.equiv
    (P202.Topology.pointedHomeomorphEquiv e _ B.m (e.apply_symm_apply B.m))

end IndexGeometry.TOP08.NormalPi
