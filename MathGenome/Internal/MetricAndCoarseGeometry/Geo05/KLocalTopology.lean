import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSmallBalls
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KContractible
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalTopology

/-! The local topology needed for the covering-space argument in C04.05. -/

set_option autoImplicit false

open scoped Topology
open unitInterval

namespace Geo05.KLocalTopology

universe u

variable {X : Type u} [MetricSpace X]

private theorem catZeroBallInNeighborhood (hX : LengthSpace X) (h : LocallyCATZero X)
    (x : X) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ V ∧ CAT 0 (Metric.ball x r) := by
  obtain ⟨R, hR, hballs⟩ := hasConvexCATZeroBalls_of_locallyCATZero hX h x
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hV
  let r := min (R / 2) ε
  have hr : 0 < r := lt_min (half_pos hR) hε
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  exact ⟨r, hr, (Metric.ball_subset_ball (min_le_right _ _)).trans hsub, (hballs r hr hrR).1⟩

/-- Open CAT(0) balls give a basis of contractible, path-connected neighborhoods. -/
theorem contractibleNeighborhoodBasis (hX : LengthSpace X) (h : LocallyCATZero X)
    (x : X) (V : Set X) (hV : V ∈ 𝓝 x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ContractibleSpace U ∧ IsPathConnected U := by
  obtain ⟨r, hr, hsub, hcat⟩ := catZeroBallInNeighborhood hX h x hV
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have : Nonempty (Metric.ball x r) := ⟨⟨x, hx⟩⟩
  have : ContractibleSpace (Metric.ball x r) := KContractible.contractibleSpace hcat
  exact ⟨Metric.ball x r, Metric.isOpen_ball, hx, hsub, inferInstance,
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance⟩

theorem locallyPathConnectedSpace (hX : LengthSpace X) (h : LocallyCATZero X) :
    LocallyPathConnectedSpace X := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro V hV
  obtain ⟨U, hopen, hx, hsub, _, hpath⟩ := contractibleNeighborhoodBasis hX h x V hV
  exact ⟨U, hopen.mem_nhds hx, hpath, hsub⟩

/-- Contract a loop in a small ball through paths keeping its basepoint fixed. -/
theorem semilocallySimplyConnected (hX : LengthSpace X) (h : LocallyCATZero X) :
    P202Specs.Topology.SemilocallySimplyConnected X := by
  intro x
  obtain ⟨r, hr, _, hcat⟩ := catZeroBallInNeighborhood hX h x Filter.univ_mem
  let o : Metric.ball x r := ⟨x, Metric.mem_ball_self hr⟩
  obtain ⟨H, hH, _, hzero, hone, hfixed⟩ := KContractible.geodesicContraction hcat o
  refine ⟨Metric.ball x r, Metric.isOpen_ball, o.property, ?_⟩
  intro a ha
  let aBall (t : I) : Metric.ball x r := ⟨a t, ha t⟩
  have hcont : Continuous aBall := a.continuous.subtype_mk ha
  have hh : Path.Homotopic a (Path.refl x) := by
    refine ⟨{
      toFun := fun z => (H (aBall z.2, z.1)).val
      continuous_toFun := continuous_subtype_val.comp
        (hH.comp ((hcont.comp continuous_snd).prodMk continuous_fst))
      map_zero_left := fun t => congrArg Subtype.val (hzero (aBall t))
      map_one_left := fun t => congrArg Subtype.val (hone (aBall t))
      prop' := ?_ }⟩
    intro t s hs
    have hsx : a s = x := by
      rcases hs with hs | hs
      · exact (congrArg a hs).trans a.source
      · have hs' : s = 1 := hs
        exact (congrArg a hs').trans a.target
    have hso : aBall s = o := Subtype.ext hsx
    change (H (aBall s, t)).val = a s
    rw [hso, hfixed, hsx]
  change P202Specs.Topology.ofClass (Path.Homotopic.Quotient.mk a) =
    P202Specs.Topology.ofClass (Path.Homotopic.Quotient.mk (Path.refl x))
  exact congrArg P202Specs.Topology.ofClass (Path.Homotopic.Quotient.eq.mpr hh)

theorem pathConnectedSpace [ConnectedSpace X] (hX : LengthSpace X) (h : LocallyCATZero X) :
    PathConnectedSpace X := by
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace hX h
  exact PathConnectedSpace.of_locallyPathConnectedSpace

end Geo05.KLocalTopology
