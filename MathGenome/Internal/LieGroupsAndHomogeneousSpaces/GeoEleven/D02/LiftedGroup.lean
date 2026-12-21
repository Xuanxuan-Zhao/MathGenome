import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverDefinitions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LiftedGroup
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Product

open scoped ContDiff Manifold Pointwise
open Set Function

namespace GeoEleven.D02

private theorem simplyConnectedSpace_prod (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace A] [SimplyConnectedSpace B] : SimplyConnectedSpace (A × B) := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, ?_⟩
  intro x y p q
  obtain ⟨h₁⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_fst)
    (q.map continuous_fst)
  obtain ⟨h₂⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_snd)
    (q.map continuous_snd)
  exact ⟨Path.Homotopic.prodHomotopy h₁ h₂⟩

section Lift

variable {C G : Type*} [TopologicalSpace C] [TopologicalSpace G]
  [Group G] [IsTopologicalGroup G] [LocallyPathConnectedSpace C] [SimplyConnectedSpace C]

/-- The covering group law is determined by pointed lifts of multiplication and inversion. -/
private theorem existsUnique_groupLaw {p : C → G} {e : C}
    (hp : IsCoveringMap p) (he : p e = 1) :
    ∃! law : Group C, GeoElevenSpecs.D02.IsLiftedGroupLaw p e law := by
  let : SimplyConnectedSpace (C × C) := simplyConnectedSpace_prod C C
  let baseMul : C(C × C, G) :=
    ⟨fun z => p z.1 * p z.2,
      (hp.continuous.comp continuous_fst).mul (hp.continuous.comp continuous_snd)⟩
  let baseInv : C(C, G) := ⟨fun x => (p x)⁻¹, hp.continuous.inv⟩
  obtain ⟨m, ⟨hm, hm_comp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts baseMul (e, e) e (by simp [baseMul, he])
  obtain ⟨i, ⟨hi, hi_comp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts baseInv e e (by simp [baseInv, he])
  have pm (x y : C) : p (m (x, y)) = p x * p y := congrFun hm_comp (x, y)
  have pi (x : C) : p (i x) = (p x)⁻¹ := congrFun hi_comp x
  have assoc (x y z : C) : m (m (x, y), z) = m (x, m (y, z)) := by
    have h := hp.eq_of_comp_eq
      (g₁ := fun a : C × C × C => m (m (a.1, a.2.1), a.2.2))
      (g₂ := fun a : C × C × C => m (a.1, m (a.2.1, a.2.2)))
      (m.continuous.comp ((m.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
      (m.continuous.comp (continuous_fst.prodMk (m.continuous.comp continuous_snd)))
      (funext fun a => by simp only [comp_apply, pm, mul_assoc])
      (e, e, e) (by simp only [hm])
    exact congrFun h (x, y, z)
  have unit (x : C) : m (e, x) = x := by
    have h := hp.eq_of_comp_eq (g₁ := fun a => m (e, a)) (g₂ := id)
      (m.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
      (funext fun a => by simp only [comp_apply, id_eq, pm, he, one_mul]) e hm
    exact congrFun h x
  have inv (x : C) : m (i x, x) = e := by
    have h := hp.eq_of_comp_eq (g₁ := fun a => m (i a, a)) (g₂ := fun _ => e)
      (m.continuous.comp (i.continuous.prodMk continuous_id)) continuous_const
      (funext fun a => by simp only [comp_apply, pm, pi, inv_mul_cancel, he])
      e (by simpa only [hi] using hm)
    exact congrFun h x
  let law : Group C := by
    let : Mul C := ⟨fun x y => m (x, y)⟩
    let : Inv C := ⟨i⟩
    let : One C := ⟨e⟩
    exact Group.ofLeftAxioms assoc unit inv
  have compatible : GeoElevenSpecs.D02.IsLiftedGroupLaw p e law := by
    refine ⟨?_, rfl, pm⟩
    exact { continuous_mul := m.continuous, continuous_inv := i.continuous }
  refine ⟨law, compatible, ?_⟩
  intro other ho
  let : Group C := other
  obtain ⟨ht, hOne, hMul⟩ := ho
  let : IsTopologicalGroup C := ht
  have h := hp.eq_of_comp_eq (g₁ := fun a : C × C => a.1 * a.2) (g₂ := m)
    continuous_mul m.continuous
    (funext fun a => (hMul a.1 a.2).trans (pm a.1 a.2).symm)
    (e, e) (by change e * e = m (e, e); rw [hm, ← hOne, one_mul])
  exact Group.ext (funext fun x => funext fun y => congrFun h (x, y))

end Lift

/-- Pull back each base chart through a sheet at the chosen point of the total space. -/
@[instance_reducible]
private noncomputable def coveringCharts {E G C : Type*}
    [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace C] [ChartedSpace E G]
    {p : C → G} (hp : IsCoveringMap p) : ChartedSpace E C := by
  let sheet (x : C) := (hp.isLocalHomeomorph x).choose
  let chart (x : C) := (sheet x).trans (chartAt E (p x))
  exact
    { atlas := range chart
      chartAt := chart
      mem_chart_source := fun x => by
        obtain ⟨hx, he⟩ := (hp.isLocalHomeomorph x).choose_spec
        change x ∈ ((sheet x).trans (chartAt E (p x))).source
        rw [OpenPartialHomeomorph.trans_source]
        refine ⟨hx, ?_⟩
        change (sheet x) x ∈ (chartAt E (p x)).source
        rw [show (sheet x) x = p x from (congrFun he x).symm]
        exact mem_chart_source E (p x)
      chart_mem_atlas := fun x => mem_range_self x }

section Manifold

variable {E G C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [fd : FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [haus : T2Space G] [countable : SecondCountableTopology G] [charts : ChartedSpace E G]
  [smooth : IsManifold 𝓘(ℝ, E) ∞ G] [lie : LieGroup 𝓘(ℝ, E) ∞ G]
  [conn : ConnectedSpace G] [TopologicalSpace C]

include fd haus countable charts smooth lie conn

set_option linter.unusedSectionVars false in
set_option linter.overlappingInstances false in
/-- A based universal cover of a connected Lie group has a unique topological group law. -/
theorem existsUnique_liftedGroup (p : C → G) (e : C) (h : BasedUniversalCover p e 1) :
    ∃! law : Group C, GeoElevenSpecs.D02.IsLiftedGroupLaw p e law := by
  obtain ⟨⟨hp, -, he⟩, hc⟩ := h
  let : SimplyConnectedSpace C := hc
  let : ChartedSpace E C := coveringCharts hp
  let : LocallyPathConnectedSpace C := ChartedSpace.locallyPathConnectedSpace E C
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  exact existsUnique_groupLaw hp he

set_option linter.overlappingInstances false in
/-- The covering topology satisfies the Hausdorff and countability conventions. -/
theorem liftedGroupTopology (p : C → G) (e : C) (h : BasedUniversalCover p e 1) :
    T2Space C ∧ SecondCountableTopology C ∧ SigmaCompactSpace C := by
  obtain ⟨law, hlaw, -⟩ := existsUnique_liftedGroup (E := E) p e h
  let : Group C := law
  let : IsTopologicalGroup C := hlaw.1
  obtain ⟨⟨hp, -, -⟩, hc⟩ := h
  let : SimplyConnectedSpace C := hc
  let : T2Space C := by
    constructor
    intro x y hxy
    by_cases hEq : p x = p y
    · exact hp.isSeparatedMap x y hEq hxy
    · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hEq
      exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hp.continuous, hV.preimage hp.continuous,
        hx, hy, hd.preimage p⟩
  let : ChartedSpace E C := coveringCharts hp
  let : LocallyCompactSpace C := ChartedSpace.locallyCompactSpace E C
  obtain ⟨V, hV, h1V, hK⟩ := exists_isOpen_mem_isCompact_closure (1 : C)
  let U := V ∩ V⁻¹
  have hU : IsOpen U := hV.inter hV.inv
  have h1 : (1 : C) ∈ U := ⟨h1V, by simpa using h1V⟩
  have hsymm : U⁻¹ = U := by simp [U, inter_comm]
  have hcompact : IsCompact (closure U) :=
    hK.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  let H : Subgroup C :=
    { carrier := {x | ∃ n : ℕ, x ∈ U ^ n}
      one_mem' := ⟨1, by simpa using h1⟩
      mul_mem' := by
        rintro x y ⟨m, hx⟩ ⟨n, hy⟩
        exact ⟨m + n, by rw [pow_add]; exact Set.mul_mem_mul hx hy⟩
      inv_mem' := by
        rintro x ⟨n, hx⟩
        refine ⟨n, ?_⟩
        have hmem : x⁻¹ ∈ (U ^ n)⁻¹ := by simpa using hx
        simpa [← inv_pow, hsymm] using hmem }
  have hUH : U ⊆ H := fun x hx => ⟨1, by simpa using hx⟩
  have ho : IsOpen (H : Set C) :=
    H.isOpen_of_mem_nhds (Filter.mem_of_superset (hU.mem_nhds h1) hUH)
  have htotal : (H : Set C) = univ :=
    (isClopen_iff.mp ⟨H.isClosed_of_isOpen ho, ho⟩).resolve_left
      (nonempty_iff_ne_empty.mp ⟨1, H.one_mem⟩)
  have hcompactPow (n : ℕ) : IsCompact (closure U ^ n) := by
    induction n with
    | zero => simpa only [pow_zero, Set.singleton_one] using
        (isCompact_singleton (x := (1 : C)))
    | succ n ih => rw [pow_succ]; exact ih.mul hcompact
  let : SigmaCompactSpace C := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨fun n => closure U ^ n, hcompactPow, eq_univ_of_forall fun x => by
      have hx : x ∈ (H : Set C) := by rw [htotal]; trivial
      obtain ⟨n, hn⟩ := hx
      exact mem_iUnion.mpr ⟨n, Set.pow_subset_pow_left subset_closure hn⟩⟩
  exact ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact E C, inferInstance⟩

end Manifold
end GeoEleven.D02
