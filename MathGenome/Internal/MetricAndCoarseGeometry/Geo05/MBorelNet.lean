import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MBorelNet

open scoped NNReal

namespace Geo05

private theorem exists_first_minimizer {ι : Type*} [Finite ι] [Nonempty ι]
    [LinearOrder ι] (d : ι → ℝ) :
    ∃ i, (∀ j, d i ≤ d j) ∧ (∀ j < i, d i < d j) := by
  obtain ⟨k, _, hk⟩ := Set.exists_min_image Set.univ d Set.finite_univ Set.univ_nonempty
  let M : Set ι := {i | d i = d k}
  have hM : M.Nonempty := ⟨k, rfl⟩
  obtain ⟨i, hi, hfirst⟩ := Set.exists_min_image M id (Set.toFinite M) hM
  have hvalue : d i = d k := hi
  have hmin (j : ι) : d i ≤ d j := hvalue ▸ hk j (Set.mem_univ j)
  refine ⟨i, hmin, fun j hj => (hmin j).lt_of_ne ?_⟩
  intro heq
  have hjM : j ∈ M := heq.symm.trans hvalue
  exact (not_le_of_gt hj) (hfirst j hjM)

theorem exists_borel_nearest_net : Specs.Geo05.exists_borel_nearest_net := by
  classical
  intro Z _ _ _ A hA hne δ hδ
  obtain ⟨N, hNA, hNfin, hNcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact hδ.ne' hA
  have hnet : IsNet δ A N := ⟨hNA, hNcover⟩
  have hcover := isDenseWithin_iff.mp hnet.2
  have hNne : N.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨y, hy, _⟩ := hcover a ha
    exact ⟨y, hy⟩
  let : Nonempty N := hNne.to_subtype
  let : Fintype N := hNfin.fintype
  let n := Fintype.card N
  let e : N ≃ Fin n := Fintype.equivFin N
  let : Nonempty (Fin n) := Nonempty.map e inferInstance
  let c (i : Fin n) : A := ⟨e.symm i, hNA (e.symm i).property⟩
  have hrange : (Set.range fun i => (c i : Z)) = N := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hy
      exact ⟨e ⟨y, hy⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)⟩
  choose pick hpick using fun z : Z =>
    exists_first_minimizer (fun i : Fin n => dist z (c i : Z))
  let f (z : Z) := c (pick z)
  have hcell (i : Fin n) :
      MeasurableSet {z : Z | pick z = i} := by
    have heq : {z : Z | pick z = i} =
        (⋂ j : Fin n, {z : Z | dist z (c i : Z) ≤ dist z (c j : Z)}) ∩
        (⋂ j : {j : Fin n // j < i}, {z : Z | dist z (c i : Z) < dist z (c j : Z)}) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro rfl
        exact ⟨(hpick z).1, fun j => (hpick z).2 j j.property⟩
      · rintro ⟨hmin, hfirst⟩
        rcases lt_trichotomy (pick z) i with h | h | h
        · exact False.elim ((not_lt_of_ge ((hpick z).1 i)) (hfirst ⟨pick z, h⟩))
        · exact h
        · exact False.elim ((not_lt_of_ge (hmin (pick z))) ((hpick z).2 i h))
    rw [heq]
    exact (MeasurableSet.iInter fun _ =>
      (isClosed_le (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).measurableSet).inter
      (MeasurableSet.iInter fun _ =>
        (isOpen_lt (continuous_id.dist continuous_const)
          (continuous_id.dist continuous_const)).measurableSet)
  have hf : Measurable f := by
    intro s _
    have heq : f ⁻¹' s = ⋃ i : {i : Fin n // c i ∈ s}, {z : Z | pick z = i} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hz
        exact ⟨⟨pick z, hz⟩, rfl⟩
      · rintro ⟨i, hi⟩
        simpa only [f, hi] using i.property
    rw [heq]
    exact MeasurableSet.iUnion fun i => hcell i
  refine ⟨n, c, f, hrange.symm ▸ hnet, hf, Set.finite_range c |>.subset ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact Set.mem_range_self (pick z)
  · intro z
    exact ⟨pick z, rfl, hpick z⟩
  · intro z
    obtain ⟨a, ha, hdist⟩ := hA.exists_infDist_eq_dist hne z
    obtain ⟨y, hy, hay⟩ := hcover a ha
    obtain ⟨i, hi⟩ : y ∈ Set.range (fun i => (c i : Z)) := hrange.symm ▸ hy
    calc
      dist z (f z : Z) ≤ dist z (c i : Z) := (hpick z).1 i
      _ = dist z y := congrArg (dist z) hi
      _ ≤ dist z a + dist a y := dist_triangle z a y
      _ ≤ Metric.infDist z A + (δ : ℝ) := by rw [hdist]; exact add_le_add_right hay _

theorem exists_borel_finite_approximation_id :
    Specs.Geo05.exists_borel_finite_approximation_id := by
  intro Z _ _ _ _ _ δ hδ
  obtain ⟨_, _, f, _, hf, hfin, _, hdist⟩ :=
    exists_borel_nearest_net (A := (Set.univ : Set Z)) isCompact_univ Set.univ_nonempty hδ
  refine ⟨fun z => (f z : Z), measurable_subtype_coe.comp hf, ?_, ?_⟩
  · exact (hfin.image Subtype.val).subset (by rintro _ ⟨z, rfl⟩; exact ⟨f z, ⟨z, rfl⟩, rfl⟩)
  · intro z
    simpa only [Metric.infDist_zero_of_mem (Set.mem_univ z), zero_add] using hdist z

end Geo05
