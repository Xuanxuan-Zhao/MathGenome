import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BaireGroup
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Baire.Lemmas

namespace PC2D1.FND06
open Set Filter
open scoped Pointwise Topology symmDiff
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem inv_mul_mem_nhds_one_of_nonmeagre {A : Set G}
    (ha : ¬ IsMeagre A) (hb : BaireMeasurableSet A) : A⁻¹ * A ∈ 𝓝 (1 : G) := by
  obtain ⟨U, ho, hm⟩ := (baire_iff_open_symmDiff A).mp hb
  have hu : U.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hm
    exact ha (hm.mono fun _ hx => Set.mem_symmDiff.mpr (Or.inl ⟨hx, id⟩))
  obtain ⟨u, hu⟩ := hu
  have hn : {g : G | u * g ∈ U} ∈ 𝓝 (1 : G) :=
    (ho.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hu)
  refine mem_of_superset hn fun g hg => ?_
  let e := Homeomorph.mulRight g
  have hne : (U ∩ e ⁻¹' U).Nonempty := ⟨u, hu, hg⟩
  have hbig := not_isMeagre_open_of_nonmeagre ha (ho.inter (ho.preimage e.continuous)) hne
  by_contra h
  apply hbig
  refine (hm.union (hm.preimage_of_isOpenMap e.continuous e.isOpenMap)).mono ?_
  rintro x ⟨hx, hxg⟩
  by_cases hxa : x ∈ A
  · right
    apply Set.mem_symmDiff.mpr
    refine Or.inr ⟨hxg, fun hxga => h ?_⟩
    exact Set.mem_mul.mpr ⟨x⁻¹, by simpa using hxa, x * g, hxga, inv_mul_cancel_left x g⟩
  · exact Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨hx, hxa⟩))

theorem continuous_of_baire_preimages [BaireSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace.SeparableSpace H] (f : G →* H)
    (hf : ∀ U : Set H, IsOpen U → BaireMeasurableSet (f ⁻¹' U)) : Continuous f := by
  apply continuous_of_tendsto_nhds_one f
  intro W hw
  have hpair : (fun p : H × H => p.1⁻¹ * p.2) ⁻¹' W ∈ 𝓝 ((1 : H), (1 : H)) :=
    (continuous_fst.inv.mul continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hw)
  obtain ⟨U, T, hu, h1, ht, h2, hsub⟩ := mem_nhds_prod_iff'.mp hpair
  let V := U ∩ T
  have hv : IsOpen V := hu.inter ht
  have hv1 : (1 : H) ∈ V := ⟨h1, h2⟩
  let A := fun d : H => f ⁻¹' {y | d⁻¹ * y ∈ V}
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense H
  have hex : ∃ d ∈ D, ¬ IsMeagre (A d) := by
    by_contra! hall
    apply not_isMeagre_of_isOpen (isOpen_univ : IsOpen (univ : Set G)) univ_nonempty
    refine (isMeagre_biUnion hc hall).mono fun x _ => ?_
    have ho : IsOpen {d : H | d⁻¹ * f x ∈ V} :=
      hv.preimage (continuous_inv.mul continuous_const)
    obtain ⟨d, hdx, hdD⟩ := hd.inter_open_nonempty _ ho ⟨f x, by simpa using hv1⟩
    exact mem_iUnion₂.mpr ⟨d, hdD, hdx⟩
  obtain ⟨d, _, hnm⟩ := hex
  have hb : BaireMeasurableSet (A d) :=
    hf _ (hv.preimage (continuous_const.mul continuous_id))
  change f ⁻¹' W ∈ 𝓝 (1 : G)
  refine mem_of_superset (inv_mul_mem_nhds_one_of_nonmeagre hnm hb) ?_
  intro g hg
  obtain ⟨a, ha, b, hb', rfl⟩ := Set.mem_mul.mp hg
  have hax : d⁻¹ * f a⁻¹ ∈ V := Set.mem_inv.mp ha
  have hbx : d⁻¹ * f b ∈ V := hb'
  have hmem : (d⁻¹ * f a⁻¹)⁻¹ * (d⁻¹ * f b) ∈ W :=
    hsub (a := (d⁻¹ * f a⁻¹, d⁻¹ * f b)) ⟨hax.1, hbx.2⟩
  change f (a * b) ∈ W
  simpa [mul_assoc] using hmem

end PC2D1.FND06
