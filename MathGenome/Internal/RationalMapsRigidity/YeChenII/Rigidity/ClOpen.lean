import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClOpen
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClHyper
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRoots
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClTrap
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter Topology
open ClParamdefsSpec (CoefficientIndex)
local notation "chartDomain" => ClParamdefsSpec.rationalChartDomain
local notation "chartRat" => ClParamdefsSpec.ratInCoefficientChart
open ClRootsSpec (criticalWeight)
open private jointRatIterate range_iterates_of_fixed from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClTrap
open private sphere_disk_basis from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract

private theorem finite_entry_of_tendsToCycle {d : ℕ} {f : Rat d}
    {C : Cycle f} {c : S} {O : Set S} (h : TendsToCycle c C)
    (hO : IsOpen O) (hCO : C.val ⊆ O) : ∃ n : ℕ, ratIterate f n c ∈ O := by
  obtain ⟨a, p, hp, hC⟩ := C.property
  have hr := range_iterates_of_fixed hp.1 hp.2.1
  have hfin : C.val.Finite := by
    rw [hC, ← hr]
    exact finite_range _
  let : Finite C.val := hfin
  have hballs (b : C.val) : ∃ r > (0 : ℝ), ∀ x, sphericalDist x b.val < r → x ∈ O :=
    sphere_disk_basis b.val (hO.mem_nhds (hCO b.property))
  choose r hrpos hrsub using hballs
  have hlim (b : C.val) :
      ∀ᶠ n in atTop, sphericalDistToSet (ratIterate f n c) C.val < r b :=
    h.eventually (gt_mem_nhds (hrpos b))
  obtain ⟨n, hn⟩ := (eventually_all.mpr hlim).exists
  have hne : C.val.Nonempty := by
    rw [hC]
    exact ⟨a, 0, rfl⟩
  obtain ⟨m, hm⟩ := (hfin.image (sphericalDist (ratIterate f n c))).isCompact.exists_isLeast
    (hne.image _)
  obtain ⟨b, hb, rfl⟩ := hm.1
  have hdist := hn ⟨b, hb⟩
  change sInf (sphericalDist (ratIterate f n c) '' C.val) < r ⟨b, hb⟩ at hdist
  rw [hm.csInf_eq] at hdist
  exact ⟨n, hrsub ⟨b, hb⟩ _ hdist⟩

private theorem attracting_basin_near {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    (t₀ : chartDomain i) (c : S)
    (C : Cycle (chartRat (by omega) i t₀))
    (hC : IsAttractingCycle C) (hc : TendsToCycle c C) :
    ∃ O : Set S, IsOpen O ∧ c ∈ O ∧
      ∀ᶠ t : chartDomain i in 𝓝 t₀, ∀ y ∈ O,
        ∃ C' : Cycle (chartRat (by omega) i t),
          IsAttractingCycle C' ∧ TendsToCycle y C' := by
  let base := chartRat (by omega : 1 ≤ d) i t₀
  obtain ⟨a, p, hp, hCa⟩ := C.property
  have ha : a ∈ C.val := by
    rw [hCa]
    exact ⟨0, rfl⟩
  obtain ⟨r, V, hVopen, hV₀, hVsub, b, μ, C', _, hD, _, _, _, hcycles, hentry⟩ :=
    attracting_cycle_trapping hd i t₀ C hC a p ha hp (fun _ => univ)
      (fun _ => ⟨isOpen_univ, mem_univ _⟩)
  let D : Fin p → Set S := fun j => ClTrapSpec.disk (ratIterate base j.val a) (r j)
  have hcover : C.val ⊆ ⋃ j, D j := by
    rw [hCa, ← range_iterates_of_fixed hp.1 hp.2.1]
    rintro _ ⟨j, rfl⟩
    exact mem_iUnion.mpr ⟨j, (hD j).2.2.1⟩
  obtain ⟨n, hn⟩ := finite_entry_of_tendsToCycle hc
    (isOpen_iUnion fun j => (hD j).2.1) hcover
  obtain ⟨j, hj⟩ := mem_iUnion.mp hn
  have hcont : Continuous (fun u : chartDomain i × S =>
      ratIterate (chartRat (by omega : 1 ≤ d) i u.1) n u.2) :=
    (jointRatIterate n).comp
      (((rat_coefficient_charts hd).2.1 i).continuous.comp continuous_fst |>.prodMk
        continuous_snd)
  have hvalid : {u : chartDomain i × S | ratIterate (chartRat (by omega) i u.1) n u.2 ∈
      D j} ∈ 𝓝 (t₀, c) :=
    hcont.continuousAt.preimage_mem_nhds ((hD j).2.1.mem_nhds hj)
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hvalid
  obtain ⟨O, hOW, hO, hcO⟩ := mem_nhds_iff.mp hW
  refine ⟨O, hO, hcO, ?_⟩
  filter_upwards [hU, continuous_subtype_val.continuousAt.preimage_mem_nhds
    (hVopen.mem_nhds hV₀)] with t ht htV
  intro y hy
  have hyD : ratIterate (chartRat (by omega : 1 ≤ d) i t) n y ∈ D j :=
    @hUW (t, y) ⟨ht, hOW hy⟩
  let t' : V := ⟨t.val, htV⟩
  exact ⟨C' t', (hcycles t').1, hentry t' y n j hyD⟩

/-- The hyperbolic locus is open in the uniform spherical topology. -/
theorem hyperbolic_isOpen : ClOpenSpec.hyperbolic_isOpen_type := by
  intro d hd
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  change Hyperbolic f at hf
  obtain ⟨_, hemb, hcover⟩ := rat_coefficient_charts hd
  obtain ⟨i, t₀, rfl⟩ := hcover f
  rw [← (hemb i).map_nhds_eq t₀]
  change ∀ᶠ t : chartDomain i in 𝓝 t₀,
    Hyperbolic (chartRat (by omega : 1 ≤ d) i t)
  obtain ⟨hvar, _, hweight⟩ := criticalRootVariation hd i
  have hcrit (t : chartDomain i) (z : S) :
      z ∈ criticalSet univ (chartRat (by omega : 1 ≤ d) i t).val ↔
        0 < criticalWeight i t.val z := by
    change (z ∈ univ ∧ 1 < DegreeDefsSpec.localDegree (chartRat (by omega) i t).val z) ↔ _
    rw [hweight t z]
    simp
  let K := {z : S | 0 < criticalWeight i t₀.val z}
  let : Finite K := hvar.1 t₀
  have hbasin (c : K) := hf c.val ((hcrit t₀ c.val).mpr c.property)
  have hnear (c : K) : ∃ O : Set S, IsOpen O ∧ c.val ∈ O ∧
      ∀ᶠ t : chartDomain i in 𝓝 t₀, ∀ y ∈ O,
        ∃ C' : Cycle (chartRat (by omega) i t),
          IsAttractingCycle C' ∧ TendsToCycle y C' := by
    obtain ⟨C, hC, hc⟩ := hbasin c
    exact attracting_basin_near hd i t₀ c.val C hC hc
  choose O hO hcO hstay using hnear
  have hOopen : IsOpen (⋃ c, O c) := isOpen_iUnion hO
  have hKO : K ⊆ ⋃ c, O c := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hcO ⟨z, hz⟩⟩
  filter_upwards [hvar.2.2 t₀ _ hOopen hKO, eventually_all.mpr hstay] with t ht hOstay
  intro z hz
  obtain ⟨c, hc⟩ := mem_iUnion.mp (ht ((hcrit t z).mp hz))
  exact hOstay c z hc

end YeChenII
