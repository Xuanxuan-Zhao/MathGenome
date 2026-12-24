import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Basin
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
import Batteries.Tactic.OpenPrivate

open Set Filter Function
open scoped Topology

namespace YeChenII

open BasinSpec
open GermSpec (Holomorphic ComponentwiseNonconstant criticalPoints chosenChart chart
  derivativeNorm density)
open LiftSpec (HolomorphicCover)
open RadiusSpec (radius Hyperbolic)
open private fatouComponent_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents
open private iterate_holomorphic pointwise_at from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private orbit_step cycle_period_at iterate_mul_fixed mul_tendsto_atTop from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private holomorphic_restrict density_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private critical_closed nonconstant_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper

private theorem forwardOrbit_eq_cycle {d : ℕ} {f : Rat d} {C : Cycle f} {a : S}
    (ha : a ∈ C.val) : forwardOrbit f a = C.val := by
  obtain ⟨b, p, hp, hCb⟩ := C.property
  apply Subset.antisymm
  · rintro _ ⟨n, rfl⟩
    exact orbit_step hCb ha n
  · rw [hCb] at ha ⊢
    obtain ⟨k, rfl⟩ := ha
    rintro _ ⟨j, rfl⟩
    have hk : k ≤ p * k := by
      simpa using Nat.mul_le_mul_right k hp.1
    refine ⟨j + (p * k - k), ?_⟩
    change f.val^[j + (p * k - k)] (f.val^[k] b) = f.val^[j] b
    rw [← iterate_add_apply, Nat.add_assoc, Nat.sub_add_cancel hk, iterate_add_apply]
    exact congrArg (f.val^[j]) (iterate_mul_fixed f b p hp.2.1 k)

theorem immediateBasinComponent_eq_fatouComponent :
    immediateBasinComponent_eq_fatouComponent_type := by
  intro d f C hC a ha
  obtain ⟨b, p, hp, hCb⟩ := C.property
  have hb : b ∈ C.val := by
    rw [hCb]
    exact ⟨0, rfl⟩
  have hap := cycle_period_at hb ha hp
  have hmult : ‖returnMultiplier f a p‖ < 1 := by
    change ‖CyclesSpec.returnMultiplier f a p‖ < 1
    rw [multiplier_cycle C ha hap]
    exact hC
  have h := fatouComponent_attracting f hap hmult
  have heq : cycleOf f a ⟨p, hap⟩ = C := Subtype.ext (forwardOrbit_eq_cycle ha)
  have hsub : fatouComponent f a ⊆ cycleBasin C := heq ▸ h.2.2
  have hbasin := attracting_basin C hC
  change connectedComponentIn (cycleBasin C) a = connectedComponentIn (fatouSet f) a
  exact (connectedComponentIn_mono a hbasin.2.2.1).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn h.1) hsub)

private theorem rat_global_nonconstant {d : ℕ} (f : Rat d) :
    ComponentwiseNonconstant univ f.val := by
  apply Proper.sphere_componentwiseNonconstant
  by_contra! h
  exact rat_nonconstant f ⟨f.val sphereInfty, funext fun x => h x sphereInfty⟩

private theorem fatouComponent_cover_of_no_criticalPoint {d : ℕ} (f : Rat d) {a : S}
    (ha : a ∈ fatouSet f) (ha' : f.val a ∈ fatouSet f)
    (hn : ∀ x ∈ fatouComponent f a, x ∉ DegreeDefsSpec.criticalSet univ f.val) :
    HolomorphicCover (E := .sphere) (B := .sphere)
      (fatouComponent f a) (fatouComponent f (f.val a)) f.val := by
  have hU := fatouComponent_open f a
  have hV := fatouComponent_open f (f.val a)
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hproper := (fatouComponent_proper f ha).1
  have h := Proper.regular_cover (holomorphic_restrict hf hU (subset_univ _))
    (nonconstant_restrict hf (rat_global_nonconstant f) hU (subset_univ _))
    ⟨a, mem_connectedComponentIn ha⟩ hV (isConnected_connectedComponentIn_iff.mpr ha') hproper
  have hempty : criticalPoints (M := .sphere) (N := .sphere) (fatouComponent f a) f.val = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : 1 < GermSpec.degree (M := .sphere) (N := .sphere) f.val x := hx.2
    rw [Germs.sphere_degree] at hx'
    exact hn x hx.1 ⟨mem_univ x, hx'⟩
  have hvalues : ProperSpec.CriticalValues (M := .sphere) (N := .sphere)
      (fatouComponent f a) f.val = ∅ := by simp [ProperSpec.CriticalValues, hempty]
  dsimp only at h
  rw [hvalues, sdiff_empty] at h
  have hm : fatouComponent f a ⊆ f.val ⁻¹' fatouComponent f (f.val a) := hproper.choose
  rw [inter_eq_left.mpr hm] at h
  exact h

theorem attractingCycle_has_criticalPoint : attractingCycle_has_criticalPoint_type := by
  intro d f hd C hC
  by_contra! hnone
  obtain ⟨a, p, hp, hCa⟩ := C.property
  have ha : a ∈ C.val := by
    rw [hCa]
    exact ⟨0, rfl⟩
  have hbasin := attracting_basin C hC
  have hCmem (n : ℕ) : ratIterate f n a ∈ C.val := by
    rw [hCa]
    exact ⟨n, rfl⟩
  have hFatou (n : ℕ) : ratIterate f n a ∈ fatouSet f :=
    hbasin.2.2.1 (hbasin.1 (hCmem n))
  have hstep (n : ℕ) : HolomorphicCover (E := .sphere) (B := .sphere)
      (fatouComponent f (ratIterate f n a))
      (fatouComponent f (ratIterate f (n + 1) a)) f.val := by
    have hs : ratIterate f (n + 1) a = f.val (ratIterate f n a) := iterate_succ_apply' _ _ _
    rw [hs]
    refine fatouComponent_cover_of_no_criticalPoint f (hFatou n) (hs ▸ hFatou (n + 1)) ?_
    intro x hx
    apply hnone _ ?_ x hx
    exact ⟨hC, _, hCmem n, hbasin.1 (hCmem n),
      (immediateBasinComponent_eq_fatouComponent hC _ (hCmem n)).symm⟩
  have hiter (n : ℕ) : HolomorphicCover (E := .sphere) (B := .sphere)
      (fatouComponent f a) (fatouComponent f (ratIterate f (n + 1) a))
      (ratIterate f (n + 1)) := by
    induction n with
    | zero =>
      simpa only [show ratIterate f 0 a = a from rfl, show ratIterate f (0 + 1) = f.val from
        iterate_one f.val] using hstep 0
    | succ n ih =>
      have hs : ratIterate f (n + 1 + 1) = f.val ∘ ratIterate f (n + 1) :=
        iterate_succ' _ _
      simpa only [← hs] using Lift.holomorphic_cover_comp ih (hstep (n + 1))
  let U := fatouComponent f a
  have hfix : ratIterate f p a = a := hp.2.1
  have hret : HolomorphicCover (E := .sphere) (B := .sphere) U U (ratIterate f p) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.1.ne'
    change HolomorphicCover (E := .sphere) (B := .sphere)
      (fatouComponent f a) (fatouComponent f a)
      (ratIterate f (n + 1))
    have hret := hiter n
    rw [show ratIterate f (n + 1) a = a from hfix] at hret
    exact hret
  have haF : a ∈ fatouSet f := hFatou 0
  have haU : a ∈ U := mem_connectedComponentIn haF
  have hU : Hyperbolic (M := .sphere) U :=
    ⟨fatouComponent_open f a, fatouComponent_diskCover f hd haF⟩
  obtain ⟨π, hπ⟩ := hU.2 a haU
  have hpos := (pointedDiskCover_radius (M := .sphere) hπ).2
  have hiso := coveringRadius_comp_eq hU hU hret a haU
  rw [hfix] at hiso
  have hnorm : derivativeNorm (M := .sphere) (N := .sphere) (ratIterate f p) a =
      ‖returnMultiplier f a p‖ := by
    let c := chosenChart .sphere a
    have hc := Germs.chart_valid .sphere a
    have he := Germs.derivative_norm_in_charts c c (iterate_holomorphic f p)
      (mem_univ a) hc (hfix.symm ▸ hc)
    rw [hfix] at he
    rw [he, mul_div_cancel_right₀ _ (density_pos .sphere (chart c a)).ne']
    rfl
  have hlt : ‖returnMultiplier f a p‖ < 1 := by
    change ‖CyclesSpec.returnMultiplier f a p‖ < 1
    rw [multiplier_cycle C ha hp]
    exact hC
  rw [hnorm] at hiso
  have hcontract := mul_lt_mul_of_pos_right hlt hpos
  rw [one_mul, hiso] at hcontract
  exact (lt_irrefl _) hcontract

private theorem attractingCycles_eq_of_mem_basins {d : ℕ} {f : Rat d} {C D : Cycle f}
    (hC : IsAttractingCycle C) (hD : IsAttractingCycle D) {x : S}
    (hxC : x ∈ cycleBasin C) (hxD : x ∈ cycleBasin D) : C = D := by
  obtain ⟨a, p, hp, hCa⟩ := C.property
  obtain ⟨b, q, hq, hDb⟩ := D.property
  have ha : a ∈ C.val := by
    rw [hCa]
    exact ⟨0, rfl⟩
  have hb : b ∈ D.val := by
    rw [hDb]
    exact ⟨0, rfl⟩
  obtain ⟨U, c, _, hxU, _, hc, hUc⟩ := (attracting_basin C hC).2.2.2 x hxC a p ha hp
  obtain ⟨V, e, _, hxV, _, he, hVe⟩ := (attracting_basin D hD).2.2.2 x hxD b q hb hq
  have hc0 := pointwise_at (hUc 0 hp.1) hxU
  have he0 := pointwise_at (hVe 0 hq.1) hxV
  simp only [Nat.add_zero] at hc0 he0
  change Tendsto (fun n : ℕ => ratIterate f (p * n) x) atTop (𝓝 c) at hc0
  change Tendsto (fun n : ℕ => ratIterate f (q * n) x) atTop (𝓝 e) at he0
  have hc' : Tendsto (fun n : ℕ => ratIterate f (p * (q * n)) x) atTop (𝓝 c) :=
    hc0.comp (mul_tendsto_atTop q hq.1)
  have he' : Tendsto (fun n : ℕ => ratIterate f (p * (q * n)) x) atTop (𝓝 e) := by
    simpa only [Function.comp_def, Nat.mul_left_comm q p] using
      he0.comp (mul_tendsto_atTop p hp.1)
  have hce := tendsto_nhds_unique hc' he'
  exact Subtype.ext ((forwardOrbit_eq_cycle hc).symm.trans (forwardOrbit_eq_cycle (hce.symm ▸ he)))

private theorem rat_criticalSet_finite {d : ℕ} (f : Rat d) :
    (DegreeDefsSpec.criticalSet univ f.val).Finite := by
  let K := criticalPoints (M := .sphere) (N := .sphere) univ f.val
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hn := rat_global_nonconstant f
  have hclosed : IsClosed K := by
    have h := (isClosed_univ : IsClosed (univ : Set S)).isClosedMap_subtype_val _
      (critical_closed hf hn)
    simpa only [Subtype.image_preimage_coe, univ_inter] using h
  have hK := hclosed.isCompact.finite (Germs.discrete_critical hf hn).1
  exact hK

theorem attractingCycles_finite : attractingCycles_finite_type := by
  classical
  intro d f hd
  let A := {C : Cycle f | IsAttractingCycle C}
  have hw (C : A) : ∃ c ∈ DegreeDefsSpec.criticalSet univ f.val, c ∈ cycleBasin C.val := by
    obtain ⟨U, hU, c, hcU, hcrit⟩ := attractingCycle_has_criticalPoint hd C.property
    obtain ⟨_, a, _, _, rfl⟩ := hU
    exact ⟨c, hcrit, connectedComponentIn_subset _ a hcU⟩
  let g (C : A) : S := (hw C).choose
  have hg : Injective g := by
    intro C D h
    apply Subtype.ext
    have hc : g C ∈ cycleBasin C.val := (hw C).choose_spec.2
    have hd : g D ∈ cycleBasin D.val := (hw D).choose_spec.2
    rw [← h] at hd
    exact attractingCycles_eq_of_mem_basins C.property D.property hc hd
  have hgfin : (g '' univ).Finite :=
    (rat_criticalSet_finite f).subset (image_subset_iff.mpr fun C _ => (hw C).choose_spec.1)
  have : Finite A := Finite.of_finite_univ (hgfin.of_finite_image hg.injOn)
  exact Set.toFinite A

end YeChenII
