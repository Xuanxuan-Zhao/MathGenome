import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClExpandDomain
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClTrap
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClHyper
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Basin
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Batteries.Tactic.OpenPrivate

namespace YeChenII

open Set Filter
open scoped Topology
open GermSpec (Holomorphic criticalPoints)
open D12Complex.Mobius
open private iterate_cont iterate_mul_fixed iterate_add sphere_disk_basis cycle_is_finite
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private rat_global_nonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Basin
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem cycle_mem_trapping_union {d : ℕ} {f : Rat d} {C : Cycle f}
    {a : S} {p : ℕ} (hp : HasExactPeriod f a p) (hC : C.val = forwardOrbit f a)
    {D : Fin p → Set S} (hD : ∀ j : Fin p, ratIterate f j.val a ∈ D j) :
    C.val ⊆ ⋃ j, D j := by
  rw [hC]
  rintro _ ⟨n, rfl⟩
  let j : Fin p := ⟨n % p, Nat.mod_lt _ hp.1⟩
  have he : ratIterate f j.val a = ratIterate f n a := by
    calc
      ratIterate f j.val a = ratIterate f j.val (ratIterate f (p * (n / p)) a) := by
        rw [iterate_mul_fixed f a p hp.2.1]
      _ = ratIterate f n a := by
        rw [← Function.comp_apply (f := ratIterate f j.val), ← iterate_add]
        change ratIterate f (n % p + p * (n / p)) a = _
        rw [Nat.mod_add_div]
  refine mem_iUnion.mpr ⟨j, ?_⟩
  change ratIterate f n a ∈ D j
  rw [← he]
  exact hD j

private theorem cycle_trapping_union {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (C : Cycle f) (hC : IsAttractingCycle C) :
    ∃ U : Set S, IsOpen U ∧ C.val ⊆ U ∧ closure U ⊆ fatouSet f ∧
      MapsTo f.val (closure U) U := by
  obtain ⟨i, t, rfl⟩ := (rat_coefficient_charts hd).2.2 f
  let base := ClParamdefsSpec.ratInCoefficientChart (by omega : 1 ≤ d) i t
  obtain ⟨a, p, hp, hCa⟩ := C.property
  have ha : a ∈ C.val := by
    rw [hCa]
    exact ⟨0, rfl⟩
  have hFatou := (attracting_basin C hC).1.trans (attracting_basin C hC).2.2.1
  have hCenters (j : Fin p) : ratIterate base j.val a ∈ fatouSet base := by
    apply hFatou
    rw [hCa]
    exact ⟨j.val, rfl⟩
  obtain ⟨r, V, _, htV, hV, b, μ, C', _, hD, _, _, _, htr, _⟩ :=
    attracting_cycle_trapping hd i t C hC a p ha hp (fun _ => fatouSet _)
      (fun j => ⟨fatouSet_open base, hCenters j⟩)
  let D : Fin p → Set S := fun j => ClTrapSpec.disk (ratIterate base j.val a) (r j)
  let tV : V := ⟨t.val, htV⟩
  refine ⟨⋃ j, D j, isOpen_iUnion (fun j => (hD j).2.1),
    cycle_mem_trapping_union hp hCa (fun j => (hD j).2.2.1), ?_, ?_⟩
  · rw [closure_iUnion_of_finite]
    exact iUnion_subset fun j => (hD j).2.2.2.1
  · intro z hz
    rw [closure_iUnion_of_finite] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨ClTrapSpec.next j, ((htr tV).2.2.2 j).2.2.2.1 hj⟩

private theorem orbit_enters_open {d : ℕ} {f : Rat d} {C : Cycle f} {x : S} {U : Set S}
    (hx : TendsToCycle x C) (hU : IsOpen U) (hCU : C.val ⊆ U) :
    ∃ n : ℕ, ratIterate f n x ∈ U := by
  have hb (b : C.val) := sphere_disk_basis b.val (hU.mem_nhds (hCU b.property))
  choose r hr hsub using hb
  let : Finite C.val := (cycle_is_finite C).to_subtype
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b : C.val, ε < r b :=
    eventually_all.mpr fun b => nhdsWithin_le_nhds (gt_mem_nhds (hr b))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨ε, hε, hεr⟩ := (hpos.and hsmall).exists
  obtain ⟨n, hn⟩ := hx.eventually (gt_mem_nhds (show 0 < ε from hε)) |>.exists
  refine ⟨n, ?_⟩
  by_contra hnU
  have hCne : C.val.Nonempty := by
    obtain ⟨a, p, hp, hC⟩ := C.property
    rw [hC]
    exact ⟨a, 0, rfl⟩
  apply (not_lt_of_ge ?_) hn
  apply le_csInf (hCne.image _)
  rintro _ ⟨b, hb, rfl⟩
  exact (hεr ⟨b, hb⟩).le.trans (le_of_not_gt fun h => hnU (hsub ⟨b, hb⟩ _ h))

private theorem add_orbit_segment {d : ℕ} (f : Rat d) (n : ℕ) {x : S} {U : Set S}
    (hx : x ∈ fatouSet f) (hU : IsOpen U) (hUF : closure U ⊆ fatouSet f)
    (htrap : MapsTo f.val (closure U) U) (hn : ratIterate f n x ∈ U) :
    ∃ W : Set S, IsOpen W ∧ x ∈ W ∧ closure W ⊆ fatouSet f ∧
      MapsTo f.val (closure W) W := by
  induction n generalizing x with
  | zero => exact ⟨U, hU, hn, hUF, htrap⟩
  | succ n ih =>
    have hfx : f.val x ∈ fatouSet f := by
      change x ∈ f.val ⁻¹' DynSpec.fatouSet f
      rwa [fatouSet_preimage f]
    have hstep : ratIterate f n (f.val x) = ratIterate f (n + 1) x :=
      (Function.iterate_succ_apply f.val n x).symm
    obtain ⟨W, hWo, hfxW, hWF, hWtrap⟩ := ih hfx (hstep.symm ▸ hn)
    have hf : Continuous f.val := iterate_cont f 1
    let N := fatouSet f ∩ f.val ⁻¹' W
    have hN : IsOpen N := (fatouSet_open f).inter (hWo.preimage hf)
    obtain ⟨B, hBo, hxB, hBN⟩ :=
      isCompact_singleton (x := x) |>.exists_isOpen_closure_subset
        (hN.mem_nhdsSet.mpr (singleton_subset_iff.mpr ⟨hx, hfxW⟩))
    refine ⟨W ∪ B, hWo.union hBo, Or.inr (hxB (mem_singleton x)), ?_, ?_⟩
    · rw [closure_union]
      exact union_subset hWF (hBN.trans inter_subset_left)
    · intro z hz
      rw [closure_union] at hz
      exact Or.inl (hz.elim (fun hzW => hWtrap hzW) (fun hzB => (hBN hzB).2))

private theorem critical_value_trapping_neighborhood {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Hyperbolic f) {c : S} (hc : c ∈ criticalSet univ f.val) :
    ∃ W : Set S, IsOpen W ∧ f.val c ∈ W ∧ closure W ⊆ fatouSet f ∧
      MapsTo f.val (closure W) W := by
  obtain ⟨C, hC, hcC⟩ := hf c hc
  have hc' : TendsToCycle (f.val c) C := by
    change Tendsto (fun n : ℕ => sphericalDistToSet (ratIterate f n (f.val c)) C.val)
      atTop (𝓝 0)
    simpa only [show ∀ n : ℕ, ratIterate f (n + 1) c = ratIterate f n (f.val c) from
      fun n => Function.iterate_succ_apply f.val n c]
      using (tendsto_add_atTop_iff_nat 1).mpr hcC
  obtain ⟨U, ho, hCU, hUF, htrap⟩ := cycle_trapping_union hd f C hC
  obtain ⟨n, hn⟩ := orbit_enters_open hc' ho hCU
  exact add_orbit_segment f n ((attracting_basin C hC).2.2.1 hc') ho hUF htrap hn

private theorem pole_coordinate (x : S) :
    ∃ M : Coefficients, Regular M ∧ mobiusMap M x = sphereInfty := by
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨1, by simp [Regular], (mobiusMap_infty 1).2 ?_⟩
    norm_num [Matrix.one_apply]
  | coe z =>
    let M : Coefficients := !![0, 1; 1, -z]
    have hM : Regular M := by simp [M, Regular, Matrix.det_fin_two]
    refine ⟨M, hM, ?_⟩
    change mobiusMap M (D12Complex.sphereFinite z) = D12Complex.sphereInfty
    simpa [M] using mobiusMap_pole M hM (by simp [M])

private theorem regular_preimage_cover {d : ℕ} (f : Rat d) {V : Set S}
    (hV : IsOpen V) (hreg : Disjoint V (f.val '' criticalSet univ f.val)) :
    LiftSpec.HolomorphicCover (E := .sphere) (B := .sphere) (f.val ⁻¹' V) V f.val := by
  have hhol : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hf : Continuous f.val := iterate_cont f 1
  have hcrit : ProperSpec.CriticalValues (M := .sphere) (N := .sphere) univ f.val =
      f.val '' criticalSet univ f.val := by
    unfold ProperSpec.CriticalValues
    rfl
  let R : Set S := univ \ (f.val '' criticalSet univ f.val)
  have hVR : V ⊆ R := fun y hy => ⟨mem_univ _, fun hc => disjoint_left.mp hreg hy hc⟩
  have hcover : LiftSpec.HolomorphicCover (E := .sphere) (B := .sphere)
      (f.val ⁻¹' R) R f.val := by
    have h := Proper.regular_cover hhol (rat_global_nonconstant f) univ_nonempty
      isOpen_univ isConnected_univ (Proper.sphere_proper hhol)
    dsimp only at h
    simpa only [hcrit, univ_inter] using h
  obtain ⟨_, hRo, ⟨hmap, hsurj, hcov⟩, hinv⟩ := hcover
  have hVo := hV.preimage hf
  refine ⟨holomorphic_restrict hhol hVo (subset_univ _), hV, ?_, ?_⟩
  · refine ⟨fun _ hx => hx, ?_, ?_⟩
    · intro y
      obtain ⟨x, hx⟩ := hsurj ⟨y.val, hVR y.property⟩
      have he : f.val x = y.val := congrArg Subtype.val hx
      refine ⟨⟨x.val, ?_⟩, Subtype.ext he⟩
      change f.val x ∈ V
      rw [he]
      exact y.property
    · have hcovOn := IsCoveringMapOn.of_isCoveringMap_restrictPreimage R hRo
        (hRo.preimage hf) (show IsCoveringMap (R.restrictPreimage f.val) from hcov)
      exact (hcovOn.mono hVR).isCoveringMap_restrictPreimage
  · intro x hx
    obtain ⟨A, B, g, hAo, hBo, hxA, hfxB, hAR, hBR, hfAB, hgBA, hl, hr, hg⟩ :=
      hinv x (hVR hx)
    let Z := B ∩ V
    let E := A ∩ f.val ⁻¹' V
    refine ⟨E, Z, g, hAo.inter hVo, hBo.inter hV, ⟨hxA, hx⟩, ⟨hfxB, hx⟩,
      inter_subset_right, inter_subset_right, ?_, ?_, ?_, ?_,
      holomorphic_restrict hg (hBo.inter hV) inter_subset_left⟩
    · intro y hy
      exact ⟨hfAB hy.1, hy.2⟩
    · intro y hy
      exact ⟨hgBA hy.1, show f.val (g y) ∈ V from (hr hy.1).symm ▸ hy.2⟩
    · exact hl.mono inter_subset_left
    · exact hr.mono inter_subset_left

theorem hyperbolic_expansion_domain : ClExpandDomainSpec.hyperbolic_expansion_domain_type := by
  classical
  intro d hd f hf
  obtain ⟨K, hK, _⟩ := rat_total_ramification hd f
  let : Finite (criticalSet univ f.val) :=
    (K.finite_toSet.subset fun x hx => (hK x).mpr hx).to_subtype
  have hW (c : criticalSet univ f.val) := critical_value_trapping_neighborhood hd f hf c.property
  choose U ho hmem hF htrap using hW
  let W := ⋃ c, U c
  have hWo : IsOpen W := isOpen_iUnion ho
  have hWF : closure W ⊆ fatouSet f := by
    rw [closure_iUnion_of_finite]
    exact iUnion_subset hF
  have hWt : MapsTo f.val (closure W) W := by
    intro x hx
    rw [closure_iUnion_of_finite] at hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨c, htrap c hc⟩
  have hcrit : f.val '' criticalSet univ f.val ⊆ W := by
    rintro _ ⟨c, hc, rfl⟩
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, hmem ⟨c, hc⟩⟩
  obtain ⟨c, _, _, hc, _⟩ := rat_exists_two_critical hd f
  obtain ⟨M, hM, hpole⟩ := pole_coordinate (f.val c)
  let V := (closure W)ᶜ
  let V' := f.val ⁻¹' V
  have hVo : IsOpen V := isClosed_closure.isOpen_compl
  have hcont : Continuous f.val := iterate_cont f 1
  have hJ : juliaSet f ⊆ V' := by
    intro x hx
    change x ∈ DynSpec.juliaSet f at hx
    rw [← juliaSet_preimage f] at hx
    exact fun h => hx (hWF h)
  have hcompact : closure V' ⊆ V := by
    have hsub : V' ⊆ f.val ⁻¹' Wᶜ :=
      preimage_mono (compl_subset_compl.mpr subset_closure)
    have hcl := closure_minimal hsub (hWo.isClosed_compl.preimage hcont)
    exact fun x hx hxW => hcl hx (hWt hxW)
  refine ⟨W, M, hWo, hM, ⟨f.val c, hcrit ⟨c, hc, rfl⟩, hpole⟩, hcrit, hWF, hWt,
    hVo, hVo.preimage hcont, hJ, isClosed_closure.isCompact, hcompact, ?_⟩
  apply regular_preimage_cover f hVo
  exact disjoint_left.mpr fun y hy hc => hy (subset_closure (hcrit hc))

end YeChenII
