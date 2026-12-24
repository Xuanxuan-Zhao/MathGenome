import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Julia
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Moving
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
import Mathlib.Topology.DerivedSet

namespace YeChenII

open Set Filter Function JuliaSpec
open scoped Topology BigOperators
open GermSpec (Holomorphic degree chart chosenChart)
open private rat_continuous rat_openMap iterate_holomorphic mem_fatouSet_iff
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private iterateDeriv iterateDeriv_return iterateDeriv_add sphere_dist_pos
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract

private theorem exactPeriod_of_finite_bijOn {d : ℕ} {f : Rat d} {E : Set S}
    (hE : E.Finite) (hf : BijOn f.val E E) {x : S} (hx : x ∈ E) :
    ∃ p, HasExactPeriod f x p := by
  classical
  have hmem (n : ℕ) : f.val^[n] x ∈ E := hf.mapsTo.iterate n hx
  obtain ⟨m, -, n, -, hmn, he⟩ := (infinite_univ : (univ : Set ℕ).Infinite)
    |>.exists_ne_map_eq_of_mapsTo (fun k _ => hmem k) hE
  have cancel {a b : ℕ} (hab : a < b) (heq : f.val^[a] x = f.val^[b] x) :
      ∃ p : ℕ, 0 < p ∧ ratIterate f p x = x := by
    refine ⟨b-a, Nat.sub_pos_of_lt hab, ?_⟩
    change f.val^[b-a] x = x
    apply hf.injOn.iterate hf.mapsTo a (hmem _) hx
    rw [← iterate_add_apply, Nat.add_sub_cancel' hab.le]
    exact heq.symm
  obtain ⟨p, hp⟩ := if h : m < n then cancel h he else
    cancel (lt_of_le_of_ne (le_of_not_gt h) hmn.symm) he.symm
  let P (n : ℕ) := 0 < n ∧ ratIterate f n x = x
  have hP : ∃ n, P n := ⟨p, hp⟩
  exact ⟨Nat.find hP, (Nat.find_spec hP).1, (Nat.find_spec hP).2,
    fun q hq hlt heq => Nat.find_min hP hlt ⟨hq, heq⟩⟩

private theorem multiplier_zero_of_localDegree {d : ℕ} (f : Rat d) {x : S} {p : ℕ}
    (hp : 0 < p) (hfix : ratIterate f p x = x) (hx : 1 < localDegree f.val x) :
    returnMultiplier f x p = 0 := by
  have hn : GermSpec.ComponentwiseNonconstant univ f.val := by
    intro a _ h
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at h
    exact rat_nonconstant f ⟨f.val a, funext fun y => h (mem_univ y)⟩
  have hz : iterateDeriv f 1 x = 0 := by
    exact (Germs.derivative_order (chosenChart .sphere x) (chosenChart .sphere (f.val x))
      (rat_holomorphic f) hn (mem_univ x) (Germs.chart_valid .sphere x)
      (Germs.chart_valid .sphere (f.val x))).2.mp ⟨mem_univ x, hx⟩
  rw [← iterateDeriv_return f p x hfix]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.succ_eq_add_one, iterateDeriv_add, hz, mul_zero]

theorem finiteInvariantSet : finiteInvariantSet_type := by
  classical
  intro d f hd E _ hE hpre
  have hm : MapsTo f.val E E := fun x hx => show x ∈ f.val ⁻¹' E by rwa [hpre]
  have hs : SurjOn f.val E E := by
    intro y hy
    obtain ⟨x, rfl⟩ := rat_surjective f y
    exact ⟨x, by rwa [← hpre], rfl⟩
  have hb := (hE.surjOn_iff_bijOn_of_mapsTo hm).mp hs
  have ht (x : S) (hx : x ∈ E) : localDegree f.val x = d := by
    obtain ⟨A, hA, hsum⟩ := rat_fiber_total f (f.val x)
    have hsingle : A = {x} := by
      ext y
      rw [Finset.mem_singleton, hA]
      refine ⟨fun he => hb.injOn ?_ hx he, fun h => by rw [h]⟩
      rw [← hpre, mem_preimage, he]
      exact hm hx
    change DegreeDefsSpec.localDegree f.val x = d
    simpa only [hsingle, Finset.sum_singleton] using hsum
  have hperiod (x : S) (hx : x ∈ E) :
      ∃ p, HasExactPeriod f x p ∧ returnMultiplier f x p = 0 := by
    obtain ⟨p, hp⟩ := exactPeriod_of_finite_bijOn hE hb hx
    refine ⟨p, hp, multiplier_zero_of_localDegree f hp.1 hp.2.1 ?_⟩
    rw [ht x hx]
    exact hd
  refine ⟨hb, ht, hperiod, ?_⟩
  intro x hx
  obtain ⟨p, hp, hz⟩ := hperiod x hx
  let C := cycleOf f x ⟨p, hp⟩
  have hxC : x ∈ C.val := ⟨0, rfl⟩
  have hatt : IsAttractingCycle C := by
    change ‖CyclesSpec.cycleMultiplier C‖ < 1
    change CyclesSpec.returnMultiplier f x p = 0 at hz
    rw [← multiplier_cycle C hxC hp, hz, norm_zero]
    exact zero_lt_one
  have ha := attracting_basin C hatt
  exact ha.2.2.1 (ha.1 hxC)

theorem juliaSet_infinite : juliaSet_infinite_type := by
  intro d f hd hfin
  obtain ⟨x, hx⟩ := juliaSet_nonempty f hd
  exact hx ((finiteInvariantSet f hd ⟨x, hx⟩ hfin (juliaSet_preimage f)).2.2.2 hx)

private theorem iterate_mem_of_preimage {d : ℕ} {f : Rat d} {E : Set S}
    (hE : f.val ⁻¹' E = E) (n : ℕ) (x : S) :
    ratIterate f n x ∈ E ↔ x ∈ E := by
  have h (y : S) : f.val y ∈ E ↔ y ∈ E := by
    change y ∈ f.val ⁻¹' E ↔ y ∈ E
    rw [hE]
  change f.val^[n] x ∈ E ↔ x ∈ E
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', h, ih]

private theorem mem_fatou_of_omits_infinite {d : ℕ} (f : Rat d) {U E : Set S}
    (hU : IsOpen U) (hE : E.Infinite) (ho : ∀ n : ℕ, ∀ x ∈ U, ratIterate f n x ∉ E) :
    U ⊆ fatouSet f := by
  classical
  obtain ⟨a, ha⟩ := hE.nonempty
  obtain ⟨b, hb, hba⟩ := hE.exists_notMem_finite (finite_singleton a)
  obtain ⟨c, hc, hcab⟩ := hE.exists_notMem_finite ((finite_singleton b).insert a)
  have hab : a ≠ b := fun h => hba (mem_singleton_iff.mpr h.symm)
  have hac : a ≠ c := fun h => hcab (mem_insert_iff.mpr (Or.inl h.symm))
  have hbc : b ≠ c := fun h => hcab (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h.symm)))
  let t : MobiusTriple := ⟨(a, b, c), hab, hac, hbc⟩
  let ε := min (sphericalDist a b) (min (sphericalDist a c) (sphericalDist b c))
  have hε : 0 < ε :=
    lt_min (sphere_dist_pos hab) (lt_min (sphere_dist_pos hac) (sphere_dist_pos hbc))
  have ht : MobiusSpec.tripleSeparation ε t :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hn := (separatedOmissions (M := .sphere) ε hU hε).1
  intro x hx
  refine mem_fatouSet_iff.mpr ⟨U, hx, hn.1, fun F hF => hn.2 F ?_⟩
  intro k
  obtain ⟨n, h⟩ := hF k
  rw [← h]
  refine ⟨?_, t, ht, fun y hy => ⟨?_, ?_, ?_⟩⟩
  · exact ⟨hU, fun y hy => (iterate_holomorphic f n).2 y (mem_univ y)⟩
  · exact fun h => ho n y hy (h ▸ ha)
  · exact fun h => ho n y hy (h ▸ hb)
  · exact fun h => ho n y hy (h ▸ hc)

private theorem julia_derivedSet_preimage {d : ℕ} (f : Rat d) :
    f.val ⁻¹' derivedSet (juliaSet f) = derivedSet (juliaSet f) := by
  classical
  have hm (x : S) : f.val x ∈ juliaSet f ↔ x ∈ juliaSet f :=
    iterate_mem_of_preimage (juliaSet_preimage f) 1 x
  ext x
  change AccPt (f.val x) (𝓟 (juliaSet f)) ↔ AccPt x (𝓟 (juliaSet f))
  simp only [accPt_iff_nhds]
  constructor
  · intro h U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, hy, hyne⟩ := h (f.val '' V)
      ((rat_openMap f V hVo).mem_nhds (mem_image_of_mem _ hxV))
    obtain ⟨z, hzV, rfl⟩ := hy.1
    exact ⟨z, ⟨hVU hzV, (hm z).mp hy.2⟩, fun hzx => hyne (congrArg f.val hzx)⟩
  · intro h V hV
    let B : Set S := {y | f.val y = f.val x} \ {x}
    have hB : B.Finite := (rat_fibers_finite f (f.val x)).subset sdiff_subset
    have hxB : x ∈ Bᶜ := fun hx => hx.2 (mem_singleton x)
    obtain ⟨y, hy, hyne⟩ := h (f.val ⁻¹' V ∩ Bᶜ)
      (inter_mem ((rat_continuous f).continuousAt hV) (hB.isClosed.isOpen_compl.mem_nhds hxB))
    exact ⟨f.val y, ⟨hy.1.1, (hm y).mpr hy.2⟩,
      fun he => hy.1.2 ⟨he, fun hmem => hyne (mem_singleton_iff.mp hmem)⟩⟩

theorem juliaSet_perfect : juliaSet_perfect_type := by
  intro d f hd
  apply perfect_iff_eq_derivedSet.mpr
  refine Subset.antisymm ?_ ((derivedSet_subset_closure _).trans (juliaSet_closed f).closure_subset)
  have hnon : (derivedSet (juliaSet f)).Nonempty :=
    (juliaSet_infinite f hd).exists_accPt_principal
  have hinf : (derivedSet (juliaSet f)).Infinite := by
    intro hf
    have hnon' := hnon
    obtain ⟨x, hx⟩ := hnon'
    exact (juliaSet_closed f).closure_subset (derivedSet_subset_closure _ hx)
      ((finiteInvariantSet f hd hnon hf (julia_derivedSet_preimage f)).2.2.2 hx)
  intro x hx
  by_contra hnx
  have hsub := mem_fatou_of_omits_infinite f ((isClosed_derivedSet (A := juliaSet f)).isOpen_compl) hinf
    (fun n y hy h => hy ((iterate_mem_of_preimage (julia_derivedSet_preimage f) n y).mp h))
  exact hx (hsub hnx)

private theorem open_infinite {V : Set S} (hV : IsOpen V) (hne : V.Nonempty) :
    V.Infinite := by
  intro hfin
  obtain ⟨x, hx⟩ := hne
  have hacc : AccPt x (𝓟 (univ : Set S)) := PerfectSpace.univ_preperfect x (mem_univ x)
  have hW := (hV.inter (hfin.sdiff (t := {x})).isClosed.isOpen_compl).mem_nhds
    (show x ∈ V ∩ (V \ {x})ᶜ from ⟨hx, fun h => h.2 (mem_singleton x)⟩)
  obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.mp hacc _ hW
  exact hy.1.2 ⟨hy.1.1, fun h => hne (mem_singleton_iff.mp h)⟩

theorem juliaSet_iterate_hits : juliaSet_iterate_hits_type := by
  classical
  intro d f hd U V hU hJU hV hnV
  by_contra he
  have hsub := mem_fatou_of_omits_infinite f hU (open_infinite hV hnV)
    (fun n x hx hv => he ⟨n, _, mem_image_of_mem _ hx, hv⟩)
  obtain ⟨x, hx, hj⟩ := hJU
  exact hj (hsub hx)

theorem juliaSet_power_hits : juliaSet_power_hits_type := by
  intro d f hd m hm U V hU hJU hV hnV
  obtain ⟨g, hg⟩ := rat_iterate f m
  have hd' : 2 ≤ d ^ m := le_trans hd (Nat.le_self_pow hm.ne' d)
  have hJ := juliaSet_iterate f hm g hg
  obtain ⟨n, hn⟩ := juliaSet_iterate_hits g hd' hU (hJ ▸ hJU) hV hnV
  refine ⟨n, ?_⟩
  change (g.val^[n] '' U ∩ V).Nonempty at hn
  change (f.val^[m * n] '' U ∩ V).Nonempty
  change g.val = f.val^[m] at hg
  rw [iterate_mul, ← hg]
  exact hn

private theorem finite_backwardOrbit_preimage {d : ℕ} (f : Rat d) (x : S)
    (hf : (backwardOrbit f x).Finite) :
    f.val ⁻¹' backwardOrbit f x = backwardOrbit f x := by
  have hsub : f.val ⁻¹' backwardOrbit f x ⊆ backwardOrbit f x := by
    rintro y ⟨n, hn⟩
    exact ⟨n+1, hn⟩
  obtain ⟨g, hg⟩ := (rat_surjective f).hasRightInverse
  have hm : MapsTo g (backwardOrbit f x) (backwardOrbit f x) := by
    intro y hy
    apply hsub
    change f.val (g y) ∈ backwardOrbit f x
    rwa [hg y]
  have hb := (hf.injOn_iff_bijOn_of_mapsTo hm).mp hg.injective.injOn
  refine Subset.antisymm hsub ?_
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hb.surjOn hy
  change f.val (g z) ∈ backwardOrbit f x
  rwa [hg z]

theorem julia_backwardOrbit_infinite : julia_backwardOrbit_infinite_type := by
  intro d f hd x hx hf
  have hxb : x ∈ backwardOrbit f x := ⟨0, rfl⟩
  exact hx ((finiteInvariantSet f hd ⟨x, hxb⟩ hf
    (finite_backwardOrbit_preimage f x hf)).2.2.2 hxb)

theorem julia_backwardOrbit_closure : julia_backwardOrbit_closure_type := by
  classical
  intro d f hd x hx
  refine Subset.antisymm (closure_minimal ?_ (juliaSet_closed f)) ?_
  · rintro y ⟨n, hn⟩
    apply (iterate_mem_of_preimage (juliaSet_preimage f) n y).mp
    change RatdefsSpec.ratIterate f n y ∈ juliaSet f
    rwa [hn]
  · intro y hy
    apply mem_closure_iff.mpr
    intro U hU hyU
    by_contra hno
    have hsub := mem_fatou_of_omits_infinite f hU (julia_backwardOrbit_infinite f hd hx)
      (fun n z hz ⟨k, hk⟩ => hno ⟨z, hz, ⟨k+n, by
        change f.val^[k+n] z = x
        rwa [iterate_add_apply]⟩⟩)
    exact hy (hsub hyU)

theorem repellingPoint_mem_juliaSet : repellingPoint_mem_juliaSet_type := by
  intro d f _ x p hp hr hfat
  obtain ⟨U, hxU, hn⟩ := mem_fatouSet_iff.mp hfat
  have hh : ∀ g ∈ iterateFamily f, Holomorphic (M := .sphere) (N := .sphere) U g := by
    rintro g ⟨n, h⟩
    rw [← h]
    exact ⟨hn.1, fun y _ => (iterate_holomorphic f n).2 y (mem_univ y)⟩
  have hb := (normalOn_iff_locallyBoundedSphericalDerivatives (M := .sphere) hn.1 hh).mp hn
  obtain ⟨B, hB⟩ := hb {x} isCompact_singleton (singleton_subset_iff.mpr hxU)
  obtain ⟨n, hnB⟩ := pow_unbounded_of_one_lt B hr
  have hfix : ratIterate f (p*n) x = x := by
    change f.val^[p*n] x = x
    rw [iterate_mul]
    exact (show IsFixedPt (f.val^[p]) x from hp.2.1).iterate n
  let c := chosenChart .sphere x
  have hc := Germs.chart_valid .sphere x
  have hcx : ratIterate f (p*n) x ∈ (chart c).source := by rwa [hfix]
  have hnorm := Germs.derivative_norm_in_charts c c (iterate_holomorphic f (p*n))
    (mem_univ x) hc hcx
  rw [hfix, mul_div_cancel_right₀ _ (show GermSpec.density .sphere (chart c x) ≠ 0 by
    change (1 + ‖chart c x‖ ^ 2)⁻¹ ≠ 0
    positivity)] at hnorm
  change GermSpec.derivativeNorm (M := .sphere) (N := .sphere) (ratIterate f (p*n)) x =
    ‖returnMultiplier f x (p*n)‖ at hnorm
  have hbnd := hB (ratIterate f (p*n)) ⟨p*n, rfl⟩ x (mem_singleton x)
  rw [hnorm] at hbnd
  change ‖CyclesSpec.returnMultiplier f x (p*n)‖ ≤ B at hbnd
  rw [multiplier_power f x p n hp.2.1, norm_pow] at hbnd
  exact (not_lt_of_ge hbnd) hnB

theorem fatouSet_dense : fatouSet_dense_type := by
  intro d f hd hne
  apply dense_iff_inter_open.mpr
  intro U hU hnU
  by_contra hno
  obtain ⟨x, hx⟩ := hnU
  have hxJ : x ∈ juliaSet f := fun h => hno ⟨x, hx, h⟩
  obtain ⟨n, y, ⟨z, hz, rfl⟩, hy⟩ :=
    juliaSet_iterate_hits f hd hU ⟨x, hx, hxJ⟩ (fatouSet_open f) hne
  exact hno ⟨z, hz, (iterate_mem_of_preimage (fatouSet_preimage f) n z).mp hy⟩

end YeChenII
