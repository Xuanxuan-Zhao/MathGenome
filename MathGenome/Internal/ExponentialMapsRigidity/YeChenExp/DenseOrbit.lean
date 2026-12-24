import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.DenseOrbit

open Function Set Filter
open scoped Topology

namespace YeChenExp

abbrev backwardOrbit : Specs.YeChenExp.DenseOrbit.backwardOrbit_type :=
  Specs.YeChenExp.DenseOrbit.backwardOrbit

theorem mem_backwardOrbit {c p x : ℂ} :
    x ∈ backwardOrbit c p ↔ ∃ n : ℕ, (f c)^[n] x = p := by
  change x ∈ (⋃ n : ℕ, (f c)^[n] ⁻¹' {p}) ↔ _
  simp

private theorem backwardOrbit_countable {c : ℂ} (hc : c ≠ 0) (p : ℂ) :
    (backwardOrbit c p).Countable :=
  countable_iUnion fun n => iterate_preimage_countable hc n (countable_singleton p)

private theorem target_hit {c y w : ℂ} {r : ℝ} (hc : c ≠ 0) (hy : y ≠ 0)
    (hU : (disk w r ∩ J c).Nonempty) :
    ∃ n : ℕ, ∃ x ∈ disk w r, (f c)^[n + 1] x = y := by
  have h : y ∈ ⋃ n : ℕ, (f c)^[n + 1] '' disk w r := by
    have himages : (⋃ n : ℕ, (f c)^[n + 1] '' disk w r) = ({0} : Set ℂ)ᶜ :=
      forward_images_disk_eq_punctured c hc w r hU
    rw [himages]
    exact hy
  obtain ⟨n, x, hx, heq⟩ := mem_iUnion.mp h
  exact ⟨n, x, hx, heq⟩

private theorem julia_subset_closure_backwardOrbit {c p : ℂ}
    (hc : c ≠ 0) (hp : p ≠ 0) : J c ⊆ closure (backwardOrbit c p) := by
  intro w hw
  apply Metric.mem_closure_iff.mpr
  intro r hr
  have hU : (disk w r ∩ J c).Nonempty := ⟨w, Metric.mem_ball_self hr, hw⟩
  obtain ⟨n, x, hx, hxp⟩ := target_hit hc hp hU
  exact ⟨x, mem_backwardOrbit.mpr ⟨n + 1, hxp⟩,
    dist_comm x w ▸ Metric.mem_ball.mp hx⟩

theorem backward_orbit_properties : Specs.YeChenExp.DenseOrbit.backward_orbit_properties_type := by
  change ∀ {c p : ℂ}, c ≠ 0 → Repelling c 1 p → p ∉ range (a c) →
    (backwardOrbit c p).Countable ∧ 0 ∉ backwardOrbit c p ∧
      backwardOrbit c p ⊆ J c ∧ closure (backwardOrbit c p) = J c
  intro c p hc hrep hp
  have hpJ := repelling_mem_julia c hc 1 p hrep
  have hzero : 0 ∉ backwardOrbit c p := fun h =>
    hp ((mem_backwardOrbit.mp h).imp fun _ hn => hn)
  have hsub : backwardOrbit c p ⊆ J c := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_backwardOrbit.mp hx
    have hpre (z : ℂ) : f c z ∈ J c → z ∈ J c := by
      intro hz
      have h : z ∈ f c ⁻¹' J c := hz
      have hJ : f c ⁻¹' J c = J c := preimage_julia c hc
      rwa [hJ] at h
    have hiter : ∀ n : ℕ, (f c)^[n] x ∈ J c → x ∈ J c := by
      intro n
      induction n with
      | zero => exact id
      | succ n ih =>
        rw [iterate_succ_apply']
        exact fun hz => ih (hpre _ hz)
    exact hiter n (hn.symm ▸ hpJ)
  have hp0 : p ≠ 0 := fun he => hp ⟨0, he.symm⟩
  exact ⟨backwardOrbit_countable hc p, hzero, hsub,
    (closure_minimal hsub (julia_isClosed c)).antisymm
      (julia_subset_closure_backwardOrbit hc hp0)⟩

private theorem shifted_fixed_preimage {c p : ℂ} (hc : c ≠ 0) (hp : f c p = p)
    {k : ℤ} (hk : k ≠ 0) :
    let q := p + (k : ℂ) * (2 * Real.pi * Complex.I)
    f c q = p ∧ q ≠ p := by
  dsimp
  have hshift : (k : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hk)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  refine ⟨?_, fun h => hshift (add_left_cancel (h.trans (add_zero p).symm))⟩
  exact ((f_eq_iff hc _ _).mpr ⟨k, rfl⟩).trans hp

private theorem iterate_eq_fixed_of_le {c p x : ℂ} (hp : IsFixedPt (f c) p)
    {j n : ℕ} (hj : (f c)^[j] x = p) (hjn : j ≤ n) : (f c)^[n] x = p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
  rw [Nat.add_comm, iterate_add_apply, hj]
  exact hp.iterate d

theorem backward_orbit_exhaustion : Specs.YeChenExp.DenseOrbit.backward_orbit_exhaustion_type := by
  change ∀ {c p : ℂ}, c ≠ 0 → f c p = p →
    ∃ Z : ℕ → Finset ℂ, Monotone Z ∧
      (∀ n, p ∈ Z n ∧ p + 2 * Real.pi * Complex.I ∈ Z n ∧
        2 ≤ (Z n).card ∧ MapsTo (f c) (↑(Z n)) (↑(Z n))) ∧
      (⋃ n, (↑(Z n) : Set ℂ)) = backwardOrbit c p ∧
      (J c = univ → Dense (⋃ n, (↑(Z n) : Set ℂ)))
  classical
  intro c p hc hp
  let q : ℂ := p + 2 * Real.pi * Complex.I
  have hq_and : f c q = p ∧ q ≠ p := by
    simpa [q] using shifted_fixed_preimage hc hp (k := 1) (by decide)
  obtain ⟨hq, hqp⟩ := hq_and
  have hpP : p ∈ backwardOrbit c p := mem_backwardOrbit.mpr ⟨0, rfl⟩
  have hqP : q ∈ backwardOrbit c p := mem_backwardOrbit.mpr ⟨1, hq⟩
  obtain ⟨e, he⟩ := (backwardOrbit_countable hc p).exists_surjective ⟨p, hpP⟩
  choose t ht using fun i => mem_backwardOrbit.mp (e i).property
  let path (i : ℕ) : Finset ℂ :=
    (Finset.range (t i + 1)).image fun j => (f c)^[j] (e i : ℂ)
  let Z (n : ℕ) : Finset ℂ := {p, q} ∪ (Finset.range n).biUnion path
  have hmon : Monotone Z := by
    intro n m hnm x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ hx
    · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hnm), hx⟩)
  have hpZ (n : ℕ) : p ∈ Z n := Finset.mem_union_left _ (by simp)
  have hqZ (n : ℕ) : q ∈ Z n := Finset.mem_union_left _ (by simp)
  have hmap (n : ℕ) : MapsTo (f c) (↑(Z n)) (↑(Z n)) := by
    intro x hx
    change x ∈ Z n at hx
    change f c x ∈ Z n
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [hp]; exact hpZ n
      · rw [Finset.mem_singleton.mp hx, hq]; exact hpZ n
    · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjle : j ≤ t i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases hjle.eq_or_lt with heq | hlt
      · rw [heq, ht i, hp]
        exact hpZ n
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi,
          Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (Nat.succ_lt_succ hlt),
            iterate_succ_apply' (f c) j (e i)⟩⟩)
  have hunion : (⋃ n, (↑(Z n) : Set ℂ)) = backwardOrbit c p := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hx⟩ := mem_iUnion.mp hx
      rcases Finset.mem_union.mp (show x ∈ Z n from hx) with hx | hx
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hpP
        · rwa [Finset.mem_singleton.mp hx]
      · obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        apply mem_backwardOrbit.mpr
        refine ⟨t i - j, ?_⟩
        rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        exact ht i
    · intro hx
      obtain ⟨i, hi⟩ := he ⟨x, hx⟩
      refine mem_iUnion.mpr ⟨i + 1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), Finset.mem_image.mpr ⟨0, ?_, ?_⟩⟩)⟩
      · exact Finset.mem_range.mpr (Nat.zero_lt_succ _)
      · exact congrArg Subtype.val hi
  refine ⟨Z, hmon, fun n => ⟨hpZ n, hqZ n, ?_, hmap n⟩, hunion, ?_⟩
  · exact Finset.Nontrivial.two_le_card ⟨q, hqZ n, p, hpZ n, hqp⟩
  · rw [hunion]
    intro hJ x
    have hx : x ∈ J c := hJ ▸ mem_univ x
    exact julia_subset_closure_backwardOrbit hc
      (fun h => f_ne_zero hc p (hp.trans h)) hx

theorem nonperiodic_preimage_in_disk : Specs.YeChenExp.DenseOrbit.nonperiodic_preimage_in_disk_type := by
  change ∀ {c p : ℂ}, c ≠ 0 → f c p = p →
    ∀ (w : ℂ) (r : ℝ), (disk w r ∩ J c).Nonempty →
      ∃ x ∈ disk w r, x ∈ backwardOrbit c p ∧
        ∀ n : ℕ, 0 < n → (f c)^[n] x ≠ x
  intro c p hc hp w r hU
  let d : ℂ := 2 * Real.pi * Complex.I
  obtain ⟨q, hq, hqp, hq0⟩ : ∃ q : ℂ, f c q = p ∧ q ≠ p ∧ q ≠ 0 := by
    by_cases h : p + d = 0
    · have hd : d ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero
      have htwo : p + (2 : ℤ) * d = d := by
        push_cast
        linear_combination h
      have hq_and : f c (p + (2 : ℤ) * d) = p ∧ p + (2 : ℤ) * d ≠ p :=
        shifted_fixed_preimage hc hp (k := 2) (by decide)
      exact ⟨_, hq_and.1, hq_and.2, htwo.symm ▸ hd⟩
    · have hq_and : f c (p + d) = p ∧ p + d ≠ p := by
        simpa [d] using shifted_fixed_preimage hc hp (k := 1) (by decide)
      exact ⟨_, hq_and.1, hq_and.2, h⟩
  obtain ⟨k, x, hx, hk⟩ := target_hit hc hq0 hU
  have hland : (f c)^[k + 1 + 1] x = p := by rw [iterate_succ_apply', hk, hq]
  have hxp : x ≠ p := fun he => hqp (hk.symm.trans (he ▸ (show IsFixedPt (f c) p from hp).iterate _))
  refine ⟨x, hx, mem_backwardOrbit.mpr ⟨k + 1 + 1, hland⟩, ?_⟩
  intro n hn hreturn
  have hperiod : IsPeriodicPt (f c) n x := hreturn
  have hle : k + 1 + 1 ≤ (k + 1 + 1) * n := by
    simpa using Nat.mul_le_mul_left (k + 1 + 1) (Nat.succ_le_of_lt hn)
  exact hxp ((hperiod.const_mul (k + 1 + 1)).eq.symm.trans
    (iterate_eq_fixed_of_le hp hland hle))

theorem no_identity_limit_on_julia_disk :
    Specs.YeChenExp.DenseOrbit.no_identity_limit_on_julia_disk_type := by
  change ∀ {c : ℂ}, c ≠ 0 → ∀ (w : ℂ) (r : ℝ), (disk w r ∩ J c).Nonempty →
    ∀ m : ℕ → ℕ, (∀ n, 0 < m n) →
      ¬ ∀ x ∈ disk w r, Tendsto (fun n => (f c)^[m n] x) atTop (𝓝 x)
  classical
  intro c hc w r hU m hm hlim
  obtain ⟨_, _, _, _, _, _, _, _, _, _, p, _, hp, _, _, _⟩ :=
    two_bands hc (∅ : Set ℂ) isCompact_empty
  obtain ⟨x, hx, hxP, hnret⟩ := nonperiodic_preimage_in_disk hc hp w r hU
  obtain ⟨j, hj⟩ := mem_backwardOrbit.mp hxP
  let orbitPrefix : Finset ℂ := (Finset.range (j + 1)).image fun i => (f c)^[i] x
  let S : Set ℂ := (↑orbitPrefix : Set ℂ) \ {x}
  have hclosed : IsClosed S := (orbitPrefix.finite_toSet.subset sdiff_subset).isClosed
  have hmem (n : ℕ) : (f c)^[m n] x ∈ S := by
    refine ⟨?_, hnret (m n) (hm n)⟩
    change (f c)^[m n] x ∈ orbitPrefix
    by_cases h : m n ≤ j
    · exact Finset.mem_image.mpr ⟨m n, Finset.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩
    · rw [iterate_eq_fixed_of_le hp hj (le_of_lt (lt_of_not_ge h))]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), hj⟩
  exact (hclosed.mem_of_tendsto (hlim x hx) (Eventually.of_forall hmem)).2 (mem_singleton x)

end YeChenExp
