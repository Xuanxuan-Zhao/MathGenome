import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LAut

noncomputable section

open Filter Set

namespace YeChenExp

abbrev PositiveTime := Specs.YeChenExp.LReturns.PositiveTime
abbrev identityConvergenceSet := Specs.YeChenExp.LReturns.identityConvergenceSet
abbrev returnComponent := Specs.YeChenExp.LReturns.returnComponent
abbrev SignedTime := Specs.YeChenExp.LReturns.SignedTime
abbrev signedOfNat := Specs.YeChenExp.LReturns.signedOfNat
abbrev PositiveReturnLimit := Specs.YeChenExp.LReturns.PositiveReturnLimit
abbrev positiveReturnTimes := Specs.YeChenExp.LReturns.positiveReturnTimes
abbrev returnGroup := Specs.YeChenExp.LReturns.returnGroup
abbrev signedReturnTimes := Specs.YeChenExp.LReturns.signedReturnTimes
abbrev SignedReturnLimit := Specs.YeChenExp.LReturns.SignedReturnLimit
abbrev returnAutomorphism := Specs.YeChenExp.LReturns.returnAutomorphism

variable {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {s i j : ℕ → ℕ}
  {a : ℂ} {A : Set ℂ} {t : SignedTime U} {H K : Aut A}

theorem isOpen_identityConvergenceSet (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (s : ℕ → ℕ) : IsOpen (identityConvergenceSet c U r s) := by
  refine isOpen_sUnion ?_
  rintro D ⟨z, ρ, _, rfl, _⟩
  exact Metric.isOpen_ball

theorem tendsto_identityConvergenceSet (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (s : ℕ → ℕ) : TendstoLocallyUniformlyOn (rescaledIterate c r s) id (freeFilter U)
      (identityConvergenceSet c U r s) := by
  apply tendstoLocallyUniformlyOn_sUnion
  · rintro D ⟨z, ρ, _, rfl, _⟩
    exact Metric.isOpen_ball
  · rintro D ⟨_, _, _, _, h⟩
    exact h

theorem returnComponent_isDomain (ha : a ∈ identityConvergenceSet c U r s) :
    D12Complex.IsDomain (returnComponent c U r s a) :=
  ⟨⟨a, mem_connectedComponentIn ha⟩, (isOpen_identityConvergenceSet c U r s).connectedComponentIn,
    isPreconnected_connectedComponentIn⟩

theorem identityConvergenceSet_congr (h : i =ᶠ[freeFilter U] j) :
    identityConvergenceSet c U r i = identityConvergenceSet c U r j := by
  have hF := rescaledIterate_congr c U r i j h
  unfold identityConvergenceSet Specs.YeChenExp.LReturns.identityConvergenceSet
  congr 1
  ext D
  change (∃ (z : ℂ) (ρ : ℝ), 0 < ρ ∧ D = Metric.ball z ρ ∧
    TendstoLocallyUniformlyOn (rescaledIterate c r i) id (freeFilter U) D) ↔ _
  constructor
  · rintro ⟨z, ρ, hρ, hD, hlim⟩
    exact ⟨z, ρ, hρ, hD, hlim.congr_inseparable
      (hF.mono fun _ hn _ _ => Inseparable.of_eq (congrFun hn _))⟩
  · rintro ⟨z, ρ, hρ, hD, hlim⟩
    exact ⟨z, ρ, hρ, hD, hlim.congr_inseparable
      (hF.symm.mono fun _ hn _ _ => Inseparable.of_eq (congrFun hn _))⟩

theorem signedOfNat_eq_iff : signedOfNat U i = signedOfNat U j ↔ i =ᶠ[freeFilter U] j := by
  unfold signedOfNat Specs.YeChenExp.LReturns.signedOfNat
  rw [Germ.coe_eq]
  exact eventually_congr (Eventually.of_forall fun n => Int.ofNat_inj)

theorem signedOfNat_pos_iff : 0 < signedOfNat U s ↔ PositiveTime U s := by
  unfold signedOfNat Specs.YeChenExp.LReturns.signedOfNat PositiveTime Specs.YeChenExp.LReturns.PositiveTime
  rw [Germ.coe_pos]
  exact eventually_congr (Eventually.of_forall fun n => Int.natCast_pos)

theorem positiveReturnLimit_iff {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {A : Set ℂ} {s : ℕ → ℕ} {H : Aut A} :
    PositiveReturnLimit c U r A (signedOfNat U s) H ↔
      PositiveTime U s ∧ s ∈ effectiveTimes c U r ∧
        TendstoLocallyUniformlyOn (rescaledIterate c r s) (Aut.toPlaneMap H)
          (freeFilter U) A := by
  constructor
  · rintro ⟨i, hi, hpos, heff, hlim⟩
    have heq := signedOfNat_eq_iff.mp hi
    have hF := rescaledIterate_congr c U r i s heq
    refine ⟨?_, (mem_effectiveTimes_congr c U r i s heq).mp heff, ?_⟩
    · exact (hpos.and heq).mono fun _ ⟨hp, h⟩ => h ▸ hp
    · exact hlim.congr_inseparable
        (hF.mono fun _ hn _ _ => Inseparable.of_eq (congrFun hn _))
  · rintro ⟨hpos, heff, hlim⟩
    exact ⟨s, rfl, hpos, heff, hlim⟩

theorem PositiveReturnLimit.time_pos (h : PositiveReturnLimit c U r A t H) : 0 < t := by
  obtain ⟨s, rfl, hs, _, _⟩ := h
  exact signedOfNat_pos_iff.mpr hs

theorem PositiveReturnLimit.unique (h : PositiveReturnLimit c U r A t H)
    (k : PositiveReturnLimit c U r A t K) : H = K := by
  obtain ⟨s, rfl, _, _, hlim⟩ := h
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot (U.1 : Filter ℕ))
  exact (Aut.ext_iff H K).mpr (hlim.unique (positiveReturnLimit_iff.mp k).2.2)

theorem signedReturnLimit_unique (h : SignedReturnLimit c U r A t H)
    (k : SignedReturnLimit c U r A t K) : H = K := by
  rcases h with h | ⟨ht, hH⟩ | h <;> rcases k with k | ⟨ht', hK⟩ | k
  · exact PositiveReturnLimit.unique h k
  · exact (ne_of_gt (PositiveReturnLimit.time_pos h) ht').elim
  · exact (not_lt_of_ge (PositiveReturnLimit.time_pos h).le
      (neg_pos.mp (PositiveReturnLimit.time_pos k))).elim
  · exact (ne_of_gt (PositiveReturnLimit.time_pos k) ht).elim
  · exact hH.trans hK.symm
  · have hk := PositiveReturnLimit.time_pos k
    rw [ht, neg_zero] at hk
    exact (lt_irrefl _ hk).elim
  · exact (not_lt_of_ge (PositiveReturnLimit.time_pos k).le
      (neg_pos.mp (PositiveReturnLimit.time_pos h))).elim
  · have hh := PositiveReturnLimit.time_pos h
    rw [ht', neg_zero] at hh
    exact (lt_irrefl _ hh).elim
  · exact inv_injective (PositiveReturnLimit.unique h k)

theorem mem_signedReturnTimes_iff :
    t ∈ signedReturnTimes c U r A ↔ ∃ H, SignedReturnLimit c U r A t H := by
  change (t ∈ (Neg.neg '' positiveReturnTimes c U r A) ∪ {0} ∪
    positiveReturnTimes c U r A) ↔ _
  simp only [mem_union, mem_singleton_iff, mem_image]
  constructor
  · rintro ((⟨p, ⟨H, hp⟩, rfl⟩ | rfl) | ⟨H, h⟩)
    · exact ⟨H⁻¹, Or.inr (Or.inr (by simpa using hp))⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨H, Or.inl h⟩
  · rintro ⟨H, h | ⟨rfl, _⟩ | h⟩
    · exact Or.inr ⟨H, h⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl ⟨-t, ⟨H⁻¹, h⟩, neg_neg t⟩)

theorem returnAutomorphism_spec :
    SignedReturnLimit c U r A t H ↔
      t ∈ signedReturnTimes c U r A ∧ returnAutomorphism c U r A t = H := by
  by_cases he : ∃ K, SignedReturnLimit c U r A t K
  · have hchosen : SignedReturnLimit c U r A t (returnAutomorphism c U r A t) := by
      simpa only [Specs.YeChenExp.LReturns.returnAutomorphism, dite_eq_left he] using he.choose_spec
    exact ⟨fun h => ⟨mem_signedReturnTimes_iff.mpr he, signedReturnLimit_unique hchosen h⟩,
      fun ⟨_, eq⟩ => eq ▸ hchosen⟩
  · exact ⟨fun h => (he ⟨H, h⟩).elim, fun h => (he (mem_signedReturnTimes_iff.mp h.1)).elim⟩

theorem returnAutomorphism_zero (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (A : Set ℂ) :
    returnAutomorphism c U r A 0 = 1 :=
  (returnAutomorphism_spec.mp (Or.inr (Or.inl ⟨rfl, rfl⟩))).2

theorem returnAutomorphism_neg (ht : t ∈ signedReturnTimes c U r A) :
    returnAutomorphism c U r A (-t) = (returnAutomorphism c U r A t)⁻¹ := by
  obtain ⟨H, h⟩ := mem_signedReturnTimes_iff.mp ht
  rw [(returnAutomorphism_spec.mp h).2]
  apply (returnAutomorphism_spec.mp ?_).2
  rcases h with h | ⟨rfl, rfl⟩ | h
  · exact Or.inr (Or.inr (by simpa using h))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inl h

end YeChenExp
