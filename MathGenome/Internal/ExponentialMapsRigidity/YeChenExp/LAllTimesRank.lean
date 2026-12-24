import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LAllTimesRank

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LBoundedTimeRank
noncomputable section

open Filter Set
open Specs.YeChenExp
open Limits LReturns LBoundedTimeRank LAllTimesRank
open scoped BigOperators

namespace YeChenExp

private theorem positiveReturnTime_pos {c U r A} {t : SignedTime U}
    (ht : t ∈ positiveReturnTimes c U r A) : 0 < t := by
  obtain ⟨H, s, rfl, hs, _, _⟩ := ht
  change 0 < (Germ.ofFun fun n => (s n : ℤ) : SignedTime U)
  rw [Germ.coe_pos]
  exact hs.mono fun _ hn => Int.natCast_pos.mpr hn

private theorem pos_of_signedReturn {c U r A} {t : SignedTime U}
    (ht : t ∈ signedReturnTimes c U r A) (hpos : 0 < t) :
    t ∈ positiveReturnTimes c U r A := by
  rcases ht with (⟨s, hs, rfl⟩ | hzero) | h
  · exact (hpos.not_ge (neg_nonpos.mpr (positiveReturnTime_pos hs).le)).elim
  · exact (hpos.ne' (mem_singleton_iff.mp hzero)).elim
  · exact h

private theorem mem_bounded_of_abs_le {U} {T : AddSubgroup (SignedTime U)} {u t : T}
    (h : |(t : SignedTime U)| ≤ (u : SignedTime U)) :
    t ∈ boundedReturnTimes T u :=
  ⟨1, by simpa using (abs_le.mp h).1, by simpa using (abs_le.mp h).2⟩

private theorem mem_bounded_of_relation {U} {T : AddSubgroup (SignedTime U)}
    {u t v : T} {m : ℤ} {k : ℕ} (hm : m ≠ 0) (he : m • t = v)
    (hv : |(v : SignedTime U)| ≤ k • (u : SignedTime U)) :
    t ∈ boundedReturnTimes T u := by
  have he' : m • (t : SignedTime U) = (v : SignedTime U) := congrArg Subtype.val he
  have habs : |(v : SignedTime U)| = m.natAbs • |(t : SignedTime U)| := by
    rw [← he', abs_zsmul, Int.abs_eq_natAbs, natCast_zsmul]
  have hle : |(t : SignedTime U)| ≤ |(v : SignedTime U)| := by
    rw [habs]
    calc
      |(t : SignedTime U)| = 1 • |(t : SignedTime U)| := (one_nsmul _).symm
      _ ≤ m.natAbs • |(t : SignedTime U)| := nsmul_le_nsmul_left (abs_nonneg _) (by omega)
  exact ⟨k, (abs_le.mp (hle.trans hv)).1, (abs_le.mp (hle.trans hv)).2⟩

private theorem abs_zsmul_le_of_abs_le {U} {u t : SignedTime U}
    (h : |t| ≤ u) (m : ℤ) : |m • t| ≤ m.natAbs • u := by
  rw [abs_zsmul, Int.abs_eq_natAbs, natCast_zsmul]
  exact nsmul_le_nsmul_right h _

private theorem rank_two_of_nondiscrete {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (b : M →+ ℝ) (hb : ¬ DiscreteTopology (Set.range b))
    (hr : Module.finrank ℤ M ≤ 2) : Module.finrank ℤ M = 2 := by
  by_contra hne
  have hr' : Module.finrank ℤ M = 0 ∨ Module.finrank ℤ M = 1 := by omega
  apply hb
  rcases hr' with h | h
  · have := (Module.finrank_eq_zero_iff_of_free ℤ M).mp h
    have : Subsingleton (Set.range b) :=
      ⟨fun ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ => Subtype.ext (congrArg b (Subsingleton.elim x y))⟩
    infer_instance
  · let basis := Module.finBasisOfFinrankEq ℤ M h
    have hrange : Set.range b = (AddSubgroup.zmultiples (b (basis 0)) : Set ℝ) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        have hx : basis.repr x 0 • basis 0 = x := by
          simpa [Fin.sum_univ_one] using basis.sum_repr x
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨basis.repr x 0, by rw [← map_zsmul, hx]⟩
      · intro hy
        obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
        exact ⟨n • basis 0, map_zsmul _ _ _⟩
    rw [hrange]
    exact NormedSpace.discreteTopology_zmultiples _

/-- In the nonelliptic case, a single positive scale contains all signed
returns, and their time and displacement coordinates give a full lattice. -/
theorem all_times_rank_conditional (bounded : bounded_time_rank_type) :
    all_times_rank_type := by
  classical
  intro c μ U r d a hdata
  dsimp only
  intro T hT S P Q β hS hPQ hβ hnd hconj
  let A := returnComponent c U r d a
  have lattice := bounded hdata T hT S P Q β hS hPQ hβ hconj
  have positive {v : T} (hv : 0 < (v : SignedTime U)) :
      (v : SignedTime U) ∈ positiveReturnTimes c U r A :=
    pos_of_signedReturn
      (Eq.mp (congrArg (fun s : Set (SignedTime U) => (v : SignedTime U) ∈ s) hT)
        v.property) hv
  have hnonzero : ∃ v : T, (v : SignedTime U) ≠ 0 := by
    by_contra! hn
    apply hnd
    have : Subsingleton (Set.range β) :=
      ⟨fun ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ => Subtype.ext (congrArg β (Subtype.ext ((hn x).trans (hn y).symm)))⟩
    infer_instance
  obtain ⟨v, hv⟩ := hnonzero
  have abs_mem (t : T) : |(t : SignedTime U)| ∈ T := by
    rcases abs_choice (t : SignedTime U) with h | h
    · rw [h]; exact t.property
    · rw [h]; exact T.neg_mem t.property
  let u₀ : T := ⟨|(v : SignedTime U)|, abs_mem v⟩
  have hu₀ : 0 < (u₀ : SignedTime U) := abs_pos.mpr hv
  -- At any common positive scale, three times map into a module of rank at most two.
  have hTriple (p q t : T) (u : T) (hu : 0 < (u : SignedTime U))
      (hp : |(p : SignedTime U)| ≤ (u : SignedTime U))
      (hq : |(q : SignedTime U)| ≤ (u : SignedTime U))
      (ht : |(t : SignedTime U)| ≤ (u : SignedTime U)) :
      ¬ LinearIndependent ℤ (![p, q, t] : Fin 3 → T) := by
    obtain ⟨B, hB, e, he, _, _, _, hfin, _, hr⟩ := lattice u (positive hu)
    have := hfin
    have mem_B {x : T} (hx : |(x : SignedTime U)| ≤ (u : SignedTime U)) : x ∈ B :=
      show x ∈ (B : Set T) from hB.symm ▸ mem_bounded_of_abs_le hx
    let w : Fin 3 → B := ![⟨p, mem_B hp⟩, ⟨q, mem_B hq⟩, ⟨t, mem_B ht⟩]
    intro hind
    have hw : (B.subtype.toIntLinearMap ∘ w) = ![p, q, t] := by
      funext i
      fin_cases i <;> rfl
    have hw' := LinearIndependent.of_comp B.subtype.toIntLinearMap (hw ▸ hind)
    let f : B →ₗ[ℤ] e.range.toIntSubmodule := e.toIntLinearMap.rangeRestrict
    have hf : Function.Injective f := fun _ _ h => he (congrArg Subtype.val h)
    have hd := (hw'.map' f (LinearMap.ker_eq_bot.mpr hf)).fintype_card_le_finrank
    have h3 : 3 ≤ Module.finrank ℤ e.range.toIntSubmodule := by simpa using hd
    omega
  have hall : ∃ u : T, 0 < (u : SignedTime U) ∧ ∀ t, t ∈ boundedReturnTimes T u := by
    by_cases hpair : ∃ t : T, LinearIndependent ℤ (![u₀, t] : Fin 2 → T)
    · -- Independence of the first two times forces the coefficient of the third to be nonzero.
      obtain ⟨q, hq⟩ := hpair
      let u : T := ⟨max (u₀ : SignedTime U) |(q : SignedTime U)|,
        (max_choice (u₀ : SignedTime U) |(q : SignedTime U)|).elim
          (fun h => h.symm ▸ u₀.property) (fun h => h.symm ▸ abs_mem q)⟩
      have hu : 0 < (u : SignedTime U) := hu₀.trans_le (le_max_left ..)
      have hp : |(u₀ : SignedTime U)| ≤ (u : SignedTime U) := by
        rw [abs_of_pos hu₀]; exact le_max_left ..
      have hqu : |(q : SignedTime U)| ≤ (u : SignedTime U) := le_max_right ..
      refine ⟨u, hu, fun t => ?_⟩
      let w : T := ⟨max (u : SignedTime U) |(t : SignedTime U)|,
        (max_choice (u : SignedTime U) |(t : SignedTime U)|).elim
          (fun h => h.symm ▸ u.property) (fun h => h.symm ▸ abs_mem t)⟩
      have huw : (u : SignedTime U) ≤ (w : SignedTime U) := le_max_left ..
      obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp
        (hTriple u₀ q t w (hu.trans_le huw) (hp.trans huw) (hqu.trans huw) (le_max_right ..))
      have hsum : g 0 • u₀ + g 1 • q + g 2 • t = 0 := by
        simpa [Fin.sum_univ_three] using hg
      have hg2 : g 2 ≠ 0 := by
        intro hz
        have hpq : g 0 • u₀ + g 1 • q = 0 := by simpa [hz] using hsum
        have hcoeff := Fintype.linearIndependent_iff.mp hq ![g 0, g 1]
          (by simpa [Fin.sum_univ_two] using hpq)
        apply hi
        fin_cases i
        · exact hcoeff 0
        · exact hcoeff 1
        · exact hz
      have he : g 2 • t = -(g 0 • u₀ + g 1 • q) := eq_neg_of_add_eq_zero_right hsum
      apply mem_bounded_of_relation hg2 he (k := (g 0).natAbs + (g 1).natAbs)
      change |-(g 0 • (u₀ : SignedTime U) + g 1 • (q : SignedTime U))| ≤ _
      rw [abs_neg, add_nsmul]
      exact (abs_add_le ..).trans (add_le_add (abs_zsmul_le_of_abs_le hp _)
        (abs_zsmul_le_of_abs_le hqu _))
    · -- Dependence with the fixed nonzero time bounds every time by a multiple of it.
      refine ⟨u₀, hu₀, fun t => ?_⟩
      obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp (fun h => hpair ⟨t, h⟩)
      have hsum : g 0 • u₀ + g 1 • t = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 ≠ 0 := by
        intro hz
        have h0 : g 0 • u₀ = 0 := by simpa [hz] using hsum
        have h0' := congrArg (T.subtype) h0
        simp only [map_zsmul, map_zero, smul_eq_zero] at h0'
        have hz0 : g 0 = 0 := h0'.resolve_right hu₀.ne'
        apply hi
        fin_cases i
        · exact hz0
        · exact hz
      apply mem_bounded_of_relation hg1 (eq_neg_of_add_eq_zero_right hsum) (k := (g 0).natAbs)
      change |-(g 0 • (u₀ : SignedTime U))| ≤ _
      rw [abs_neg]
      exact abs_zsmul_le_of_abs_le ((abs_of_pos hu₀).le) _
  obtain ⟨u, hu, hall⟩ := hall
  have hpos := positive hu
  have hUniv : boundedReturnTimes T u = Set.univ := Set.eq_univ_of_forall hall
  obtain ⟨B, hB, e, he, hecoord, _, hdisc, hfin, hfree, hle⟩ := lattice u hpos
  have := hfin
  have := hfree
  let f : T →+ B :=
    { toFun := fun t => ⟨t, show t ∈ (B : Set T) from hB.symm ▸ hall t⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Bijective f :=
    ⟨fun _ _ h => congrArg Subtype.val h, fun t => ⟨t.val, Subtype.ext rfl⟩⟩
  let e' := e.comp f
  have hrange : e'.range = e.range := by
    ext x
    change (∃ t, e (f t) = x) ↔ ∃ t, e t = x
    exact ⟨fun ⟨t, ht⟩ => ⟨f t, ht⟩, fun ⟨t, ht⟩ =>
      let ⟨s, hs⟩ := hf.surjective t
      ⟨s, by rw [hs, ht]⟩⟩
  refine ⟨u, hpos, hUniv, e', he.comp hf.injective, fun t => hecoord (f t), ?_⟩
  rw [hrange]
  let L := e.range.toIntSubmodule
  let ι : B ≃ₗ[ℤ] L := LinearEquiv.ofInjective e.toIntLinearMap he
  let b : L →+ ℝ := (β.comp B.subtype).comp ι.symm.toAddEquiv.toAddMonoidHom
  have hb : Set.range b = Set.range β := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(ι.symm y : T), rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨ι (f t), by simp [b, f]⟩
  have hnond : ¬ DiscreteTopology (Set.range b) := by rwa [hb]
  have htwo : Module.finrank ℤ L = 2 := rank_two_of_nondiscrete b hnond hle
  refine ⟨hdisc, hfin, hfree, htwo, Submodule.eq_top_of_finrank_eq ?_⟩
  have hspan : Submodule.span ℤ (L : Set (ℝ × ℝ)) = L := Submodule.span_eq L
  have hd : DiscreteTopology (Submodule.span ℤ (L : Set (ℝ × ℝ))) := hspan.symm ▸ hdisc
  have hr := Real.finrank_eq_int_finrank_of_discrete hd
  change Module.finrank ℝ (Submodule.span ℝ (L : Set (ℝ × ℝ))) =
    Module.finrank ℤ (Submodule.span ℤ (L : Set (ℝ × ℝ))) at hr
  rw [hspan, htwo] at hr
  rw [Module.finrank_prod]
  simpa only [Module.finrank_self, Nat.reduceAdd] using hr

end YeChenExp

theorem _root_.«YeChenExp».«all_times_rank» : _root_.«Specs».«YeChenExp».«LAllTimesRank».«all_times_rank_type» :=
  @_root_.«YeChenExp».«all_times_rank_conditional» (@_root_.«YeChenExp».«bounded_time_rank»)
