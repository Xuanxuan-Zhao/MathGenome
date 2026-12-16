import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Inverse.ObservedInverse
import MathGenome.Internal.ShiftLimits.ShiftLimits.Inverse.ObservedPrefix
import MathGenome.Internal.ShiftLimits.ShiftLimits.Inverse.ObservedDyadic
import MathGenome.Internal.ShiftLimits.ShiftLimits.Inverse.DyadicTwist
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ShiftEndpoints
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.PiNat

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.ObservedInverse

open private wordBounds from MathGenome.Internal.ShiftLimits.ShiftLimits.Inverse.ObservedDyadic
open private norm_zeroExtend_le_one from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ShiftEndpoints

private def HasCutoffTwist (s N : ℕ) (v : Phase) (C : ℝ) : Prop :=
  ∃ (χ : LocalUniformity.ModelCharacter) (t : ℝ),
    (χ.character.conductor : ℝ) ≤ C ∧ |t| ≤ C * (N : ℝ) ^ s ∧
    Phase.delta N v (Phase.characterStar χ * Phase.twist t) ≤ C

private theorem HasCutoffTwist.mono {s N : ℕ} {v : Phase} {C C' : ℝ}
    (h : HasCutoffTwist s N v C) (hle : C ≤ C') : HasCutoffTwist s N v C' := by
  obtain ⟨χ, t, hχ, ht, hd⟩ := h
  exact ⟨χ, t, hχ.trans hle, ht.trans (by gcongr), hd.trans hle⟩

private theorem prefixMean_mem_Icc (s m B N : ℕ) (hs : 0 < s) (v : Phase) :
    ObservedDyadicSpec.prefixMean s m B N v ∈ Set.Icc 0 1 := by
  unfold ObservedDyadicSpec.prefixMean
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun u _ => (wordBounds s m hs v u).1) (by positivity)
  · by_cases h : 4 * B * N = 0
    · simp [h]
    · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr
      calc
        _ ≤ ∑ _u ∈ Finset.Icc 1 (4 * B * N), (1 : ℝ) :=
          Finset.sum_le_sum fun u _ => (wordBounds s m hs v u).2
        _ = _ := by simp [Nat.card_Icc]

private theorem normalized_subsequence (s : ℕ) (hs : 2 ≤ s)
    (v : Fin s → Phase) (h : Fin s → ℤ) (N : ℕ → ℕ) (γ : ℂ)
    (hdist : Function.Injective h) (hzero : h ⟨0, by omega⟩ = 0)
    (hN : ∀ j, 0 < N j) (hNt : Tendsto N atTop atTop) (hγne : γ ≠ 0)
    (hγ : Tendsto (fun j => Phase.mixedShiftAverage (N j) v h) atTop (𝓝 γ)) :
    ∃ (p : ℕ → ℕ) (C : ℝ), StrictMono p ∧
      ∀ j, HasCutoffTwist s (N (p j)) (v ⟨0, by omega⟩) C := by
  let w := v ⟨0, by omega⟩
  obtain ⟨φ, L, c₀, K₁, K₂, hφ, hc₀, hK₁, hK₂, hprefix⟩ :=
    ObservedPrefix.prefix_estimate s hs v h N γ hdist hzero hN hNt hγne hγ
  -- The extraction interface also asks for convergence at the finitely many
  -- small dyadic scales for each length. Extract limits for all coordinates.
  let F (j : ℕ) (mb : ℕ × ℕ) :=
    ObservedDyadicSpec.prefixMean s mb.1 (2 ^ mb.2) (N (φ j)) w
  have hcompact : IsCompact (Set.Icc (0 : ℕ × ℕ → ℝ) 1) := isCompact_Icc
  obtain ⟨U, _, ψ, hψ, hU⟩ := hcompact.tendsto_subseq (x := F) fun j =>
    ⟨fun mb => (prefixMean_mem_Icc s _ _ _ (by omega) w).1,
      fun mb => (prefixMean_mem_Icc s _ _ _ (by omega) w).2⟩
  let N' j := N (φ (ψ j))
  let L' (m B : ℕ) := U (m, Nat.log 2 B)
  have hN't : Tendsto N' atTop atTop := hNt.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hlim (m b : ℕ) :
      Tendsto (fun j => ObservedDyadicSpec.prefixMean s m (2 ^ b) (N' j) w)
        atTop (𝓝 (L' m (2 ^ b))) := by
    simpa [F, N', L', Nat.log_pow] using (tendsto_pi_nhds.mp hU (m, b))
  have hband (m b : ℕ) (hm : 0 < m) (hB : 64 ≤ 2 ^ b) (hBm : 4 * m ≤ 2 ^ b) :
      c₀ ≤ K₁ * (4 * L' m (2 ^ b) + K₂ * (m : ℝ) / ((2 ^ b : ℕ) : ℝ)) ^
        (1 / (2 : ℝ) ^ s) := by
    obtain ⟨hlimOld, hineq⟩ := hprefix m (2 ^ b) hm hB ⟨b, rfl⟩
    have heq : L' m (2 ^ b) = L m (2 ^ b) :=
      tendsto_nhds_unique (hlim m b) (hlimOld.comp hψ.tendsto_atTop)
    rw [heq, one_div]
    exact hineq hBm
  obtain ⟨B, l, r₀, C, a, b, hl, ha, hb, _, _, hpieces⟩ :=
    ObservedDyadic.extraction s w N' L' c₀ K₁ K₂ hs (fun _ => hN _) hN't
      hc₀ hK₁ hK₂ (fun m b _ => hlim m b) hband
  let c : ℝ := (c₀ / K₁) ^ (2 ^ s : ℕ) / 8
  have hX : ∀ᶠ (m : ℕ) in atTop, ∃ X : ℕ,
      a * (m : ℝ) * (N' (l m) : ℝ) ≤ (X : ℝ) ∧
      (X : ℝ) ≤ b * (m : ℝ) * (N' (l m) : ℝ) ∧
      c / 4 ≤ OrdinaryV89.dyadicCubeAverage s m w.toArithmeticSequence X := by
    filter_upwards [hpieces] with m hm
    obtain ⟨r, X, _, _, _, _, hlo, hhi, hmean⟩ := hm.2
    refine ⟨X, hlo, hhi, ?_⟩
    unfold OrdinaryV89.dyadicCubeAverage
    rw [show 2 * (X : ℝ) = ((2 * X : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast, Nat.floor_natCast]
    exact hmean
  classical
  let X (m : ℕ) := if hm : ∃ X : ℕ,
      a * (m : ℝ) * (N' (l m) : ℝ) ≤ (X : ℝ) ∧
      (X : ℝ) ≤ b * (m : ℝ) * (N' (l m) : ℝ) ∧
      c / 4 ≤ OrdinaryV89.dyadicCubeAverage s m w.toArithmeticSequence X
    then Classical.choose hm else 0
  -- Keep the chosen windows indexed by their word lengths.
  have hbounds : ∀ᶠ (m : ℕ) in atTop,
      a * (m : ℝ) * (N' (l m) : ℝ) ≤ (X m : ℝ) ∧
      (X m : ℝ) ≤ b * (m : ℝ) * (N' (l m) : ℝ) ∧
      c / 4 ≤ OrdinaryV89.dyadicCubeAverage s m w.toArithmeticSequence (X m) := by
    filter_upwards [hX] with m hm
    simpa only [X, dite_eq_left hm] using Classical.choose_spec hm
  have hNatReal : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hNreal : Tendsto (fun m => (N' (l m) : ℝ)) atTop atTop :=
    hNatReal.comp (hN't.comp hl.tendsto_atTop)
  have hscale := (hNatReal.const_mul_atTop ha).eventually_ge_atTop 1
  have hcut : ∀ᶠ (m : ℕ) in atTop, N' (l m) ≤ X m := by
    filter_upwards [hbounds, hscale] with m hm hs'
    exact_mod_cast (le_mul_of_one_le_left (by positivity : 0 ≤ (N' (l m) : ℝ)) hs').trans hm.1
  have hwindow : ∀ᶠ (m : ℕ) in atTop, m ≤ X m := by
    filter_upwards [hbounds, hNreal.eventually_ge_atTop (1 / a)] with m hm hn
    have hh : 1 ≤ a * (N' (l m) : ℝ) := by
      rwa [mul_comm, ← div_le_iff₀ ha]
    have hreal : (m : ℝ) ≤ (X m : ℝ) := (le_mul_of_one_le_left (Nat.cast_nonneg m) hh).trans (by
      simpa only [mul_right_comm a, mul_comm (m : ℝ)] using hm.1)
    exact_mod_cast hreal
  have hXt : Tendsto X atTop atTop := tendsto_atTop.2 fun q =>
    ((eventually_ge_atTop q).and hwindow).mono fun _ hm => hm.1.trans hm.2
  obtain ⟨ι, hι, Q, D, T₀, E, T, _, _, _, _, _, htwist⟩ :=
    DyadicTwist.at_cutoffs s hs w X id (N' ∘ l) (c / 4) b
      (by dsimp [c]; positivity) hb hXt tendsto_id hwindow
      (hbounds.mono fun _ hm => hm.2.2)
      (hcut.and (hbounds.mono fun _ hm => hm.2.1))
  refine ⟨φ ∘ ψ ∘ l ∘ ι, max (Q : ℝ) (max T E),
    hφ.comp (hψ.comp (hl.comp hι)), fun j => ?_⟩
  obtain ⟨χ, t, hQ, _, _, hD, hT⟩ := htwist j
  exact ⟨χ, t, (Nat.cast_le.mpr hQ).trans (le_max_left _ _),
    hT.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
      (by positivity)), hD.trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩

private theorem norm_mixedShiftAverage_le_one {k : ℕ} (N : ℕ)
    (v : Fin k → Phase) (h : Fin k → ℤ) : ‖Phase.mixedShiftAverage N v h‖ ≤ 1 := by
  unfold Phase.mixedShiftAverage Phase.mean
  rw [norm_div, Complex.norm_natCast]
  by_cases hN : N = 0
  · simp [hN]
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖∏ i, (v i).zeroExtend ((n : ℤ) + h i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        refine (Finset.norm_prod_le _ _).trans ?_
        simpa only [Finset.prod_const_one] using
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun i _ => norm_zeroExtend_le_one (v i) ((n : ℤ) + h i)))
      _ = _ := by simp [Nat.card_Icc]

private theorem tendsto_mixedShiftAverage_translate {k : ℕ}
    (v : Fin k → Phase) (h : Fin k → ℤ) (b : ℤ) (N : ℕ → ℕ)
    (hNt : Tendsto N atTop atTop) {γ : ℂ}
    (hγ : Tendsto (fun j => Phase.mixedShiftAverage (N j) v h) atTop (𝓝 γ)) :
    Tendsto (fun j => Phase.mixedShiftAverage (N j) v (fun i => h i + b)) atTop (𝓝 γ) := by
  have herr (j : ℕ) : ‖Phase.mixedShiftAverage (N j) v (fun i => h i + b) -
      Phase.mixedShiftAverage (N j) v h‖ ≤ 2 * (b.natAbs : ℝ) / (N j : ℝ) := by
    simpa only [ShiftEndpoints.centeredAverage_zero, norm_zero, add_zero, Finset.prod_const_one,
      mul_one] using ShiftEndpoints.norm_centeredAverage_translate_sub_le (N j) v h
        (fun _ => 0) b
  have hsmall : Tendsto (fun j => 2 * (b.natAbs : ℝ) / (N j : ℝ)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop.comp hNt) _
  have hdiff : Tendsto (fun j => Phase.mixedShiftAverage (N j) v (fun i => h i + b) -
      Phase.mixedShiftAverage (N j) v h) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) herr hsmall)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hγ

private theorem subsequence_at_site (k : ℕ) (v : Fin k → Phase) (h : Fin k → ℤ)
    (i : Fin k) (N : ℕ → ℕ) (γ : ℂ)
    (hdist : Function.Injective h) (hN : ∀ j, 0 < N j) (hNt : Tendsto N atTop atTop)
    (hγne : γ ≠ 0)
    (hγ : Tendsto (fun j => Phase.mixedShiftAverage (N j) v h) atTop (𝓝 γ)) :
    ∃ (p : ℕ → ℕ) (C : ℝ), StrictMono p ∧
      ∀ j, HasCutoffTwist (max k 2) (N (p j)) (v i) C := by
  classical
  let d (j : Fin k) := h j + -(h i)
  have hd : Function.Injective d := fun _ _ heq => hdist (add_right_cancel heq)
  have hdi : d i = 0 := add_neg_cancel _
  have hlim : Tendsto (fun j => Phase.mixedShiftAverage (N j) v d) atTop (𝓝 γ) :=
    tendsto_mixedShiftAverage_translate v h (-(h i)) N hNt hγ
  by_cases hk : 2 ≤ k
  · let z : Fin k := ⟨0, by omega⟩
    let e := Equiv.swap z i
    have he : e z = i := Equiv.swap_apply_left z i
    have hcorr (M : ℕ) :
        Phase.mixedShiftAverage M (v ∘ e) (d ∘ e) = Phase.mixedShiftAverage M v d := by
      unfold Phase.mixedShiftAverage Phase.mean
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      exact Equiv.prod_comp e (fun j => (v j).zeroExtend ((n : ℤ) + d j))
    obtain ⟨p, C, hp, htwist⟩ := normalized_subsequence k hk (v ∘ e) (d ∘ e) N γ
      (hd.comp e.injective) (show d (e z) = 0 by rw [he, hdi]) hN hNt hγne
      (by simpa only [hcorr] using hlim)
    refine ⟨p, C, hp, fun j => ?_⟩
    simpa only [max_eq_left hk, Function.comp_apply, show e ⟨0, by omega⟩ = i from he]
      using htwist j
  · have hk' : k = 1 := by have := i.isLt; omega
    subst k
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    let w : Fin 2 → Phase := ![v 0, 1]
    let g : Fin 2 → ℤ := ![0, 1]
    have hg : Function.Injective g := by
      intro j j' hgg
      have hg' (j : Fin 2) : g j = (j.val : ℤ) := by
        fin_cases j <;> decide
      apply Fin.ext
      exact_mod_cast ((hg' j).symm.trans (hgg.trans (hg' j')))
    have hcorr (M : ℕ) :
        Phase.mixedShiftAverage M w g = Phase.mixedShiftAverage M v d := by
      unfold Phase.mixedShiftAverage Phase.mean
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      dsimp only
      rw [Fin.prod_univ_two, Fin.prod_univ_one, hdi]
      change (v 0).zeroExtend ((n : ℤ) + 0) * (1 : Phase).zeroExtend ((n : ℤ) + 1) =
        (v 0).zeroExtend ((n : ℤ) + 0)
      have hone : (1 : Phase).zeroExtend ((n : ℤ) + 1) = 1 := by
        rw [Phase.zeroExtend_of_pos (1 : Phase) (by omega), Phase.one_eval, Circle.coe_one]
      rw [hone, mul_one]
    have hwlim : Tendsto (fun j => Phase.mixedShiftAverage (N j) w g) atTop (𝓝 γ) := by
      exact hlim.congr fun j => (hcorr (N j)).symm
    have hgzero : g ⟨0, by decide⟩ = 0 := by decide
    obtain ⟨p, C, hp, htwist⟩ :=
      normalized_subsequence 2 (by decide) w g N γ hg hgzero hN hNt hγne hwlim
    rw [show max 1 2 = 2 by decide]
    refine ⟨p, C, hp, fun j => ?_⟩
    have hwzero : w ⟨0, by decide⟩ = v 0 := rfl
    simpa only [hwzero] using htwist j

theorem twist_at_contributing_sites : ObservedInverseSpec.twistAtContributingSites := by
  classical
  intro k v h hdist δ hδ
  change ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
    ∀ N : ℕ, N₀ ≤ N → δ ≤ ‖Phase.mixedShiftAverage N v h‖ →
      ∀ j : Fin k, HasCutoffTwist (max k 2) N (v j) C
  by_contra! hfail
  have hbad (l : ℕ) : ∃ N : ℕ, l + 1 ≤ N ∧ δ ≤ ‖Phase.mixedShiftAverage N v h‖ ∧
      ∃ i : Fin k, ¬ HasCutoffTwist (max k 2) N (v i) (l + 1 : ℝ) :=
    hfail (l + 1) (l + 1) (by positivity)
  choose N hN hlarge hbadSite using hbad
  have hfreq : ∃ᶠ l in atTop, ∃ i : Fin k, ¬ HasCutoffTwist (max k 2) (N l) (v i) (l + 1 : ℝ) :=
    Frequently.of_forall hbadSite
  obtain ⟨i, hi⟩ := frequently_exists.mp hfreq
  let avg l := Phase.mixedShiftAverage (N l) v h
  have hcompact : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  -- Extract a fixed offending site first so that it persists on the convergent subsequence.
  obtain ⟨η, hη, hηbad⟩ := extraction_of_frequently_atTop hi
  obtain ⟨γ, _, σ, hσ, hγ⟩ := hcompact.tendsto_subseq (x := avg ∘ η) (fun l => by
    simpa [Metric.mem_closedBall, dist_zero_right, avg] using norm_mixedShiftAverage_le_one (N (η l)) v h)
  let q := η ∘ σ
  have hq : StrictMono q := hη.comp hσ
  have hγδ : δ ≤ ‖γ‖ := ge_of_tendsto' hγ.norm (fun j => hlarge (q j))
  have hγne : γ ≠ 0 := by
    intro heq
    simp [heq] at hγδ
    exact hδ.not_ge hγδ
  have hNt : Tendsto N atTop atTop := tendsto_atTop.2 fun m =>
    (eventually_ge_atTop m).mono fun l hl => by have := hN l; omega
  obtain ⟨p, C, hp, htwist⟩ := subsequence_at_site k v h i (N ∘ q) γ hdist
    (fun j => (Nat.zero_lt_succ (q j)).trans_le (hN (q j))) (hNt.comp hq.tendsto_atTop) hγne hγ
  have hct : Tendsto (fun j => (q (p j) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (hq.comp hp).tendsto_atTop)
  obtain ⟨j, hj⟩ := (hct.eventually_ge_atTop C).exists
  exact hηbad (σ (p j)) ((htwist j).mono hj)

end ShiftLimits.ObservedInverse
