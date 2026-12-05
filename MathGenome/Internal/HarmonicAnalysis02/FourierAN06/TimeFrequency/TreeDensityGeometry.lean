import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.Tiles
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.TreeDensityGeometry
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Analysis.SpecificLimits.Basic

/-! Spatial geometry for the time-frequency tree pairing estimate. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

abbrev dyadicParent := Specs.FourierAN06.TimeFrequency.dyadicParent
abbrev tripleInterval := Specs.FourierAN06.TimeFrequency.tripleInterval
abbrev TreeIntervalAdmissible := Specs.FourierAN06.TimeFrequency.TreeIntervalAdmissible
abbrev TreePartitionInterval := Specs.FourierAN06.TimeFrequency.TreePartitionInterval
abbrev largeTileSet := Specs.FourierAN06.TimeFrequency.largeTileSet
abbrev intervalDistance := Specs.FourierAN06.TimeFrequency.intervalDistance
abbrev smallTileWeight := Specs.FourierAN06.TimeFrequency.smallTileWeight

namespace DyadicInterval

theorem lower_mem (I : DyadicInterval) : I.lower ∈ I.carrier := ⟨le_rfl, I.lower_lt_upper⟩

theorem center_eq_lower_add (I : DyadicInterval) : I.center = I.lower + I.length / 2 := by
  change ((I.2 : ℝ) + 1 / 2) * I.length = (I.2 : ℝ) * I.length + I.length / 2
  ring

theorem center_mem (I : DyadicInterval) : I.center ∈ I.carrier := by
  rw [center_eq_lower_add]
  have := I.upper_sub_lower
  have := I.length_pos
  exact ⟨by linarith, by linarith⟩

theorem length_le_iff {I J : DyadicInterval} : I.length ≤ J.length ↔ I.1 ≤ J.1 :=
  zpow_le_zpow_iff_right₀ (by norm_num)

theorem length_lt_iff {I J : DyadicInterval} : I.length < J.length ↔ I.1 < J.1 :=
  zpow_lt_zpow_iff_right₀ (by norm_num)

private theorem length_add_scale (j k m : ℤ) :
    DyadicInterval.length (j + m, k) = (2 : ℝ) ^ m * (2 : ℝ) ^ j := by
  change (2 : ℝ) ^ (j + m) = _
  rw [zpow_add₀ two_ne_zero, mul_comm]

@[simp] theorem parent_length (I : DyadicInterval) : (dyadicParent I).length = 2 * I.length := by
  change DyadicInterval.length (I.1 + 1, I.2 / 2) = _
  rw [length_add_scale, zpow_one]
  rfl

theorem subset_parent (I : DyadicInterval) : I.carrier ⊆ (dyadicParent I).carrier := by
  apply (Ico_subset_Ico_iff I.lower_lt_upper).2
  have h₁ : 2 * (I.2 / 2) ≤ I.2 := by omega
  have h₂ : I.2 + 1 ≤ 2 * (I.2 / 2 + 1) := by omega
  have h₁' : 2 * ((I.2 / 2 : ℤ) : ℝ) ≤ I.2 := by exact_mod_cast h₁
  have h₂' : (I.2 : ℝ) + 1 ≤ 2 * (((I.2 / 2 : ℤ) : ℝ) + 1) := by exact_mod_cast h₂
  have hlen := parent_length I
  constructor
  · change ((I.2 / 2 : ℤ) : ℝ) * (dyadicParent I).length ≤ (I.2 : ℝ) * I.length
    rw [hlen]
    nlinarith [mul_le_mul_of_nonneg_right h₁' I.length_pos.le]
  · change ((I.2 : ℝ) + 1) * I.length ≤ (((I.2 / 2 : ℤ) : ℝ) + 1) * (dyadicParent I).length
    rw [hlen]
    nlinarith [mul_le_mul_of_nonneg_right h₂' I.length_pos.le]

/-- The unique half-open dyadic interval at a prescribed exponent containing the point. -/
def atScale (j : ℤ) (x : ℝ) : DyadicInterval := (j, ⌊x / (2 : ℝ) ^ j⌋)

@[simp] theorem atScale_mem (j : ℤ) (x : ℝ) : x ∈ (atScale j x).carrier := by
  have h : 0 < (2 : ℝ) ^ j := zpow_pos zero_lt_two _
  exact ⟨(le_div_iff₀ h).1 (Int.floor_le _), (div_lt_iff₀ h).1 (Int.lt_floor_add_one _)⟩

theorem eq_atScale {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.carrier) :
    I = atScale I.1 x := by
  obtain ⟨ha, hb⟩ := hx
  refine Prod.ext rfl ?_
  exact (Int.floor_eq_iff.2
    ⟨(le_div_iff₀ I.length_pos).2 ha, (div_lt_iff₀ I.length_pos).2 hb⟩).symm

theorem eq_of_level_of_mem {I J : DyadicInterval} {x : ℝ} (h : I.1 = J.1)
    (hx : x ∈ I.carrier) (hy : x ∈ J.carrier) : I = J :=
  (eq_atScale hx).trans ((congrArg (fun j => atScale j x) h).trans (eq_atScale hy).symm)

theorem exists_ancestor (I : DyadicInterval) (j : ℤ) (hj : I.1 ≤ j) :
    ∃ J : DyadicInterval, J.1 = j ∧ I.carrier ⊆ J.carrier := by
  have aux (n : ℕ) : ∃ J : DyadicInterval, J.1 = I.1 + n ∧ I.carrier ⊆ J.carrier := by
    induction n with
    | zero => exact ⟨I, by simp, Subset.rfl⟩
    | succ n ih =>
      obtain ⟨J, hJ, hsub⟩ := ih
      refine ⟨dyadicParent J, ?_, hsub.trans J.subset_parent⟩
      change J.1 + 1 = I.1 + (↑(n + 1) : ℤ)
      omega
  obtain ⟨J, hJ, hsub⟩ := aux (j - I.1).toNat
  exact ⟨J, by omega, hsub⟩

theorem subset_of_level_of_mem {I J : DyadicInterval} {x : ℝ} (h : I.1 ≤ J.1)
    (hx : x ∈ I.carrier) (hy : x ∈ J.carrier) : I.carrier ⊆ J.carrier := by
  obtain ⟨K, hK, hIK⟩ := I.exists_ancestor J.1 h
  rwa [eq_of_level_of_mem hK (hIK hx) hy] at hIK

theorem subset_or_disjoint_of_level {I J : DyadicInterval} (h : I.1 ≤ J.1) :
    I.carrier ⊆ J.carrier ∨ Disjoint I.carrier J.carrier := by
  rw [Set.disjoint_left]
  by_cases hex : ∃ x ∈ I.carrier, x ∈ J.carrier
  · obtain ⟨x, hx, hy⟩ := hex
    exact Or.inl (subset_of_level_of_mem h hx hy)
  · exact Or.inr (fun _ hx hy => hex ⟨_, hx, hy⟩)

theorem triple_mono {I J : DyadicInterval} (h : I.carrier ⊆ J.carrier) :
    tripleInterval I ⊆ tripleInterval J := by
  have hEnds := (Ico_subset_Ico_iff I.lower_lt_upper).1 h
  have hLen := length_le_of_subset h
  intro x hx
  exact ⟨le_trans (sub_le_sub hEnds.1 hLen) hx.1, hx.2.trans_le (add_le_add hEnds.2 hLen)⟩

theorem subset_triple (I : DyadicInterval) : I.carrier ⊆ tripleInterval I := by
  intro x hx
  exact ⟨(sub_le_self _ I.length_pos.le).trans hx.1, hx.2.trans_le (le_add_of_nonneg_right I.length_pos.le)⟩

theorem length_le_three_of_subset_triple {I J : DyadicInterval}
    (h : I.carrier ⊆ tripleInterval J) : I.length ≤ 3 * J.length := by
  have hEnds := (Ico_subset_Ico_iff I.lower_lt_upper).1 h
  have := I.upper_sub_lower
  have := J.upper_sub_lower
  linarith [hEnds.1, hEnds.2]

end DyadicInterval

theorem treePartitionInterval_iff_parent (T : Finset Tile) (J : DyadicInterval) :
    TreePartitionInterval T J ↔
      TreeIntervalAdmissible T J ∧
        ∃ R ∈ T, R.time.carrier ⊆ tripleInterval (dyadicParent J) := by
  classical
  constructor
  · rintro ⟨hJ, hmax⟩
    refine ⟨hJ, ?_⟩
    by_contra h
    have hp : TreeIntervalAdmissible T (dyadicParent J) :=
      fun R hR hsub => h ⟨R, hR, hsub⟩
    have heq := congrArg Prod.fst (hmax _ J.subset_parent hp)
    change J.1 + 1 = J.1 at heq
    omega
  · rintro ⟨hJ, R, hR, hw⟩
    refine ⟨hJ, fun K hJK hK => ?_⟩
    have hx := hJK J.lower_mem
    have hlev := DyadicInterval.length_le_iff.1 (DyadicInterval.length_le_of_subset hJK)
    rcases eq_or_lt_of_le hlev with heq | hlt
    · exact DyadicInterval.eq_of_level_of_mem heq.symm hx J.lower_mem
    · have hp : (dyadicParent J).carrier ⊆ K.carrier :=
        DyadicInterval.subset_of_level_of_mem (by change J.1 + 1 ≤ K.1; omega)
          (J.subset_parent J.lower_mem) hx
      exact False.elim (hK R hR (hw.trans (DyadicInterval.triple_mono hp)))

theorem treePartition_disjoint {T : Finset Tile} {J K : DyadicInterval}
    (hJ : TreePartitionInterval T J) (hK : TreePartitionInterval T K) (hJK : J ≠ K) :
    Disjoint J.carrier K.carrier := by
  rcases le_total J.1 K.1 with h | h
  · exact (DyadicInterval.subset_or_disjoint_of_level h).resolve_left
      (fun hs => hJK (hJ.2 K hs hK.1).symm)
  · exact ((DyadicInterval.subset_or_disjoint_of_level h).resolve_left
      (fun hs => hJK (hK.2 J hs hJ.1))).symm

theorem treePartition (T : Finset Tile) (hT : T.Nonempty) (x : ℝ) :
    ∃! J : DyadicInterval, TreePartitionInterval T J ∧ x ∈ J.carrier := by
  classical
  let A := DyadicInterval.atScale
  have hsmall : ∃ j : ℤ, TreeIntervalAdmissible T (A j x) := by
    let S := T.image (fun P : Tile => P.time.1)
    have hS : S.Nonempty := hT.image _
    refine ⟨S.min' hS - 2, fun P hP hp => ?_⟩
    have hmin := S.min'_le _ (Finset.mem_image_of_mem (fun P : Tile => P.time.1) hP)
    have hlen : (4 : ℝ) * (A (S.min' hS - 2) x).length ≤ P.time.length := by
      have heq : (4 : ℝ) * (A (S.min' hS - 2) x).length =
          (2 : ℝ) ^ (S.min' hS) := by
        change (4 : ℝ) * (2 : ℝ) ^ (S.min' hS - 2) = (2 : ℝ) ^ S.min' hS
        rw [zpow_sub₀ two_ne_zero]
        norm_num
        ring
      rw [heq]
      exact zpow_le_zpow_right₀ (by norm_num) hmin
    linarith [DyadicInterval.length_le_three_of_subset_triple hp, (A (S.min' hS - 2) x).length_pos]
  have hbig : ∃ j : ℤ, ¬ TreeIntervalAdmissible T (A j x) := by
    obtain ⟨R, hR⟩ := hT
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      (max (x - R.time.lower) (R.time.upper - x)) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, fun h => h R hR ?_⟩
    have hx := DyadicInterval.atScale_mem (n : ℤ) x
    have hlen : (A (n : ℤ) x).length = (2 : ℝ) ^ n := zpow_natCast ..
    have ha := le_max_left (x - R.time.lower) (R.time.upper - x)
    have hb := le_max_right (x - R.time.lower) (R.time.upper - x)
    have h₁ := hx.1
    have h₂ := hx.2
    apply (Ico_subset_Ico_iff R.time.lower_lt_upper).2
    rw [← hlen] at hn
    exact ⟨by linarith, by linarith⟩
  obtain ⟨b, hb⟩ := hbig
  have hbounded : ∃ b : ℤ, ∀ n : ℤ, TreeIntervalAdmissible T (A n x) → n ≤ b := by
    refine ⟨b, fun n hn => le_of_not_gt fun hbn => hb ?_⟩
    have hs : (A b x).carrier ⊆ (A n x).carrier :=
      DyadicInterval.subset_of_level_of_mem hbn.le
        (DyadicInterval.atScale_mem b x) (DyadicInterval.atScale_mem n x)
    exact fun P hP hp => hn P hP (hp.trans (DyadicInterval.triple_mono hs))
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd hbounded hsmall
  have hx := DyadicInterval.atScale_mem j x
  have hJ : TreePartitionInterval T (A j x) := by
    refine ⟨hj, fun K hs hK => ?_⟩
    have heq := DyadicInterval.eq_atScale (hs hx)
    rw [heq] at hK
    have h₁ := hmax K.1 hK
    have h₂ := DyadicInterval.length_le_iff.1 (DyadicInterval.length_le_of_subset hs)
    exact DyadicInterval.eq_of_level_of_mem (le_antisymm h₁ h₂) (hs hx) hx
  refine ⟨A j x, ⟨hJ, hx⟩, fun K ⟨hK, hxK⟩ => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (treePartition_disjoint hK hJ hne) hxK hx


private theorem abs_sub_lt_of_mem_parent_triple {J : DyadicInterval} {x y : ℝ}
    (hx : x ∈ J.carrier) (hy : y ∈ tripleInterval (dyadicParent J)) :
    |x - y| < 4 * J.length := by
  have hx' := J.subset_parent hx
  have hxl := hx'.1
  have hxu := hx'.2
  let K : DyadicInterval := dyadicParent J
  have hlen : K.length = 2 * J.length := DyadicInterval.parent_length J
  have hyl : K.lower - 2 * J.length ≤ y := by rw [← hlen]; exact hy.1
  have hyu : y < K.upper + 2 * J.length := by rw [← hlen]; exact hy.2
  have hw := K.upper_sub_lower.trans hlen
  change K.lower ≤ x at hxl
  change x < K.upper at hxu
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem largeTileWitness (T : Finset Tile) (Q : Tile) (J : DyadicInterval)
    (hT : IsTree T Q) (hJ : TreePartitionInterval T J) :
    ∃ R ∈ T, ∃ L : Tile, R.time.carrier ⊆ tripleInterval (dyadicParent J) ∧
      L.length = 4 * J.length ∧ R ≤ L ∧
      (∀ P ∈ T, 4 * J.length ≤ P.length → P.frequency.right.carrier ⊆ L.frequency.carrier) ∧
      (∀ x ∈ J.carrier, |x - L.time.center| ≤ 8 * J.length) := by
  obtain ⟨_, R, hR, hRsub⟩ := (treePartitionInterval_iff_parent T J).1 hJ
  -- The triple of the parent has length 6|J|, so a dyadic interval inside it has length at most 4|J|.
  have hRscale : R.time.1 ≤ J.1 + 2 := by
    by_contra! h
    have hs : J.1 + 3 ≤ R.time.1 := by omega
    have h₁ : (2 : ℝ) ^ (J.1 + 3) ≤ R.length :=
      zpow_le_zpow_right₀ (by norm_num) hs
    rw [zpow_add₀ two_ne_zero] at h₁
    norm_num at h₁
    have h₂ := DyadicInterval.length_le_three_of_subset_triple hRsub
    change R.length ≤ 3 * DyadicInterval.length (dyadicParent J) at h₂
    have heq : DyadicInterval.length (dyadicParent J) = 2 * J.length :=
      DyadicInterval.parent_length J
    change J.length * 8 ≤ R.length at h₁
    linarith [J.length_pos]
  obtain ⟨I, hI, hRI⟩ := R.time.exists_ancestor (J.1 + 2) hRscale
  let ξ := Q.frequency.center
  let Ω := DyadicInterval.atScale (-I.1) ξ
  let L : Tile := Tile.mk I Ω.2
  have hLtime : L.time = I := rfl
  have hLlen : L.length = 4 * J.length := by
    change (2 : ℝ) ^ I.1 = 4 * (2 : ℝ) ^ J.1
    rw [hI, zpow_add₀ two_ne_zero]
    ring
  have hξ : ξ ∈ L.frequency.carrier := DyadicInterval.atScale_mem _ _
  have hξP (P : Tile) (hP : P ∈ T) : ξ ∈ P.frequency.carrier :=
    (hT P hP).2 Q.frequency.center_mem
  refine ⟨R, hR, L, hRsub, hLlen, ⟨hRI, ?_⟩, ?_, ?_⟩
  · exact DyadicInterval.subset_of_level_of_mem
      (show -I.1 ≤ -R.time.1 by omega) hξ (hξP R hR)
  · intro P hP hlarge
    have hLP : I.length ≤ P.time.length := by
      change L.length ≤ P.length
      rwa [hLlen]
    have hscale : I.1 ≤ P.time.1 := DyadicInterval.length_le_iff.1 hLP
    have hsub := DyadicInterval.subset_of_level_of_mem
      (show -P.time.1 ≤ -I.1 by omega) (hξP P hP) hξ
    refine Subset.trans ?_ hsub
    rw [P.frequency.right_carrier]
    intro x hx
    exact ⟨(P.frequency.center_mem.1).trans hx.1, hx.2⟩
  · intro x hx
    have hnear := abs_sub_lt_of_mem_parent_triple hx (hRsub R.time.lower_mem)
    have hy := hRI R.time.lower_mem
    have h₁ := hy.1
    have h₂ := hy.2
    have h₃ := I.upper_sub_lower
    have h₄ := I.center_eq_lower_add
    rw [hLtime]
    have hlen : I.length = 4 * J.length := hLlen
    have hdy : |R.time.lower - I.center| ≤ 2 * J.length :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |x - I.center| = |(x - R.time.lower) + (R.time.lower - I.center)| := by ring_nf
      _ ≤ |x - R.time.lower| + |R.time.lower - I.center| := abs_add_le _ _
      _ ≤ 8 * J.length := by linarith [J.length_pos]

theorem largeTileSet_measurable (T : Finset Tile) {F : Set ℝ} {N : ℝ → ℝ}
    (J : DyadicInterval) (hF : MeasurableSet F) (hN : Measurable N) :
    MeasurableSet (largeTileSet T F N J) := by
  refine (hF.inter J.measurableSet_carrier).inter (hN ?_)
  exact MeasurableSet.biUnion T.finite_toSet.countable fun P _ =>
    MeasurableSet.iUnion fun _ => DyadicInterval.measurableSet_carrier P.frequency.right

theorem largeTileDensity :
    Specs.FourierAN06.TimeFrequency.LargeTileDensity := by
  refine ⟨4 * (3 : ℝ)^10, by positivity, ?_⟩
  intro T Q F N J hT hF hFfinite hN hJ
  obtain ⟨R, hR, L, _, hlen, hRL, hfreq, hnear⟩ := largeTileWitness T Q J hT hJ
  let G := largeTileSet T F N J
  have hGmeas : MeasurableSet G := largeTileSet_measurable T J hF hN
  have hGsub : G ⊆ F ∩ N ⁻¹' L.frequency.carrier := by
    rintro x ⟨⟨hxF, _⟩, hfreqx⟩
    refine ⟨hxF, ?_⟩
    change N x ∈ ⋃ P ∈ T, ⋃ (_ : 4 * J.length ≤ P.length), P.frequency.right.carrier at hfreqx
    simp only [mem_iUnion] at hfreqx
    obtain ⟨P, hP, hlarge, hxP⟩ := hfreqx
    exact hfreq P hP hlarge hxP
  have hGfinite : volume G ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono fun _ hx => (hGsub hx).1) hFfinite)
  let c : ℝ := (4 * (3 : ℝ)^10 * J.length)⁻¹
  have hJpos := DyadicInterval.length_pos J
  have hc : 0 < c := by dsimp [c]; positivity
  have hbound : ∀ x ∈ G, c ≤ chi L.time x := by
    intro x hx
    have h : |x - L.time.center| ≤ 8 * J.length := hnear x hx.1.2
    change c ≤ L.time.length⁻¹ * (1 + |x - L.time.center| / L.time.length)^(-10 : ℤ)
    change L.time.length = 4 * J.length at hlen
    rw [hlen]
    have hthree : 1 + |x - L.time.center| / (4 * J.length) ≤ 3 := by
      have hdiv : |x - L.time.center| / (4 * J.length) ≤ 2 :=
        (div_le_iff₀ (by positivity)).2 (by linarith)
      linarith
    have hpow : (3 : ℝ)^(-10 : ℤ) ≤
        (1 + |x - L.time.center| / (4 * J.length))^(-10 : ℤ) := by
      rw [show (-10 : ℤ) = -(10 : ℤ) by norm_num, zpow_neg, zpow_neg]
      exact inv_anti₀ (zpow_pos (by positivity) _) (zpow_le_zpow_left₀ (by norm_num)
        (by positivity) hthree)
    calc
      c = (4 * J.length)⁻¹ * (3 : ℝ)^(-10 : ℤ) := by
        dsimp [c]
        norm_num [mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hInt : (volume G).toReal * c ≤ density T F N := by
    calc
      (volume G).toReal * c = ∫ _x in G, c := by rw [setIntegral_const]; rfl
      _ ≤ ∫ x in G, chi L.time x :=
        setIntegral_mono_on (integrableOn_const hGfinite) (chi_integrable L.time).integrableOn
          hGmeas hbound
      _ ≤ densityIntegral F N L :=
        setIntegral_mono_set (chi_integrable L.time).integrableOn
          (ae_of_all _ (chi_nonneg L.time)) (Eventually.of_forall hGsub)
      _ ≤ density T F N := le_density T F N hR hRL
  rw [← ENNReal.ofReal_toReal hGfinite]
  apply ENNReal.ofReal_le_ofReal
  dsimp [c] at hInt
  have h := (div_le_iff₀ (show 0 < 4 * (3 : ℝ)^10 * J.length by positivity)).1
    (show (volume G).toReal / (4 * (3 : ℝ)^10 * J.length) ≤ density T F N by
      simpa only [div_eq_mul_inv] using hInt)
  convert h using 1
  ring

theorem largeTileLocalization (T : Finset Tile) (Q : Tile) (J : DyadicInterval)
    (hT : IsTree T Q) (hJ : TreePartitionInterval T J)
    (hlarge : ∃ P ∈ T, 4 * J.length ≤ P.length) : J.carrier ⊆ tripleInterval Q.time := by
  obtain ⟨P, hP, hp⟩ := hlarge
  have hlen : 4 * J.length ≤ Q.time.length := hp.trans (Tile.length_le (hT P hP))
  obtain ⟨_, R, hR, hnear⟩ := (treePartitionInterval_iff_parent T J).1 hJ
  have hy := (hT R hR).1 R.time.lower_mem
  intro x hx
  have h := abs_lt.mp (abs_sub_lt_of_mem_parent_triple hx (hnear R.time.lower_mem))
  have h₁ := hy.1
  have h₂ := hy.2
  exact ⟨by linarith, by linarith⟩


theorem intervalDistance_nonneg (I J : DyadicInterval) : 0 ≤ intervalDistance I J :=
  le_max_left _ _

private theorem intervalDistance_mono {I P Q : DyadicInterval}
    (h : P.carrier ⊆ Q.carrier) : intervalDistance I Q ≤ intervalDistance I P := by
  obtain ⟨hl, hu⟩ := (Ico_subset_Ico_iff P.lower_lt_upper).1 h
  exact max_le_max_left _ (max_le_max (sub_le_sub_left hu _) (sub_le_sub_right hl _))

private theorem le_intervalDistance_of_not_subset_triple {I J : DyadicInterval}
    (hlevel : I.1 ≤ J.1) (hsub : ¬ I.carrier ⊆ tripleInterval J) :
    J.length ≤ intervalDistance J I := by
  obtain ⟨K, hK, hIK⟩ := I.exists_ancestor J.1 hlevel
  have hlen : K.length = J.length := congrArg (fun n : ℤ => (2 : ℝ)^n) hK
  apply le_trans _ (intervalDistance_mono hIK)
  by_cases hleft : K.2 ≤ J.2 - 2
  · apply le_trans _ (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    have hc : (K.2 : ℝ) + 2 ≤ (J.2 : ℝ) := by
      exact_mod_cast (show K.2 + 2 ≤ J.2 by omega)
    change J.length ≤ (J.2 : ℝ) * J.length - ((K.2 : ℝ) + 1) * K.length
    rw [hlen]
    nlinarith [mul_le_mul_of_nonneg_right hc J.length_pos.le]
  by_cases hright : J.2 + 2 ≤ K.2
  · apply le_trans _ (le_max_right _ _)
    apply le_trans _ (le_max_right _ _)
    have hc : (J.2 : ℝ) + 2 ≤ (K.2 : ℝ) := by exact_mod_cast hright
    change J.length ≤ (K.2 : ℝ) * K.length - ((J.2 : ℝ) + 1) * J.length
    rw [hlen]
    nlinarith [mul_le_mul_of_nonneg_right hc J.length_pos.le]
  exfalso
  apply hsub
  refine hIK.trans ((Ico_subset_Ico_iff K.lower_lt_upper).2 ⟨?_, ?_⟩)
  · have h : (J.2 : ℝ) ≤ (K.2 : ℝ) + 1 := by
      exact_mod_cast (show J.2 ≤ K.2 + 1 by omega)
    change (J.2 : ℝ) * J.length - J.length ≤ (K.2 : ℝ) * K.length
    rw [hlen]
    nlinarith [mul_le_mul_of_nonneg_right h J.length_pos.le]
  · have h : (K.2 : ℝ) ≤ (J.2 : ℝ) + 1 := by
      exact_mod_cast (show K.2 ≤ J.2 + 1 by omega)
    change ((K.2 : ℝ) + 1) * K.length ≤ ((J.2 : ℝ) + 1) * J.length + J.length
    rw [hlen]
    nlinarith [mul_le_mul_of_nonneg_right h J.length_pos.le]

private theorem abs_sub_center_le (J I : DyadicInterval) {x : ℝ} (hx : x ∈ J.carrier) :
    |x - I.center| ≤ intervalDistance J I + J.length + I.length / 2 := by
  have hl := hx.1
  have hu := hx.2
  have hJ := J.upper_sub_lower
  have hI := I.upper_sub_lower
  have hc := I.center_eq_lower_add
  have h₁ : J.lower - I.upper ≤ intervalDistance J I :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : I.lower - J.upper ≤ intervalDistance J I :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exists_endpoint_near {J I : DyadicInterval}
    (h : ¬ I.carrier ⊆ J.carrier) {y : ℝ} (hy : y ∈ I.carrier) :
    |y - J.lower| ≤ intervalDistance J I + I.length ∨
      |y - J.upper| ≤ intervalDistance J I + I.length := by
  have hil := hy.1
  have hiu := hy.2
  have hwidth := I.upper_sub_lower
  have h₀ := intervalDistance_nonneg J I
  have left (hle : I.upper ≤ J.lower) : |y - J.lower| ≤ intervalDistance J I + I.length := by
    have hd : J.lower - I.upper ≤ intervalDistance J I :=
      (le_max_left _ _).trans (le_max_right _ _)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have right (hle : J.upper ≤ I.lower) : |y - J.upper| ≤ intervalDistance J I + I.length := by
    have hd : I.lower - J.upper ≤ intervalDistance J I :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [abs_of_nonneg (by linarith)]
    linarith
  by_cases hd : Disjoint I.carrier J.carrier
  · change Disjoint (Ico I.lower I.upper) (Ico J.lower J.upper) at hd
    rcases le_total I.upper J.upper with hh | hh
    · have hh' := Set.Ico_disjoint_Ico.1 hd
      rw [min_eq_left hh, le_max_iff] at hh'
      exact Or.inl (left (hh'.resolve_left I.lower_lt_upper.not_ge))
    · have hh' := Set.Ico_disjoint_Ico.1 hd
      rw [min_eq_right hh, le_max_iff] at hh'
      exact Or.inr (right (hh'.resolve_right J.lower_lt_upper.not_ge))
  have hi : ¬ I.1 ≤ J.1 :=
    fun hlev => (DyadicInterval.subset_or_disjoint_of_level hlev).elim h hd
  have hsub : J.carrier ⊆ I.carrier :=
    (DyadicInterval.subset_or_disjoint_of_level (le_of_not_ge hi)).resolve_right
      (fun hh => hd hh.symm)
  have hl := (hsub J.lower_mem).1
  have hu := (hsub J.lower_mem).2
  exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)

private def squareDecay (a l x : ℝ) : ℝ := ((1 + |x - a| / l)^2)⁻¹

private theorem squareDecay_nonneg (a l x : ℝ) : 0 ≤ squareDecay a l x := by
  unfold squareDecay
  positivity

private theorem squareDecay_integrable (a : ℝ) {l : ℝ} (hl : 0 < l) :
    Integrable (squareDecay a l) volume := by
  have h : Integrable (fun x : ℝ => (1 + |x|) ^ (-2 : ℤ)) volume := by
    simpa [Real.norm_eq_abs, ← Real.rpow_intCast] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp))
  convert (h.comp_div hl.ne').comp_sub_right a using 1
  funext x
  simp [squareDecay, abs_div, abs_of_pos hl, zpow_neg]

private theorem squareDecay_integral (a : ℝ) {l : ℝ} (hl : 0 < l) :
    (∫ x, squareDecay a l x) = 2 * l := by
  have hfun : squareDecay a l = fun x => (1 + |(x-a)/l|)^(-2 : ℤ) := by
    funext x
    simp [squareDecay, abs_div, abs_of_pos hl, zpow_neg]
  rw [hfun, integral_sub_right_eq_self (fun x : ℝ => (1 + |x/l|)^(-2 : ℤ))]
  change (∫ x, (fun t : ℝ => (1 + |t|)^(-2 : ℤ)) (x/l)) = _
  rw [Measure.integral_comp_div (fun t : ℝ => (1 + |t|)^(-2 : ℤ)) l, abs_of_pos hl, smul_eq_mul]
  change l * (∫ x, (fun t : ℝ => (1 + t)^(-2 : ℤ)) |x|) = _
  rw [integral_comp_abs (f := fun t : ℝ => (1 + t)^(-2 : ℤ))]
  have hShift := (measurePreserving_add_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
    ((Homeomorph.addRight (1 : ℝ)).measurableEmbedding)
    (fun x : ℝ => x ^ (-2 : ℤ)) (Ioi 1)
  have hPre : (fun x : ℝ => x + 1) ⁻¹' Ioi 1 = Ioi 0 := by ext x; simp
  rw [hPre] at hShift
  simp only [add_comm _ (1 : ℝ)] at hShift
  rw [hShift]
  have hpow (y : ℝ) : y^(-2 : ℤ) = y^(-2 : ℝ) := by
    rw [← Real.rpow_intCast]
    norm_num
  simp_rw [hpow]
  rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num
  ring

private theorem inv_sq_le_mul_inv_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h : b ≤ c * a) : (a^2)⁻¹ ≤ c^2 * (b^2)⁻¹ := by
  calc
    (a^2)⁻¹ = c^2 * ((c*a)^2)⁻¹ := by field_simp
    _ ≤ c^2 * (b^2)⁻¹ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le h 2)) (by positivity)

private theorem le_four_endpoint_envelope {J I : DyadicInterval}
    (h : ¬ I.carrier ⊆ J.carrier) {x : ℝ} (hx : x ∈ I.carrier) :
    ((1 + intervalDistance J I / I.length)^2)⁻¹ ≤
      4 * (squareDecay J.lower I.length x + squareDecay J.upper I.length x) := by
  have hl := I.length_pos
  have hd := intervalDistance_nonneg J I
  have comp (a : ℝ) (ha : |x-a| ≤ intervalDistance J I + I.length) :
      ((1 + intervalDistance J I / I.length)^2)⁻¹ ≤ 4 * squareDecay a I.length x := by
    have hb : 1 + |x - a| / I.length ≤ 2 * (1 + intervalDistance J I / I.length) := by
      apply (le_of_sub_nonneg ?_)
      have hh := div_le_div_of_nonneg_right ha hl.le
      rw [add_div, div_self hl.ne'] at hh
      linarith [div_nonneg hd hl.le]
    simpa only [squareDecay, show (2 : ℝ)^2 = 4 by norm_num] using
      (inv_sq_le_mul_inv_sq (by positivity) (by positivity) (by norm_num) hb)
  rcases exists_endpoint_near h hx with h₁ | h₂
  · have hnn := squareDecay_nonneg J.upper I.length x
    linarith [comp J.lower h₁]
  · have hnn := squareDecay_nonneg J.lower I.length x
    linarith [comp J.upper h₂]

private theorem smallTileWeight_le {T : Finset Tile} {Q P : Tile} {J : DyadicInterval}
    (hT : IsTree T Q) (hP : P ∈ T) :
    smallTileWeight J P ≤
      ((1 + intervalDistance J Q.time / Q.length)^2)⁻¹ *
      (P.length * ((1 + intervalDistance J P.time / P.length)^2)⁻¹) := by
  let a := 1 + intervalDistance J P.time / P.length
  let b := 1 + intervalDistance J Q.time / Q.length
  have hPa := P.length_pos
  have hQb := Q.length_pos
  have hdist := intervalDistance_nonneg J P.time
  have hdist' := intervalDistance_nonneg J Q.time
  have ha : 1 ≤ a := by dsimp [a]; linarith [div_nonneg hdist hPa.le]
  have hb : 1 ≤ b := by dsimp [b]; linarith [div_nonneg hdist' hQb.le]
  -- Reserve inverse-square decay both for counting the intervals and for summing over the partition.
  have hba : b ≤ a := by
    dsimp [a, b]
    gcongr
    · exact intervalDistance_mono (hT P hP).1
    · exact Tile.length_le (hT P hP)
  have hpow : (a^10)⁻¹ ≤ (a^2)⁻¹ * (b^2)⁻¹ := by
    rw [← mul_inv_rev, mul_comm (b^2) (a^2)]
    apply inv_anti₀ (by positivity)
    calc
      a^2 * b^2 ≤ a^2 * a^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hba 2) (by positivity)
      _ = a^4 := by ring
      _ ≤ a^10 := pow_le_pow_right₀ ha (by norm_num)
  change P.length * a^(-10 : ℤ) ≤ (b^2)⁻¹ * (P.length * (a^2)⁻¹)
  rw [show (-10 : ℤ) = -(10 : ℤ) by norm_num, zpow_neg]
  norm_cast
  calc
    P.length * (a^10)⁻¹ ≤ P.length * ((a^2)⁻¹ * (b^2)⁻¹) :=
      mul_le_mul_of_nonneg_left hpow hPa.le
    _ = _ := by ring


/-- The endpoint formula is bounded by the distance between any two points of the intervals. -/
theorem intervalDistance_le_abs_sub {I J : DyadicInterval} {x y : ℝ}
    (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) : intervalDistance I J ≤ |x-y| := by
  have hl := hx.1
  have hu := hx.2
  have hl' := hy.1
  have hu' := hy.2
  unfold intervalDistance Specs.FourierAN06.TimeFrequency.intervalDistance
  exact max_le (abs_nonneg _) (max_le
    (by linarith [le_abs_self (x-y)]) (by linarith [neg_le_abs (x-y)]))

/-- The endpoint formula is the infimum of the distances over both half-open carriers. -/
theorem intervalDistance_eq_sInf (I J : DyadicInterval) :
    intervalDistance I J = sInf {r | ∃ x ∈ I.carrier, ∃ y ∈ J.carrier, r = |x-y|} := by
  let D : Set ℝ := {r | ∃ x ∈ I.carrier, ∃ y ∈ J.carrier, r = |x-y|}
  have hne : D.Nonempty := ⟨_, I.lower, I.lower_mem, J.lower, J.lower_mem, rfl⟩
  have hbdd : BddBelow D := ⟨0, fun _ ⟨_, _, _, _, hr⟩ => hr ▸ abs_nonneg _⟩
  apply le_antisymm
  · exact le_csInf hne (fun _ ⟨_, hx, _, hy, hr⟩ => hr ▸ intervalDistance_le_abs_sub hx hy)
  have hclosed (x : ℝ) (hx : x ∈ Icc I.lower I.upper) (y : ℝ) (hy : y ∈ Icc J.lower J.upper) :
      sInf D ≤ |x-y| := by
    have extendI (y : ℝ) (hy : y ∈ J.carrier) :
        sInf D ≤ |x-y| := by
      have hcl : IsClosed {a : ℝ | sInf D ≤ |a-y|} :=
        isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)
      have hsub : I.carrier ⊆ {a : ℝ | sInf D ≤ |a-y|} :=
        fun a ha => csInf_le hbdd ⟨a, ha, y, hy, rfl⟩
      have hx' : x ∈ closure I.carrier := by
        change x ∈ closure (Ico I.lower I.upper)
        rwa [closure_Ico I.lower_lt_upper.ne]
      exact closure_minimal hsub hcl hx'
    have hcl : IsClosed {b : ℝ | sInf D ≤ |x-b|} :=
      isClosed_le continuous_const ((continuous_const.sub continuous_id).abs)
    have hy' : y ∈ closure J.carrier := by
      change y ∈ closure (Ico J.lower J.upper)
      rwa [closure_Ico J.lower_lt_upper.ne]
    exact closure_minimal (fun b hb => extendI b hb) hcl hy'
  change sInf D ≤ intervalDistance I J
  unfold intervalDistance Specs.FourierAN06.TimeFrequency.intervalDistance
  by_cases h₁ : I.upper ≤ J.lower
  · have h := hclosed I.upper ⟨I.lower_lt_upper.le, le_rfl⟩
      J.lower ⟨le_rfl, J.lower_lt_upper.le⟩
    rw [abs_of_nonpos (sub_nonpos.2 h₁), neg_sub] at h
    exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  by_cases h₂ : J.upper ≤ I.lower
  · have h := hclosed I.lower ⟨le_rfl, I.lower_lt_upper.le⟩
      J.upper ⟨J.lower_lt_upper.le, le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.2 h₂)] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hxI : max I.lower J.lower ∈ Icc I.lower I.upper :=
    ⟨le_max_left _ _, max_le I.lower_lt_upper.le (le_of_not_ge h₁)⟩
  have hxJ : max I.lower J.lower ∈ Icc J.lower J.upper :=
    ⟨le_max_right _ _, max_le (le_of_not_ge h₂) J.lower_lt_upper.le⟩
  have hzero : sInf D ≤ 0 := by simpa only [sub_self, abs_zero] using hclosed _ hxI _ hxJ
  exact hzero.trans (le_max_left _ _)

private theorem disjoint_time_at_scale {T : Finset Tile} {Q P R : Tile}
    (hT : IsTree T Q) (hP : P ∈ T) (hR : R ∈ T) (hscale : P.time.1 = R.time.1) (hne : P ≠ R) :
    Disjoint P.time.carrier R.time.carrier := by
  rw [Set.disjoint_left]
  intro x hxP hxR
  have ht := DyadicInterval.eq_of_level_of_mem hscale hxP hxR
  have hf := DyadicInterval.eq_of_level_of_mem (congrArg Neg.neg hscale)
    ((hT P hP).2 Q.frequency.center_mem) ((hT R hR).2 Q.frequency.center_mem)
  apply hne
  have hk : P.frequencyIndex = R.frequencyIndex := congrArg Prod.snd hf
  cases P
  cases R
  congr

/-- At a fixed scale, absorb each interval's weight into a common envelope at the two
endpoints of the partition interval, then use disjointness of the tile times. -/
private theorem sum_local_decay_at_scale {T A : Finset Tile} {Q : Tile} {J : DyadicInterval}
    (hT : IsTree T Q) (hJ : TreeIntervalAdmissible T J)
    (hA : A ⊆ T) (n : ℤ) (hscale : ∀ P ∈ A, P.time.1 = n) :
    (∑ P ∈ A, P.length * ((1 + intervalDistance J P.time / P.length)^2)⁻¹) ≤
      16 * (2 : ℝ)^n := by
  let l := (2 : ℝ)^n
  let f : ℝ → ℝ := fun x => 4 * (squareDecay J.lower l x + squareDecay J.upper l x)
  have hl : 0 < l := zpow_pos zero_lt_two _
  have hfi : Integrable f volume :=
    ((squareDecay_integrable J.lower hl).add (squareDecay_integrable J.upper hl)).const_mul 4
  have hfnonneg (x : ℝ) : 0 ≤ f x := by
    dsimp [f]
    linarith [squareDecay_nonneg J.lower l x, squareDecay_nonneg J.upper l x]
  have hdisj : (↑A : Set Tile).PairwiseDisjoint (fun P => P.time.carrier) :=
    fun P hP R hR hne =>
      disjoint_time_at_scale hT (hA hP) (hA hR) ((hscale P hP).trans (hscale R hR).symm) hne
  calc
    _ ≤ ∑ P ∈ A, ∫ x in P.time.carrier, f x := by
      apply Finset.sum_le_sum
      intro P hP
      let c := ((1 + intervalDistance J P.time / P.length)^2)⁻¹
      have hlen : P.length = l := congrArg (fun j : ℤ => (2 : ℝ)^j) (hscale P hP)
      have hvol : volume P.time.carrier ≠ ∞ := by rw [P.time.volume_carrier]; exact ENNReal.ofReal_ne_top
      have hmono : (∫ _x in P.time.carrier, c) ≤ ∫ x in P.time.carrier, f x := by
        refine setIntegral_mono_on (integrableOn_const hvol)
          hfi.integrableOn P.time.measurableSet_carrier (fun x hx => ?_)
        have hsub : ¬ P.time.carrier ⊆ J.carrier :=
          fun hh => hJ P (hA hP) (hh.trans J.subset_triple)
        have hd := le_four_endpoint_envelope hsub hx
        change c ≤ 4 * (squareDecay J.lower l x + squareDecay J.upper l x)
        change c ≤ 4 * (squareDecay J.lower P.length x + squareDecay J.upper P.length x) at hd
        rwa [hlen] at hd
      rw [setIntegral_const, Measure.real, P.time.volume_carrier,
        ENNReal.toReal_ofReal P.time.length_pos.le, smul_eq_mul] at hmono
      exact hmono
    _ = ∫ x in ⋃ P ∈ A, P.time.carrier, f x :=
      (integral_biUnion_finset A (fun P _ => P.time.measurableSet_carrier)
        hdisj (fun _ _ => hfi.integrableOn)).symm
    _ ≤ ∫ x, f x := setIntegral_le_integral hfi (ae_of_all _ hfnonneg)
    _ = 16 * (2 : ℝ)^n := by
      dsimp [f]
      rw [integral_const_mul, integral_add (squareDecay_integrable _ hl)
        (squareDecay_integrable _ hl), squareDecay_integral _ hl, squareDecay_integral _ hl]
      ring

private theorem sum_scales_le (S : Finset ℤ) (j : ℤ) (hS : ∀ n ∈ S, n ≤ j+1) :
    (∑ n ∈ S, (2 : ℝ)^n) ≤ 4 * (2 : ℝ)^j := by
  let g (n : ℤ) := (j + 1 - n).toNat
  have hg (n : ℤ) (hn : n ∈ S) : (g n : ℤ) = j + 1 - n :=
    Int.toNat_of_nonneg (sub_nonneg.2 (hS n hn))
  have hinj : Set.InjOn g (↑S : Set ℤ) := by
    intro a ha b hb hab
    have h := (hg a ha).symm.trans ((congrArg (fun i : ℕ => (i : ℤ)) hab).trans (hg b hb))
    omega
  have hfun (n : ℤ) (hn : n ∈ S) : (2 : ℝ)^n =
      (2 : ℝ)^(j+1) * (1/2 : ℝ)^(g n) := by
    rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ two_ne_zero, hg n hn]
    congr 1
    omega
  calc
    _ = ∑ n ∈ S, (2 : ℝ)^(j+1) * (1/2 : ℝ)^(g n) := Finset.sum_congr rfl hfun
    _ = (2 : ℝ)^(j+1) * ∑ k ∈ S.image g, (1/2 : ℝ)^k := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (2 : ℝ)^(j+1) * ∑' k : ℕ, (1/2 : ℝ)^k := by
      gcongr
      exact Summable.sum_le_tsum _ (fun _ _ => by positivity)
        (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1))
    _ = 4 * (2 : ℝ)^j := by
      rw [tsum_geometric_two, zpow_add_one₀ two_ne_zero]
      ring

private theorem sum_smallWeights_on_interval {T : Finset Tile} {Q : Tile} {J : DyadicInterval}
    (hT : IsTree T Q) (hJ : TreeIntervalAdmissible T J) :
    (∑ P ∈ T.filter (fun P => P.length ≤ 2 * J.length), smallTileWeight J P) ≤
      64 * J.length * ((1 + intervalDistance J Q.time / Q.length)^2)⁻¹ := by
  classical
  let U := T.filter (fun P => P.length ≤ 2 * J.length)
  let level (P : Tile) := P.time.1
  let S := U.image level
  let b := ((1 + intervalDistance J Q.time / Q.length)^2)⁻¹
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hS (n : ℤ) (hn : n ∈ S) : n ≤ J.1 + 1 := by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hn
    have hp := (Finset.mem_filter.1 hP).2
    rw [← DyadicInterval.parent_length J] at hp
    exact DyadicInterval.length_le_iff.1 hp
  change ∑ P ∈ U, smallTileWeight J P ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun P hP => Finset.mem_image_of_mem level hP : ∀ P ∈ U, level P ∈ S)]
  calc
    _ ≤ ∑ n ∈ S, b * (16 * (2 : ℝ)^n) := by
      apply Finset.sum_le_sum
      intro n _
      let A := U.filter (fun P => level P = n)
      have hAT : A ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc
        (∑ P ∈ A, smallTileWeight J P) ≤
          ∑ P ∈ A, b * (P.length * ((1 + intervalDistance J P.time / P.length)^2)⁻¹) :=
            Finset.sum_le_sum (fun P hP => smallTileWeight_le hT (hAT hP))
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_local_decay_at_scale hT hJ hAT n (fun P hP => (Finset.mem_filter.1 hP).2)) hb
    _ = (b * 16) * ∑ n ∈ S, (2 : ℝ)^n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_left (sum_scales_le S J.1 hS)
        (show 0 ≤ b * 16 by positivity)
      change (b * 16) * (∑ n ∈ S, (2 : ℝ)^n) ≤ 64 * J.length * b
      convert hs using 1
      change 64 * J.length * b = b * 16 * (4 * J.length)
      ring

/-- Integrating this envelope over the disjoint partition intervals bounds the outer sum. -/
private theorem top_weight_le_envelope {T : Finset Tile} {Q : Tile} {J : DyadicInterval}
    (hT : IsTree T Q) (hJ : TreeIntervalAdmissible T J) (hNE : T.Nonempty)
    {x : ℝ} (hx : x ∈ J.carrier) :
    ((1 + intervalDistance J Q.time / Q.length)^2)⁻¹ ≤
      9 * squareDecay Q.time.center Q.length x := by
  have hd := intervalDistance_nonneg J Q.time
  have hq := Q.length_pos
  have hsize : J.length ≤ Q.length ∨ J.length ≤ intervalDistance J Q.time := by
    apply or_iff_not_imp_left.2
    intro h
    obtain ⟨P, hP⟩ := hNE
    have hsub : ¬ Q.time.carrier ⊆ tripleInterval J :=
      fun hs => hJ P hP ((hT P hP).1.trans hs)
    exact le_intervalDistance_of_not_subset_triple
      (DyadicInterval.length_le_iff.1 (le_of_not_ge h)) hsub
  have hnorm := abs_sub_center_le J Q.time hx
  change |x - Q.time.center| ≤ intervalDistance J Q.time + J.length + Q.length / 2 at hnorm
  have hh : 1 + |x - Q.time.center| / Q.length ≤
      3 * (1 + intervalDistance J Q.time / Q.length) := by
    have hd' := div_nonneg hd hq.le
    have hdiv := div_le_div_of_nonneg_right hnorm hq.le
    rw [add_div, add_div, div_right_comm Q.length 2 Q.length, div_self hq.ne'] at hdiv
    rcases hsize with h | h
    · have h' := (div_le_iff₀ hq).2 (by simpa using h : J.length ≤ 1 * Q.length)
      linarith
    · have h' := div_le_div_of_nonneg_right h hq.le
      linarith
  simpa only [squareDecay, show (3 : ℝ)^2 = 9 by norm_num] using
    (inv_sq_le_mul_inv_sq (by positivity) (by positivity) (by norm_num) hh)

theorem smallTileWeight_nonneg (J : DyadicInterval) (P : Tile) :
    0 ≤ smallTileWeight J P := by
  change 0 ≤ P.length * (1 + intervalDistance J P.time / P.length)^(-10 : ℤ)
  have := intervalDistance_nonneg J P.time
  have := P.length_pos
  positivity

private theorem smallWeights_le_setLIntegral {T : Finset Tile} {Q : Tile} {J : DyadicInterval}
    (hT : IsTree T Q) (hJ : TreeIntervalAdmissible T J) (hNE : T.Nonempty) :
    (∑ P ∈ T.filter (fun P => P.length ≤ 2 * J.length),
      ENNReal.ofReal (smallTileWeight J P)) ≤
      ∫⁻ x in J.carrier, ENNReal.ofReal (576 * squareDecay Q.time.center Q.length x) := by
  let f : ℝ → ℝ := fun x => 576 * squareDecay Q.time.center Q.length x
  have hf : Integrable f volume := (squareDecay_integrable _ Q.length_pos).const_mul _
  have hfn (x : ℝ) : 0 ≤ f x := by
    dsimp [f]
    positivity [squareDecay_nonneg Q.time.center Q.length x]
  change _ ≤ ∫⁻ x in J.carrier, ENNReal.ofReal (f x)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ => smallTileWeight_nonneg J P),
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hfn)]
  apply ENNReal.ofReal_le_ofReal
  let b := ((1 + intervalDistance J Q.time / Q.length)^2)⁻¹
  calc
    _ ≤ 64 * J.length * b := sum_smallWeights_on_interval hT hJ
    _ = ∫ _x in J.carrier, 64 * b := by
      rw [setIntegral_const, Measure.real, J.volume_carrier,
        ENNReal.toReal_ofReal J.length_pos.le, smul_eq_mul]
      ring
    _ ≤ _ := by
      have hfin : volume J.carrier ≠ ∞ := by rw [J.volume_carrier]; exact ENNReal.ofReal_ne_top
      refine setIntegral_mono_on (integrableOn_const hfin) hf.integrableOn
        J.measurableSet_carrier (fun x hx => ?_)
      have hh := top_weight_le_envelope hT hJ hNE hx
      change 64 * b ≤ 576 * squareDecay Q.time.center Q.length x
      change b ≤ 9 * squareDecay Q.time.center Q.length x at hh
      linarith

private theorem sum_over_partition (T : Finset Tile) (Q : Tile) (hT : IsTree T Q) :
    (∑' J : {J : DyadicInterval // TreePartitionInterval T J},
        ∑ P ∈ T.filter (fun P => P.length ≤ 2 * DyadicInterval.length J.1),
          ENNReal.ofReal (smallTileWeight J.1 P)) ≤ ENNReal.ofReal (1152 * Q.length) := by
  classical
  by_cases hNE : T.Nonempty
  swap
  · have h : T = ∅ := Finset.not_nonempty_iff_eq_empty.1 hNE
    subst T
    simp
  let W := {J : DyadicInterval // TreePartitionInterval T J}
  let f : ℝ → ℝ := fun x => 576 * squareDecay Q.time.center Q.length x
  have hf : Integrable f volume := (squareDecay_integrable _ Q.length_pos).const_mul _
  have hfn (x : ℝ) : 0 ≤ f x := by
    dsimp [f]
    positivity [squareDecay_nonneg Q.time.center Q.length x]
  have hdisj : Pairwise (Function.onFun Disjoint (fun J : W => DyadicInterval.carrier J.1)) :=
    fun J K hne => treePartition_disjoint J.2 K.2 (fun h => hne (Subtype.ext h))
  calc
    _ ≤ ∑' J : W, ∫⁻ x in DyadicInterval.carrier J.1, ENNReal.ofReal (f x) :=
      ENNReal.tsum_le_tsum (fun J : W => smallWeights_le_setLIntegral hT J.2.1 hNE)
    _ = ∫⁻ x in ⋃ J : W, DyadicInterval.carrier J.1, ENNReal.ofReal (f x) :=
      (lintegral_iUnion (s := fun J : W => DyadicInterval.carrier J.1)
        (fun J => DyadicInterval.measurableSet_carrier J.1) hdisj _).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (1152 * Q.length) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hfn)]
      congr 1
      dsimp [f]
      rw [integral_const_mul, squareDecay_integral _ Q.length_pos]
      ring

theorem smallTileSummation : Specs.FourierAN06.TimeFrequency.SmallTileSummation :=
  ⟨1152, by norm_num, sum_over_partition⟩

end

end FourierAN06.TimeFrequency
