import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpReach
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpExpand

open Filter
open scoped Classical

set_option linter.unusedSectionVars false

namespace LocalUniformity.SpReach

open SpRecordsSpec SpExpandSpec SpReachSpec SpScaleSpec

noncomputable section

private theorem cut_pos : 0 < cutConstant := by
  unfold cutConstant
  have h : (2 : ℝ) ^ (-(1 / 3 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  linarith

private theorem cut_le_one : cutConstant ≤ 1 := by
  unfold cutConstant
  have h : 0 ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  linarith

section Finite

variable {V E : Type*} [Fintype E] {I : Incidence V E} {R : Finset E}
  {A B U : Finset V}

private theorem mem_records {e : E} :
    e ∈ recordsBetween I A B ↔ I.src e ∈ A ∧ I.dst e ∈ B := by
  simp [recordsBetween]

private theorem mem_retained {e : E} :
    e ∈ retainedBetween I R A B ↔ e ∈ R ∧ I.src e ∈ A ∧ I.dst e ∈ B := by
  simp [retainedBetween, mem_records]

private theorem cut_symm (hrev : ∀ e ∈ R, I.reverse e ∈ R) :
    (retainedBetween I R A B).card = (retainedBetween I R B A).card := by
  apply le_antisymm
  all_goals
    apply Finset.card_le_card_of_injOn I.reverse _ I.reverse_involutive.injective.injOn
    intro e he
    rcases mem_retained.mp he with ⟨hr, hs, ht⟩
    exact mem_retained.mpr ⟨hrev e hr, by simpa [I.reverse_src], by simpa [I.reverse_dst]⟩

private theorem volume_le_internal_add_cut (hRU : R ⊆ recordsBetween I U U)
    (hAB : A ∪ B = U) :
    volume I R A ≤ (edgeCount I A A : ℝ) + (retainedBetween I R A B).card := by
  unfold volume edgeCount
  norm_cast
  apply Finset.card_le_card_of_injOn id _ (fun _ _ _ _ h => h) |>.trans
    (Finset.card_union_le (recordsBetween I A A) (retainedBetween I R A B))
  intro e he
  have hm := Finset.mem_filter.mp he
  have ht := (mem_records.mp (hRU hm.1)).2
  rw [← hAB, Finset.mem_union] at ht
  rcases ht with ht | ht
  · exact Finset.mem_union_left _ (mem_records.mpr ⟨hm.2, ht⟩)
  · exact Finset.mem_union_right _ (mem_retained.mpr ⟨hm.1, hm.2, ht⟩)

private theorem original_cut_le (hR : R ⊆ recordsBetween I U U)
    (hAU : A ⊆ U) (hBU : B ⊆ U) :
    (edgeCount I A B : ℝ) ≤ (retainedBetween I R A B).card +
      ((recordsBetween I U U).card - (R.card : ℝ)) := by
  classical
  have hsub : recordsBetween I A B ⊆ recordsBetween I U U := fun e he => by
    obtain ⟨hs, ht⟩ := mem_records.mp he
    exact mem_records.mpr ⟨hAU hs, hBU ht⟩
  have hdiff : recordsBetween I A B \ R ⊆ recordsBetween I U U \ R := by
    intro e he
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨hsub hm, hn⟩
  have hcard := Finset.card_le_card hdiff
  have hfull := Finset.card_sdiff_add_card_eq_card hR
  have hpart := Finset.card_sdiff_add_card_inter (recordsBetween I A B) R
  unfold edgeCount retainedBetween
  rw [Finset.inter_comm R]
  exact (show ((recordsBetween I A B).card : ℝ) ≤
      ((recordsBetween I A B ∩ R).card : ℝ) +
        (((recordsBetween I U U).card : ℝ) - R.card) by
    have h₁ : ((recordsBetween I A B \ R).card : ℝ) ≤
        (recordsBetween I U U \ R).card := by exact_mod_cast hcard
    have h₂ : ((recordsBetween I U U \ R).card : ℝ) + R.card =
        (recordsBetween I U U).card := by exact_mod_cast hfull
    have h₃ : ((recordsBetween I A B \ R).card : ℝ) +
        (recordsBetween I A B ∩ R).card = (recordsBetween I A B).card := by
      exact_mod_cast hpart
    linarith)


private theorem volume_nonneg : 0 ≤ volume I R A := by unfold volume; positivity

private theorem volume_partition (hR : R ⊆ recordsBetween I U U) : volume I R A + volume I R (U \ A) = R.card := by
  have heq : R.filter (fun e => I.src e ∈ U \ A) =
      R.filter (fun e => I.src e ∉ A) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, (mem_records.mp (hR h.1)).1, h.2⟩⟩
  unfold volume
  rw [heq]
  exact_mod_cast Finset.card_filter_add_card_filter_not (s := R) (p := fun e => I.src e ∈ A)

private theorem cut_le_volume :
    ((retainedBetween I R A B).card : ℝ) ≤ volume I R A := by
  unfold volume
  exact_mod_cast Finset.card_le_card (show retainedBetween I R A B ⊆
    R.filter (fun e => I.src e ∈ A) from fun e he =>
      Finset.mem_filter.mpr ⟨(mem_retained.mp he).1, (mem_retained.mp he).2.1⟩)

private theorem reached_succ_subset (seeds : Finset V) (j : ℕ) :
    reached I U R seeds j ⊆ reached I U R seeds (j+1) := by
  rw [reached]
  exact Finset.subset_union_left

private theorem reached_subset (hseeds : A ⊆ U) (j : ℕ) :
    reached I U R A j ⊆ U := by
  induction j with
  | zero => exact hseeds
  | succ j ih =>
    rw [reached]
    exact Finset.union_subset ih (Finset.filter_subset _ _)

private theorem add_cut_le_reached_volume (hrev : ∀ e ∈ R, I.reverse e ∈ R)
    (seeds : Finset V) (j : ℕ) :
    let X := reached I U R seeds j
    volume I R X + ((retainedBetween I R X (U \ X)).card : ℝ) ≤
      volume I R (reached I U R seeds (j+1)) := by
  dsimp only
  let X := reached I U R seeds j
  let Y := reached I U R seeds (j+1)
  change volume I R X + ((retainedBetween I R X (U \ X)).card : ℝ) ≤ volume I R Y
  rw [cut_symm hrev]
  let S := R.filter (fun e => I.src e ∈ X)
  let T := retainedBetween I R (U \ X) X
  change (S.card : ℝ) + T.card ≤ ((R.filter (fun e => I.src e ∈ Y)).card : ℝ)
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun e hs ht =>
    (Finset.mem_sdiff.mp (mem_retained.mp ht).2.1).2 (Finset.mem_filter.mp hs).2
  have hsub : S ∪ T ⊆ R.filter (fun e => I.src e ∈ Y) := by
    intro e he
    rcases Finset.mem_union.mp he with hs | ht
    · obtain ⟨hr, hx⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hr, reached_succ_subset seeds j hx⟩
    · obtain ⟨hr, hu, hx⟩ := mem_retained.mp ht
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      change I.src e ∈ reached I U R seeds (j+1)
      rw [reached]
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,
        ⟨I.reverse e, hrev e hr, by simpa [I.reverse_src], I.reverse_dst e⟩⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_eq_card_add_card.mpr hd] at hc
  exact_mod_cast hc

end Finite

section Graph

variable {H : NilpotentLieGroup} {k d : ℕ} {M : FilteredNilmanifold H k}
  {V E : Type*} [Fintype V] [Fintype E] {C : PositionBounds}
  {G : ComparisonGraph M d V E C} {U : Finset V} {c₁ cStar dStar : ℝ}

private theorem scale_pos (G : ComparisonGraph M d V E C) : 0 < graphScale G :=
  div_pos G.Y_pos G.windows.length_pos

private theorem primes_pos (h : 0 < density G U) : 0 < (primeCount G.T : ℝ) := by
  by_contra! hn
  have hz : (primeCount G.T : ℝ) = 0 := le_antisymm hn (by positivity)
  simp [density, hz] at h

private theorem density_mul (A : Finset V) (hA : 0 < (A.card : ℝ))
    (hp : 0 < (primeCount G.T : ℝ)) :
    density G A * (A.card : ℝ) * (primeCount G.T : ℝ)^2 = edgeCount G.incidence A A := by
  unfold density
  rw [mul_assoc, div_mul_cancel₀ _ (by positivity : (A.card : ℝ) * (primeCount G.T : ℝ)^2 ≠ 0)]

private theorem surviving_cut (hU : expandingSet G c₁ cStar dStar U) (hc₁ : 0 < c₁)
    (hd : 0 < density G U) {R : Finset E}
    (hR : R ⊆ recordsBetween G.incidence U U)
    (hrev : ∀ e ∈ R, G.incidence.reverse e ∈ R)
    (hloss : ((recordsBetween G.incidence U U).card : ℝ) - R.card ≤
      cutConstant * density G U * c₁ * graphScale G * (primeCount G.T : ℝ)^2 / 4)
    {A B : Finset V} (hdis : Disjoint A B) (hu : A ∪ B = U)
    (ha : c₁ * graphScale G ≤ (A.card : ℝ)) (hb : c₁ * graphScale G ≤ (B.card : ℝ)) :
    let cut : ℝ := ((retainedBetween G.incidence R A B).card : ℝ)
    cutConstant / 2 * density G U * min (A.card : ℝ) (B.card : ℝ) *
      (primeCount G.T : ℝ)^2 ≤ cut ∧
    cutConstant / 4 * min (volume G.incidence R A) (volume G.incidence R B) ≤ cut := by
  dsimp only
  have hc := cut_pos
  have hs := scale_pos G
  have hp := primes_pos hd
  have hau : A ⊆ U := hu ▸ Finset.subset_union_left
  have hbu : B ⊆ U := hu ▸ Finset.subset_union_right
  have hh := hU.2.2.2.2.2.1 A B hdis hu ha hb
  change cutConstant * density G U * min (A.card : ℝ) (B.card : ℝ) *
    (primeCount G.T : ℝ)^2 ≤ (edgeCount G.incidence A B : ℝ) at hh
  have hdif := original_cut_le hR hau hbu
  have hloss' : ((recordsBetween G.incidence U U).card : ℝ) - R.card ≤
      cutConstant * density G U * min (A.card : ℝ) (B.card : ℝ) *
        (primeCount G.T : ℝ)^2 / 4 := by
    refine hloss.trans ?_
    rw [mul_assoc (cutConstant * density G U) c₁]
    gcongr
    exact le_min ha hb
  have hcut : cutConstant / 2 * density G U * min (A.card : ℝ) (B.card : ℝ) *
      (primeCount G.T : ℝ)^2 ≤ ((retainedBetween G.incidence R A B).card : ℝ) := by
    linarith only [hh, hdif, hloss', show 0 ≤ cutConstant * density G U *
      min (A.card : ℝ) (B.card : ℝ) * (primeCount G.T : ℝ)^2 by positivity]
  refine ⟨hcut, ?_⟩
  have hvol (P Q : Finset V) (hPU : P ⊆ U) (hu' : P ∪ Q = U)
      (hP : c₁ * graphScale G ≤ (P.card : ℝ)) :
      volume G.incidence R P ≤ density G U * (P.card : ℝ) *
         (primeCount G.T : ℝ)^2 + (retainedBetween G.incidence R P Q).card := by
    have hPpos := (mul_pos hc₁ hs).trans_le hP
    have hUpos := (mul_pos hc₁ hs).trans_le hU.1
    have hratio : (P.card : ℝ) / U.card ≤ 1 :=
      (div_le_one hUpos).mpr (by exact_mod_cast Finset.card_le_card hPU)
    have hrpow : ((P.card : ℝ) / U.card) ^ (1 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) hratio (by norm_num)
    have hdense : density G P ≤ density G U :=
      (hU.2.2.2.2.1 P hPU hP).trans (mul_le_of_le_one_right hd.le hrpow)
    have hi : (edgeCount G.incidence P P : ℝ) ≤
        density G U * (P.card : ℝ) * (primeCount G.T : ℝ)^2 := by
      rw [← density_mul P hPpos hp]
      gcongr
    exact (volume_le_internal_add_cut hR hu').trans (add_le_add_left hi _)
  have hmin : min (volume G.incidence R A) (volume G.incidence R B) ≤
      density G U * min (A.card : ℝ) (B.card : ℝ) * (primeCount G.T : ℝ)^2 +
        (retainedBetween G.incidence R A B).card := by
    rcases le_total (A.card : ℝ) B.card with h | h
    · rw [min_eq_left h]
      exact (min_le_left ..).trans (hvol A B hau hu ha)
    · rw [min_eq_right h, cut_symm hrev]
      exact (min_le_right ..).trans (hvol B A hbu (by rw [Finset.union_comm, hu]) hb)
  have hh₁ := mul_le_mul_of_nonneg_left hmin (show 0 ≤ cutConstant / 4 by positivity)
  have hh₂ : cutConstant / 4 * ((retainedBetween G.incidence R A B).card : ℝ) ≤
      ((retainedBetween G.incidence R A B).card : ℝ) / 2 := by
    calc
      _ ≤ (1 / 2 : ℝ) * ((retainedBetween G.incidence R A B).card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [cut_le_one]) (by positivity)
      _ = _ := by ring
  linarith only [hcut, hh₁, hh₂]

end Graph

private theorem log_ratio_growth {x y x' y' κ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy' : 0 < y') (hκ : 0 ≤ κ)
    (ht : x' + y' = x + y) (hg : x + κ * min x y ≤ x') :
    Real.log (1 + κ) + Real.log (x / y) ≤ Real.log (x' / y') := by
  have hxle : x ≤ x' := le_trans (le_add_of_nonneg_right (by positivity)) hg
  have hyle : y' ≤ y := by linarith
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [← mul_div_assoc, div_le_div_iff₀ hy hy']
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy] at hg
    exact (mul_le_mul_of_nonneg_left hyle (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith : (1 + κ) * x ≤ x') hy.le)
  · rw [min_eq_right hyx] at hg
    have hh : (1 + κ) * y' ≤ y := by
      have h₁ := mul_le_mul_of_nonneg_left hyle hκ
      linarith
    calc
      (1 + κ) * x * y' = x * ((1 + κ) * y') := by ring
      _ ≤ x * y := mul_le_mul_of_nonneg_left hh hx.le
      _ ≤ x' * y := mul_le_mul_of_nonneg_right hxle hy.le

private def growthLog : ℝ := Real.log (1 + cutConstant / 4)

private theorem growthLog_pos : 0 < growthLog := by
  apply Real.log_pos
  linarith [cut_pos]

private def layerConstant : ℝ := 2 + 2 / growthLog * (1 - Real.log cutConstant)

private theorem layerConstant_pos : 0 < layerConstant := by
  have hlog := growthLog_pos
  have hc : 0 < 1 - Real.log cutConstant := by
    linarith [Real.log_nonpos cut_pos.le cut_le_one]
  unfold layerConstant
  positivity

section Graph

variable {H : NilpotentLieGroup} {k d : ℕ} {M : FilteredNilmanifold H k}
  {V E : Type*} [Fintype V] [Fintype E] {C : PositionBounds}
  {G : ComparisonGraph M d V E C} {U : Finset V} {c₀ t₀ c₁ cStar dStar : ℝ}

private theorem logarithmic_layers (hU : expandingSet G c₁ cStar dStar U)
    (hc₀ : 0 < c₀) (ht₀ : 0 < t₀) (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1)
    (hdStar : 0 < dStar)
    (hsmall : c₁ < cStar * min c₀ t₀ / 2) :
    ∃ L₀ : ℕ, (L₀ : ℝ) ≤ layerConstant *
        (1 + Real.log (2 * max 1 ((U.card : ℝ) / graphScale G) / c₁)) ∧
      layerBounds G U c₀ t₀ c₁ L₀ := by
  have hc := cut_pos
  have hg := growthLog_pos
  have hs := scale_pos G
  have hd := hdStar.trans_le hU.2.2.2.1
  have hp := primes_pos hd
  have hn := (mul_pos hc₁ hs).trans_le hU.1
  let W := 2 * max 1 ((U.card : ℝ) / graphScale G) / c₁
  let Z := W / cutConstant
  have hW : 1 ≤ W := by
    apply (le_div_iff₀ hc₁).mpr
    have h := le_max_left (1 : ℝ) ((U.card : ℝ) / graphScale G)
    linarith
  have hZ : 1 ≤ Z := (le_div_iff₀ hc).mpr (by linarith [cut_le_one])
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  let L₀ := ⌈2 * Real.log Z / growthLog⌉₊ + 1
  refine ⟨L₀, ?_, ?_⟩
  · have hlogW := Real.log_nonneg hW
    have hlogZ := Real.log_nonneg hZ
    have hlogc := Real.log_nonpos hc.le cut_le_one
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ 2 * Real.log Z / growthLog by positivity)
    have hb : (L₀ : ℝ) ≤ 2 + 2 / growthLog * Real.log Z := by
      dsimp [L₀]
      push_cast
      linarith only [hceil, show 2 * Real.log Z / growthLog =
        2 / growthLog * Real.log Z by ring]
    refine hb.trans ?_
    change 2 + 2 / growthLog * Real.log (W / cutConstant) ≤
      layerConstant * (1 + Real.log W)
    rw [Real.log_div hWpos.ne' hc.ne']
    have hco : 0 ≤ 2 / growthLog := by positivity
    have hproduct := mul_nonneg (mul_nonneg hco (neg_nonneg.mpr hlogc)) hlogW
    unfold layerConstant
    nlinarith only [hlogW, hco, hproduct]
  · intro R hR hrev hloss
    have hcut := fun A B hdis hu ha hb =>
      surviving_cut hU hc₁ hd hR hrev hloss (A := A) (B := B) hdis hu ha hb
    refine ⟨hcut, ?_⟩
    intro seeds hseed hcount
    by_contra! hfail
    let A := reached G.incidence U R seeds
    let x := fun j => volume G.incidence R (A j)
    let y := fun j => volume G.incidence R (U \ A j)
    let m := cutConstant / 2 * density G U * (c₁ * graphScale G) *
      (primeCount G.T : ℝ)^2
    let Mvol := density G U * (U.card : ℝ) * (primeCount G.T : ℝ)^2
    have hm : 0 < m := by dsimp [m]; positivity
    have hsub (j : ℕ) : A j ⊆ U := reached_subset hseed j
    have hmono : Monotone A :=
      monotone_nat_of_le_succ (reached_succ_subset seeds)
    have hxya (j : ℕ) : x j + y j = R.card := volume_partition hR
    have hM : (R.card : ℝ) ≤ Mvol := by
      rw [show Mvol = (edgeCount G.incidence U U : ℝ) from density_mul U hn hp]
      unfold edgeCount
      exact_mod_cast Finset.card_le_card hR
    have hMZ : Mvol ≤ m * Z := by
      have hN : (U.card : ℝ) ≤ graphScale G * max 1 ((U.card : ℝ) / graphScale G) := by
        rw [mul_comm]
        exact (div_le_iff₀ hs).mp (le_max_right _ _)
      have heq : m * Z = density G U *
          (graphScale G * max 1 ((U.card : ℝ) / graphScale G)) * (primeCount G.T : ℝ)^2 := by
        dsimp [m, Z, W]
        field_simp
      rw [heq]
      dsimp [Mvol]
      gcongr
    have hsmall' : c₁ * graphScale G ≤ min c₀ t₀ * (U.card : ℝ) := by
      calc
        _ ≤ (cStar * min c₀ t₀) * graphScale G := by
          apply mul_le_mul_of_nonneg_right _ hs.le
          linarith only [hsmall, hc₁]
        _ = min c₀ t₀ * (cStar * graphScale G) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hU.2.2.1 (le_min hc₀.le ht₀.le)
    have hb (j : ℕ) (hj : j ≤ L₀) : c₁ * graphScale G ≤ ((U \ A j).card : ℝ) := by
      have hv := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl U) (hmono hj))
      exact hsmall'.trans ((mul_le_mul_of_nonneg_right (min_le_right ..) hn.le).trans
        (hfail.le.trans (by exact_mod_cast hv)))
    have ha (j : ℕ) : c₁ * graphScale G ≤ (A j).card := by
      have hv := Finset.card_le_card (hmono (Nat.zero_le j))
      exact hsmall'.trans ((mul_le_mul_of_nonneg_right (min_le_left ..) hn.le).trans
        (hcount.trans (by exact_mod_cast hv)))
    have hjcut (j : ℕ) (hj : j ≤ L₀) :=
      hcut (A j) (U \ A j) Finset.disjoint_sdiff
        (Finset.union_sdiff_of_subset (hsub j)) (ha j) (hb j hj)
    have hlow (j : ℕ) (hj : j ≤ L₀) : m ≤ x j ∧ m ≤ y j := by
      have hcj : m ≤ ((retainedBetween G.incidence R (A j) (U \ A j)).card : ℝ) := by
        refine le_trans ?_ (hjcut j hj).1
        dsimp only [m]
        gcongr
        exact le_min (ha j) (hb j hj)
      refine ⟨hcj.trans cut_le_volume, ?_⟩
      rw [cut_symm hrev] at hcj
      exact hcj.trans cut_le_volume
    have hhigh (j : ℕ) : x j ≤ m * Z ∧ y j ≤ m * Z := by
      have hx := volume_nonneg (I := G.incidence) (R := R) (A := A j)
      have hy := volume_nonneg (I := G.incidence) (R := R) (A := U \ A j)
      have hxy := hxya j
      constructor <;> linarith only [hMZ, hM, hx, hy, hxy]
    have hlog (j : ℕ) (hj : j ≤ L₀) :
        -(Real.log Z) ≤ Real.log (x j / y j) ∧ Real.log (x j / y j) ≤ Real.log Z := by
      have hx := hm.trans_le (hlow j hj).1
      have hy := hm.trans_le (hlow j hj).2
      constructor
      · rw [← Real.log_inv]
        apply Real.log_le_log (by positivity)
        rw [inv_eq_one_div, div_le_div_iff₀ hZpos hy, one_mul]
        exact (hhigh j).2.trans (by simpa [mul_comm] using
          mul_le_mul_of_nonneg_right (hlow j hj).1 hZpos.le)
      · apply Real.log_le_log (by positivity)
        apply (div_le_iff₀ hy).mpr
        exact (hhigh j).1.trans (by simpa [mul_comm] using
          mul_le_mul_of_nonneg_right (hlow j hj).2 hZpos.le)
    have hiter (j : ℕ) (hj : j ≤ L₀) :
        Real.log (x 0 / y 0) + j * growthLog ≤ Real.log (x j / y j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj' := (Nat.le_succ j).trans hj
        have hstep := add_cut_le_reached_volume hrev seeds j (U := U)
        have hmin := (hjcut j hj').2
        have hprogress : x j + (cutConstant / 4) * min (x j) (y j) ≤ x (j+1) :=
          (add_le_add_right hmin _).trans hstep
        have hmass : x (j+1) + y (j+1) = x j + y j := (hxya _).trans (hxya _).symm
        have h := log_ratio_growth (hm.trans_le (hlow j hj').1)
          (hm.trans_le (hlow j hj').2) (hm.trans_le (hlow (j+1) hj).2)
          (show 0 ≤ cutConstant / 4 by positivity) hmass hprogress
        change growthLog + Real.log (x j / y j) ≤ _ at h
        push_cast
        linarith only [h, ih hj']
    have hpoly : (L₀ : ℝ) * growthLog ≤ 2 * Real.log Z := by
      linarith only [hiter L₀ le_rfl, (hlog 0 (Nat.zero_le _)).1, (hlog L₀ le_rfl).2]
    have hceil := Nat.le_ceil (2 * Real.log Z / growthLog)
    have hstrict : 2 * Real.log Z / growthLog < (L₀ : ℝ) := by
      dsimp [L₀]
      push_cast
      linarith
    exact (div_lt_iff₀ hg).mp hstrict |>.not_ge hpoly

end Graph

private theorem envelope_mono {q q' X : ℝ} (ht : 1 ≤ tStar X) (hq : q ≤ q') :
    spectralEnvelope q X ≤ spectralEnvelope q' X :=
  Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht hq)

private theorem envelope_pos (q X : ℝ) : 0 < spectralEnvelope q X := Real.exp_pos _

private theorem envelope_one_le {q X : ℝ} (ht : 1 ≤ tStar X) :
    1 ≤ spectralEnvelope q X := by
  unfold spectralEnvelope
  exact Real.one_le_exp (by positivity : 0 ≤ tStar X ^ q)

private theorem envelope_step {q X K : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (ht : 3 + Real.log K ≤ tStar X) :
    K * spectralEnvelope q X ^ 2 < spectralEnvelope (q + 1) X := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hlog := Real.log_nonneg hK
  have ht' : 1 ≤ tStar X := by linarith
  have hp := Real.one_le_rpow ht' hq
  have hm := mul_le_mul_of_nonneg_right ht (show 0 ≤ tStar X ^ q from by positivity)
  have hml := mul_le_mul_of_nonneg_left hp hlog
  unfold spectralEnvelope
  calc
    K * Real.exp (tStar X ^ q) ^ 2 = Real.exp (Real.log K + 2 * tStar X ^ q) := by
      rw [Real.exp_add, Real.exp_log hKpos, ← Real.exp_nat_mul]
      norm_num
    _ < Real.exp (tStar X ^ (q + 1)) := by
      apply Real.exp_lt_exp.mpr
      rw [Real.rpow_add (zero_lt_one.trans_le ht'), Real.rpow_one]
      nlinarith only [hp, hm, hml]

private theorem inv_bound {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (h : |r⁻¹| ≤ b) :
    b⁻¹ ≤ r := by
  rw [abs_of_pos (inv_pos.mpr hr)] at h
  exact (inv_le_comm₀ hb hr).mpr h

private theorem spectral_log_bound {X q K : ℝ}
    (hq : 0 ≤ q) (hK : 1 ≤ K)
    (ht : 1 ≤ tStar X)
    (htBig : layerConstant * (2 + Real.log (2 * K)) ≤ tStar X) :
    layerConstant * (1 + Real.log (2 * K / (spectralEnvelope q X)⁻¹)) ≤
      tStar X ^ (q + 1) := by
  have hc := layerConstant_pos
  have hp := Real.one_le_rpow ht hq
  have hKpos : 0 < 2 * K := by linarith
  have hlog : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have he := envelope_pos q X
  have hm := mul_le_mul_of_nonneg_right htBig (show 0 ≤ tStar X ^ q by positivity)
  have hm' := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ layerConstant * (1 + Real.log (2 * K)) by positivity)
  rw [Real.rpow_add (zero_lt_one.trans_le ht), Real.rpow_one, div_inv_eq_mul,
    Real.log_mul hKpos.ne' he.ne']
  unfold spectralEnvelope
  rw [Real.log_exp]
  nlinarith only [hm, hm']

/-- Conditional derivation from the mixing and expanding-set result of §8. -/
theorem reach_conditional.{a,u,v,w,z} :
    expansionStatement.{a,u,v,w,z} → reachStatement.{a,u,v,w,z} := by
  intro hexpand
  refine ⟨layerConstant, layerConstant_pos, ?_⟩
  intro D k Δ hstruct hΔ
  obtain ⟨bg, hbg, hgraphs⟩ := hexpand D k Δ hstruct hΔ
  refine ⟨bg, hbg, ?_⟩
  intro ι l X bStar B hX hb hB H k' d M hd C V E instV instE G hY hh hT Q hQ hJ
  obtain ⟨Cmix, hCmix, hmix, hsets⟩ := hgraphs l X bStar B hX hb hB hd C G hY hh hT Q hQ hJ
  refine ⟨Cmix, hCmix, hmix, ?_⟩
  intro K d₀ hv
  obtain ⟨cStar, dStar, hcStar, hdStar, hmax⟩ := hsets K d₀ hv
  refine ⟨cStar, dStar, hcStar, hdStar, ?_⟩
  intro c₀ Q₀ hQ₀ hc₀
  obtain ⟨Qc, hQc, hCM⟩ := hCmix
  obtain ⟨Qs, hQs, hsBound⟩ := hcStar
  obtain ⟨Qd, hQd, hdBound⟩ := hdStar
  let q := max Q (max Q₀ (max Qc (max Qs Qd)))
  have hqQ : Q ≤ q := le_max_left ..
  have hq₀ : Q₀ ≤ q := (le_max_left ..).trans (le_max_right ..)
  have hqC : Qc ≤ q := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hqS : Qs ≤ q := (le_max_left ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (le_max_right ..)))
  have hqD : Qd ≤ q := (le_max_right ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (le_max_right ..)))
  have hq := hQ.trans_le hqQ
  let Qt := q + 1
  let Q₁ := Qt + 1
  let P := Q₁ + 1
  let t₀ := fun i => (spectralEnvelope Qt (X i))⁻¹
  let c₁ := fun i => (spectralEnvelope Q₁ (X i))⁻¹
  have hQt : 0 < Qt := by dsimp [Qt]; linarith
  have hQ₁ : 0 < Q₁ := by dsimp [Q₁]; linarith
  have hP : 0 < P := by dsimp [P]; linarith
  refine ⟨t₀, c₁, Qt, Q₁, P, hQt, hQ₁, hP, ?_⟩
  have htend : Tendsto (fun i => tStar (X i)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX))
  let K' := max 1 K
  have hK' : 1 ≤ K' := le_max_left ..
  filter_upwards [hv, hmix, hc₀, hCM, hsBound, hdBound, hmax Q₁ hQ₁,
    htend.eventually_ge_atTop 1,
    htend.eventually_ge_atTop (3 + Real.log (8 * K')),
    htend.eventually_ge_atTop (3 + Real.log 2),
    htend.eventually_ge_atTop (layerConstant * (2 + Real.log (2 * K')))]
    with i hiV hiMix hi₀ hiCM hiS hiD hiMax ht ht₁ ht₂ ht₃
  obtain ⟨hcS, hdS, hiMax⟩ := hiMax
  have hn := scale_pos (G i)
  have hci : 0 < Cmix i := hiMix.1
  let e := spectralEnvelope q (X i)
  let f := spectralEnvelope Qt (X i)
  let g := spectralEnvelope Q₁ (X i)
  have he := envelope_pos q (X i)
  have hf := envelope_pos Qt (X i)
  have hg := envelope_pos Q₁ (X i)
  have hCM' : Cmix i ≤ e := (le_abs_self _).trans (hiCM.trans (envelope_mono ht hqC))
  have hdS' : e⁻¹ ≤ dStar i := inv_bound he hdS (hiD.trans (envelope_mono ht hqD))
  have hcS' : e⁻¹ ≤ cStar i := inv_bound he hcS (hiS.trans (envelope_mono ht hqS))
  have hc₀' : e⁻¹ ≤ c₀ i := (inv_anti₀ (envelope_pos Q₀ (X i))
    (envelope_mono ht hq₀)).trans hi₀
  have htube : 8 * K' * e^2 < f := envelope_step hq.le (by linarith) ht₁
  have hcube : 2 * f^2 < g := envelope_step hQt.le (by norm_num) ht₂
  have hef : e ≤ f := envelope_mono ht (by dsimp [Qt]; linarith)
  have hff : 1 ≤ f := envelope_one_le (q := Qt) ht
  have hcut : c₁ i < min (cStar i * min (c₀ i) (t₀ i) / 2)
      ((Fintype.card (V i) : ℝ) / graphScale (G i)) := by
    have hgf : (2 * f^2)⁻¹ > g⁻¹ := inv_strictAnti₀ (by positivity) hcube
    have hfe : f⁻¹ ≤ e⁻¹ := inv_anti₀ he hef
    apply lt_min
    · change g⁻¹ < cStar i * min (c₀ i) f⁻¹ / 2
      refine hgf.trans_le ?_
      have hh : (2 * f^2)⁻¹ = f⁻¹ * f⁻¹ / 2 := by field_simp
      rw [hh]
      gcongr
      · exact hfe.trans hcS'
      · exact le_min (hfe.trans hc₀') le_rfl
    · change g⁻¹ < (Fintype.card (V i) : ℝ) / graphScale (G i)
      refine hgf.trans_le ?_
      have hf2 : f ≤ 2 * f^2 := by
        nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hff), hf.le]
      have hvol : (spectralEnvelope Q (X i))⁻¹ ≤
          (Fintype.card (V i) : ℝ) / graphScale (G i) := by
        apply (le_div_iff₀ hn).mpr
        simpa [div_eq_mul_inv, mul_comm] using hiV.1
      exact (inv_anti₀ hf hf2).trans (hfe.trans
        ((inv_anti₀ (envelope_pos Q (X i)) (envelope_mono ht hqQ)).trans hvol))
  have hKnonneg : 0 ≤ K := by
    have hk : 0 ≤ K * graphScale (G i) := le_trans (by positivity) hiV.2.1
    exact nonneg_of_mul_nonneg_left hk hn
  have htBound : 2 * Cmix i * t₀ i * K ≤ dStar i / 4 := by
    have hmul : Cmix i * K ≤ e * K' :=
      mul_le_mul hCM' (le_max_right ..) hKnonneg he.le
    have rh : 2 * e * f⁻¹ * K' ≤ e⁻¹ / 4 := by
      have hprod : 2 * e * K' * (4 * e) ≤ f := by nlinarith only [htube]
      have hdiv := (le_div_iff₀ (show 0 < 4 * e by positivity)).mpr hprod
      calc
        _ = (2 * e * K') / f := by ring
        _ ≤ (f / (4 * e)) / f := div_le_div_of_nonneg_right hdiv hf.le
        _ = _ := by field_simp
    calc
      _ = 2 * (Cmix i * K) * f⁻¹ := by dsimp [t₀, f]; ring
      _ ≤ 2 * (e * K') * f⁻¹ := by gcongr
      _ = 2 * e * f⁻¹ * K' := by ring
      _ ≤ _ := rh.trans (by gcongr)
  have htn : 0 < t₀ i := inv_pos.mpr hf
  have hcn : 0 < c₁ i := inv_pos.mpr hg
  have hc1' : c₁ i ≤ 1 := inv_le_one_of_one_le₀ (envelope_one_le (q := Q₁) ht)
  refine ⟨hcS, hdS, le_rfl, le_rfl, htBound, hcut,
    hiMax (c₁ i) le_rfl ((lt_min_iff.mp hcut).2.le), ?_⟩
  intro U hU
  have hUK : (U.card : ℝ) / graphScale (G i) ≤ K := by
    apply (div_le_iff₀ hn).mpr
    exact (by exact_mod_cast (Finset.card_le_univ U) : (U.card : ℝ) ≤
      Fintype.card (V i)).trans hiV.2.1
  have hdU := hU.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hUK (by positivity)).trans
      (htBound.trans (by gcongr))
  · obtain ⟨L₀, hL₀, hLayers⟩ := logarithmic_layers hU
      ((inv_pos.mpr he).trans_le hc₀') htn hcn hc1' hdS (lt_min_iff.mp hcut).1
    refine ⟨L₀, hL₀, hL₀.trans ?_, hLayers⟩
    refine le_trans ?_ (spectral_log_bound hQ₁.le hK' ht ht₃)
    have hl : 2 * max 1 ((U.card : ℝ) / graphScale (G i)) / c₁ i ≤
        2 * K' / c₁ i := by
      gcongr
      exact max_le_max le_rfl hUK
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (Real.log_le_log (by positivity) hl) 1) layerConstant_pos.le

/-- Uniform cut and breadth-first reachability bounds for the maximizing sets of §8. -/
theorem reach.{a,u,v,w,z} : reachStatement.{a,u,v,w,z} :=
  reach_conditional SpExpand.expansion

end

end LocalUniformity.SpReach
