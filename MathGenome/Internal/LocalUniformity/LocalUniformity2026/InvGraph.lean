import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvGraph

open Finset
open scoped Pointwise

namespace LocalUniformity.InvGraph

open InvGraphSpec
noncomputable section

private noncomputable def discrepancy {d : ℕ} (f : Fin 4 → ℕ → Fin d → ℝ)
    (ε : Fin d → ℝ) (h : Fin 4 → ℕ) (i : Fin d) : ℤ :=
  round (f 0 (h 0) i / ε i) + round (f 1 (h 1) i / ε i) -
  round (f 2 (h 2) i / ε i) - round (f 3 (h 3) i / ε i)

private theorem discrepancy_mem {d : ℕ} {H : Fin 4 → Finset ℕ}
    {f : Fin 4 → ℕ → Fin d → ℝ} {ε : Fin d → ℝ} {h : Fin 4 → ℕ}
    (he : ∀ i, 0 < ε i) (hh : h ∈ approximateQuadruples H f ε) :
    discrepancy f ε h ∈ Fintype.piFinset (fun _ : Fin d => Icc (-3 : ℤ) 3) := by
  classical
  have hc := ((mem_filter.mp hh).2).2
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_Icc]
  have ha := abs_le.mp (hc i)
  have hb := abs_le.mp (abs_sub_round (f 0 (h 0) i / ε i))
  have hz := abs_le.mp (abs_sub_round (f 1 (h 1) i / ε i))
  have hd := abs_le.mp (abs_sub_round (f 2 (h 2) i / ε i))
  have hg := abs_le.mp (abs_sub_round (f 3 (h 3) i / ε i))
  have hlo : -(1 : ℝ) ≤ f 0 (h 0) i / ε i + f 1 (h 1) i / ε i -
      f 2 (h 2) i / ε i - f 3 (h 3) i / ε i := by
    rw [← add_div, ← sub_div, ← sub_div, le_div_iff₀ (he i)]
    simpa using ha.1
  have hhi : f 0 (h 0) i / ε i + f 1 (h 1) i / ε i -
      f 2 (h 2) i / ε i - f 3 (h 3) i / ε i ≤ 1 := by
    rw [← add_div, ← sub_div, ← sub_div, div_le_iff₀ (he i)]
    simpa using ha.2
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    simp only [discrepancy, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ofNat]
    linarith [hb.2, hz.2, hd.1, hg.1]
  · apply (Int.cast_le (R := ℝ)).mp
    simp only [discrepancy, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    linarith [hb.1, hz.1, hd.2, hg.2]

private theorem rounding {d : ℕ} (H : Fin 4 → Finset ℕ)
    (f : Fin 4 → ℕ → Fin d → ℝ) (ε : Fin d → ℝ) (he : ∀ i, 0 < ε i) :
    ∃ z : Fin d → ℤ, (approximateQuadruples H f ε).card ≤
      7^d * (exactQuadruples H f ε (fun i => ε i * z i)).card := by
  classical
  let S := approximateQuadruples H f ε
  let T := Fintype.piFinset (fun _ : Fin d => Icc (-3 : ℤ) 3)
  have ht : T.card = 7^d := by
    simp [T, Fintype.card_piFinset, Int.card_Icc]
  have hT : T.Nonempty := by rw [← card_pos, ht]; positivity
  have hs : S.card = ∑ z ∈ T, (S.filter fun h => discrepancy f ε h = z).card :=
    card_eq_sum_card_fiberwise (fun _ hh => discrepancy_mem he hh)
  obtain ⟨z, hz, hzmax⟩ := exists_max_image T
    (fun z => (S.filter fun h => discrepancy f ε h = z).card) hT
  refine ⟨z, ?_⟩
  calc
    S.card = ∑ z ∈ T, (S.filter fun h => discrepancy f ε h = z).card := hs
    _ ≤ ∑ _ ∈ T, (S.filter fun h => discrepancy f ε h = z).card :=
      sum_le_sum fun x hx => hzmax x hx
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, ht]
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro h hh
      obtain ⟨hm, hdis⟩ := mem_filter.mp hh
      refine mem_filter.mpr ⟨hm, ?_⟩
      funext i
      have hi := congrFun hdis i
      have hic := congrArg (fun n : ℤ => (n : ℝ)) hi
      simp only [discrepancy, Int.cast_add, Int.cast_sub] at hic
      change ε i * (round (f 0 (h 0) i / ε i) : ℝ) +
        ε i * (round (f 1 (h 1) i / ε i) : ℝ) =
        ε i * (round (f 2 (h 2) i / ε i) : ℝ) +
          (ε i * (round (f 3 (h 3) i / ε i) : ℝ) + ε i * (z i : ℝ))
      linear_combination ε i * hic


section Energy

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def pairSum (p : G × G) : G := p.1 + p.2
private def pairDiff (p : G × G) : G := p.1 - p.2

private def matchPairs (S T : Finset (G × G)) (u : G × G → G) :
    Finset ((G × G) × (G × G)) :=
  (S ×ˢ T).filter fun p => u p.1 = u p.2

omit [AddCommGroup G] in
private theorem matchPairs_card (S T : Finset (G × G)) (u : G × G → G)
    (D : Finset G) (hD : S.image u ⊆ D) :
    (matchPairs S T u).card =
      ∑ x ∈ D, (S.filter fun a => u a = x).card * (T.filter fun b => u b = x).card := by
  calc
    _ = ∑ x ∈ D, ((matchPairs S T u).filter fun p => u p.1 = x).card :=
      card_eq_sum_card_fiberwise (f := fun p => u p.1) (fun p hp =>
        hD (mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1))
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← card_product]
      congr 1
      ext p
      simp only [matchPairs, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hp, hq⟩, he⟩, hx⟩
        exact ⟨⟨hp, hx⟩, ⟨hq, he.symm.trans hx⟩⟩
      · rintro ⟨⟨hp, hx⟩, ⟨hq, hy⟩⟩
        exact ⟨⟨⟨hp, hq⟩, hx.trans hy.symm⟩, hx⟩

omit [AddCommGroup G] in
private theorem matchPairs_cauchy (S T : Finset (G × G)) (u : G × G → G) :
    (matchPairs S T u).card ^ 2 ≤
      (matchPairs S S u).card * (matchPairs T T u).card := by
  let D := S.image u ∪ T.image u
  rw [matchPairs_card S T u D subset_union_left, matchPairs_card S S u D subset_union_left,
    matchPairs_card T T u D subset_union_right]
  simpa only [pow_two] using sum_mul_sq_le_sq_mul_sq D
    (fun x => (S.filter fun a => u a = x).card) (fun x => (T.filter fun b => u b = x).card)

private theorem addEnergy_match (S T : Finset G) :
    S.addEnergy T = (matchPairs (S ×ˢ T) (S ×ˢ T) pairSum).card :=
  addEnergy_eq_card_filter S T

private theorem addEnergy_matchDiff (S T : Finset G) :
    S.addEnergy T = (matchPairs (S ×ˢ S) (T ×ˢ T) pairDiff).card := by
  rw [addEnergy_match]
  refine card_nbij' (fun p => ((p.1.1, p.2.1), (p.2.2, p.1.2)))
    (fun p => ((p.1.1, p.2.2), (p.1.2, p.2.1))) ?_ ?_ ?_ ?_
  · intro p hp
    have h := mem_filter.mp (show p ∈ matchPairs (S ×ˢ T) (S ×ˢ T) pairSum from hp)
    have ha := mem_product.mp (mem_product.mp h.1).1
    have hb := mem_product.mp (mem_product.mp h.1).2
    change ((p.1.1, p.2.1), (p.2.2, p.1.2)) ∈ matchPairs (S ×ˢ S) (T ×ˢ T) pairDiff
    refine mem_filter.mpr ⟨by simp [ha.1, ha.2, hb.1, hb.2], ?_⟩
    change p.1.1 - p.2.1 = p.2.2 - p.1.2
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [pairSum, add_comm] using h.2)
  · intro p hp
    have h := mem_filter.mp (show p ∈ matchPairs (S ×ˢ S) (T ×ˢ T) pairDiff from hp)
    have ha := mem_product.mp (mem_product.mp h.1).1
    have hb := mem_product.mp (mem_product.mp h.1).2
    change ((p.1.1, p.2.2), (p.1.2, p.2.1)) ∈ matchPairs (S ×ˢ T) (S ×ˢ T) pairSum
    refine mem_filter.mpr ⟨by simp [ha.1, ha.2, hb.1, hb.2], ?_⟩
    change p.1.1 + p.2.2 = p.1.2 + p.2.1
    have hd : p.1.1 - p.1.2 = p.2.1 - p.2.2 := h.2
    simpa [add_comm] using sub_eq_sub_iff_add_eq_add.mp hd
  · intro p _; rfl
  · intro p _; rfl


private theorem mixed_energy (S T U V : Finset G) :
    (matchPairs (S ×ˢ T) (U ×ˢ V) pairSum).card ^ 4 ≤
      S.addEnergy S * T.addEnergy T * (U.addEnergy U * V.addEnergy V) := by
  have h₁ := matchPairs_cauchy (S ×ˢ T) (U ×ˢ V) pairSum
  rw [← addEnergy_match, ← addEnergy_match] at h₁
  have h₂ := matchPairs_cauchy (S ×ˢ S) (T ×ˢ T) pairDiff
  rw [← addEnergy_matchDiff, ← addEnergy_matchDiff, ← addEnergy_matchDiff] at h₂
  have h₃ := matchPairs_cauchy (U ×ˢ U) (V ×ˢ V) pairDiff
  rw [← addEnergy_matchDiff, ← addEnergy_matchDiff, ← addEnergy_matchDiff] at h₃
  calc
    _ = ((matchPairs (S ×ˢ T) (U ×ˢ V) pairSum).card ^ 2) ^ 2 := by ring
    _ ≤ (S.addEnergy T * U.addEnergy V) ^ 2 := Nat.pow_le_pow_left h₁ _
    _ = (S.addEnergy T)^2 * (U.addEnergy V)^2 := mul_pow .. 
    _ ≤ _ := Nat.mul_le_mul h₂ h₃

private theorem addEnergy_le_cube (S : Finset G) : S.addEnergy S ≤ S.card ^ 3 := by
  rw [addEnergy_match]
  calc
    _ ≤ (S ×ˢ S ×ˢ S).card := by
      refine card_le_card_of_injOn (fun p => (p.1.1, p.1.2, p.2.1)) ?_ ?_
      · intro p hp
        have h := mem_product.mp (mem_filter.mp hp).1
        exact mem_product.mpr ⟨(mem_product.mp h.1).1, mem_product.mpr
          ⟨(mem_product.mp h.1).2, (mem_product.mp h.2).1⟩⟩
      · rintro ⟨⟨a,b⟩,c,d⟩ hp ⟨⟨a',b'⟩,c',d'⟩ hq he
        have h := (mem_filter.mp hp).2
        have h' := (mem_filter.mp hq).2
        simp only [pairSum] at h h'
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl,rfl,rfl⟩ := he
        have : d = d' := add_left_cancel (h.symm.trans h')
        subst d'
        rfl
    _ = _ := by simp only [card_product]; ring


private theorem of_mixed_count (S T U V : Finset G) (N : ℕ) (K : ℝ)
    (hN : 0 < N) (hK : 0 < K) (hT : T.card ≤ N) (hU : U.card ≤ N) (hV : V.card ≤ N)
    (hm : (N : ℝ)^3 / K ≤ (matchPairs (S ×ˢ T) (U ×ˢ V) pairSum).card) :
    (N : ℝ)^3 / K^4 ≤ S.addEnergy S := by
  have h := mixed_energy S T U V
  have hT' := (addEnergy_le_cube T).trans (Nat.pow_le_pow_left hT 3)
  have hU' := (addEnergy_le_cube U).trans (Nat.pow_le_pow_left hU 3)
  have hV' := (addEnergy_le_cube V).trans (Nat.pow_le_pow_left hV 3)
  have h' : ((matchPairs (S ×ˢ T) (U ×ˢ V) pairSum).card : ℝ)^4 ≤
      (S.addEnergy S : ℝ) * (N : ℝ)^9 := by
    have h'' := h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hT') (Nat.mul_le_mul hU' hV'))
    have he : S.addEnergy S * N^3 * (N^3 * N^3) = S.addEnergy S * N^9 := by ring
    rw [he] at h''
    exact_mod_cast h''
  have hpow := (pow_le_pow_left₀ (by positivity) hm 4).trans h'
  rw [div_pow, ← pow_mul] at hpow
  have hNp : (0 : ℝ) < (N : ℝ)^9 := by positivity
  apply (div_le_iff₀ (by positivity : 0 < K^4)).2
  apply (le_of_mul_le_mul_right _ hNp)
  calc
    (N : ℝ)^3 * (N : ℝ)^9 = (N : ℝ)^(3*4) := by ring
    _ ≤ ((S.addEnergy S : ℝ) * (N : ℝ)^9) * K^4 :=
      (div_le_iff₀ (by positivity : 0 < K^4)).1 hpow
    _ = _ := by ring

end Energy

private theorem roundedGraph_card {d : ℕ} (H : Finset ℕ) (f : ℕ → Fin d → ℝ)
    (ε : Fin d → ℝ) (c : Fin d → ℝ) :
    ((H.image fun n : ℕ => ((n : ℤ), rounded ε (f n) + c))).card = H.card := by
  classical
  apply card_image_of_injective
  intro a b h
  have he : (a : ℤ) = (b : ℤ) := congrArg Prod.fst h
  exact_mod_cast he

private theorem exact_le_mixed {d : ℕ} (H : Fin 4 → Finset ℕ)
    (f : Fin 4 → ℕ → Fin d → ℝ) (ε c : Fin d → ℝ) :
    (exactQuadruples H f ε c).card ≤
      (matchPairs (roundedGraph (H 0) (f 0) ε ×ˢ roundedGraph (H 1) (f 1) ε)
        (roundedGraph (H 2) (f 2) ε ×ˢ
          (H 3).image (fun n : ℕ => ((n : ℤ), rounded ε (f 3 n) + c))) pairSum).card := by
  classical
  let v := fun (j : Fin 4) (n : ℕ) => ((n : ℤ), rounded ε (f j n))
  refine card_le_card_of_injOn
    (fun h => ((v 0 (h 0), v 1 (h 1)), (v 2 (h 2), ((h 3 : ℤ), rounded ε (f 3 (h 3)) + c)))) ?_ ?_
  · intro h hh
    have ha := (mem_filter.mp (mem_filter.mp hh).1)
    have hH := Fintype.mem_piFinset.mp ha.1
    have he := (mem_filter.mp hh).2
    change _ ∈ matchPairs _ _ _
    apply mem_filter.mpr
    constructor
    · simp only [mem_product, roundedGraph]
      exact ⟨⟨mem_image_of_mem _ (hH 0), mem_image_of_mem _ (hH 1)⟩,
        ⟨mem_image_of_mem _ (hH 2), mem_image_of_mem _ (hH 3)⟩⟩
    · apply Prod.ext
      · change (h 0 : ℤ) + (h 1 : ℤ) = (h 2 : ℤ) + (h 3 : ℤ)
        exact_mod_cast ha.2.1
      · exact he
  · intro h _ k _ hk
    funext j
    fin_cases j
    · have he : (h 0 : ℤ) = (k 0 : ℤ) := congrArg (fun p => p.1.1.1) hk
      exact_mod_cast he
    · have he : (h 1 : ℤ) = (k 1 : ℤ) := congrArg (fun p => p.1.2.1) hk
      exact_mod_cast he
    · have he : (h 2 : ℤ) = (k 2 : ℤ) := congrArg (fun p => p.2.1.1) hk
      exact_mod_cast he
    · have he : (h 3 : ℤ) = (k 3 : ℤ) := congrArg (fun p => p.2.2.1) hk
      exact_mod_cast he


private theorem sum_card_filter_swap {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α → β → Prop) [DecidableRel P] :
    (∑ a ∈ S, (T.filter fun b => P a b).card) =
      ∑ b ∈ T, (S.filter fun a => P a b).card := by
  simp only [card_filter]
  exact sum_comm

section Popular

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def neighbors (B D : Finset G) (b : G) : Finset G :=
  B.filter fun a => a - b ∈ D

private def common (B D : Finset G) (a c : G) : Finset G :=
  B.filter fun b => a - b ∈ D ∧ c - b ∈ D

private theorem popular_differences (B : Finset G) (N : ℕ) (δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hB : B.card ≤ N)
    (hE : 2 * δ * (N : ℝ)^3 ≤ B.addEnergy B) :
    ∃ D : Finset G, (D.card : ℝ) ≤ N / δ ∧
      δ * (N : ℝ)^2 ≤ ∑ b ∈ B, ((neighbors B D b).card : ℝ) := by
  classical
  let P := B ×ˢ B
  let T := P.image pairDiff
  let r : G → ℕ := fun x => (P.filter fun p => pairDiff p = x).card
  let D := T.filter fun x => δ * N ≤ (r x : ℝ)
  have hr : ∀ x, r x ≤ B.card := by
    intro x
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).2
    · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
      change b = d at he
      subst d
      have ha : a - b = x := (mem_filter.mp hp).2
      have hc : c - b = x := (mem_filter.mp hq).2
      have hz : a = c := sub_left_inj.mp (ha.trans hc.symm)
      simp [hz]
  have hsum : (∑ x ∈ T, (r x : ℝ)) = (B.card : ℝ)^2 := by
    have h := card_eq_sum_card_image pairDiff P
    have h' : ∑ x ∈ T, r x = B.card ^ 2 := by
      calc
        _ = P.card := h.symm
        _ = _ := by simp [P, pow_two]
    exact_mod_cast h'
  have hsd : (∑ x ∈ D, (r x : ℝ)) ≤ (N : ℝ)^2 := by
    calc
      _ ≤ ∑ x ∈ T, (r x : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ _ := hsum.trans_le (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hB) _)
  refine ⟨D, (le_div_iff₀ hδ).2 ?_, ?_⟩
  · have hd : (D.card : ℝ) * (δ * N) ≤ ∑ x ∈ D, (r x : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => (mem_filter.mp hx).2
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    apply le_of_mul_le_mul_right _ hn
    calc
      (D.card : ℝ) * δ * N = (D.card : ℝ) * (δ * N) := by ring
      _ ≤ (N : ℝ)^2 := hd.trans hsd
      _ = _ := by ring
  · have he : (B.addEnergy B : ℝ) = ∑ x ∈ T, (r x : ℝ)^2 := by
      rw [addEnergy_matchDiff, matchPairs_card _ _ _ T subset_rfl]
      push_cast
      simp [r, P, pow_two]
    have hEd : ∑ x ∈ D, (r x : ℝ)^2 ≤ N * ∑ x ∈ D, (r x : ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      have hx : (r x : ℝ) ≤ N := by exact_mod_cast (hr x).trans hB
      simpa [pow_two] using mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)
    have hEt : ∑ x ∈ T \ D, (r x : ℝ)^2 ≤ (δ * N) * ∑ x ∈ T, (r x : ℝ) := by
      rw [mul_sum]
      calc
        _ ≤ ∑ x ∈ T \ D, (δ * N) * (r x : ℝ) := by
          apply sum_le_sum
          intro x hx
          have hle : (r x : ℝ) ≤ δ * N := by
            by_contra hn
            exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, le_of_lt (lt_of_not_ge hn)⟩)
          simpa [pow_two] using mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
    have hgb : (∑ x ∈ D, (r x : ℝ)) = ∑ b ∈ B, ((neighbors B D b).card : ℝ) := by
      have h := sum_card_fiberwise_eq_card_filter P D pairDiff
      have heq : (P.filter fun p => pairDiff p ∈ D).card =
          ∑ b ∈ B, (neighbors B D b).card := by
        rw [card_filter]
        simp only [P, neighbors, card_filter, sum_product, pairDiff]
        exact sum_comm
      exact_mod_cast h.trans heq
    rw [← hgb]
    have hsplit := sum_sdiff (f := fun x => (r x : ℝ)^2) (filter_subset (fun x => δ * N ≤ (r x : ℝ)) T)
    rw [he, ← hsplit] at hE
    have hTot : (∑ x ∈ T, (r x : ℝ)) ≤ (N : ℝ)^2 :=
      hsum.trans_le (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hB) _)
    have hlow := hEt.trans (mul_le_mul_of_nonneg_left hTot (by positivity))
    have hh : δ * (N : ℝ)^2 * N ≤ (∑ x ∈ D, (r x : ℝ)) * N := by
      linarith [show (δ * N) * (N : ℝ)^2 = δ * (N : ℝ)^3 by ring,
        show (N : ℝ) * (∑ x ∈ D, (r x : ℝ)) = (∑ x ∈ D, (r x : ℝ)) * N by ring,
        show δ * (N : ℝ)^2 * N = δ * (N : ℝ)^3 by ring]
    exact le_of_mul_le_mul_right hh (by exact_mod_cast hN)


private def badPairs (B D S : Finset G) (t : ℝ) : Finset (G × G) :=
  (S ×ˢ S).filter fun p => ((common B D p.1 p.2).card : ℝ) < t

private theorem count_badPairs (B D : Finset G) (t : ℝ) :
    (∑ b ∈ B, (badPairs B D (neighbors B D b) t).card) =
      ∑ p ∈ badPairs B D B t, (common B D p.1 p.2).card := by
  classical
  have heq (b : G) : badPairs B D (neighbors B D b) t =
      (badPairs B D B t).filter (fun p => p.1 - b ∈ D ∧ p.2 - b ∈ D) := by
    ext p
    simp only [badPairs, neighbors, mem_filter, mem_product]
    tauto
  simp_rw [heq]
  unfold common
  exact sum_card_filter_swap _ _ _

private theorem good_neighborhood (B D : Finset G) (N : ℕ) (δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hB : B.card ≤ N)
    (hd : δ * (N : ℝ)^2 ≤ ∑ b ∈ B, ((neighbors B D b).card : ℝ)) :
    ∃ S : Finset G, S ⊆ B ∧ δ * N / 2 ≤ (S.card : ℝ) ∧
      64 * ((badPairs B D S (δ^2 * N / 128)).card : ℝ) ≤ (S.card : ℝ)^2 := by
  classical
  let t := δ^2 * (N : ℝ) / 128
  let n := fun b => ((neighbors B D b).card : ℝ)
  let q := fun b => ((badPairs B D (neighbors B D b) t).card : ℝ)
  have hBpos : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hd
    exact (not_le_of_gt (by positivity : 0 < δ * (N : ℝ)^2)) hd
  have hBc : (B.card : ℝ) ≤ N := by exact_mod_cast hB
  have hbad : ∑ b ∈ B, q b ≤ t * (N : ℝ)^2 := by
    have hcnt : (∑ b ∈ B, q b) =
        ∑ p ∈ badPairs B D B t, ((common B D p.1 p.2).card : ℝ) := by
      dsimp only [q]
      exact_mod_cast count_badPairs B D t
    rw [hcnt]
    calc
      _ ≤ ∑ p ∈ badPairs B D B t, t := sum_le_sum fun p hp => (mem_filter.mp hp).2.le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        gcongr
        have hle := (card_le_card (filter_subset _ (B ×ˢ B)) :
          (badPairs B D B t).card ≤ (B ×ˢ B).card)
        rw [card_product, ← pow_two] at hle
        exact (by exact_mod_cast hle : ((badPairs B D B t).card : ℝ) ≤ (B.card : ℝ)^2) |>.trans
          (pow_le_pow_left₀ (by positivity) hBc 2)
  have hsq : δ^2 * (N : ℝ)^3 ≤ ∑ b ∈ B, n b ^ 2 := by
    have hcs : (∑ b ∈ B, n b)^2 ≤ (B.card : ℝ) * ∑ b ∈ B, n b ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (R := ℝ) B 1 n
    have hh := (pow_le_pow_left₀ (by positivity) hd 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right hBc (by positivity)))
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hN : (0 : ℝ) < N)
    calc
      (N : ℝ) * (δ^2 * (N : ℝ)^3) = (δ * (N : ℝ)^2)^2 := by ring
      _ ≤ _ := hh
  let score := fun b => n b ^ 2 - 64 * q b
  obtain ⟨b, hb, hbmax⟩ := exists_max_image B score hBpos
  have hsum : δ^2 * (N : ℝ)^3 / 2 ≤ ∑ b ∈ B, score b := by
    simp only [score, sum_sub_distrib, ← mul_sum]
    linarith [show 64 * (t * (N : ℝ)^2) = δ^2 * (N : ℝ)^3 / 2 by unfold t; ring]
  have hbound : δ^2 * (N : ℝ)^3 / 2 ≤ B.card * score b := by
    refine hsum.trans ?_
    simpa using (sum_le_sum (fun x hx => hbmax x hx) :
      (∑ x ∈ B, score x) ≤ ∑ _ ∈ B, score b)
  have hpos : 0 < score b := by
    by_contra hn
    exact (not_le_of_gt (by positivity : 0 < δ^2 * (N : ℝ)^3 / 2))
      (hbound.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hn)))
  have hscore : δ^2 * (N : ℝ)^2 / 2 ≤ score b := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hN : (0 : ℝ) < N)
    calc
      (N : ℝ) * (δ^2 * (N : ℝ)^2 / 2) = δ^2 * (N : ℝ)^3 / 2 := by ring
      _ ≤ _ := hbound.trans (mul_le_mul_of_nonneg_right hBc hpos.le)
  have hq0 : 0 ≤ q b := by unfold q; positivity
  refine ⟨neighbors B D b, filter_subset _ _, ?_, ?_⟩
  · change δ * N / 2 ≤ n b
    have hle : (δ * N / 2)^2 ≤ n b ^ 2 := by
      dsimp [score] at hscore
      nlinarith [sq_nonneg (δ * (N : ℝ))]
    exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by unfold n; positivity) hle
  · change 64 * q b ≤ n b ^ 2
    exact sub_nonneg.mp hpos.le

private def badDegree (B D S : Finset G) (t : ℝ) (a : G) : Finset G :=
  S.filter fun c => ((common B D a c).card : ℝ) < t

private theorem prune_neighborhood (B D S : Finset G) (t : ℝ)
    (hs : 0 < S.card)
    (hbad : 64 * ((badPairs B D S t).card : ℝ) ≤ (S.card : ℝ)^2) :
    ∃ S' : Finset G, S' ⊆ S ∧ (S.card : ℝ) / 2 ≤ S'.card ∧
      ∀ a ∈ S', ((badDegree B D S t a).card : ℝ) ≤ S.card / 4 := by
  classical
  let S' := S.filter fun a => ((badDegree B D S t a).card : ℝ) ≤ S.card / 4
  refine ⟨S', filter_subset _ _, ?_, fun a ha => (mem_filter.mp ha).2⟩
  have hsum : (∑ a ∈ S, ((badDegree B D S t a).card : ℝ)) = (badPairs B D S t).card := by
    have he : (∑ a ∈ S, (badDegree B D S t a).card) = (badPairs B D S t).card := by
      unfold badPairs
      rw [card_filter, sum_product]
      simp only [badDegree, card_filter]
    exact_mod_cast he
  have hdel : ((S \ S').card : ℝ) * (S.card / 4 : ℝ) ≤ (badPairs B D S t).card := by
    calc
      _ = ∑ _ ∈ S \ S', (S.card / 4 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ S \ S', ((badDegree B D S t a).card : ℝ) := by
        apply sum_le_sum
        intro a ha
        by_contra h
        exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, le_of_not_ge h⟩)
      _ ≤ ∑ a ∈ S, ((badDegree B D S t a).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
      _ = _ := hsum
  have hdel' : ((S \ S').card : ℝ) ≤ S.card / 2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (S.card : ℝ) / 4)
    nlinarith [show 0 ≤ (S.card : ℝ)^2 by positivity]
  have hc : ((S \ S').card : ℝ) + (S'.card : ℝ) = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset (fun a =>
      ((badDegree B D S t a).card : ℝ) ≤ S.card / 4) S)
  linarith


private def walkValue (p : (G × G) × (G × G)) : G :=
  p.1.1 - p.1.2 + p.2.1 - p.2.2

private theorem difference_fiber (B D S : Finset G) (t : ℝ) (ht : 0 ≤ t)
    {a a' : G} (ha : ((badDegree B D S t a).card : ℝ) ≤ S.card / 4)
    (ha' : ((badDegree B D S t a').card : ℝ) ≤ S.card / 4) :
    (S.card : ℝ) / 2 * t^2 ≤
      (((D ×ˢ D) ×ˢ (D ×ˢ D)).filter fun p => walkValue p = a - a').card := by
  classical
  let Bad := badDegree B D S t a ∪ badDegree B D S t a'
  let Mid := S \ Bad
  have hbs : Bad ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hmid : (S.card : ℝ) / 2 ≤ Mid.card := by
    have hb : (Bad.card : ℝ) ≤ (badDegree B D S t a).card + (badDegree B D S t a').card := by
      exact_mod_cast card_union_le (badDegree B D S t a) (badDegree B D S t a')
    have hc : (Mid.card : ℝ) + (Bad.card : ℝ) = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hbs
    linarith
  let Paths := Mid.sigma fun c => common B D a c ×ˢ common B D a' c
  let vals := fun p : Σ _ : G, G × G =>
    ((a - p.2.1, p.1 - p.2.1), (p.1 - p.2.2, a' - p.2.2))
  have hv : Paths.card ≤
      (((D ×ˢ D) ×ˢ (D ×ˢ D)).filter fun p => walkValue p = a - a').card := by
    refine card_le_card_of_injOn vals ?_ ?_
    · intro p hp
      have h := mem_product.mp (mem_sigma.mp hp).2
      have h₁ := (mem_filter.mp h.1).2
      have h₂ := (mem_filter.mp h.2).2
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_product.mpr h₁, mem_product.mpr ⟨h₂.2, h₂.1⟩⟩, ?_⟩
      simp only [vals, walkValue]
      abel
    · rintro ⟨c,b,b'⟩ _ ⟨d,e,e'⟩ _ he
      have h₁ : a - b = a - e := congrArg (fun p => p.1.1) he
      have hb : b = e := sub_right_inj.mp h₁
      subst e
      have h₂ : c - b = d - b := congrArg (fun p => p.1.2) he
      have hc : c = d := sub_left_inj.mp h₂
      subst d
      have h₃ : c - b' = c - e' := congrArg (fun p => p.2.1) he
      have hb' : b' = e' := sub_right_inj.mp h₃
      subst e'
      rfl
  have hs : (Paths.card : ℝ) =
      ∑ c ∈ Mid, ((common B D a c).card : ℝ) * ((common B D a' c).card : ℝ) := by
    simp [Paths, card_sigma, card_product]
  calc
    _ ≤ (Mid.card : ℝ) * t^2 := mul_le_mul_of_nonneg_right hmid (by positivity)
    _ = ∑ _ ∈ Mid, t^2 := by simp [nsmul_eq_mul]
    _ ≤ Paths.card := by
      rw [hs]
      apply sum_le_sum
      intro c hc
      have hc' := mem_sdiff.mp hc
      have he₁ : t ≤ ((common B D a c).card : ℝ) := by
        apply le_of_not_gt
        intro h
        exact hc'.2 (mem_union_left _ (mem_filter.mpr ⟨hc'.1, h⟩))
      have he₂ : t ≤ ((common B D a' c).card : ℝ) := by
        apply le_of_not_gt
        intro h
        exact hc'.2 (mem_union_right _ (mem_filter.mpr ⟨hc'.1, h⟩))
      simpa [pow_two] using mul_le_mul he₁ he₂ ht (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)
    _ ≤ _ := by exact_mod_cast hv

private theorem small_difference (B : Finset G) (N : ℕ) (δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hB : B.card ≤ N)
    (hE : 2 * δ * (N : ℝ)^3 ≤ B.addEnergy B) :
    ∃ B' : Finset G, B' ⊆ B ∧ δ * N / 4 ≤ (B'.card : ℝ) ∧
      ((B' - B').card : ℝ) ≤ 65536 * N / δ^9 := by
  classical
  obtain ⟨D, hD, hd⟩ := popular_differences B N δ hN hδ hB hE
  obtain ⟨S, hSB, hS, hsbad⟩ := good_neighborhood B D N δ hN hδ hB hd
  let t := δ^2 * (N : ℝ) / 128
  have hs : 0 < S.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < δ * (N : ℝ) / 2) hS)
  obtain ⟨B', hB'S, hB', hdeg⟩ := prune_neighborhood B D S t hs hsbad
  refine ⟨B', hB'S.trans hSB, by linarith, ?_⟩
  let P := (D ×ˢ D) ×ˢ (D ×ˢ D)
  have hfiber : ∀ z ∈ B' - B', δ^5 * (N : ℝ)^3 / 65536 ≤
      ((P.filter fun p => walkValue p = z).card : ℝ) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hz
    calc
      _ = (δ * N / 4) * t^2 := by unfold t; ring
      _ ≤ (S.card : ℝ) / 2 * t^2 := by
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
      _ ≤ _ := difference_fiber B D S t (by positivity) (hdeg a ha) (hdeg b hb)
  have hsum : ∑ z ∈ B' - B', ((P.filter fun p => walkValue p = z).card : ℝ) ≤
      (D.card : ℝ)^4 := by
    have h := (sum_card_fiberwise_eq_card_filter P (B' - B') walkValue).trans_le
      (card_filter_le _ _)
    have hc : P.card = D.card ^ 4 := by simp only [P, card_product]; ring
    rw [hc] at h
    exact_mod_cast h
  have hbnd : ((B' - B').card : ℝ) * (δ^5 * (N : ℝ)^3 / 65536) ≤ (N / δ)^4 := by
    calc
      _ = ∑ _ ∈ B' - B', δ^5 * (N : ℝ)^3 / 65536 := by simp [nsmul_eq_mul]
      _ ≤ _ := (sum_le_sum hfiber).trans (hsum.trans (pow_le_pow_left₀ (by positivity) hD 4))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < δ^5 * (N : ℝ)^3 / 65536)
  calc
    _ ≤ (N / δ)^4 := hbnd
    _ = _ := by field_simp

end Popular


private theorem pluennecke_real {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) (j l : ℕ) :
    ((j • B - l • B).card : ℝ) ≤
      (((B - B).card : ℝ) / B.card) ^ (j+l) * B.card := by
  simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using
    (NNRat.cast_mono (K := ℝ) (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B j l))

private theorem expanded_bound (Cdim Cin E : ℕ) :
    ∃ Cout, ∀ (A : ℝ) (d : ℕ), 2 ≤ A → InvSizeSpec.ControlledCount A Cdim d →
      (2 * (7 : ℝ)^d * InvSizeSpec.Q A Cin)^E ≤ InvSizeSpec.Q A Cout := by
  let C := max Cdim Cin
  refine ⟨C + 4 + E, ?_⟩
  intro A d hA hd
  change (d : ℝ) ≤ A^Cdim at hd
  have hA1 : 1 ≤ A := by linarith
  have hC : 1 ≤ A^C := one_le_pow₀ hA1
  have hdC := hd.trans (pow_le_pow_right₀ hA1 (le_max_left Cdim Cin))
  have hinC : A^Cin ≤ A^C := pow_le_pow_right₀ hA1 (le_max_right Cdim Cin)
  have hbase : 2 * (7 : ℝ)^d * InvSizeSpec.Q A Cin ≤ Real.exp (A^(C+4)) := by
    calc
      _ = Real.exp (Real.log 2 + (d : ℝ) * Real.log 7 + A^Cin) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.exp_log (by norm_num : (0 : ℝ) < 7)]
        rfl
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have h₇ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7)
        have hx := mul_le_mul_of_nonneg_left h₇ (Nat.cast_nonneg d : (0 : ℝ) ≤ _)
        have hy : (16 : ℝ) ≤ A^4 := by
          simpa only [show (2 : ℝ)^4 = 16 by norm_num] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hA 4
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ A^C by positivity)]
  have he : (E : ℝ) ≤ A^E := by
    induction E with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have hn : 1 ≤ A^n := one_le_pow₀ hA1
      nlinarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ A^n by positivity)]
  calc
    _ ≤ Real.exp (A^(C+4)) ^ E := pow_le_pow_left₀ (by unfold InvSizeSpec.Q; positivity) hbase _
    _ = Real.exp ((E : ℝ) * A^(C+4)) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := by
      unfold InvSizeSpec.Q InvSizeSpec.power
      apply Real.exp_le_exp.mpr
      rw [pow_add A (C+4) E, mul_comm (A^(C+4))]
      exact mul_le_mul_of_nonneg_right he (by positivity)

private theorem growth_from_energy {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (N L : ℕ) (K : ℝ) (hN : 0 < N) (hK : 1 ≤ K) (hB : B.card ≤ N)
    (hE : (N : ℝ)^3 / K^4 ≤ B.addEnergy B) :
    let W := 2*K
    ∃ B' : Finset G, B' ⊆ B ∧ (N : ℝ) / W^6 ≤ B'.card ∧
      ((B'-B').card : ℝ) ≤ W^52 * N ∧
      ∀ j l : ℕ, j ≤ L → l ≤ L → ((j • B' - l • B').card : ℝ) ≤ W^(116*L) * N := by
  let W := 2*K
  let δ := 1 / (2*K^4)
  have hK0 : 0 < K := by linarith
  have hW : 2 ≤ W := by unfold W; linarith
  have hW1 : 1 ≤ W := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hδW : δ⁻¹ ≤ W^4 := by
    unfold δ W
    rw [one_div, inv_inv, mul_pow]
    gcongr
    norm_num
  have hE' : 2 * δ * (N : ℝ)^3 ≤ B.addEnergy B := by
    convert hE using 1
    unfold δ
    field_simp
  obtain ⟨B', hsub, hs, hdiff⟩ := small_difference B N δ hN hδ hB hE'
  have hsize : (N : ℝ) / W^6 ≤ B'.card := by
    have h := mul_le_mul (show (4 : ℝ) ≤ W^2 by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hW 2])
      hδW (by positivity) (by positivity : (0 : ℝ) ≤ W^2)
    rw [← pow_add] at h
    change 4 * δ⁻¹ ≤ W^6 at h
    have h' : 1 / W^6 ≤ δ / 4 := by
      apply (div_le_iff₀ (by positivity : 0 < W^6)).2
      have hh := mul_le_mul_of_nonneg_right h hδ.le
      field_simp at hh
      linarith [show δ / 4 * W^6 = (δ * W^6) / 4 by ring]
    calc
      _ = (1 / W^6) * N := by ring
      _ ≤ (δ / 4) * N := mul_le_mul_of_nonneg_right h' (by positivity)
      _ ≤ _ := by linarith
  have hsmall : ((B'-B').card : ℝ) ≤ W^52 * N := by
    calc
      _ ≤ 65536 * N / δ^9 := hdiff
      _ = (65536 * (δ⁻¹)^9) * N := by rw [inv_pow]; ring
      _ ≤ (W^16 * (W^4)^9) * N := by
        have hconst : (65536 : ℝ) ≤ W^16 := by
          have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hW 16
          norm_num at hh
          exact hh
        gcongr
      _ = _ := by rw [← pow_mul, ← pow_add]
  have hBp : B'.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < N / W^6) hsize)
  have hB'N : (B'.card : ℝ) ≤ N := by exact_mod_cast (card_le_card hsub).trans hB
  refine ⟨B', hsub, hsize, hsmall, ?_⟩
  intro j l hj hl
  have hr : ((B'-B').card : ℝ) / B'.card ≤ W^58 := by
    apply (div_le_iff₀ (by exact_mod_cast hBp.card_pos : (0 : ℝ) < B'.card)).2
    calc
      _ ≤ W^52 * N := hsmall
      _ = W^58 * ((N : ℝ) / W^6) := by
        rw [show 58 = 52 + 6 by decide, pow_add]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)
  calc
    _ ≤ (((B'-B').card : ℝ) / B'.card)^(j+l) * B'.card := pluennecke_real hBp j l
    _ ≤ (W^58)^(j+l) * N := by gcongr
    _ ≤ (W^58)^(2*L) * N := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_le_pow₀ hW1) (by omega)) (by positivity)
    _ = _ := by rw [← pow_mul, ← Nat.mul_assoc]


/-- Round the four graphs, extract a dense subgraph, and control its bounded iterated
difference sets. The exponent in the loss depends only on the input exponents and
the bound on the number of summands. -/
theorem extract : extractionStatement := by
  classical
  intro Cdim Cin L
  let E := 52 + 116*L
  obtain ⟨Cout, hCout⟩ := expanded_bound Cdim Cin E
  refine ⟨Cout, ?_⟩
  intro A N d hA hN hd H f ε hH he hmany
  let K := (7 : ℝ)^d * InvSizeSpec.Q A Cin
  let W := 2*K
  let Q := InvSizeSpec.Q A Cout
  have hQa : 1 ≤ InvSizeSpec.Q A Cin := by
    unfold InvSizeSpec.Q InvSizeSpec.power
    exact Real.one_le_exp (pow_nonneg (by linarith) _)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hQa
  have hW : 2 ≤ W := by unfold W; linarith
  have hW1 : 1 ≤ W := by linarith
  have hWQ : W^E ≤ Q := by simpa only [W, K, Q, mul_assoc] using hCout A d hA hd
  have hloss : ∀ i : ℕ, i ≤ E → W^i ≤ Q := fun i hi =>
    (pow_le_pow_right₀ hW1 hi).trans hWQ
  have hK_W : K ≤ W := by unfold W; linarith
  have hKQ : K ≤ Q := hK_W.trans (by simpa only [pow_one] using hloss 1 (by dsimp [E]; omega))
  have hK4Q : K^4 ≤ Q :=
    (pow_le_pow_left₀ (by positivity) hK_W 4).trans (hloss 4 (by dsimp [E]; omega))
  have hcard (j : Fin 4) : (H j).card ≤ N := by
    have h := card_le_card (hH j)
    simpa [LocalUniformity.initialSegment, Nat.card_Icc] using h
  have hgraph (j : Fin 4) : (roundedGraph (H j) (f j) ε).card ≤ N := by
    exact card_image_le.trans (hcard j)
  obtain ⟨z, hz⟩ := rounding H f ε he
  let c : Fin d → ℝ := fun i => ε i * z i
  have hz' : (N : ℝ)^3 / K ≤ (exactQuadruples H f ε c).card := by
    unfold K
    rw [mul_comm, ← div_div]
    apply (div_le_iff₀ (by positivity : 0 < (7 : ℝ)^d)).2
    calc
      _ ≤ ((approximateQuadruples H f ε).card : ℝ) := hmany
      _ ≤ ((exactQuadruples H f ε c).card : ℝ) * (7 : ℝ)^d := by
        rw [mul_comm]
        exact_mod_cast hz
  let B := roundedGraph (H 0) (f 0) ε
  have hener : (N : ℝ)^3 / K^4 ≤ B.addEnergy B := by
    apply of_mixed_count B (roundedGraph (H 1) (f 1) ε) (roundedGraph (H 2) (f 2) ε)
      ((H 3).image fun n : ℕ => ((n : ℤ), rounded ε (f 3 n) + c))
      N K hN (by positivity) (hgraph 1) (hgraph 2) (by rw [roundedGraph_card]; exact hcard 3)
    exact hz'.trans (by exact_mod_cast exact_le_mixed H f ε c)
  obtain ⟨B', hsub, hsize, hdiff, hgrowth⟩ := growth_from_energy B N L K hN hK (hgraph 0) hener
  change (∃ z : Fin d → ℤ, (N : ℝ)^3 / Q ≤
      (exactQuadruples H f ε (fun i => ε i * z i)).card) ∧
    (N : ℝ)^3 / Q ≤ B.addEnergy B ∧
    ∃ B' : Finset (ℤ × (Fin d → ℝ)), B' ⊆ B ∧ (N : ℝ) / Q ≤ B'.card ∧
      ((B' - B').card : ℝ) ≤ Q * N ∧
      ∀ j l : ℕ, j ≤ L → l ≤ L → ((j • B' - l • B').card : ℝ) ≤ Q * N
  refine ⟨⟨z, (div_le_div_of_nonneg_left (by positivity) (by positivity) hKQ).trans hz'⟩,
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hK4Q).trans hener, B',
    hsub, ?_, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (hloss 6 (by dsimp [E]; omega))).trans hsize
  · exact hdiff.trans (mul_le_mul_of_nonneg_right (hloss 52 (by dsimp [E]; omega)) (by positivity))
  · intro j l hj hl
    exact (hgrowth j l hj hl).trans
      (mul_le_mul_of_nonneg_right (hloss (116*L) (by dsimp [E]; omega)) (by positivity))

end
end LocalUniformity.InvGraph
