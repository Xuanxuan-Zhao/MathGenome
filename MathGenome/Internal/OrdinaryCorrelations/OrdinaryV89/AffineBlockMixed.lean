import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineBlockMixed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCornerBound

open scoped BigOperators

namespace OrdinaryV89.AffineBlockMixed

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position)
open AffineCubeTransfer (translatedBlock translatedBlockIntegers)

noncomputable section

private def onBlock (m : ℕ) (z : ℤ) : Prop := 0 ≤ z ∧ z < (m : ℤ)

private theorem vertex_onBlock {s n : ℕ} {c : CubeTuple s} (hc : c ∈ cubes s n)
    (ω : CubeVertex s) : onBlock n (position c.1 c.2 ω) :=
  mem_cubes.mp hc ω

private theorem mem_blockInterval {m : ℕ} {z : ℤ} :
    z ∈ (blockInterval m).integers ↔ onBlock m z := by
  have he : blockInterval m = translatedBlock 0 m := by
    simp [blockInterval, translatedBlock, AffineCubeTransferSpec.translatedBlock]
  rw [he, translatedBlockIntegers]
  simp [onBlock]

private def mixedTerm {s : ℕ} (x : IntegerSequence) (f : CubeVertex s → IntegerSequence)
    (c : CubeTuple s) : ℂ :=
  x c.1 * ∏ ω ∈ Finset.univ.erase ∅, f ω (position c.1 c.2 ω)

private def cornerWindow (s m : ℕ) :=
  translatedBlock (-(s : ℤ) * (m : ℤ)) ((2 * s + 1) * m + 1)

private theorem mem_cornerWindow {s m : ℕ} {z : ℤ} :
    z ∈ (cornerWindow s m).integers ↔
      -(s : ℤ) * (m : ℤ) ≤ z ∧ z ≤ ((s : ℤ) + 1) * (m : ℤ) := by
  rw [cornerWindow, translatedBlockIntegers, Finset.mem_Ico]
  push_cast
  have he : -(s : ℤ) * (m : ℤ) + ((2 * (s : ℤ) + 1) * (m : ℤ) + 1) =
      ((s : ℤ) + 1) * (m : ℤ) + 1 := by ring
  rw [he]
  omega

private theorem vertex_mem_cornerWindow {s m : ℕ} (c : CubeTuple s)
    (hb : onBlock m c.1) (hu : ∀ k, onBlock m (c.1 + c.2 k))
    (ω : CubeVertex s) : position c.1 c.2 ω ∈ (cornerWindow s m).integers := by
  have hl : ∑ k ∈ ω, -(m : ℤ) ≤ ∑ k ∈ ω, c.2 k :=
    Finset.sum_le_sum (fun k _ => by have hk := hu k; unfold onBlock at hb hk; omega)
  have hr : ∑ k ∈ ω, c.2 k ≤ ∑ k ∈ ω, (m : ℤ) :=
    Finset.sum_le_sum (fun k _ => by have hk := hu k; unfold onBlock at hb hk; omega)
  simp only [Finset.sum_const, nsmul_eq_mul] at hl hr
  have hcard : (ω.card : ℤ) ≤ s := by
    exact_mod_cast (Finset.card_le_univ ω).trans_eq (Fintype.card_fin s)
  have hmul := mul_le_mul_of_nonneg_right hcard (Int.natCast_nonneg m)
  rw [mem_cornerWindow, position]
  unfold onBlock at hb
  constructor <;> linarith

private def blockShift {s : ℕ} (m a : ℕ) (b : Fin s → ℕ) : CubeTuple s ≃ CubeTuple s where
  toFun c := ((a : ℤ) * m + c.1, fun k => ((b k : ℤ) - a) * m + c.2 k)
  invFun c := (c.1 - (a : ℤ) * m, fun k => c.2 k - ((b k : ℤ) - a) * m)
  left_inv c := Prod.ext (by simp) (by funext k; simp)
  right_inv c := Prod.ext (by simp) (by funext k; simp)

private def blockOffset {s : ℕ} (m a : ℕ) (b : Fin s → ℕ) (ω : CubeVertex s) : ℤ :=
  ((a : ℤ) + ∑ k ∈ ω, ((b k : ℤ) - a)) * m

private theorem position_blockShift {s m a : ℕ} (b : Fin s → ℕ)
    (c : CubeTuple s) (ω : CubeVertex s) :
    position (blockShift m a b c).1 (blockShift m a b c).2 ω =
      blockOffset m a b ω + position c.1 c.2 ω := by
  simp only [position, blockShift, Equiv.coe_fn_mk, blockOffset, Finset.sum_add_distrib,
    add_mul, Finset.sum_mul]
  ring

private def blockFiber {s : ℕ} (m n a : ℕ) (b : Fin s → ℕ) :
    Finset (CubeTuple s) := by
  classical
  exact (cubes s n).filter fun c => onBlock m (c.1 - (a : ℤ) * m) ∧
    ∀ k, onBlock m (position c.1 c.2 {k} - (b k : ℤ) * m)

-- Offsets read the original words, while the local singleton cutoffs pick out one fiber.
private def localCorner {s : ℕ} (m n a : ℕ) (b : Fin s → ℕ)
    (x : IntegerSequence) (f : CubeVertex s → IntegerSequence)
    (ω : CubeVertex s) (z : ℤ) : ℂ := by
  classical
  exact if ω = ∅ then
    if z ∈ (blockInterval m).integers then x ((a : ℤ) * m + z) else 0
  else if z ∈ (cornerWindow s m).integers ∧
    onBlock n (blockOffset m a b ω + z) ∧ (ω.card = 1 → onBlock m z) then
      f ω (blockOffset m a b ω + z)
  else 0

private theorem mem_blockFiber_shift {s m n a : ℕ} {b : Fin s → ℕ} {c : CubeTuple s} :
    blockShift m a b c ∈ blockFiber m n a b ↔
      blockShift m a b c ∈ cubes s n ∧ onBlock m c.1 ∧
        ∀ k, onBlock m (c.1 + c.2 k) := by
  classical
  unfold blockFiber
  rw [Finset.mem_filter]
  have hb : (blockShift m a b c).1 - (a : ℤ) * m = c.1 := by simp [blockShift]
  have hu (k : Fin s) : position (blockShift m a b c).1 (blockShift m a b c).2 {k} -
      (b k : ℤ) * m = c.1 + c.2 k := by
    simp [position, blockShift]
    ring
  simp only [hb, hu]

private theorem blockFiber_sum {s m n a : ℕ} (b : Fin s → ℕ) (x : IntegerSequence)
    (f : CubeVertex s → IntegerSequence) (ha : (a + 1) * m ≤ n) :
    AffineCornerBound.integerCornerSum (fun _ => false) (localCorner m n a b x f) =
      ∑ c ∈ blockFiber m n a b, mixedTerm x f c := by
  classical
  let e := blockShift m a b
  let S := (blockFiber m n a b).map e.symm.toEmbedding
  have hS (c : CubeTuple s) : c ∈ S ↔ e c ∈ blockFiber m n a b := by
    simp [S, Finset.mem_map_equiv]
  have hprod (c : CubeTuple s) :
      (∏ ω : CubeVertex s, localCorner m n a b x f ω (position c.1 c.2 ω)) =
      mixedTerm (localCorner m n a b x f ∅) (localCorner m n a b x f) c := by
    rw [mixedTerm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex s))]
    simp [position]
  -- A nonzero local product determines a cube in the specified fiber.
  have hsupp : Function.support
      (fun c : CubeTuple s => ∏ ω : CubeVertex s,
        localCorner m n a b x f ω (position c.1 c.2 ω)) ⊆ ↑S := by
    intro c hc
    have hne (ω : CubeVertex s) :
        localCorner m n a b x f ω (position c.1 c.2 ω) ≠ 0 := by
      intro hz
      exact hc (Finset.prod_eq_zero (Finset.mem_univ ω) hz)
    have hb : onBlock m c.1 := by
      by_contra hn
      apply hne ∅
      simp [localCorner, position, mem_blockInterval, hn]
    have hconditions (ω : CubeVertex s) (hω : ω ≠ ∅) :
        position c.1 c.2 ω ∈ (cornerWindow s m).integers ∧
        onBlock n (position (e c).1 (e c).2 ω) ∧
        (ω.card = 1 → onBlock m (position c.1 c.2 ω)) := by
      rw [position_blockShift]
      by_contra hn
      exact hne ω (by simp [localCorner, hω, hn])
    rw [Finset.mem_coe, hS, mem_blockFiber_shift]
    refine ⟨mem_cubes.mpr ?_, hb, fun k => ?_⟩
    · intro ω
      by_cases hω : ω = ∅
      · subst ω
        have ha' : ((a : ℤ) + 1) * (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast ha
        have hnonneg : 0 ≤ (a : ℤ) * (m : ℤ) := by positivity
        simp only [Finset.sum_empty, add_zero]
        unfold onBlock at hb
        constructor <;> linarith
      · exact (hconditions ω hω).2.1
    · have h := (hconditions {k} (by simp)).2.2 (by simp)
      simpa [position] using h
  change (∑ᶠ c : CubeTuple s, ∏ ω : CubeVertex s,
      if false then _ else _) = _
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (finsum_eq_finsetSum_of_support_subset _ hsupp).trans ?_
  calc
    _ = ∑ c ∈ S, mixedTerm x f (e c) := by
      apply Finset.sum_congr rfl
      intro c hc
      rcases mem_blockFiber_shift.mp ((hS c).mp hc) with ⟨hcubes, hb, hu⟩
      rw [hprod, mixedTerm, mixedTerm]
      congr 1
      · simp [localCorner, mem_blockInterval, hb, e, blockShift]
      · apply Finset.prod_congr rfl
        intro ω hω
        have hne := (Finset.mem_erase.mp hω).1
        have hwin := vertex_mem_cornerWindow c hb hu ω
        have hglobal := vertex_onBlock hcubes ω
        rw [position_blockShift] at hglobal ⊢
        have hunit : ω.card = 1 → onBlock m (position c.1 c.2 ω) := by
          intro hc
          obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hc
          simpa [position] using hu k
        have htest : position c.1 c.2 ω ∈ (cornerWindow s m).integers ∧
            onBlock n (blockOffset m a b ω + position c.1 c.2 ω) ∧
            (ω.card = 1 → onBlock m (position c.1 c.2 ω)) := ⟨hwin, hglobal, hunit⟩
        simp only [localCorner, ite_eq_right hne, ite_eq_left htest]
    _ = _ := by simp [S, Finset.sum_map]

private def blockLabel (m : ℕ) (z : ℤ) : ℕ := (z / (m : ℤ)).toNat

private theorem blockLabel_eq_iff {m a : ℕ} {z : ℤ} (hm : 0 < m) (hz : 0 ≤ z) :
    blockLabel m z = a ↔ onBlock m (z - (a : ℤ) * m) := by
  have hp : (0 : ℤ) < m := by exact_mod_cast hm
  have he : ((blockLabel m z : ℕ) : ℤ) = z / (m : ℤ) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hz hp.le)
  rw [← Int.natCast_inj, he, Int.ediv_eq_iff_of_pos hp]
  unfold onBlock
  omega

private theorem blockLabel_lt {m q : ℕ} {z : ℤ} (hm : 0 < m) (hz : 0 ≤ z)
    (hq : z < (q : ℤ) * (m : ℤ)) : blockLabel m z < q := by
  have hp : (0 : ℤ) < m := by exact_mod_cast hm
  have he : ((blockLabel m z : ℕ) : ℤ) = z / (m : ℤ) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hz hp.le)
  exact_mod_cast (show ((blockLabel m z : ℕ) : ℤ) < q by
    rw [he]
    exact Int.ediv_lt_of_lt_mul hp hq)

private theorem blockLabel_lt_succ {m n : ℕ} {z : ℤ} (hm : 0 < m) (hz : onBlock n z) :
    blockLabel m z < n / m + 1 := by
  apply blockLabel_lt hm hz.1
  have hh : n < (n / m + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    have hmod := Nat.mod_lt n hm
    have he := Nat.div_add_mod n m
    rw [Nat.mul_comm m] at he
    omega
  exact hz.2.trans (by exact_mod_cast hh)

-- The last label covers the incomplete block and is unused when the lengths divide.
private def singletonLabels (s m n : ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (n / m + 1)

private abbrev fullBase (m n : ℕ) (i : ℤ) : Prop := i < (m * (n / m) : ℕ)

private theorem full_sum_eq {s m n : ℕ} (hm : 0 < m) (x : IntegerSequence)
    (f : CubeVertex s → IntegerSequence) :
    ∑ c ∈ (cubes s n).filter (fun c : CubeTuple s => fullBase m n c.1), mixedTerm x f c =
      ∑ a ∈ Finset.range (n / m), ∑ b ∈ singletonLabels s m n,
        ∑ c ∈ blockFiber m n a b, mixedTerm x f c := by
  classical
  let S := (cubes s n).filter (fun c : CubeTuple s => fullBase m n c.1)
  let T := Finset.range (n / m) ×ˢ singletonLabels s m n
  let label (c : CubeTuple s) :=
    (blockLabel m c.1, fun k : Fin s => blockLabel m (position c.1 c.2 {k}))
  have hmaps (c : CubeTuple s) (hc : c ∈ S) : label c ∈ T := by
    obtain ⟨hcn, hfull⟩ := Finset.mem_filter.mp hc
    have hb : onBlock n c.1 := by simpa [position] using vertex_onBlock hcn ∅
    simp only [T, label, Finset.mem_product, Finset.mem_range]
    refine ⟨blockLabel_lt hm hb.1 ?_, Fintype.mem_piFinset.mpr ?_⟩
    · simpa [fullBase, mul_comm] using hfull
    · intro k
      exact Finset.mem_range.mpr (blockLabel_lt_succ hm (vertex_onBlock hcn {k}))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (mixedTerm x f)]
  change (∑ p ∈ T, _) = _
  unfold T
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext c
  unfold S blockFiber
  simp only [Finset.mem_filter, label, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨⟨hc, _⟩, hbase, hstep⟩
    have hb : onBlock n c.1 := by simpa [position] using vertex_onBlock hc ∅
    exact ⟨hc, (blockLabel_eq_iff hm hb.1).mp hbase,
      fun k => (blockLabel_eq_iff hm (vertex_onBlock hc {k}).1).mp (hstep k)⟩
  · rintro ⟨hc, hbase, hstep⟩
    have hb : onBlock n c.1 := by simpa [position] using vertex_onBlock hc ∅
    have hlabel := (blockLabel_eq_iff hm hb.1).mpr hbase
    have ha' : ((a : ℤ) + 1) * (m : ℤ) ≤ (n / m : ℕ) * (m : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right m (Finset.mem_range.mp ha)
    have hf : fullBase m n c.1 := by
      unfold fullBase
      rw [Int.natCast_mul, mul_comm (m : ℤ)]
      unfold onBlock at hbase
      linarith
    exact ⟨⟨hc, hf⟩, hlabel,
      fun k => (blockLabel_eq_iff hm (vertex_onBlock hc {k}).1).mpr (hstep k)⟩

private theorem tail_count (s m n : ℕ) :
    ((cubes s n).filter (fun c : CubeTuple s => ¬fullBase m n c.1)).card ≤
      (n - m * (n / m)) * n ^ s := by
  classical
  let T := Finset.Ico ((m * (n / m) : ℕ) : ℤ) (n : ℤ) ×ˢ
    (Fintype.piFinset fun _ : Fin s => Finset.Ico (0 : ℤ) (n : ℤ))
  have ht : T.card = (n - m * (n / m)) * n ^ s := by
    simp only [T, Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast,
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.toNat_sub]
  rw [← ht]
  apply Finset.card_le_card_of_injOn (fun c : CubeTuple s => (c.1, fun k => c.1 + c.2 k))
  · intro c hc
    obtain ⟨hcn, htail⟩ := Finset.mem_filter.mp hc
    have hb : onBlock n c.1 := by simpa [position] using vertex_onBlock hcn ∅
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨le_of_not_gt htail, hb.2⟩,
      Fintype.mem_piFinset.mpr fun k =>
        Finset.mem_Ico.mpr (by simpa [position, onBlock] using vertex_onBlock hcn {k})⟩
  · intro c _ d _ h
    change (c.1, fun k : Fin s => c.1 + c.2 k) =
      (d.1, fun k : Fin s => d.1 + d.2 k) at h
    have hb : c.1 = d.1 := (Prod.mk.inj h).1
    exact Prod.ext hb (funext fun k => by
      have hk : c.1 + c.2 k = d.1 + d.2 k := congrFun (Prod.mk.inj h).2 k
      omega)

private theorem mixedTerm_norm_le_one {s n : ℕ} {x : IntegerSequence}
    {f : CubeVertex s → IntegerSequence}
    (hx : ∀ i, onBlock n i → ‖x i‖ ≤ 1)
    (hf : ∀ ω ≠ ∅, ∀ i, onBlock n i → ‖f ω i‖ ≤ 1)
    {c : CubeTuple s} (hc : c ∈ cubes s n) : ‖mixedTerm x f c‖ ≤ 1 := by
  have hb : onBlock n c.1 := by simpa [position] using vertex_onBlock hc ∅
  rw [mixedTerm, norm_mul]
  calc
    _ ≤ 1 * ‖∏ ω ∈ Finset.univ.erase ∅, f ω (position c.1 c.2 ω)‖ :=
      mul_le_mul_of_nonneg_right (hx _ hb) (norm_nonneg _)
    _ ≤ 1 := by
      rw [one_mul]
      refine (Finset.norm_prod_le _ _).trans ?_
      calc
        _ ≤ ∏ _ω ∈ (Finset.univ.erase ∅ : Finset (CubeVertex s)), (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω hω =>
            hf ω (Finset.mem_erase.mp hω).1 _ (vertex_onBlock hc ω)
        _ = 1 := by simp

private theorem fullBlock_sum_nonneg {s m n : ℕ} (hs : 0 < s) (x : IntegerSequence) :
    0 ≤ ∑ a ∈ Finset.range (n / m),
      blockGowers s m (fun j => x ((a : ℤ) * (m : ℤ) + j)) :=
  Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (AffineCubeCs.intervalCube_power (blockInterval m) _ hs).2.1 _

private theorem full_sum_bound {s : ℕ} (hs : 2 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m n : ℕ) (x : IntegerSequence) (f : CubeVertex s → IntegerSequence),
      0 < m → m ≤ n → (∀ ω ≠ ∅, ∀ i, onBlock n i → ‖f ω i‖ ≤ 1) →
      ‖∑ c ∈ (cubes s n).filter (fun c : CubeTuple s => fullBase m n c.1), mixedTerm x f c‖ ≤
        (K * (2 : ℝ)^s) * ((m : ℝ) * (n : ℝ)^s) *
          (∑ a ∈ Finset.range (n / m), blockGowers s m (fun j => x ((a : ℤ) * m + j))) := by
  classical
  obtain ⟨K, hK, hcorner⟩ := AffineCornerBound.norm_integerCornerSum_le s hs
  refine ⟨K, hK, ?_⟩
  intro m n x f hm hmn hf
  let G (a : ℕ) := blockGowers s m (fun j => x ((a : ℤ) * (m : ℤ) + j))
  have hfiber (a : ℕ) (ha : a ∈ Finset.range (n / m)) (b : Fin s → ℕ) :
      ‖∑ c ∈ blockFiber m n a b, mixedTerm x f c‖ ≤ K * (m : ℝ)^(s+1) * G a := by
    have han : (a + 1) * m ≤ n :=
      (Nat.mul_le_mul_right _ (Finset.mem_range.mp ha)).trans (Nat.div_mul_le_self n m)
    rw [← blockFiber_sum b x f han]
    apply hcorner m (cornerWindow s m) (fun _ => false) (localCorner m n a b x f)
      (fun j => x ((a : ℤ) * m + j)) hm (Or.inr rfl) rfl
    · intro z
      simp [localCorner]
    · intro ω hω z hz
      simp [localCorner, hω, hz]
    · intro ω hω z
      simp only [localCorner, ite_eq_right hω]
      split
      · rename_i h
        exact hf ω hω _ h.2.1
      · simp
  have hcard : (singletonLabels s m n).card = (n / m + 1)^s := by
    simp [singletonLabels]
  have hsize : (((singletonLabels s m n).card : ℕ) : ℝ) * (m : ℝ)^s ≤ ((2 : ℝ) * n)^s := by
    rw [hcard, Nat.cast_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hdiv : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ n := by
      exact_mod_cast Nat.div_mul_le_self n m
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    push_cast
    nlinarith
  rw [full_sum_eq hm]
  calc
    _ ≤ ∑ a ∈ Finset.range (n / m), ∑ b ∈ singletonLabels s m n,
        ‖∑ c ∈ blockFiber m n a b, mixedTerm x f c‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ a ∈ Finset.range (n / m), ∑ _b ∈ singletonLabels s m n,
        K * (m : ℝ)^(s+1) * G a :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b _ => hfiber a ha b
    _ = K * (m : ℝ) * ((singletonLabels s m n).card * (m : ℝ)^s) *
          (∑ a ∈ Finset.range (n / m), G a) := by
      simp only [Finset.sum_const, nsmul_eq_mul, pow_succ]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ K * (m : ℝ) * ((2 : ℝ) * n)^s * (∑ a ∈ Finset.range (n / m), G a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by positivity))
        (fullBlock_sum_nonneg (m := m) (n := n) (by omega) x)
    _ = _ := by rw [mul_pow]; ring

/-- A bounded cube average is controlled by the local norms of the base word
on the full blocks, with an error proportional to the leftover length. -/
theorem norm_blockMixed_le : AffineBlockMixedSpec.blockMixedStatement := by
  classical
  intro s hs
  obtain ⟨K, hK, hfull⟩ := full_sum_bound hs
  let D := (K + 1) * (2 : ℝ)^s
  let B := ((s + 1 : ℕ) : ℝ)^(s+1)
  have hD : 1 ≤ D := by
    dsimp [D]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B * D, mul_pos hB (by linarith), ?_⟩
  intro m n x f hm hmn hx hf
  have hn : 0 < n := hm.trans_le hmn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let R := (n - m * (n / m) : ℕ)
  let G := ∑ a ∈ Finset.range (n / m), blockGowers s m (fun j => x ((a : ℤ) * m + j))
  have hG : 0 ≤ G := fullBlock_sum_nonneg (by omega) x
  let A := (m : ℝ) / (n : ℝ) * G + (R : ℝ) / (n : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcount : (n : ℝ)^(s+1) ≤ B * (cubes s n).card := by
    dsimp [B]
    exact_mod_cast (AffineCubeCounts.cube_count s n hn).1
  have hcard : (0 : ℝ) < (cubes s n).card := by
    by_contra! h
    have hz : B * (cubes s n).card ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB.le h
    exact (not_lt_of_ge (hcount.trans hz)) (by positivity)
  let tail := (cubes s n).filter (fun c : CubeTuple s => ¬fullBase m n c.1)
  have htail : ‖∑ c ∈ tail, mixedTerm x f c‖ ≤ (R : ℝ) * (n : ℝ)^s := by
    calc
      _ ≤ ∑ _c ∈ tail, (1 : ℝ) := norm_sum_le_of_le _ fun c hc =>
        mixedTerm_norm_le_one (fun i hi => hx i hi.1 hi.2)
          (fun ω hω i hi => hf ω hω i hi.1 hi.2) (Finset.mem_filter.mp hc).1
      _ = (tail.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast tail_count s m n
  have hsum : ‖∑ c ∈ cubes s n, mixedTerm x f c‖ ≤ (n : ℝ)^(s+1) * (D * A) := by
    rw [← Finset.sum_filter_add_sum_filter_not (cubes s n) (fun c : CubeTuple s => fullBase m n c.1)
      (mixedTerm x f)]
    refine (norm_add_le _ _).trans (add_le_add
      (hfull m n x f hm hmn (fun ω hω i hi => hf ω hω i hi.1 hi.2)) htail |>.trans ?_)
    change K * (2 : ℝ)^s * ((m : ℝ) * (n : ℝ)^s) * G + (R : ℝ) * (n : ℝ)^s ≤ _
    calc
      _ ≤ D * ((m : ℝ) * (n : ℝ)^s) * G + D * ((R : ℝ) * (n : ℝ)^s) := by
        apply add_le_add
        · have hKD : K * (2 : ℝ)^s ≤ D :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKD (by positivity)) hG
        · simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hD (show 0 ≤ (R : ℝ) * (n : ℝ)^s by positivity)
      _ = _ := by
        dsimp [A]
        rw [pow_succ]
        field_simp
  change ‖(∑ c ∈ cubes s n, mixedTerm x f c) / ((cubes s n).card : ℂ)‖ ≤ B * D * A
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hcard]
  calc
    _ ≤ (n : ℝ)^(s+1) * (D * A) := hsum
    _ ≤ (B * (cubes s n).card) * (D * A) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by ring

end
end OrdinaryV89.AffineBlockMixed
