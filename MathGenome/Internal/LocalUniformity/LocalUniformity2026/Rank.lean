import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rank
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Manifold ContDiff

namespace LocalUniformity.Rank

noncomputable section

open CubeSpec InvRankDataSpec InvSizeSpec

private abbrev segment (N : ℕ) : ShortInterval := ⟨0, (N : ℝ)⟩

private theorem mem_segment {N : ℕ} {n : ℤ} :
    n ∈ (segment N).integers ↔ 1 ≤ n ∧ n ≤ (N : ℤ) := by
  change n ∈ Finset.Ioc ⌊(0 : ℝ)⌋ ⌊(0 : ℝ) + (N : ℝ)⌋ ↔ _
  simp
  omega

private theorem segment_card (N : ℕ) : (segment N).integers.card = N := by
  change (Finset.Ioc ⌊(0 : ℝ)⌋ ⌊(0 : ℝ) + (N : ℝ)⌋).card = N
  simp

private theorem mem_initial {N n : ℕ} : n ∈ initialSegment N ↔ 1 ≤ n ∧ n ≤ N := by
  simp [initialSegment]

private theorem initial_card (N : ℕ) : (initialSegment N).card = N := by
  simp [initialSegment]

private theorem norm_truncate_le {N : ℕ} {f : IntegerSequence}
    (hf : OneBoundedOnSegment N f) (n : ℤ) : ‖truncateToSegment N f n‖ ≤ 1 := by
  unfold truncateToSegment
  split_ifs with h
  · have heq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← heq]
    exact hf _ (mem_initial.mpr (by omega))
  · simp

private theorem norm_derivative_le {N : ℕ} {f : IntegerSequence}
    (hf : OneBoundedOnSegment N f) (a n : ℤ) : ‖derivative N f a n‖ ≤ 1 := by
  simp only [derivative, norm_mul]
  change ‖truncateToSegment N f (n + a)‖ * ‖(starRingEnd ℂ) (truncateToSegment N f n)‖ ≤ 1
  rw [Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_right (norm_truncate_le hf _) (norm_nonneg _)).trans
    (by simpa using norm_truncate_le hf n)

private def lowerFace {s : ℕ} (w : CubeVertex s) : CubeVertex (s + 1) :=
  w.map ⟨Fin.succ, Fin.succ_injective _⟩

private def upperFace {s : ℕ} (w : CubeVertex s) : CubeVertex (s + 1) :=
  insert 0 (lowerFace w)

@[simp] private theorem zero_not_mem_lowerFace {s : ℕ} (w : CubeVertex s) :
    (0 : Fin (s + 1)) ∉ lowerFace w := by simp [lowerFace]

private theorem vertex_faces {s : ℕ} (v : CubeVertex (s + 1)) :
    (∃ w, lowerFace w = v) ∨ ∃ w, upperFace w = v := by
  classical
  let w : CubeVertex s := Finset.univ.filter (fun i : Fin s => i.succ ∈ v)
  have hs (i : Fin s) : i.succ ∈ lowerFace w ↔ i.succ ∈ v := by
    simp [lowerFace, w]
  by_cases hz : (0 : Fin (s + 1)) ∈ v
  · right
    refine ⟨w, Finset.ext fun i => ?_⟩
    induction i using Fin.cases with
    | zero => simpa [upperFace] using hz
    | succ i => simpa [upperFace] using hs i
  · left
    refine ⟨w, Finset.ext fun i => ?_⟩
    induction i using Fin.cases with
    | zero => simp [hz]
    | succ i => exact hs i

private def faceEquiv (s : ℕ) : (CubeVertex s ⊕ CubeVertex s) ≃ CubeVertex (s + 1) :=
  Equiv.ofBijective (Sum.elim lowerFace upperFace) (by
    constructor
    · intro x y h
      cases x <;> cases y
      · exact congrArg Sum.inl (Finset.map_injective ⟨Fin.succ, Fin.succ_injective _⟩ h)
      · exfalso
        have := congrArg (fun v : CubeVertex (s + 1) => (0 : Fin (s + 1)) ∈ v) h
        simp [upperFace] at this
      · exfalso
        have := congrArg (fun v : CubeVertex (s + 1) => (0 : Fin (s + 1)) ∈ v) h
        simp [upperFace] at this
      · apply congrArg Sum.inr
        apply (Finset.map_injective (⟨Fin.succ, Fin.succ_injective _⟩ : Fin s ↪ Fin (s + 1)))
        have := congrArg (fun v : CubeVertex (s + 1) => v.erase 0) h
        simpa [upperFace, lowerFace] using this
    · intro v
      rcases vertex_faces v with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact ⟨.inl w, hw⟩
      · exact ⟨.inr w, hw⟩)

private theorem position_lower {s : ℕ} (x a : ℤ) (h : Fin s → ℤ) (w : CubeVertex s) :
    position x (Fin.cons a h) (lowerFace w) = position x h w := by
  simp [position, lowerFace]

private theorem position_upper {s : ℕ} (x a : ℤ) (h : Fin s → ℤ) (w : CubeVertex s) :
    position x (Fin.cons a h) (upperFace w) = position x h w + a := by
  simp [position, upperFace, lowerFace, Finset.sum_insert]
  ring

private theorem conjugate_corner {s : ℕ} (f : IntegerSequence) (x : ℤ) (h : Fin s → ℤ) :
    conjugate (cornerProduct (fun _ => f) x h) =
      cornerProduct (fun _ n => conjugate (f n)) x h := by
  change (starRingEnd ℂ) _ = _
  rw [cornerProduct, map_prod]
  apply Finset.prod_congr rfl
  intro w _
  by_cases hw : Even w.card <;> simp [conjugateAt, conjugate, hw]

/-- The two faces in the distinguished direction use opposite parities. -/
private theorem cube_cons {s : ℕ} (f : IntegerSequence) (x a : ℤ) (h : Fin s → ℤ) :
    cornerProduct (fun _ => f) x (Fin.cons a h) =
      conjugate (cornerProduct (fun _ n => f (n + a) * conjugate (f n)) x h) := by
  rw [conjugate_corner]
  simp only [cornerProduct]
  rw [← (faceEquiv s).prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  change conjugateAt (lowerFace w) (f (position x (Fin.cons a h) (lowerFace w))) *
    conjugateAt (upperFace w) (f (position x (Fin.cons a h) (upperFace w))) = _
  rw [position_lower, position_upper]
  have hu : (upperFace w).card = w.card + 1 := by
    simp [upperFace, Finset.card_insert_of_notMem, lowerFace]
  have hl : (lowerFace w).card = w.card := by simp [lowerFace]
  by_cases hw : Even w.card
  · simp [conjugateAt, hu, hl, Nat.even_add_one, hw, conjugate, mul_comm]
  · simp [conjugateAt, hu, hl, Nat.even_add_one, hw, conjugate, mul_comm]

private def overlap {s : ℕ} (N : ℕ) (a : ℤ) : Finset (ℤ × (Fin s → ℤ)) :=
  (intervalCubes s (segment N)).filter
    (fun c => ∀ w : CubeVertex s, position c.1 c.2 w + a ∈ (segment N).integers)

private def cubeSum (j N : ℕ) (f : IntegerSequence) : ℂ :=
  ∑ c ∈ intervalCubes j (segment N), cornerProduct (fun _ => f) c.1 c.2

private theorem derivative_sum_overlap (s N : ℕ) (f : IntegerSequence) (a : ℤ) :
    cubeSum s N (derivative N f a) =
      ∑ c ∈ overlap (s := s) N a, cornerProduct (fun _ n =>
        f (n + a) * conjugate (f n)) c.1 c.2 := by
  unfold cubeSum
  classical
  rw [← Finset.sum_filter_of_ne (p := fun c : ℤ × (Fin s → ℤ) =>
    ∀ w : CubeVertex s, position c.1 c.2 w + a ∈ (segment N).integers)]
  · apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨hc, ha⟩ := Finset.mem_filter.mp hc
    apply Finset.prod_congr rfl
    intro w _
    have hb := Cube.mem_intervalCubes.mp hc w
    simp [derivative, truncateToSegment, mem_segment.mp hb, mem_segment.mp (ha w)]
  · intro c hc hne
    by_contra hn
    push Not at hn
    obtain ⟨w, hw⟩ := hn
    apply hne
    apply Finset.prod_eq_zero (Finset.mem_univ w)
    simp [conjugateAt, derivative, truncateToSegment, ← mem_segment, hw, conjugate]

private theorem mem_cons_cube {s N : ℕ} {c : ℤ × (Fin s → ℤ)} {a : ℤ} :
    (c.1, Fin.cons a c.2) ∈ intervalCubes (s + 1) (segment N) ↔ c ∈ overlap N a := by
  rw [Cube.mem_intervalCubes, overlap, Finset.mem_filter, Cube.mem_intervalCubes]
  constructor
  · intro h
    exact ⟨fun w => by simpa only [position_lower] using h (lowerFace w),
      fun w => by simpa only [position_upper] using h (upperFace w)⟩
  · rintro ⟨hb, ht⟩ v
    rcases vertex_faces v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · simpa only [position_lower] using hb w
    · simpa only [position_upper] using ht w

private theorem slice_cube_sum (s N : ℕ) (f : IntegerSequence) (a : ℤ) :
    (∑ c ∈ (intervalCubes (s + 1) (segment N)).filter (fun c => c.2 0 = a),
      cornerProduct (fun _ => f) c.1 c.2) =
      conjugate (cubeSum s N (derivative N f a)) := by
  rw [derivative_sum_overlap]
  change _ = (starRingEnd ℂ) _
  rw [map_sum]
  refine (Finset.sum_nbij' (fun c : ℤ × (Fin s → ℤ) => (c.1, Fin.cons a c.2))
    (fun c : ℤ × (Fin (s + 1) → ℤ) => (c.1, Fin.tail c.2)) ?_ ?_ ?_ ?_ ?_).symm
  · intro c hc
    exact Finset.mem_filter.mpr ⟨mem_cons_cube.mpr hc, rfl⟩
  · intro c hc
    obtain ⟨hc, ha⟩ := Finset.mem_filter.mp hc
    apply mem_cons_cube.mp
    rwa [← ha, Fin.cons_self_tail]
  · intro c _
    simp
  · intro c hc
    obtain ⟨_, ha⟩ := Finset.mem_filter.mp hc
    simp [← ha]
  · intro c _
    exact (cube_cons f c.1 a c.2).symm

private theorem position_translate {s : ℕ} (x a : ℤ) (h : Fin s → ℤ) (w : CubeVertex s) :
    position (x + a) h w = position x h w + a := by
  simp [position]
  ring

/-- Translating the base exchanges the two faces and conjugates their product. -/
private theorem derivative_sum_neg (s N : ℕ) (f : IntegerSequence) (a : ℤ) :
    cubeSum s N (derivative N f (-a)) =
      conjugate (cubeSum s N (derivative N f a)) := by
  rw [derivative_sum_overlap, derivative_sum_overlap]
  change _ = (starRingEnd ℂ) _
  rw [map_sum]
  refine Finset.sum_nbij' (fun c : ℤ × (Fin s → ℤ) => (c.1 - a, c.2))
    (fun c : ℤ × (Fin s → ℤ) => (c.1 + a, c.2)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [overlap, Finset.mem_filter] at hc ⊢
    have hcbase := Cube.mem_intervalCubes.mp hc.1
    rw [Cube.mem_intervalCubes]
    replace hc := And.intro hcbase hc.2
    simpa [sub_eq_add_neg, position_translate, add_assoc] using hc.symm
  · intro c hc
    simp only [overlap, Finset.mem_filter] at hc ⊢
    have hcbase := Cube.mem_intervalCubes.mp hc.1
    rw [Cube.mem_intervalCubes]
    replace hc := And.intro hcbase hc.2
    simpa [position_translate, add_assoc] using hc.symm
  · intro c _
    simp
  · intro c _
    simp
  · intro c _
    rw [show (starRingEnd ℂ) _ = conjugate (cornerProduct
      (fun _ n => f (n + a) * conjugate (f n)) (c.1 - a) c.2) from rfl, conjugate_corner]
    apply Finset.prod_congr rfl
    intro w _
    simp [sub_eq_add_neg, position_translate, add_assoc, conjugate, mul_comm]

private theorem sum_signed (N : ℕ) (F : ℤ → ℝ) (hF : ∀ a, F (-a) = F a) :
    ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F a =
      F 0 + 2 * ∑ a ∈ initialSegment N, F (a : ℤ) := by
  let p : ℕ ↪ ℤ := ⟨Nat.cast, Int.ofNat_injective⟩
  let m : ℕ ↪ ℤ := ⟨fun a => -(a : ℤ), fun _ _ h => Int.ofNat_injective (neg_injective h)⟩
  let S := initialSegment N
  have hp (a : ℤ) : a ∈ S.map p ↔ 1 ≤ a ∧ a ≤ (N : ℤ) := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have := mem_initial.mp hb
      change 1 ≤ (b : ℤ) ∧ (b : ℤ) ≤ (N : ℤ)
      omega
    · intro ha
      exact ⟨a.toNat, mem_initial.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩
  have hm (a : ℤ) : a ∈ S.map m ↔ 1 ≤ -a ∧ -a ≤ (N : ℤ) := by
    rw [← hp (-a), Finset.mem_map, Finset.mem_map]
    exact exists_congr fun b => and_congr_right fun _ =>
      (neg_eq_iff_eq_neg : -(b : ℤ) = a ↔ (b : ℤ) = -a)
  have hs : Finset.Icc (-(N : ℤ)) (N : ℤ) = {0} ∪ (S.map p ∪ S.map m) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, hp, hm]
    omega
  have hpm : Disjoint (S.map p) (S.map m) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have := (hp a).mp ha
    have := (hm a).mp hb
    omega
  have hz : Disjoint ({0} : Finset ℤ) (S.map p ∪ S.map m) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_singleton] at ha
    simp [ha, hp, hm] at hb
  rw [hs, Finset.sum_union hz, Finset.sum_union hpm]
  simp only [Finset.sum_singleton, Finset.sum_map]
  change F 0 + ((∑ a ∈ S, F (a : ℤ)) + ∑ a ∈ S, F (-(a : ℤ))) = _
  simp only [hF, S]
  ring

private theorem cube_recursion (s N : ℕ) (f : IntegerSequence) :
    (cubeSum (s + 1) N f).re = (cubeSum s N (derivative N f 0)).re +
      2 * ∑ h ∈ initialSegment N, (cubeSum s N (derivative N f h)).re := by
  classical
  let D := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hmaps : ∀ c ∈ intervalCubes (s + 1) (segment N), c.2 0 ∈ D := by
    intro c hc
    have h := Cube.mem_intervalCubes.mp hc
    have h₀ := mem_segment.mp (h ∅)
    have h₁ := mem_segment.mp (h {0})
    simp only [position, Finset.sum_empty, add_zero] at h₀
    simp only [position, Finset.sum_singleton] at h₁
    exact Finset.mem_Icc.mpr (by omega)
  conv_lhs => rw [cubeSum, ← Finset.sum_fiberwise_of_maps_to hmaps, Complex.re_sum]
  simp_rw [slice_cube_sum]
  change (∑ a ∈ D, (cubeSum s N (derivative N f a)).re) = _
  apply sum_signed
  intro a
  rw [derivative_sum_neg]
  rfl

private theorem cubeSum_re_le {j N : ℕ} {f : IntegerSequence}
    (hf : ∀ n : ℤ, n ∈ (segment N).integers → ‖f n‖ ≤ 1) :
    (cubeSum j N f).re ≤ ((intervalCubes j (segment N)).card : ℝ) := by
  rw [cubeSum, Complex.re_sum]
  calc
    _ ≤ ∑ _c ∈ intervalCubes j (segment N), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      apply (Complex.re_le_norm _).trans
      rw [cornerProduct, norm_prod]
      calc
        _ ≤ ∏ _w : CubeVertex j, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
        _ = _ := by simp
      intro w _
      
      have hb := hf _ (Cube.mem_intervalCubes.mp hc w)
      unfold conjugateAt
      split
      · exact hb
      · simpa [conjugate] using hb
    _ = _ := by simp

private theorem cubeMean_re_eq (j N : ℕ) (f : IntegerSequence) :
    (intervalCubeMean (j := j) (segment N) (fun _ => f)).re =
      (cubeSum j N f).re / ((intervalCubes j (segment N)).card : ℝ) := by
  rw [intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card]
  change (cubeSum j N f / _).re = _
  rw [div_eq_mul_inv, div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp

private theorem segment_cube_count (j : ℕ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (j + 1) ≤ ((j + 1 : ℕ) : ℝ) ^ (j + 1) *
      ((intervalCubes j (segment N)).card : ℝ) ∧
      ((intervalCubes j (segment N)).card : ℝ) ≤ (N : ℝ) ^ (j + 1) := by
  have h := Cube.intervalCube_count j (segment N) (by simpa [segment_card] using hN)
  rw [segment_card] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem segment_cube_card_pos (j : ℕ) {N : ℕ} (hN : 0 < N) :
    0 < ((intervalCubes j (segment N)).card : ℝ) := by
  have hh := (segment_cube_count j hN).1
  by_contra! hc
  have hp : 0 < (N : ℝ) ^ (j + 1) := by positivity
  exact (not_lt_of_ge (hh.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc))) hp

private theorem threshold_bounds {s : ℕ} {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1 / 2) :
    0 < RankSpec.derivativeThreshold s δ ∧ RankSpec.derivativeThreshold s δ < 1 := by
  unfold RankSpec.derivativeThreshold
  exact ⟨by positivity, pow_lt_one₀ hδ.le (by linarith) (by positivity)⟩

private theorem threshold_cube_count {s : ℕ} {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1 / 2) :
    8 * RankSpec.derivativeThreshold s δ * (((s + 2) ^ (s + 2) : ℕ) : ℝ) ≤
      δ ^ (2 ^ (s + 1)) := by
  let K := (s + 2) ^ (s + 2)
  have hK : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
  have hmul : δ ^ K * (K : ℝ) ≤ 1 := by
    calc
      _ ≤ δ ^ K * (2 : ℝ) ^ K := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = (δ * 2) ^ K := (mul_pow ..).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hδ4 : δ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by gcongr
  change 8 * δ ^ (2 ^ (s + 1) + K + 4) * (K : ℝ) ≤ δ ^ (2 ^ (s + 1))
  rw [pow_add, pow_add]
  calc
    _ = δ ^ (2 ^ (s + 1)) * (8 * δ ^ 4 * (δ ^ K * (K : ℝ))) := by ring
    _ ≤ δ ^ (2 ^ (s + 1)) * 1 := by
      gcongr
      calc
        _ ≤ 8 * (1 / 2 : ℝ) ^ 4 * 1 := by gcongr
        _ ≤ _ := by norm_num
    _ = _ := mul_one _

theorem manyDerivatives : RankSpec.manyDerivativesStatement := by
  classical
  intro s N δ f hs hδ hhalf hN hlen hf hU
  let τ := RankSpec.derivativeThreshold s δ
  let M := (N : ℝ) ^ (s + 1)
  let P (h : ℕ) := (cubeSum s N (derivative N f h)).re
  have hτ := threshold_bounds (s := s) hδ hhalf
  have hM : 0 < M := by dsimp [M]; positivity
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlen' : 1 ≤ τ * (N : ℝ) := by
    exact (div_le_iff₀ hNR).mp (by simpa [one_div] using hlen)
  have hP (h : ℕ) : P h ≤ M :=
    (cubeSum_re_le (fun n _ => norm_derivative_le hf h n)).trans (segment_cube_count s hN).2
  have hupper : 8 * τ * ((N : ℝ) * M) ≤ (cubeSum (s + 1) N f).re := by
    let J := intervalCubes (s + 1) (segment N)
    have hJ := segment_cube_card_pos (s + 1) hN
    have hpow : δ ^ (2 ^ (s + 1)) ≤ (cubeSum (s + 1) N f).re / (J.card : ℝ) := by
      have hnonneg := (Box.intervalCube_nonneg (j := s + 1) (segment N) f (by omega)).2
      have hh := pow_le_pow_left₀ hδ.le hU (2 ^ (s + 1))
      unfold intervalGowers at hh
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow,
        Real.rpow_inv_natCast_pow hnonneg (by positivity), cubeMean_re_eq] at hh
      exact hh
    have hcount := (segment_cube_count (s + 1) hN).1
    change (N : ℝ) ^ (s + 1 + 1) ≤
      ((s + 1 + 1 : ℕ) : ℝ) ^ (s + 1 + 1) * (J.card : ℝ) at hcount
    rw [pow_succ'] at hcount
    calc
      _ ≤ (8 * τ) * ((((s + 2) ^ (s + 2) : ℕ) : ℝ) * (J.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hτ.1.le)
        simpa only [M, Nat.cast_pow] using hcount
      _ = (8 * τ * (((s + 2) ^ (s + 2) : ℕ) : ℝ)) * (J.card : ℝ) := by ring
      _ ≤ δ ^ (2 ^ (s + 1)) * (J.card : ℝ) :=
        mul_le_mul_of_nonneg_right (threshold_cube_count hδ hhalf) hJ.le
      _ ≤ _ := (le_div_iff₀ hJ).mp hpow
  let H := (initialSegment N).filter (fun h => τ * M ≤ P h)
  have hHs : H ⊆ initialSegment N := Finset.filter_subset _ _
  have hsum : ∑ h ∈ initialSegment N, P h ≤ (H.card : ℝ) * M + (N : ℝ) * (τ * M) := by
    calc
      _ = (∑ h ∈ H, P h) + ∑ h ∈ initialSegment N \ H, P h := by
        rw [add_comm, Finset.sum_sdiff hHs]
      _ ≤ (H.card : ℝ) * M + (((initialSegment N \ H).card : ℕ) : ℝ) * (τ * M) := by
        apply add_le_add
        · simpa using (Finset.sum_le_sum (s := H) (fun h _ => hP h))
        · rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_le_sum
          intro h hh
          obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hh
          exact (le_of_not_ge (fun hp => hnot (Finset.mem_filter.mpr ⟨hmem, hp⟩)))
      _ ≤ _ := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hτ.1.le hM.le)
        exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset (s := initialSegment N) (t := H))).trans_eq
          (initial_card N)
  have hz : P 0 ≤ τ * (N : ℝ) * M :=
    (hP 0).trans (by simpa using mul_le_mul_of_nonneg_right hlen' hM.le)
  rw [cube_recursion] at hupper
  change 8 * τ * ((N : ℝ) * M) ≤ P 0 + 2 * ∑ h ∈ initialSegment N, P h at hupper
  refine ⟨H, hHs, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_right hn hM
    nlinarith only [hupper, hh, hz, hlt, mul_pos (mul_pos hτ.1 hNR) hM]
  · intro h hh
    have hp := (Finset.mem_filter.mp hh).2
    change τ * M ≤ (cubeSum s N (derivative N f h)).re at hp
    unfold intervalGowers
    rw [cubeMean_re_eq]
    have hJ := segment_cube_card_pos s hN
    have ht := mul_le_mul_of_nonneg_left (segment_cube_count s hN).2 hτ.1.le
    have hlo := (le_div_iff₀ hJ).mpr (ht.trans hp)
    have hr : (0 : ℝ) < (2 ^ s)⁻¹ := by positivity
    refine le_trans ?_ (Real.rpow_le_rpow hτ.1.le hlo hr.le)
    calc
      τ = τ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ.2.le
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

universe u v

private abbrev PointModel.{a} := ULift.{a} (Fin 0) → ℝ
private abbrev PointGroup.{b} := Multiplicative (PointModel.{b})

private def pointGroup : NilpotentLieGroup.{u,v} := by
  letI : ChartedSpace PointModel.{u} PointGroup.{v} := ChartedSpace.ofDiscreteTopology
  letI : IsManifold (𝓘(ℝ, PointModel.{u})) ∞ PointGroup.{v} := IsManifold.of_discreteTopology _
  letI : LieGroup (𝓘(ℝ, PointModel.{u})) ∞ PointGroup.{v} :=
    { contMDiff_mul := contMDiff_of_subsingleton
      contMDiff_inv := contMDiff_of_subsingleton }
  exact { Model := PointModel.{u}, G := PointGroup.{v} }

private instance : Subsingleton (pointGroup.{u,v}).G := by
  change Subsingleton PointGroup.{v}
  infer_instance

private instance : Subsingleton (pointGroup.{u,v}).Algebra := by
  change Subsingleton PointModel.{u}
  infer_instance

private theorem subsingleton_lattice {X : Type*} [Group X] [TopologicalSpace X]
    [DiscreteTopology X] [Subsingleton X] (Γ : Subgroup X) : IsLattice Γ := by
  have : Subsingleton (X ⧸ Γ) := QuotientGroup.mk_surjective.subsingleton
  have : Finite (X ⧸ Γ) := Finite.of_subsingleton
  exact ⟨inferInstance, Finite.compactSpace⟩

private def pointManifold (k : ℕ) : FilteredNilmanifold (pointGroup.{u,v}) k := by
  haveI : DiscreteTopology (pointGroup.{u,v}).G := by
    change DiscreteTopology PointGroup.{v}
    infer_instance
  exact
    { lattice := ⊤
      isLattice := subsingleton_lattice _
      layer := fun _ => ⊤
      layer_zero := rfl
      layer_one := rfl
      decreasing := fun _ _ _ => le_rfl
      trivial := fun _ _ => Subgroup.eq_bot_of_subsingleton _
      commutator_le := fun _ _ => le_top
      closed := fun _ => isClosed_univ
      connected := fun _ => by
        rw [Subgroup.eq_bot_of_subsingleton (⊤ : Subgroup (pointGroup.{u,v}).G)]
        exact isConnected_singleton
      rational := fun _ => subsingleton_lattice _ }

private def pointBasis (k : ℕ) : AdaptedIntegralBasis (pointManifold.{u,v} k) 0 where
  basis := Module.Basis.empty _
  ideal_tail := fun _ X Z _ => by
    rw [show ⁅X, Z⁆ = 0 from Subsingleton.elim _ _]
    exact Submodule.zero_mem _
  adapted_tail := fun i => by
    refine ⟨0, le_rfl, ?_⟩
    ext x
    constructor
    · intro _
      rw [show x = 0 from Subsingleton.elim _ _]
      exact Submodule.zero_mem _
    · intro _
      exact Subgroup.mem_top (pointGroup.{u,v}.exp x)
  bijective := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  integral := by
    ext x
    constructor
    · intro _
      exact Subgroup.mem_top _
    · intro _
      exact ⟨0, Subsingleton.elim _ _⟩

private def pointNilsequence (k : ℕ) : Nilsequence.{u,v} k where
  group := pointGroup
  manifold := pointManifold k
  dimension := 0
  basis := pointBasis k
  trajectory := ⟨fun _ => 0, fun _ => Subgroup.mem_top (pointGroup.{u,v}.exp 0)⟩
  observable := fun _ => 1

private def pointShiftTest (t : ℕ) : ShiftTest.{u,v} t where
  group := pointGroup
  ambientDegree := 0
  manifold := pointManifold 0
  dimension := 0
  basis := pointBasis 0
  filtration :=
    { layer := fun _ => ⊥
      layer_zero := eq_top_iff.mpr fun x _ => Subsingleton.elim x 0
      decreasing := fun _ _ _ => le_rfl
      trivial := fun _ _ => rfl
      bracket_mem := fun {_ _ X Y} _ _ => Subsingleton.elim ⁅X, Y⁆ 0 }
  test := ⟨⟨fun _ => 0, fun _ => Submodule.zero_mem _⟩, fun _ => 1⟩
  frequency := 0

private theorem one_observable_controlled {G : NilpotentLieGroup} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    {A : ℝ} {C : ℕ} (hQ : 1 ≤ Q A C) :
    InvMultidegreeDataSpec.ControlledObservable B A C (fun _ => (1 : ℂ)) :=
  ⟨1, 0, by norm_num, by norm_num, by simpa only [add_zero] using hQ, by norm_num, by simp⟩

private theorem point_nilsequence_controlled (k : ℕ) {A : ℝ} {C : ℕ} (hA : 0 ≤ A) :
    (pointNilsequence.{u,v} k).IsControlled A C := by
  have hp : 0 ≤ power A C := pow_nonneg hA _
  have hQ : 1 ≤ Q A C := Real.one_le_exp_iff.mpr hp
  exact ⟨by simpa [ControlledCount, pointNilsequence] using hp,
    fun i => Fin.elim0 i, one_observable_controlled _ hQ⟩

private theorem point_shift_controlled (t : ℕ) {A : ℝ} {C : ℕ} (hA : 0 ≤ A) :
    (pointShiftTest.{u,v} t).IsControlled A C := by
  let φ := pointShiftTest.{u,v} t
  have : Subsingleton φ.group.Algebra := inferInstanceAs (Subsingleton (pointGroup.{u,v}).Algebra)
  have hp : 0 ≤ power A C := pow_nonneg hA _
  have hQ : 1 ≤ Q A C := Real.one_le_exp_iff.mpr hp
  have h0 : ControlledCount A C 0 := by simpa [ControlledCount] using hp
  change φ.IsControlled A C
  refine ⟨⟨⟨h0, fun i => Fin.elim0 i, ?_⟩, one_observable_controlled _ hQ⟩, ?_, ?_⟩
  · intro α _
    refine ⟨0, Matrix.of (fun i _ => Fin.elim0 i), h0, h0, fun i => Fin.elim0 i,
      linearIndependent_empty_type, ?_⟩
    have hmap : (φ.filtration.layer α).map φ.basis.basis.equivFun.toLinearMap = ⊥ :=
      Submodule.map_bot φ.basis.basis.equivFun.toLinearMap
    rw [hmap, Set.range_eq_empty, Submodule.span_empty]
  · refine ⟨fun _ _ => Subsingleton.elim _ _, fun Z _ => ⟨0, by change (0 : ℝ) = (0 : ℤ); norm_num⟩, ?_⟩
    intro Z x
    change (1 : ℂ) = additivePhase (0 : ℝ) * 1
    simp [additivePhase]
  · letI : Subsingleton (φ.filtration.layer (shiftDegree t)) := by
      change Subsingleton (↥(⊥ : Submodule ℝ (pointGroup.{u,v}).Algebra))
      infer_instance
    exact ⟨0, Module.Basis.empty _, h0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩

private theorem point_four_shifts (t : ℕ) (H : Finset ℕ) {A : ℝ} {C : ℕ} (hA : 0 ≤ A) :
    HasFourShiftProperty A C H (pointShiftTest.{u,v} t) := by
  intro h₁ _ h₂ _ h₃ _ h₄ _ _ x
  refine ⟨pointNilsequence (t - 1), point_nilsequence_controlled _ hA, ?_⟩
  funext n
  change (1 : ℂ) = 1 * 1 * conjugate (1 * 1)
  simp [conjugate]

open private optimal_lipConstant lipConstants from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

private theorem conjugate_test_controlled {k : ℕ} (B : Nilsequence.{u,v} k)
    {A : ℝ} {C : ℕ}
    (hd : ControlledCount A C B.dimension)
    (hb : B.basis.structureConstantsHeightAtMost (Q A C))
    (hlip : B.basis.LipschitzObservable B.observable)
    (hnorm : B.basis.lipschitzNorm B.observable ≤ Q A C)
    (hsup : ∀ y, ‖B.observable y‖ ≤ 1) :
    ({ B with observable := fun y => conjugate (B.observable y) } :
      Nilsequence.{u,v} k).IsControlled A C := by
  let S := ⨆ x, ‖B.observable x‖
  let L := sInf (lipConstants B.basis B.observable)
  have hL := optimal_lipConstant B.basis B.observable hlip
  change 0 ≤ L ∧ ∀ x y, ‖B.observable x - B.observable y‖ ≤ L * B.basis.quotientDistance x y at hL
  have hbound : BddAbove (Set.range (fun y => ‖B.observable y‖)) := ⟨1, by rintro _ ⟨y, rfl⟩; exact hsup y⟩
  have hS (x) : ‖B.observable x‖ ≤ S := le_ciSup hbound x
  refine ⟨hd, hb, S, L, (norm_nonneg _).trans (hS (QuotientGroup.mk 1)), hL.1, hnorm, ?_, ?_⟩
  · intro x
    change ‖(starRingEnd ℂ) (B.observable x)‖ ≤ S
    rw [Complex.norm_conj]
    exact hS x
  · intro x y
    change ‖(starRingEnd ℂ) (B.observable x) - (starRingEnd ℂ) (B.observable y)‖ ≤ _
    rw [← map_sub, Complex.norm_conj]
    exact hL.2 x y

/-- The derivative threshold has inverse parameter at most a fixed multiple of the original one. -/
private theorem rank_length_and_size (s C₀ : ℕ) :
    ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      let A := inverseParameter δ
      let τ := RankSpec.derivativeThreshold s δ
      2 ≤ A ∧ 0 < τ ∧ τ < 1 / 2 ∧
        power (inverseParameter τ) C₀ ≤ power A C ∧
        (Q A C)⁻¹ ≤ τ ∧
        ∀ N : ℕ, LongEnough A C N → (N : ℝ)⁻¹ ≤ τ := by
  let D : ℕ := 2 ^ (s + 1) + (s + 2) ^ (s + 2) + 4
  let C := (D + 1) * (C₀ + 1)
  refine ⟨C, ?_⟩
  intro δ hδ hhalf A τ
  have hD : 1 ≤ D := (by decide : 1 ≤ 4).trans (Nat.le_add_left 4 _)
  have hτ : 0 < τ := by dsimp [τ, RankSpec.derivativeThreshold]; positivity
  have hτhalf : τ < 1 / 2 := calc
    τ = δ ^ D := rfl
    _ ≤ δ ^ 1 := pow_right_anti₀ hδ.le (by linarith) hD
    _ < _ := by simpa using hhalf
  have hlog : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ |>.mpr (by linarith))
  have hA : 2 ≤ A := by
    change 2 ≤ 2 + Real.log (1 / δ)
    simpa only [one_div] using le_add_of_nonneg_right hlog
  have hlogτ : Real.log (1 / τ) = (D : ℝ) * Real.log δ⁻¹ := by
    change Real.log (1 / δ ^ D) = _
    rw [one_div, ← inv_pow, Real.log_pow]
  have hA' : 0 ≤ inverseParameter τ := by
    unfold inverseParameter
    rw [hlogτ]
    positivity
  have hDA : (D : ℝ) * A ≤ A ^ (D + 1) := by
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have hD2 : (D : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast (Nat.lt_two_pow_self (n := D)).le
    exact hD2.trans (pow_le_pow_left₀ (by norm_num) hA _)
  have hcompare : inverseParameter τ ≤ A ^ (D + 1) := by
    apply le_trans _ hDA
    unfold inverseParameter
    rw [hlogτ]
    change 2 + (D : ℝ) * Real.log δ⁻¹ ≤ (D : ℝ) * (2 + Real.log (1 / δ))
    rw [one_div, mul_add]
    have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hp : power (inverseParameter τ) C₀ ≤ power A C := by
    unfold power
    refine (pow_le_pow_left₀ hA' hcompare _).trans ?_
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by linarith)
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hlogbound : Real.log (1 / τ) ≤ power A C := by
    have hle : D + 1 ≤ C := by
      simp [C]
    rw [hlogτ]
    calc
      _ ≤ (D : ℝ) * A := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change Real.log δ⁻¹ ≤ 2 + Real.log (1 / δ)
        rw [one_div]
        linarith
      _ ≤ A ^ (D + 1) := hDA
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hle
  have hprec : (Q A C)⁻¹ ≤ τ := by
    have hh := Real.exp_le_exp.mpr hlogbound
    rw [Real.exp_log (by positivity)] at hh
    simpa [Q] using (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0 < τ⁻¹)).mpr
      (by simpa only [one_div] using hh)
  refine ⟨hA, hτ, hτhalf, hp, hprec, ?_⟩
  intro N hN
  have hcast : 0 < (N : ℝ) := by exact_mod_cast hN.1
  have hh := Real.exp_le_exp.mpr hN.2
  rw [Real.exp_log hcast] at hh
  exact ((inv_le_inv₀ hcast (Real.exp_pos _)).mpr hh).trans hprec

theorem initializeRank : RankSpec.initializeStatement.{u,v} := by
  intro s hs hInv
  obtain ⟨C₀, hInv⟩ := hInv
  obtain ⟨C, hC⟩ := rank_length_and_size s C₀
  refine ⟨C, ?_⟩
  intro δ hδ hhalf A N hN f hf hU
  let τ := RankSpec.derivativeThreshold s δ
  obtain ⟨hA, hτ, hτhalf, hpow, hprec, hlen⟩ := hC δ hδ hhalf
  have hQ : Q (inverseParameter τ) C₀ ≤ Q A C := Real.exp_le_exp.mpr hpow
  have hApos : 0 ≤ A := by change 2 ≤ A at hA; linarith
  obtain ⟨H, hH, hDense, hDeriv⟩ :=
    manyDerivatives s N δ f hs hδ hhalf hN.1 (hlen N hN) hf hU
  let φ := pointShiftTest.{u,v} (s - 1)
  have hDH : Dense A C H.card N := by
    refine ⟨hN.1, (Finset.card_le_card hH).trans_eq (initial_card N), ?_⟩
    rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right hprec (by positivity)).trans hDense
  refine ⟨H, φ, hH, hDH, point_shift_controlled _ hApos, point_four_shifts _ _ hApos,
    fun _ _ => rfl, ?_⟩
  intro h hh
  have hLow : LongEnough (inverseParameter τ) C₀ N := ⟨hN.1, hpow.trans hN.2⟩
  obtain ⟨B, hDim, hBasis, hLip, hNorm, hSup, hCorr⟩ :=
    hInv τ hτ hτhalf N hLow (derivative N f h)
      (fun n _ => norm_derivative_le hf h n) (hDeriv h hh)
  let B' : Nilsequence.{u,v} (s - 1) :=
    { B with observable := fun y => conjugate (B.observable y) }
  have hB' : B'.IsControlled A C :=
    conjugate_test_controlled B (hDim.trans hpow)
      (fun i j l => by
        obtain ⟨q, hq, hq'⟩ := hBasis i j l
        exact ⟨q, hq, hq'.trans hQ⟩) hLip (hNorm.trans hQ) hSup
  refine ⟨B', hB', (InvRankAlgebra.lastSpaces B.group _ B.manifold.toFilteredLieGroup).2.1, ?_⟩
  have hp : precision A C ≤ Real.exp (-power (inverseParameter τ) C₀) := by
    unfold precision Q
    rw [one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hpow)
  apply hp.trans
  simpa only [show ∀ h n, φ.eval h n = 1 from fun _ _ => rfl, mul_one,
    show ∀ n, B'.eval n = conjugate (B.eval n) from fun _ => rfl] using hCorr

end
end LocalUniformity.Rank
