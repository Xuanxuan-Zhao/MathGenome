import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvObstruction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeForms
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvObstructionCharacters
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvObstructionProductModel
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators

namespace LocalUniformity.InvObstruction

open InvObstructionSpec InvSizeSpec PolarSpec InvPolarizeSpec InvMultidegreeDataSpec

noncomputable section

universe a b

/-- Pigeonhole a coordinate after taking the mean of an exact expansion. -/
private theorem exists_large_component {X I : Type*} [Fintype I] (S : Finset X)
    (f : I → X → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h : δ ≤ ‖finiteAverage S (fun x => ∑ i, f i x)‖) :
    ∃ i, δ ≤ (Fintype.card I : ℝ) * ‖finiteAverage S (f i)‖ := by
  classical
  have havg : finiteAverage S (fun x => ∑ i, f i x) = ∑ i, finiteAverage S (f i) := by
    unfold finiteAverage
    exact Finset.expect_sum_comm S Finset.univ (fun x i => f i x)
  rw [havg] at h
  have hn : (Finset.univ : Finset I).Nonempty := by
    by_contra! hn
    simp [hn, not_le_of_gt hδ] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖finiteAverage S (f i)‖) hn
  refine ⟨i, h.trans ((norm_sum_le _ _).trans ?_)⟩
  simpa [nsmul_eq_mul] using
    Finset.sum_le_card_nsmul (Finset.univ : Finset I)
      (fun i => ‖finiteAverage S (f i)‖) ‖finiteAverage S (f i)‖ hi

private theorem norm_average {X : Type*} (S : Finset X) (f : X → ℂ) :
    ‖finiteAverage S f‖ = ‖∑ x ∈ S, f x‖ / (S.card : ℝ) := by
  simp [finiteAverage, Finset.expect_eq_sum_div_card]

/-- A large mean survives in a good fiber if the discarded points occupy a
small enough part of the domain. -/
private theorem exists_good_fiber {X K : Type*} [DecidableEq K] (S : Finset X) (g : X → K)
    (good : K → Prop) [DecidablePred good] (f : X → ℂ) {B δ : ℝ}
    (hB : ∀ x ∈ S, ‖f x‖ ≤ B) (hδ : 0 < δ)
    (hmean : δ ≤ ‖finiteAverage S f‖)
    (hbad : ((S.filter (fun x => ¬ good (g x))).card : ℝ) * B ≤ δ / 2 * S.card) :
    ∃ y ∈ S.image g, good y ∧
      δ / 4 ≤ ‖finiteAverage (S.filter (fun x => g x = y)) f‖ := by
  classical
  let T := S.filter (fun x => good (g x))
  let U := S.filter (fun x => ¬ good (g x))
  suffices ∃ y ∈ T.image g, δ / 4 ≤ ‖finiteAverage (T.filter (fun x => g x = y)) f‖ by
    obtain ⟨y, hy, h⟩ := this
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxT := Finset.mem_filter.mp hx
    refine ⟨g x, Finset.mem_image_of_mem _ hxT.1, hxT.2, ?_⟩
    convert h using 3
    ext a
    simp only [T, Finset.mem_filter]
    exact ⟨fun ⟨ha, he⟩ => ⟨⟨ha, he ▸ hxT.2⟩, he⟩, fun ⟨ha, he⟩ => ⟨ha.1, he⟩⟩
  by_contra! hsmall
  have hS : (0 : ℝ) < S.card := by
    by_contra! h
    have hz : S.card = 0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg _))
    simp [finiteAverage, Finset.card_eq_zero.mp hz, not_le_of_gt hδ] at hmean
  have hSum : δ * (S.card : ℝ) ≤ ‖∑ x ∈ S, f x‖ := by
    rw [norm_average, le_div_iff₀ hS] at hmean
    exact hmean
  have hU : ‖∑ x ∈ U, f x‖ ≤ δ / 2 * S.card := calc
    _ ≤ ∑ x ∈ U, ‖f x‖ := norm_sum_le _ _
    _ ≤ (U.card : ℝ) * B := by
      simpa [nsmul_eq_mul] using U.sum_le_card_nsmul (fun x => ‖f x‖) B
        (fun x hx => hB x (Finset.mem_filter.mp hx).1)
    _ ≤ _ := hbad
  have hTc : (∑ y ∈ T.image g, ((T.filter (fun x => g x = y)).card : ℝ)) = T.card := by
    exact_mod_cast T.sum_card_fiberwise_eq_card_filter _ _
      |>.trans (congrArg Finset.card (Finset.filter_true_of_mem (fun x hx => Finset.mem_image_of_mem g hx)))
  have hT : ‖∑ x ∈ T, f x‖ ≤ δ / 4 * T.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem g hx) f]
    refine (norm_sum_le _ _).trans ?_
    rw [← hTc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    have hp := hsmall y hy
    rw [norm_average] at hp
    have hc : (0 : ℝ) < (T.filter (fun x => g x = y)).card := by
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hy
      exact_mod_cast Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩⟩
    exact ((div_lt_iff₀ hc).mp hp).le
  have hle : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => good (g x))] at hSum
  have hh := hSum.trans ((norm_add_le _ _).trans
    (add_le_add (hT.trans (mul_le_mul_of_nonneg_left hle (by positivity))) hU))
  nlinarith [mul_pos hδ hS]

private def tilingOrigin {r : ℕ} (m : ℕ) (x : Fin r → ℤ) : Fin r → ℤ :=
  fun i => x i / (m : ℤ) * (m : ℤ)

private theorem mem_tile {r m : ℕ} (hm : 0 < m) (x : Fin r → ℤ) :
    x ∈ integerBox (tilingOrigin m x) m := by
  simp only [integerBox, Fintype.mem_piFinset, Finset.mem_Ico]
  intro i
  have h := Int.emod_add_ediv_mul (x i) m
  have hp : (0 : ℤ) < m := by exact_mod_cast hm
  have hlo := Int.emod_nonneg (x i) hp.ne'
  have hhi := Int.emod_lt_of_pos (x i) hp
  unfold tilingOrigin
  omega

private theorem same_tile {r m : ℕ} (hm : 0 < m) (x y : Fin r → ℤ) :
    y ∈ integerBox (tilingOrigin m x) m ↔ tilingOrigin m y = tilingOrigin m x := by
  constructor
  · simp only [integerBox, Fintype.mem_piFinset, Finset.mem_Ico]
    intro hy
    funext i
    have hp : (0 : ℤ) < m := by exact_mod_cast hm
    obtain ⟨hlo, hhi⟩ := hy i
    change x i / (m : ℤ) * (m : ℤ) ≤ y i at hlo
    change y i < x i / (m : ℤ) * (m : ℤ) + (m : ℤ) at hhi
    change y i / (m : ℤ) * (m : ℤ) = x i / (m : ℤ) * (m : ℤ)
    have h₁ := (Int.le_ediv_iff_mul_le hp).2 hlo
    have h₂ : y i / (m : ℤ) < x i / (m : ℤ) + 1 := by
      apply (Int.ediv_lt_iff_lt_mul hp).2
      simpa [add_mul] using hhi
    rw [show y i / (m : ℤ) = x i / (m : ℤ) by omega]
  · intro hy
    rw [← hy]
    exact mem_tile hm y

private theorem tile_sum_close {r m : ℕ} {v x y : Fin r → ℤ} (hm : 0 < m)
    (hx : x ∈ integerBox v m) (hy : y ∈ integerBox v m) (s : Finset (Fin r)) :
    |(∑ i ∈ s, x i) - ∑ i ∈ s, y i| ≤ (r : ℤ) * ((m : ℤ) - 1) := by
  simp only [integerBox, Fintype.mem_piFinset, Finset.mem_Ico] at hx hy
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, ((m : ℤ) - 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_le]
      have := hx i
      have := hy i
      omega
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin r))
      · omega

private theorem slab_card_bound {r N : ℕ} (s : Finset (Fin r)) (hs : s.Nonempty)
    (I : Finset ℤ) :
    (((Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
        (fun x => (∑ i ∈ s, x i) ∈ I)).card) ≤ I.card * (2 * N + 1) ^ (r - 1) := by
  classical
  obtain ⟨p, hp⟩ := hs
  let f (x : Fin r → ℤ) := Function.update x p (∑ i ∈ s, x i)
  let Y := Fintype.piFinset (fun i => if i = p then I else Finset.Icc (-(N : ℤ)) (N : ℤ))
  have hY : Y.card = I.card * (2 * N + 1) ^ (r - 1) := by
    unfold Y
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    simp only [ite_true]
    rw [Finset.prod_congr rfl (fun j hj =>
      congrArg Finset.card (ite_eq_right (Finset.mem_erase.mp hj).1))]
    have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    simp [hcard, Finset.card_erase_of_mem (Finset.mem_univ p)]
  rw [← hY]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hx
    simp only [Y, Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    by_cases hi : i = p
    · subst i
      simpa [f] using hx.2
    · simpa [f, hi, Function.update_of_ne] using hx.1 i
  · intro x _ y _ h
    have hxy i (hi : i ≠ p) : x i = y i := by
      simpa [f, Function.update_of_ne hi] using congrFun h i
    have hsum : (∑ i ∈ s, x i) = ∑ i ∈ s, y i := by simpa [f] using congrFun h p
    rw [← Finset.sum_erase_add _ _ hp, ← Finset.sum_erase_add _ _ hp] at hsum
    have herase : (∑ i ∈ s.erase p, x i) = ∑ i ∈ s.erase p, y i :=
      Finset.sum_congr rfl (fun i hi => hxy i (Finset.mem_erase.mp hi).1)
    funext i
    by_cases hi : i = p
    · subst i
      omega
    · exact hxy i hi

private def boundedDomain {r : ℕ} {I : Type*} [Fintype I]
    (N : ℕ) (support : I → Finset (Fin r)) (lo hi : I → ℤ) :
    Finset (Fin r → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
    (fun x => ∀ a, lo a ≤ (∑ i ∈ support a, x i) ∧ (∑ i ∈ support a, x i) ≤ hi a)

private theorem mem_boundedDomain {r N : ℕ} {I : Type*} [Fintype I]
    {support : I → Finset (Fin r)} {lo hi : I → ℤ} {x : Fin r → ℤ} :
    x ∈ boundedDomain N support lo hi ↔
      (∀ i, -(N : ℤ) ≤ x i ∧ x i ≤ (N : ℤ)) ∧
      ∀ a, lo a ≤ (∑ i ∈ support a, x i) ∧ (∑ i ∈ support a, x i) ≤ hi a := by
  simp [boundedDomain]

private def badTiles {r : ℕ} (m : ℕ) (T : Finset (Fin r → ℤ)) : Finset (Fin r → ℤ) :=
  @Finset.filter _ (fun x => ¬ integerBox (tilingOrigin m x) m ⊆ T)
    (fun _ => Classical.propDecidable _) T

/-- Boundary points lie in the union of the slabs at the two ends of each
linear constraint. The two ambient coordinate faces are included separately. -/
private theorem tile_boundary_card {r N m : ℕ} {I : Type*} [Fintype I]
    (hm : 0 < m) (support : I → Finset (Fin r)) (lo hi : I → ℤ)
    (hne : ∀ a, (support a).Nonempty) :
    let T := boundedDomain N support lo hi
    (badTiles m T).card ≤
      (r + Fintype.card I) * (2 * (r * m)) * (2 * N + 1) ^ (r - 1) := by
  classical
  intro T
  let ambient := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(N : ℤ)) (N : ℤ))
  let s (a : Fin r ⊕ I) : Finset (Fin r) := a.elim singleton support
  let low (a : Fin r ⊕ I) := a.elim (fun _ => -(N : ℤ)) lo
  let high (a : Fin r ⊕ I) := a.elim (fun _ => (N : ℤ)) hi
  let width : ℤ := (r * m : ℕ)
  let J (a : Fin r ⊕ I) : Finset ℤ :=
    Finset.Ico (low a) (low a + width) ∪ Finset.Ioc (high a - width) (high a)
  let slabs (a : Fin r ⊕ I) := ambient.filter (fun x => (∑ i ∈ s a, x i) ∈ J a)
  have hsubset : badTiles m T ⊆ Finset.univ.biUnion slabs := by
    intro x hx
    obtain ⟨hx, hbad⟩ := (@Finset.mem_filter _ (fun x => ¬ integerBox (tilingOrigin m x) m ⊆ T)
      (fun _ => Classical.propDecidable _) T x).mp hx
    have hx' := mem_boundedDomain.mp hx
    have hbad' : ¬ integerBox (tilingOrigin m x) m ⊆ T := hbad
    obtain ⟨y, hy, hyT⟩ := Finset.not_subset.mp hbad'
    have hsat (a : Fin r ⊕ I) : low a ≤ (∑ i ∈ s a, x i) ∧ (∑ i ∈ s a, x i) ≤ high a := by
      cases a with
      | inl i => simpa [s, low, high] using hx'.1 i
      | inr a => exact hx'.2 a
    have hviolate : ∃ a : Fin r ⊕ I, (∑ i ∈ s a, y i) < low a ∨ high a < (∑ i ∈ s a, y i) := by
      by_contra! h
      apply hyT
      apply mem_boundedDomain.mpr
      refine ⟨fun i => ?_, fun a => ?_⟩
      · simpa [s, low, high] using (h (.inl i))
      · exact (h (.inr a))
    obtain ⟨a, ha⟩ := hviolate
    have hc := abs_le.mp (tile_sum_close hm (mem_tile hm x) hy (s a))
    have hw : (r : ℤ) * ((m : ℤ) - 1) ≤ width := by
      dsimp [width]
      nlinarith
    obtain ⟨hl, hh⟩ := hsat a
    apply Finset.mem_biUnion.mpr
    refine ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simpa [ambient] using hx'.1
    · rcases ha with ha | ha
      · apply Finset.mem_union_left
        exact Finset.mem_Ico.mpr ⟨hl, by omega⟩
      · apply Finset.mem_union_right
        exact Finset.mem_Ioc.mpr ⟨by omega, hh⟩
  apply (Finset.card_le_card hsubset).trans
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _a : Fin r ⊕ I, (2 * (r * m)) * (2 * N + 1) ^ (r - 1) := by
      apply Finset.sum_le_sum
      intro a _
      have hs : (s a).Nonempty := by cases a <;> simp [s, hne]
      refine (slab_card_bound (N := N) (s a) hs (J a)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans ?_))
      have h₁ : (Finset.Ico (low a) (low a + width)).card = r * m := by
        rw [Int.card_Ico]
        have hw : width.toNat = r * m := Int.toNat_natCast _
        convert hw using 1
        omega
      have h₂ : (Finset.Ioc (high a - width) (high a)).card = r * m := by
        rw [Int.card_Ioc]
        have hw : width.toNat = r * m := Int.toNat_natCast _
        convert hw using 1
        omega
      rw [h₁, h₂, two_mul]
    _ = _ := by simp [mul_assoc]

private abbrev MixedConstraint (j : ℕ) := Fin (freeDim j) ⊕ CubeVertex j

private def mixedSupport (j : ℕ) : MixedConstraint j → Finset (Fin (freeDim j)) :=
  Sum.elim singleton (fun ω => if h : j = 0 then {yIndex j}
    else insert ⟨2, by simp [freeDim, h]⟩ (ω.image (direction j)))

private def mixedLo (j N : ℕ) : MixedConstraint j → ℤ :=
  Sum.elim (fun _ => if j = 0 then 1 else -(N : ℤ)) (fun _ => 1)

private theorem mixedSupport_nonempty (j : ℕ) (i : MixedConstraint j) :
    (mixedSupport j i).Nonempty := by
  classical
  cases i with
  | inl i => simp [mixedSupport]
  | inr ω => by_cases h : j = 0 <;> simp [mixedSupport, h]

private theorem mixedSupport_card (j : ℕ) (i : MixedConstraint j) :
    (mixedSupport j i).card ≤ j + 1 := by
  classical
  cases i with
  | inl i => simp [mixedSupport]
  | inr ω =>
    by_cases h : j = 0
    · simp [mixedSupport, h]
    · simp only [mixedSupport, Sum.elim_inr, dite_eq_right h]
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact Finset.card_image_le.trans (ω.card_le_univ.trans_eq (Fintype.card_fin j))

private theorem direction_injective (j : ℕ) : Function.Injective (direction j) := by
  intro a b h
  apply Fin.ext
  have he := congrArg Fin.val h
  change a.val + 3 = b.val + 3 at he
  omega

private theorem mixedSupport_sum {j : ℕ} (hj : j ≠ 0)
    (ω : CubeVertex j) (x : Fin (freeDim j) → ℤ) :
    (∑ i ∈ mixedSupport j (.inr ω), x i) =
      CubeSpec.position (base x) (fun i => x (direction j i)) ω := by
  classical
  have hn : (⟨2, by simp [freeDim, hj]⟩ : Fin (freeDim j)) ∉ ω.image (direction j) := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    have hval := congrArg Fin.val hi
    change i.val + 3 = 2 at hval
    omega
  simp only [mixedSupport, Sum.elim_inr, dite_eq_right hj, CubeSpec.position, base]
  rw [Finset.sum_insert hn, Finset.sum_image (direction_injective j).injOn]

private theorem mixedDomain_eq (j N : ℕ) :
    mixedDomain j N = boundedDomain N (mixedSupport j) (mixedLo j N) (fun _ => N) := by
  classical
  ext x
  rw [mem_boundedDomain]
  by_cases hj : j = 0
  · simp only [mixedDomain, hj, ↓reduceIte, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · intro h
      refine ⟨fun i => ⟨by have := (h i).1; omega, (h i).2⟩, fun a => ?_⟩
      cases a with
      | inl i => simpa [mixedLo, mixedSupport, hj] using h i
      | inr ω => simpa [mixedLo, mixedSupport, hj] using h (yIndex j)
    · intro h i
      simpa [mixedLo, mixedSupport, hj] using h.2 (.inl i)
  · simp only [mixedDomain, hj, ↓reduceIte, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    have hI (v : ℤ) : v ∈ (ShortInterval.mk 0 (N : ℝ)).integers ↔ 1 ≤ v ∧ v ≤ (N : ℤ) := by
      simp only [ShortInterval.integers, Int.floor_zero, zero_add, Int.floor_natCast, Finset.mem_Ioc]
      omega
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, fun a => ?_⟩
      cases a with
      | inl i => simpa [mixedSupport, mixedLo, hj] using h₁ i
      | inr ω =>
        simp only [mixedLo, Sum.elim_inr, mixedSupport_sum hj]
        exact (hI _).mp (h₂ ω)
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, fun ω => (hI _).mpr ?_⟩
      simpa only [mixedLo, Sum.elim_inr, mixedSupport_sum hj] using h₂ (.inr ω)

private theorem mixedDomain_lower_count (j N : ℕ) :
    (N / (j + 1)) ^ freeDim j ≤ (mixedDomain j N).card := by
  classical
  let w := N / (j + 1)
  let rect := Fintype.piFinset (fun _ : Fin (freeDim j) => Finset.Icc 1 (w : ℤ))
  have hc : rect.card = w ^ freeDim j := by
    have hi : (Finset.Icc (1 : ℤ) w).card = w := by simp [Int.card_Icc]
    simp [rect, hi]
  change w ^ _ ≤ _
  rw [← hc, mixedDomain_eq]
  apply Finset.card_le_card
  intro x hx
  have h (i : Fin (freeDim j)) : 1 ≤ x i ∧ x i ≤ (w : ℤ) := by simpa using Fintype.mem_piFinset.mp hx i
  have hN : (w : ℤ) ≤ N := by exact_mod_cast Nat.div_le_self N (j + 1)
  apply mem_boundedDomain.mpr
  refine ⟨fun i => ⟨by have := (h i).1; omega, (h i).2.trans hN⟩, fun a => ?_⟩
  have hl : 1 ≤ ∑ i ∈ mixedSupport j a, x i := by
    obtain ⟨i, hi⟩ := mixedSupport_nonempty j a
    exact (h i).1.trans (Finset.single_le_sum (fun l _ => by have := (h l).1; omega) hi)
  have hu : (∑ i ∈ mixedSupport j a, x i) ≤ N := calc
    _ ≤ (mixedSupport j a).card • (w : ℤ) :=
      Finset.sum_le_card_nsmul _ _ _ (fun i _ => (h i).2)
    _ ≤ ((j + 1 : ℕ) : ℤ) * (w : ℤ) := by
      rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast mixedSupport_card j a
    _ ≤ _ := by exact_mod_cast Nat.mul_div_le N (j + 1)
  refine ⟨?_, hu⟩
  apply le_trans _ hl
  cases a with
  | inl i =>
    by_cases hj : j = 0
    · simp [mixedLo, hj]
    · simp [mixedLo, hj]
  | inr ω => simp [mixedLo]

private theorem Q_pos (A : ℝ) (c : ℕ) : 0 < Q A c := Real.exp_pos _

private theorem Q_absorbs {A : ℝ} (hA : 2 ≤ A) (c B p : ℕ) :
    (B : ℝ) * Q A c ^ p ≤ Q A (c + (B + p)) := by
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have h1 : 1 ≤ A ^ c := one_le_pow₀ hA1
  have hb : (B : ℝ) ≤ Real.exp ((B : ℝ) * A ^ c) := by
    have h0 := Real.add_one_le_exp ((B : ℝ) * A ^ c)
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  have hpow : ∀ n : ℕ, (n : ℝ) ≤ A ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have hn : 1 ≤ A ^ n := one_le_pow₀ hA1
      nlinarith
  unfold Q power
  rw [← Real.exp_nat_mul, pow_add]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hBp := hpow (B + p)
  push_cast at hBp
  nlinarith

private theorem Q_mono {A : ℝ} (hA : 2 ≤ A) {c d : ℕ} (h : c ≤ d) :
    Q A c ≤ Q A d :=
  Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) h)

private theorem freeDim_pos (j : ℕ) : 0 < freeDim j := by
  unfold freeDim
  split <;> omega

private theorem Q_le_length {A : ℝ} {C N : ℕ} (hN : LongEnough A C N) :
    Q A C ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.1
  exact (Real.exp_le_exp.mpr hN.2).trans_eq (Real.exp_log hNpos)

private theorem floor_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

/-- Select an interior tile while controlling the points discarded near the boundary. -/
theorem interiorBox : interiorBoxStatement := by
  classical
  intro j c
  let r := freeDim j
  let J : ℕ := 2 * (j + 1)
  let H : ℕ := (r + Fintype.card (MixedConstraint j)) * (2 * r)
  let K : ℕ := H * 3 ^ (r - 1) * J ^ r
  let p := c + (2 * K + 2)
  let C := max (p + (2 + 1)) (c + (4 + 1))
  let D := C + (J + 2 + 1)
  refine ⟨C, D, ?_⟩
  intro A N f hA hN hf hmean
  let T := mixedDomain j N
  let m : ℕ := ⌊(N : ℝ) / Q A p⌋₊
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.1
  have hQp := Q_pos A p
  have hQc := Q_pos A c
  have hQC := Q_pos A C
  have hQ2 : 2 * Q A p ≤ Q A C := by
    simpa only [Nat.cast_ofNat, pow_one] using
      (Q_absorbs hA p 2 1).trans (Q_mono hA (le_max_left _ _))
  have hQ4 : 4 * Q A c ≤ Q A C := by
    simpa only [Nat.cast_ofNat, pow_one] using
      (Q_absorbs hA c 4 1).trans (Q_mono hA (le_max_right _ _))
  have hC1 : 1 ≤ Q A C := Real.one_le_exp (by unfold power; positivity)
  have hNJ : (J : ℝ) ≤ N := by
    have hh := (Q_absorbs hA C (J + 2) 1).trans (Q_le_length hN)
    rw [pow_one] at hh
    push_cast at hh
    nlinarith [Nat.cast_nonneg (α := ℝ) J]
  have hNC : Q A C ≤ N := (Q_mono hA (by dsimp [D]; omega)).trans (Q_le_length hN)
  have hratio : 2 ≤ (N : ℝ) / Q A p := (le_div_iff₀ hQp).mpr (hQ2.trans hNC)
  have hmlo : (N : ℝ) / (2 * Q A p) ≤ m := by
    convert floor_half hratio using 1
    ring
  have hmhi : (m : ℝ) ≤ (N : ℝ) / Q A p := Nat.floor_le (by positivity)
  have hm : 0 < m := Nat.cast_pos.mp ((by positivity : 0 < (N : ℝ) / (2 * Q A p)).trans_le hmlo)
  have hJpos : (0 : ℝ) < J := by dsimp [J]; positivity
  have hvolume : ((N : ℝ) / J) ^ r ≤ T.card := by
    have hratioJ : 2 ≤ (N : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      apply (le_div_iff₀ (by positivity)).mpr
      simpa [J] using hNJ
    have hquot : (N : ℝ) / J ≤ ((N / (j + 1) : ℕ) : ℝ) := by
      rw [← Nat.floor_div_eq_div (K := ℝ)]
      convert floor_half hratioJ using 1
      dsimp [J]
      push_cast
      rw [div_div, mul_comm (2 : ℝ)]
    exact (pow_le_pow_left₀ (by positivity) hquot _).trans (by
      exact_mod_cast mixedDomain_lower_count j N)
  have hbadN : (badTiles m T).card ≤ H * m * (2 * N + 1) ^ (r - 1) := by
    have h := tile_boundary_card (N := N) hm (mixedSupport j) (mixedLo j N)
      (fun _ => N) (mixedSupport_nonempty j)
    simp only [← mixedDomain_eq] at h
    convert h using 1
    dsimp [H, r]
    ring
  have hK : (2 * (K : ℝ)) * Q A c ^ 2 ≤ Q A p := by
    have h := Q_absorbs hA c (2 * K) 2
    push_cast at h
    exact h
  have hconst : (K : ℝ) * Q A c / Q A p ≤ precision A c / 2 := by
    unfold precision
    apply (div_le_iff₀ hQp).2
    rw [show 1 / Q A c / 2 * Q A p = Q A p / (2 * Q A c) by ring]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Q A c)).2
    nlinarith
  have hbad : (↑(badTiles m T).card : ℝ) * Q A c ≤ precision A c / 2 * T.card := by
    calc
      _ ≤ (H : ℝ) * (m : ℝ) * (2 * (N : ℝ) + 1) ^ (r - 1) * Q A c := by
        gcongr
        exact_mod_cast hbadN
      _ ≤ (H : ℝ) * ((N : ℝ) / Q A p) * (3 * (N : ℝ)) ^ (r - 1) * Q A c := by
        gcongr
        have := hN.1
        have hOne : (1 : ℝ) ≤ N := by exact_mod_cast this
        linarith
      _ = (K : ℝ) * Q A c / Q A p * (((N : ℝ) / J) ^ r) := by
        dsimp [K]
        push_cast
        rw [div_pow, mul_pow, show (N : ℝ) ^ r = (N : ℝ) ^ (r - 1) * N by
          conv_lhs => rw [show r = (r - 1) + 1 by have := freeDim_pos j; dsimp [r]; omega, pow_succ]]
        field_simp
      _ ≤ _ := by
        gcongr
        unfold precision
        positivity
  let good := fun v : Fin r → ℤ => integerBox v m ⊆ T
  have heq : T.filter (fun x => ¬ good (tilingOrigin m x)) = badTiles m T := by
    ext x
    simp [good, badTiles]
  obtain ⟨v, hv, hgood, hlarge⟩ := exists_good_fiber T (tilingOrigin m) good f hf
    (by unfold precision; positivity) hmean (by rw [heq]; exact hbad)
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hv
  have hTile : T.filter (fun x => tilingOrigin m x = v) = integerBox v m := by
    ext y
    rw [Finset.mem_filter, ← hx, ← same_tile hm]
    exact ⟨And.right, fun hy => ⟨hgood (hx ▸ hy), hy⟩⟩
  refine ⟨v, m, (div_le_div_of_nonneg_left hNpos.le (by positivity) hQ2).trans hmlo,
    ?_, hgood, ?_⟩
  · intro i
    have hvTile : v ∈ integerBox v m := by
      simp [integerBox, hm]
    have hvT : v ∈ mixedDomain j N := hgood hvTile
    rw [mixedDomain_eq] at hvT
    exact abs_le.mpr ((mem_boundedDomain.mp hvT).1 i)
  · rw [hTile] at hlarge
    refine (le_trans ?_ hlarge : LargeMean A C _)
    unfold precision
    rw [show 1 / Q A c / 4 = 1 / (4 * Q A c) by ring]
    exact one_div_le_one_div_of_le (by positivity) hQ4

/-- The pointwise unit vector identity on the tensor of the two coordinate families. -/
private theorem sum_coordinate_pair_norms {G : NilpotentLieGroup.{a,b}} {t k : ℕ}
    {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (x y : P.grid.space.Quotient) :
    (∑ i : (Fin t.factorial → Fin P.m) × (Fin t.factorial → Fin P.m),
      ‖polarizedObservable P i.1 i.2 x y‖ ^ 2) = 1 := by
  classical
  have hn (v : P.grid.space.Quotient) : ∑ l : Fin P.m, ‖P.χ v l‖ ^ 2 = 1 := by
    rw [← PiLp.norm_sq_eq_of_L2, P.unit_χ v, one_pow]
  have hp (v : P.grid.space.Quotient) :
      ∑ f : Fin t.factorial → Fin P.m, ∏ i, ‖P.χ v (f i)‖ ^ 2 = 1 := by
    have hprod := Fintype.prod_sum (fun (_ : Fin t.factorial) (l : Fin P.m) => ‖P.χ v l‖ ^ 2)
    rw [← hprod]
    simp [hn]
  simp only [Fintype.sum_prod_type, polarizedObservable, norm_mul, conjugate,
    norm_star, norm_prod, mul_pow, ← Finset.prod_pow]
  simp only [← Finset.mul_sum, hp, mul_one]

/-- Cancellation on an arbitrary finite index type, preserving the dependent coordinate set. -/
private theorem cancellation_family {G : NilpotentLieGroup.{a,b}} {t k r c bnd out : ℕ}
    {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
    {P : PolarizedTests φ η A c} {I : Type} [Fintype I] (F : I → Factor t r)
    (cancel : CancellationIn P (t + 1) r (Fintype.card I) bnd out)
    (hF : ∀ i, (F i).Bounded A bnd) (ht : (∑ i, (F i).tensor) = 0) :
    CommonDegreeIn t (t + 1) A out
      (fun (v : ∀ i, Fin (P.coordCount (F i).kind)) x => ∏ i, P.eval (F i) (v i) x) := by
  classical
  let e := Fintype.equivFin I
  let F' : Fin (Fintype.card I) → Factor t r := fun j => F (e.symm j)
  have ht' : productTensor F' = 0 := by
    unfold productTensor F'
    exact (e.symm.sum_comp (fun i => (F i).tensor)).trans ht
  obtain ⟨H, d', X, B, L', q, obs, hL, ho, he⟩ :=
    cancel F' (fun j => hF (e.symm j)) ht'
  refine ⟨H, d', X, B, L', q, (fun v => obs (fun i => v (e.symm i))), hL,
    (fun v => ho _), fun v x => ?_⟩
  change (∏ i, P.eval (F i) (v i) x) = obs (fun i => v (e.symm i)) (QuotientGroup.mk (q.eval x))
  exact (e.symm.prod_comp (fun i => P.eval (F i) (v i) x)).symm.trans
    (he (fun i => v (e.symm i)) x)

/-- Multiplication by the unit product vector reconstructs the scalar product. -/
private theorem insert_coordinate_pair {G : NilpotentLieGroup.{a,b}} {t k : ℕ}
    {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (x y : P.grid.space.Quotient) (v : ℂ) :
    (∑ i : (Fin t.factorial → Fin P.m) × (Fin t.factorial → Fin P.m),
      polarizedObservable P i.1 i.2 x y * (v * conjugate (polarizedObservable P i.1 i.2 x y))) = v := by
  classical
  calc
    _ = v * ∑ i : (Fin t.factorial → Fin P.m) × (Fin t.factorial → Fin P.m),
      (↑(‖polarizedObservable P i.1 i.2 x y‖ ^ 2) : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        simp only [conjugate, starRingEnd_apply]
        ring
    _ = v := by
      rw [← Complex.ofReal_sum, sum_coordinate_pair_norms, Complex.ofReal_one, mul_one]

private theorem coordForm_eval {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    (coordForm i).eval x = x i := by
  simp [coordForm, AffineForm.eval, apply_ite (fun q : ℚ => (q : ℝ)), ite_mul]

private theorem signed_supersets {I : Type*} [Fintype I] [DecidableEq I] (required : Finset I) :
    (∑ ω : Finset I, if required ⊆ ω then (-1 : ℚ) ^ (Fintype.card I - ω.card) else 0) =
      if required = Finset.univ then 1 else 0 := by
  classical
  let g : I → ℚ := fun i => if i ∈ required then 0 else -1
  have hprod := Fintype.prod_add (fun _ : I => (1 : ℚ)) g
  have hω (ω : Finset I) : ∏ i ∈ ωᶜ, g i =
      if required ⊆ ω then (-1 : ℚ) ^ (Fintype.card I - ω.card) else 0 := by
    by_cases hs : required ⊆ ω
    · rw [ite_eq_left hs]
      calc
        _ = ∏ _i ∈ ωᶜ, (-1 : ℚ) := Finset.prod_congr rfl (fun i hi => ite_eq_right
          (fun hr => (Finset.mem_compl.mp hi) (hs hr)))
        _ = _ := by rw [Finset.prod_const, Finset.card_compl]
    · rw [ite_eq_right hs]
      obtain ⟨i, hir, hiω⟩ := Finset.not_subset.mp hs
      exact Finset.prod_eq_zero (Finset.mem_compl.mpr hiω) (ite_eq_left hir)
  simp only [Finset.prod_const_one, one_mul, hω] at hprod
  rw [← hprod]
  split_ifs with hr
  · simp [g, hr]
  · obtain ⟨i, -, hi⟩ := Finset.not_subset.mp (fun h => hr (Finset.Subset.antisymm (Finset.subset_univ _) h))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])

private theorem prod_option_expansion {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (v : J → ℚ) (d : J → I → ℚ) (ω : Finset I) :
    (∏ l, (v l + ∑ i ∈ ω, d l i)) =
      ∑ pick : J → Option I,
        if (∀ l i, pick l = some i → i ∈ ω) then
          ∏ l, (pick l).elim (v l) (d l)
        else 0 := by
  classical
  let f (l : J) (i : Option I) : ℚ :=
    i.elim (v l) (fun i => if i ∈ ω then d l i else 0)
  have hf (l : J) : ∑ i, f l i = v l + ∑ i ∈ ω, d l i := by
    simp [Fintype.sum_option, f]
  simp_rw [← hf]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro pick _
  split_ifs with h
  · apply Finset.prod_congr rfl
    intro l _
    cases he : pick l with
    | none => rfl
    | some i =>
      change (if i ∈ ω then d l i else 0) = d l i
      exact ite_eq_left (h l i he)
  · push Not at h
    obtain ⟨l, i, he, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    simp [f, he, hi]

/-- At the full difference, every direction occurs once in the product of
equally many linear terms. This version allows a different linear term in each slot. -/
private theorem full_difference_product (n : ℕ) (v : Fin n → ℚ) (d : Fin n → Fin n → ℚ) :
    (∑ ω : Finset (Fin n), (-1 : ℚ) ^ (n - ω.card) * (∏ l, (v l + ∑ i ∈ ω, d l i))) =
      ∑ σ : Equiv.Perm (Fin n), ∏ l, d l (σ l) := by
  classical
  simp_rw [prod_option_expansion v d, Finset.mul_sum]
  rw [Finset.sum_comm]
  let req (f : Fin n → Option (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∃ l, f l = some i)
  have hreq (f : Fin n → Option (Fin n)) (ω : Finset (Fin n)) :
      (∀ l i, f l = some i → i ∈ ω) ↔ req f ⊆ ω := by
    simp only [req, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i ⟨l, hl⟩ => h l i hl, fun h l i hl => h ⟨l, hl⟩⟩
  have hsplit (p : Prop) [Decidable p] (a b : ℚ) :
      (if p then a * b else 0) = (if p then a else 0) * b := by split <;> simp
  simp_rw [hreq, mul_ite, mul_zero, hsplit, ← Finset.sum_mul]
  simp_rw [show ∀ f : Fin n → Option (Fin n),
    (∑ ω : Finset (Fin n), if req f ⊆ ω then (-1 : ℚ) ^ (n - ω.card) else 0) =
      if req f = Finset.univ then 1 else 0 by
      intro f
      simpa using signed_supersets (req f)]
  simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have eq_univ_iff (f : Fin n → Option (Fin n)) :
      req f = Finset.univ ↔ ∀ i, ∃ l, f l = some i := by
    simp [req, Finset.filter_eq_self]
  let toPick (σ : Equiv.Perm (Fin n)) : Fin n → Option (Fin n) := some ∘ σ
  symm
  refine Finset.sum_bij (fun σ _ => toPick σ) ?_ ?_ ?_ ?_
  · intro σ _
    simp [eq_univ_iff, toPick]
    exact σ.surjective
  · intro σ _ τ _ h
    apply Equiv.ext
    intro i
    exact Option.some.inj (show some (σ i) = some (τ i) from congrFun h i)
  · intro f hf
    have hs : ∀ i, ∃ l, f l = some i := (eq_univ_iff f).mp (Finset.mem_filter.mp hf).2
    choose g hg using hs
    have hgi : Function.Injective g := fun i j h => Option.some.inj ((hg i).symm.trans
      ((congrArg f h).trans (hg j)))
    have hgs := Finite.surjective_of_injective hgi
    let e := Equiv.ofBijective g ⟨hgi, hgs⟩
    refine ⟨e.symm, Finset.mem_univ _, ?_⟩
    funext l
    change some (e.symm l) = f l
    have h := hg (e.symm l)
    change f (e (e.symm l)) = _ at h
    simpa using h.symm
  · intro σ _
    rfl

private def splitOptionSet (I : Type*) [DecidableEq I] :
    (Finset I × Bool) ≃ Finset (Option I) where
  toFun p := if p.2 then p.1.insertNone else p.1.map Function.Embedding.some
  invFun s := (s.eraseNone, decide (none ∈ s))
  left_inv p := by rcases p with ⟨w, _ | _⟩ <;> simp
  right_inv s := by
    change (if decide (none ∈ s) then s.eraseNone.insertNone else
      s.eraseNone.map Function.Embedding.some) = s
    by_cases hs : none ∈ s
    · simp [hs, Finset.insert_eq_of_mem]
    · simp [hs, Finset.erase_eq_of_notMem]

/-- A full cube difference with the extra direction written as a two-term subtraction. -/
private theorem difference_with_extra (j : ℕ) (v w : Fin (j + 1) → ℚ)
    (u : Fin j → Fin (j + 1) → ℚ) :
    (∑ ω : Finset (Fin j), (-1 : ℚ) ^ (j - ω.card) *
      ((∏ l : Fin (j + 1), (v l + (∑ i ∈ ω, u i l) + w l)) - ∏ l, (v l + ∑ i ∈ ω, u i l))) =
      ∑ σ : Equiv.Perm (Fin (j + 1)), ∏ l, ((Fin.cons w u : Fin (j + 1) → Fin (j + 1) → ℚ) (σ l)) l := by
  classical
  let e := finSuccEquiv j
  let d (l : Fin (j + 1)) (i : Option (Fin j)) := i.elim (w l) (fun i => u i l)
  have he : ∀ (l i : Fin (j + 1)), d l (e i) = ((Fin.cons w u : Fin (j + 1) → Fin (j + 1) → ℚ) i) l := by
    intro l i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [e, d]
  have h := full_difference_product (j + 1) v (fun l i => d l (e i))
  have hreindex :
      (∑ ω : Finset (Fin (j + 1)), (-1 : ℚ) ^ (j + 1 - ω.card) *
        ∏ l, (v l + ∑ i ∈ ω, d l (e i))) =
      ∑ s : Finset (Option (Fin j)), (-1 : ℚ) ^ (j + 1 - s.card) *
        ∏ l, (v l + ∑ i ∈ s, d l i) := by
    simpa only [Equiv.finsetCongr_apply, Finset.card_map, Finset.sum_map,
      Equiv.toEmbedding_apply] using (e.finsetCongr.sum_comp (fun s =>
        (-1 : ℚ) ^ (j + 1 - s.card) * ∏ l, (v l + ∑ i ∈ s, d l i)))
  rw [hreindex] at h
  have hsplit := (splitOptionSet (Fin j)).sum_comp (fun s =>
    (-1 : ℚ) ^ (j + 1 - s.card) * ∏ l, (v l + ∑ i ∈ s, d l i))
  -- Convert the sum over subsets to the sum over each vertex and the extra flag.
  have hsplit' :
      (∑ p : Finset (Fin j) × Bool, (-1 : ℚ) ^ (j + 1 - ((splitOptionSet _ p).card)) *
        ∏ l, (v l + ∑ i ∈ splitOptionSet _ p, d l i)) =
      ∑ s : Finset (Option (Fin j)), (-1 : ℚ) ^ (j + 1 - s.card) *
        ∏ l, (v l + ∑ i ∈ s, d l i) := hsplit
  simp_rw [he] at h
  rw [← h, ← hsplit', Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  have hω : ω.card ≤ j := by simpa using ω.card_le_univ
  rw [Fintype.sum_bool]
  simp only [splitOptionSet, Equiv.coe_fn_mk, Bool.false_eq_true, ite_false, ite_true,
    Finset.card_map, Finset.card_insertNone, Finset.sum_map, Function.Embedding.some_apply, d,
    Option.elim_some, Nat.add_sub_add_right]
  have sum_insert (l : Fin (j + 1)) :
      (∑ i ∈ ω.insertNone, i.elim (w l) (fun i => u i l)) =
        w l + ∑ i ∈ ω, u i l := by
    simp [Finset.insertNone]
  simp_rw [sum_insert]
  have hsub : j + 1 - ω.card = (j - ω.card) + 1 := by omega
  rw [hsub, pow_succ]
  have hadd : (∏ l : Fin (j + 1), (v l + (w l + ∑ i ∈ ω, u i l))) =
      ∏ l : Fin (j + 1), (v l + (∑ i ∈ ω, u i l) + w l) :=
    Finset.prod_congr rfl (fun _ _ => by ring)
  rw [hadd]
  ring

private theorem tensor_head_tail {t r : ℕ} (H : Fin r → ℚ)
    (W : Fin t → Fin r → ℚ) (k : Fin (t + 1) → Fin r) :
    symmetrizedTensor (Fin.cons H W) k = H (k 0) * ∑ σ : Equiv.Perm (Fin t),
      ∏ l : Fin t, W (σ l) (k l.succ) := by
  unfold symmetrizedTensor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_succ]
  rfl

private theorem tensor_repeat_tail {t r : ℕ} (H W : Fin r → ℚ)
    (k : Fin (t + 1) → Fin r) :
    symmetrizedTensor (Fin.cons H (fun _ => W)) k =
      (t.factorial : ℚ) * (H (k 0) * ∏ l : Fin t, W (k l.succ)) := by
  rw [tensor_head_tail]
  simp [Fintype.card_perm]
  ring

/-- The mixed and cube differences retain each of the required tail directions. -/
theorem mixedTensor : mixedTensorStatement := by
  classical
  intro j h z y₀ y₀'
  funext k
  let Y := (coordForm (yIndex j)).slope
  let Y' := (coordForm (y'Index j)).slope
  let Z : Fin (freeDim j) → ℚ := fun k => base (fun l => if k = l then 1 else 0)
  let U (i : Fin j) := (coordForm (direction j i)).slope
  let S : ℚ := ((j + 1 : ℕ) : ℚ) + 1
  let m : ℚ := (j + 1).factorial
  let ε (ω : CubeVertex j) := (-1 : ℚ) ^ (j - ω.card)
  let Ytail (l : Fin (j + 1)) := Y (k l.succ)
  let Y'tail (l : Fin (j + 1)) := Y' (k l.succ)
  let Ut (i : Fin j) (l : Fin (j + 1)) := U i (k l.succ)
  let ZY (l : Fin (j + 1)) := Z (k l.succ) - Ytail l
  let ZY' (l : Fin (j + 1)) := Z (k l.succ) - Y'tail l
  have hY := difference_with_extra j ZY (fun l => -Y'tail l) Ut
  have hY' := difference_with_extra j ZY' (fun l => -Ytail l) Ut
  let D (v w : Fin (j + 1) → ℚ) (ω : CubeVertex j) : ℚ :=
    (∏ l : Fin (j + 1), (v l + (∑ i ∈ ω, Ut i l) + w l)) - ∏ l, (v l + ∑ i ∈ ω, Ut i l)
  have hf (ω : CubeVertex j) :
      (∑ a : Bool × Bool × Bool, (mixedFactor j h z y₀ y₀' (ω, a.1, a.2.1, a.2.2)).tensor k) =
      ε ω * (m * S) * (Y (k 0) * D ZY (fun l => -Y'tail l) ω -
        Y' (k 0) * D ZY' (fun l => -Ytail l) ω) := by
    have hp (a b : Bool) :
        ∏ l : Fin (j + 1),
            (Z (k l.succ) + ∑ i ∈ ω, Ut i l - (if a then 0 else Ytail l) -
              (if b then 0 else Y'tail l)) =
          ∏ l : Fin (j + 1),
            (Z (k l.succ) - (if a then 0 else Ytail l) + ∑ i ∈ ω, Ut i l +
              (- if b then 0 else Y'tail l)) :=
      Finset.prod_congr rfl (fun _ _ => by ring)
    have hp' (a b : Bool) :
        ∏ l : Fin (j + 1),
            (Z (k l.succ) + ∑ i ∈ ω, Ut i l - (if a then 0 else Ytail l) -
              (if b then 0 else Y'tail l)) =
          ∏ l : Fin (j + 1),
            (Z (k l.succ) - (if b then 0 else Y'tail l) + ∑ i ∈ ω, Ut i l +
              (- if a then 0 else Ytail l)) :=
      Finset.prod_congr rfl (fun _ _ => by ring)
    have hFF := hp false false
    have hFF' := hp' false false
    have hFT := hp false true
    have hTF := hp' true false
    simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero, neg_zero, add_zero] at hFF hFF' hFT hTF
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, mixedFactor, Factor.tensor,
      Factor.sign, Kind.multiplier, Factor.slopes, Matrix.cons_val_zero, Matrix.cons_val_one,
      tensor_repeat_tail, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply, Pi.add_apply]
    change _ = ε ω * (m * S) * _
    by_cases hpω : Even (j - ω.card)
    · have he : ε ω = 1 := hpω.neg_one_pow
      simp only [hpω, decide_true, Bool.not_true, Bool.xor_false, Bool.xor_true,
        Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Pi.zero_apply, zero_mul,
        mul_zero, zero_add, add_zero, he, one_mul, D, ZY, ZY', Ytail, Y'tail, Ut, sub_zero]
      rw [← hFF, ← hFF', ← hFT, ← hTF]
      dsimp only [m, S, Y, Y', Z, Ut, Ytail, Y'tail, U]
      ring
    · have he : ε ω = -1 := (Nat.not_even_iff_odd.mp hpω).neg_one_pow
      simp only [hpω, decide_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
        Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Pi.zero_apply, zero_mul,
        mul_zero, zero_add, add_zero, he, one_mul, D, ZY, ZY', Ytail, Y'tail, Ut, sub_zero]
      rw [← hFF, ← hFF', ← hFT, ← hTF]
      dsimp only [m, S, Y, Y', Z, Ut, Ytail, Y'tail, U]
      ring
  have hflip (v : Fin (j + 1) → ℚ) :
      (∑ σ : Equiv.Perm (Fin (j + 1)), ∏ l,
        ((Fin.cons (fun l => -v l) Ut : Fin (j + 1) → Fin (j + 1) → ℚ) (σ l)) l) =
      -(∑ σ : Equiv.Perm (Fin (j + 1)), ∏ l,
        ((Fin.cons v Ut : Fin (j + 1) → Fin (j + 1) → ℚ) (σ l)) l) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ.symm 0)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ.symm 0))]
    have h0 : σ (σ.symm 0) = 0 := σ.apply_symm_apply 0
    rw [h0]
    simp only [Fin.cons_zero, neg_mul]
    apply congrArg (fun q : ℚ => -(v (σ.symm 0) * q))
    apply Finset.prod_congr rfl
    intro i hi
    have hne : σ i ≠ 0 := fun hi0 => (Finset.mem_erase.mp hi).1 (σ.injective (hi0.trans h0.symm))
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hne
    simp [← hl]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [hf]
  have hcollect : (∑ ω : CubeVertex j, ε ω * (m * S) *
      (Y (k 0) * D ZY (fun l => -Y'tail l) ω - Y' (k 0) * D ZY' (fun l => -Ytail l) ω)) =
      (m * S) * (Y (k 0) * (∑ ω : CubeVertex j, ε ω * D ZY (fun l => -Y'tail l) ω) -
          Y' (k 0) * (∑ ω : CubeVertex j, ε ω * D ZY' (fun l => -Ytail l) ω)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  rw [hcollect, show (∑ ω : CubeVertex j, ε ω * D ZY (fun l => -Y'tail l) ω) = _ from hY,
    show (∑ ω : CubeVertex j, ε ω * D ZY' (fun l => -Ytail l) ω) = _ from hY', hflip, hflip]
  have hpol (swap : Bool) : (polarizedFactor j swap).slopes =
      Fin.cons (if swap then Y' else Y) (Fin.cons (if swap then Y else Y') U) := by
    funext i
    cases swap <;> refine Fin.cases rfl (fun l => ?_) i <;>
      exact Fin.cases rfl (fun _ => rfl) l
  have htensor (swap : Bool) : (polarizedFactor j swap).tensor k =
      S * ((if swap then Y' else Y) (k 0) * ∑ σ : Equiv.Perm (Fin (j + 1)), ∏ l,
        ((Fin.cons (if swap then Y else Y') U : Fin (j + 1) → Fin (freeDim j) → ℚ) (σ l)) (k l.succ)) := by
    change (1 * S) * symmetrizedTensor (polarizedFactor j swap).slopes k = _
    rw [one_mul, hpol, tensor_head_tail]
  rw [htensor true, htensor false]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have htail (V : Fin (freeDim j) → ℚ) (i l : Fin (j + 1)) :
      ((Fin.cons (fun l => V (k l.succ)) Ut : Fin (j + 1) → Fin (j + 1) → ℚ) i) l =
        ((Fin.cons V U : Fin (j + 1) → Fin (freeDim j) → ℚ) i) (k l.succ) := by
    exact Fin.cases rfl (fun _ => rfl) i
  simp_rw [Ytail, Y'tail, htail]
  change _ = m * (S * (Y' (k 0) * _) - S * (Y (k 0) * _))
  ring

private def linearEval {r : ℕ} (v : Fin r → ℚ) (x : Fin r → ℝ) : ℝ :=
  ∑ i, (v i : ℝ) * x i

private theorem affine_eval_eq {r : ℕ} (L : AffineForm r) (x : Fin r → ℝ) :
    L.eval x = L.offset + linearEval L.slope x := rfl

private theorem linearEval_zero {r : ℕ} (x : Fin r → ℝ) :
    linearEval (0 : Fin r → ℚ) x = 0 := by simp [linearEval]

private theorem linearEval_sub {r : ℕ} (v w : Fin r → ℚ) (x : Fin r → ℝ) :
    linearEval (v - w) x = linearEval v x - linearEval w x := by
  simp [linearEval, sub_mul, Finset.sum_sub_distrib]

private theorem linearEval_add {r : ℕ} (v w : Fin r → ℚ) (x : Fin r → ℝ) :
    linearEval (v + w) x = linearEval v x + linearEval w x := by
  simp [linearEval, add_mul, Finset.sum_add_distrib]

private theorem linearEval_sum {r : ℕ} {I : Type*} (v : I → Fin r → ℚ)
    (S : Finset I) (x : Fin r → ℝ) :
    linearEval (∑ i ∈ S, v i) x = ∑ i ∈ S, linearEval (v i) x := by
  simp only [linearEval, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem linearEval_coord {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    linearEval (coordForm i).slope x = x i := by
  simpa only [coordForm, AffineForm.eval, zero_add, linearEval] using coordForm_eval i x

private theorem linearEval_base (j : ℕ) (x : Fin (freeDim j) → ℝ) :
    linearEval (fun k => base (fun l => if k = l then 1 else 0)) x = base x := by
  by_cases hj : j = 0
  · simp [base, hj, linearEval]
  · simp [base, hj, linearEval, apply_ite (fun q : ℚ => (q : ℝ)), ite_mul]

private theorem linearEval_if {r : ℕ} (flag : Bool) (v : Fin r → ℚ) (x : Fin r → ℝ) :
    linearEval (if flag then 0 else v) x = if flag then 0 else linearEval v x := by
  cases flag <;> simp [linearEval]

private def scalarCoord {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (h z y₀ y₀' : ℤ) (i : ScalarIndex j) :
    Fin (P.coordCount (mixedFactor j h z y₀ y₀' i).kind) := by
  rcases i with ⟨ω, a, b, swap⟩
  change Fin 1
  exact 0

private theorem mixedFactor_eval {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (h z y₀ y₀' : ℤ) (x : Fin (freeDim j) → ℤ)
    (ω : CubeVertex j) (a b swap : Bool) :
    let y := if a then y₀ else x (yIndex j)
    let y' := if b then y₀' else x (y'Index j)
    let n := CubeSpec.position (base x) (fun i => x (direction j i)) ω
    P.eval (mixedFactor j h z y₀ y₀' (ω, a, b, swap)) (scalarCoord P h z y₀ y₀' (ω, a, b, swap))
        (fun i => (x i : ℝ)) =
      withConj (Bool.xor (Bool.xor a b) (Bool.xor swap (!decide (Even (j - ω.card)))))
        (φ.eval ![((h + if swap then y' else y : ℤ) : ℝ), ((n + z - y - y' : ℤ) : ℝ)]) := by
  dsimp only
  change withConj _ (φ.eval _) = withConj _ (φ.eval _)
  congr 2
  funext i
  have hcastBase : ((base x : ℤ) : ℝ) = base (fun i => (x i : ℝ)) := by
    by_cases hj : j = 0 <;> simp [base, hj]
  fin_cases i
  · cases a <;> cases b <;> cases swap <;>
      simp [affine_eval_eq, linearEval_coord, linearEval_zero]
  · change (z : ℝ) - (if a then (y₀ : ℝ) else 0) - (if b then (y₀' : ℝ) else 0) +
      linearEval ((fun k => base (fun l => if k = l then 1 else 0)) +
        (∑ i ∈ ω, (coordForm (direction j i)).slope) -
        (if a then 0 else (coordForm (yIndex j)).slope) -
        (if b then 0 else (coordForm (y'Index j)).slope)) (fun i => (x i : ℝ)) = _
    simp only [linearEval_sub, linearEval_add, linearEval_sum, linearEval_if, linearEval_base,
      linearEval_coord]
    unfold CubeSpec.position
    push_cast
    rw [hcastBase]
    cases a <;> cases b <;> simp <;> ring

private theorem mixedValue_eq_factor_product {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (h z y₀ y₀' : ℤ) (x : Fin (freeDim j) → ℤ) :
    mixedValue j (fun h n => φ.eval ![(h : ℝ), (n : ℝ)]) h z y₀ y₀' x =
      ∏ i : ScalarIndex j, P.eval (mixedFactor j h z y₀ y₀' i) (scalarCoord P h z y₀ y₀' i)
        (fun i => (x i : ℝ)) := by
  unfold mixedValue InvMixedDataSpec.mixedCubeProduct
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro ω _
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, mixedFactor_eval,
    InvMixedDataSpec.mixedDifference, InvMixedDataSpec.mixedPhase]
  by_cases he : Even (j - ω.card) <;>
    simp [he, withConj, conjugate, star_mul] <;> ring

private def packPositive (j : ℕ) (hj : j ≠ 0) :
    ((ℤ × ℤ) × ℤ × (Fin j → ℤ)) ≃ (Fin (freeDim j) → ℤ) where
  toFun x i := (@Fin.cons (j + 2) (fun _ => ℤ) x.1.1 (Fin.cons x.1.2 (Fin.cons x.2.1 x.2.2)))
    ((finCongr (by simp [freeDim, hj] : freeDim j = j + 3)) i)
  invFun x := ((x (yIndex j), x (y'Index j)), base x, fun i => x (direction j i))
  left_inv := by
    rintro ⟨⟨y, y'⟩, n, u⟩
    have h (i : Fin j) : (finCongr (by simp [freeDim, hj] : freeDim j = j + 3))
        (direction j i) = i.succ.succ.succ := by apply Fin.ext; rfl
    simp only [base, dite_eq_right hj]
    have hy : (finCongr (by simp [freeDim, hj] : freeDim j = j + 3)) (yIndex j) = 0 := by
      apply Fin.ext; rfl
    have hy' : (finCongr (by simp [freeDim, hj] : freeDim j = j + 3)) (y'Index j) = 1 := by
      apply Fin.ext; rfl
    have hn : (finCongr (by simp [freeDim, hj] : freeDim j = j + 3))
        ⟨2, by simp [freeDim, hj]⟩ = 2 := by apply Fin.ext; rfl
    simp [hy, hy', hn, h]
    change @Fin.cons (j + 2) (fun _ => ℤ) y (Fin.cons y' (Fin.cons n u)) (Fin.succ (Fin.succ 0)) = n
    rfl
  right_inv := by
    intro x
    funext i
    let e := finCongr (show freeDim j = j + 3 by simp [freeDim, hj])
    obtain ⟨l, rfl⟩ := e.symm.surjective i
    change @Fin.cons (j + 2) (fun _ => ℤ) (x (yIndex j)) (Fin.cons (x (y'Index j))
      (Fin.cons (base x) (fun i => x (direction j i)))) (e (e.symm l)) = x (e.symm l)
    rw [Equiv.apply_symm_apply]
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) l) l
    · rfl
    · rfl
    · simp only [base, dite_eq_right hj]
      rfl
    · rfl

private theorem mixedDegreeOneMean_eq (N : ℕ) (f : ℤ → ℤ → ℂ) (z y₀ y₀' : ℤ) :
    InvMixedDataSpec.mixedDegreeOneMean N f z y₀ y₀' =
      finiteAverage (mixedDomain 0 N) (mixedValue 0 f 0 z y₀ y₀') := by
  classical
  unfold InvMixedDataSpec.mixedDegreeOneMean finiteAverage
  apply Finset.expect_equiv (finTwoArrowEquiv ℤ).symm
  · rintro ⟨a, b⟩
    change (a, b) ∈ Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ) ↔
      (finTwoArrowEquiv ℤ).symm (a, b) ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.Icc 1 (N : ℤ))
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    constructor
    · intro h i
      fin_cases i
      · exact h.1
      · exact h.2
    · exact fun h => ⟨h 0, h 1⟩
  · rintro ⟨a, b⟩ _
    have hw : (Finset.univ : Finset (CubeVertex 0)) = {∅} := by
      ext ω
      have hω : ω = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i => Fin.elim0 i)
      rw [hω]
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton_self _)
    unfold mixedValue InvMixedDataSpec.mixedCubeProduct
    rw [hw, Finset.prod_singleton]
    rfl

private theorem mixedCubeMean_eq {j : ℕ} (hj : j ≠ 0) (N : ℕ)
    (f : ℤ → ℤ → ℂ) (h z y₀ y₀' : ℤ) :
    InvMixedDataSpec.mixedCubeMean j N f h z y₀ y₀' =
      finiteAverage (mixedDomain j N) (mixedValue j f h z y₀ y₀') := by
  classical
  unfold InvMixedDataSpec.mixedCubeMean finiteAverage
  symm
  apply Finset.expect_equiv (packPositive j hj).symm
  · intro x
    simp only [mixedDomain, hj, ↓reduceIte, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_product, Finset.mem_Icc]
    simp only [packPositive, Equiv.symm_mk, Equiv.coe_fn_mk]
    change ((∀ i, -(N : ℤ) ≤ x i ∧ x i ≤ (N : ℤ)) ∧ _) ↔
      ((-(N : ℤ) ≤ x (yIndex j) ∧ x (yIndex j) ≤ (N : ℤ)) ∧
        (-(N : ℤ) ≤ x (y'Index j) ∧ x (y'Index j) ≤ (N : ℤ))) ∧
      (base x, fun i => x (direction j i)) ∈ CubeSpec.intervalCubes j ⟨0, (N : ℝ)⟩
    rw [Cube.mem_intervalCubes]
    refine ⟨fun ⟨h₁, h₂⟩ => ⟨⟨h₁ _, h₁ _⟩, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨?_, h₂⟩⟩
    have hc (ω : CubeVertex j) : 0 < CubeSpec.position (base x) (fun i => x (direction j i)) ω ∧
        CubeSpec.position (base x) (fun i => x (direction j i)) ω ≤ (N : ℤ) := by
      simpa [ShortInterval.integers] using h₂ ω
    have hn : 0 < base x ∧ base x ≤ (N : ℤ) := by simpa [CubeSpec.position] using hc ∅
    have hu (i : Fin j) : -(N : ℤ) ≤ x (direction j i) ∧ x (direction j i) ≤ (N : ℤ) := by
      have hh := hc {i}
      simp only [CubeSpec.position, Finset.sum_singleton] at hh
      omega
    let e := finCongr (show freeDim j = j + 3 by simp [freeDim, hj])
    intro i
    obtain ⟨l, rfl⟩ := e.symm.surjective i
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) l) l
    · exact h₁.1
    · exact h₁.2
    · have hh : x (e.symm (Fin.succ (Fin.succ 0))) = base x := by
        simp only [base, dite_eq_right hj]
        rfl
      rw [hh]
      omega
    · exact hu l
  · intro x _
    rfl

private abbrev CorrectionIndex (j : ℕ) := Fin (j + 1).factorial × Bool

private def correctionFactor (j : ℕ) (swap : Bool) : Factor (j + 1) (freeDim j) :=
  ⟨.polarized, swap, polarizedForms j swap⟩

private def combinedFactors (j : ℕ) (h z y₀ y₀' : ℤ) :
    ScalarIndex j ⊕ CorrectionIndex j → Factor (j + 1) (freeDim j) :=
  Sum.elim (mixedFactor j h z y₀ y₀') (fun i => correctionFactor j i.2)

private theorem correction_tensor (j : ℕ) (swap : Bool) :
    (correctionFactor j swap).tensor =
      if swap then -(polarizedFactor j swap).tensor else (polarizedFactor j swap).tensor := by
  cases swap <;> simp [correctionFactor, polarizedFactor, Factor.tensor, Factor.sign, Factor.slopes]

private theorem combined_tensor (j : ℕ) (h z y₀ y₀' : ℤ) :
    (∑ i, (combinedFactors j h z y₀ y₀' i).tensor) = 0 := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [combinedFactors, Sum.elim_inl, Sum.elim_inr]
  rw [show _ from mixedTensor j h z y₀ y₀']
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, correction_tensor, Bool.false_eq_true,
    ite_false, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  rw [show -(polarizedFactor j true).tensor + (polarizedFactor j false).tensor =
    -((polarizedFactor j true).tensor - (polarizedFactor j false).tensor) by abel]
  rw [← smul_add, add_neg_cancel, smul_zero]

private theorem direction_sum_slope (j : ℕ) (ω : CubeVertex j) (l : Fin (freeDim j)) :
    (∑ i ∈ ω, (coordForm (direction j i)).slope) l = if l ∈ ω.image (direction j) then 1 else 0 := by
  classical
  simp only [Finset.sum_apply, coordForm]
  rw [← Finset.sum_image (direction_injective j).injOn (f := fun i => if l = i then (1 : ℚ) else 0)]
  simp

private theorem mixed_base_slope_bound (j : ℕ) (ω : CubeVertex j) (a b : Bool)
    (l : Fin (freeDim j)) :
    let Z : Fin (freeDim j) → ℚ := fun k => base (fun l => if k = l then 1 else 0)
    let U := ∑ i ∈ ω, (coordForm (direction j i)).slope
    let Y := (coordForm (yIndex j)).slope
    let Y' := (coordForm (y'Index j)).slope
    let w := (Z + U - (if a then 0 else Y) - (if b then 0 else Y')) l
    w = 0 ∨ w = 1 ∨ w = -1 := by
  classical
  have hne i : direction j i ≠ yIndex j ∧ direction j i ≠ y'Index j := by
    constructor <;> intro h
    · have hh := congrArg Fin.val h
      change i.val + 3 = 0 at hh
      omega
    · have hh := congrArg Fin.val h
      change i.val + 3 = 1 at hh
      omega
  have hY : yIndex j ≠ y'Index j := by
    intro h
    have hh := congrArg Fin.val h
    change (0 : ℕ) = 1 at hh
    omega
  have hUy : yIndex j ∉ ω.image (direction j) := by
    simpa using fun i (_ : i ∈ ω) => (hne i).1
  have hUy' : y'Index j ∉ ω.image (direction j) := by
    simpa using fun i (_ : i ∈ ω) => (hne i).2
  dsimp only
  simp only [Pi.add_apply, Pi.sub_apply, direction_sum_slope]
  by_cases hj : j = 0
  · simp only [base, hj, ↓reduceDIte]
    have hw : ω.image (direction j) = ∅ := by
      subst j
      ext i
      simp
    rw [hw]
    cases a <;> cases b <;> by_cases h : l = yIndex j <;> by_cases h' : l = y'Index j <;>
      simp_all [coordForm]
  · let p : Fin (freeDim j) := ⟨2, by simp [freeDim, hj]⟩
    have hpY : p ≠ yIndex j := by
      intro h
      have hh := congrArg Fin.val h
      change (2 : ℕ) = 0 at hh
      omega
    have hpY' : p ≠ y'Index j := by
      intro h
      have hh := congrArg Fin.val h
      change (2 : ℕ) = 1 at hh
      omega
    have hpU : p ∉ ω.image (direction j) := by
      intro hp
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hp
      have hh := congrArg Fin.val he
      change i.val + 3 = 2 at hh
      omega
    simp only [base, dite_eq_right hj]
    change (((if l = p then 1 else 0) + _ - _) - _) = _ ∨ _ = _ ∨ _ = _
    by_cases hp : l = p
    · subst l
      dsimp only [p] at *
      cases a <;> cases b <;> simp [coordForm, hpY, hpY', hpU]
    · by_cases hy : l = yIndex j
      · subst l
        dsimp only [p] at *
        cases a <;> cases b <;> simp [coordForm, hY, hpY.symm, hUy]
      · by_cases hy' : l = y'Index j
        · subst l
          dsimp only [p] at *
          cases a <;> cases b <;> simp [coordForm, hY.symm, hpY'.symm, hUy']
        · have hp' : l ≠ (⟨2, by simp [freeDim, hj]⟩ : Fin (freeDim j)) := hp
          by_cases hu : l ∈ ω.image (direction j) <;> cases a <;> cases b <;>
            simp [coordForm, hy, hy', hu, hp, hp']

set_option maxHeartbeats 1000000 in
private theorem combined_bounded (j : ℕ) (h z y₀ y₀' : ℤ) {A : ℝ} (hA : 2 ≤ A) (c : ℕ) :
    ∀ i, (combinedFactors j h z y₀ y₀' i).Bounded A c := by
  have hQ : 1 ≤ Q A c := Real.one_le_exp (by unfold power; positivity)
  have hb (q : ℚ) (hq : q = 0 ∨ q = 1 ∨ q = -1) : (rationalHeight q : ℝ) ≤ Q A c := by
    rcases hq with rfl | rfl | rfl <;> simpa [rationalHeight] using hQ
  have hcoord (i l : Fin (freeDim j)) : (rationalHeight ((coordForm i).slope l) : ℝ) ≤ Q A c := by
    change (rationalHeight (if l = i then 1 else 0) : ℝ) ≤ Q A c
    split <;> apply hb <;> simp
  intro i
  cases i with
  | inl a =>
    rcases a with ⟨ω, a, b, swap⟩
    change ∀ (k : Fin 2) (l : Fin (freeDim j)), _
    intro k l
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => Fin.elim0 i) k) k
    · cases a <;> cases b <;> cases swap <;>
        simp only [combinedFactors, Sum.elim_inl, mixedFactor, Bool.false_eq_true, ite_false, ite_true,
          Matrix.cons_val_zero, Pi.zero_apply] <;>
        first | exact hcoord _ _ | exact hb 0 (Or.inl rfl)
    · exact hb _ (mixed_base_slope_bound j ω a b l)
  | inr a =>
    rcases a with ⟨i, swap⟩
    intro k l
    change (rationalHeight ((polarizedForms j swap k).slope l) : ℝ) ≤ Q A c
    refine Fin.cases (hcoord _ _) (fun k => Fin.cases (hcoord _ _) (fun i => hcoord _ _) k) k

private abbrev CoordPairs (m t : ℕ) :=
  (Fin t.factorial → Fin m) × (Fin t.factorial → Fin m)

private def polarizedValue {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (a : CoordPairs P.m (j + 1)) (x : Fin (freeDim j) → ℝ) : ℂ :=
  polarizedObservable P a.1 a.2
    (QuotientGroup.mk (P.trajectory.eval (fun i => (polarizedForms j true i).eval x)))
    (QuotientGroup.mk (P.trajectory.eval (fun i => (polarizedForms j false i).eval x)))

private def correctionCoord {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (h z y₀ y₀' : ℤ) (a : CoordPairs P.m (j + 1))
    (i : ScalarIndex j ⊕ CorrectionIndex j) : Fin (P.coordCount (combinedFactors j h z y₀ y₀' i).kind) :=
  match i with
  | .inl i => scalarCoord P h z y₀ y₀' i
  | .inr i => if i.2 then a.1 i.1 else a.2 i.1

set_option maxHeartbeats 2000000 in
private theorem correction_product {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (h z y₀ y₀' : ℤ) (a : CoordPairs P.m (j + 1))
    (x : Fin (freeDim j) → ℤ) :
    (∏ i, P.eval (combinedFactors j h z y₀ y₀' i) (correctionCoord P h z y₀ y₀' a i)
       (fun i => (x i : ℝ))) =
      mixedValue j (fun h n => φ.eval ![(h : ℝ), (n : ℝ)]) h z y₀ y₀' x *
        conjugate (polarizedValue P a (fun i => (x i : ℝ))) := by
  classical
  rw [Fintype.prod_sum_type]
  simp only [combinedFactors, Sum.elim_inl, Sum.elim_inr, correctionCoord]
  rw [← mixedValue_eq_factor_product P]
  congr 1
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, correctionFactor, PolarizedTests.eval,
    Bool.false_eq_true, ite_false, ite_true, withConj, polarizedValue, polarizedObservable,
    conjugate, star_mul, star_star, Finset.prod_mul_distrib, star_prod, ite_true, ite_false]
  simp [mul_comm]

private theorem scalar_product_bound {G : NilpotentLieGroup.{a,b}} {j k d c cP : ℕ}
    {L : Filtration G (inputDegree (j + 1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ} {A : ℝ}
    (B : AdaptedIntegralBasis M d) (hφ : φ.IsControlled B A c)
    (P : PolarizedTests φ η A cP) (h z y₀ y₀' : ℤ) (x : Fin (freeDim j) → ℤ) :
    ‖mixedValue j (fun h n => φ.eval ![(h : ℝ), (n : ℝ)]) h z y₀ y₀' x‖ ≤
      Q A c ^ Fintype.card (ScalarIndex j) := by
  classical
  rw [mixedValue_eq_factor_product P, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  -- Use the bound of the scalar observable before evaluating it.
  have hsup (x : Fin 2 → ℝ) : ‖φ.eval x‖ ≤ Q A c := by
    obtain ⟨s, lip, _, hlip, hsl, hs, _⟩ := hφ.2
    exact (hs _).trans (by linarith)
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rcases i with ⟨ω, l, r, swap⟩
  rw [mixedFactor_eval]
  unfold withConj
  split
  · simpa [conjugate] using hsup _
  · exact hsup _

private theorem observable_mono {G : NilpotentLieGroup.{a,b}} {k d c C : ℕ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d} {A : ℝ} {F : M.Quotient → ℂ}
    (hA : 2 ≤ A) (hc : c ≤ C) (h : ControlledObservable B A c F) :
    ControlledObservable B A C F := by
  obtain ⟨s, l, hs, hl, hsl, hf, hf'⟩ := h
  exact ⟨s, l, hs, hl, hsl.trans (Q_mono hA hc), hf, hf'⟩

/-- The phase of the factorial product comes from the top-tag character. -/
theorem productFrequency : productFrequencyStatement.{a,b} :=
  InvObstructionCharacters.taggedProductFrequency

open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

/-- The ambient nilpotency bound can always be supplied by the ordinary
filtration degree of the given nilmanifold. -/
private theorem ambientLowerCentral {G : NilpotentLieGroup.{a,b}} {k : ℕ} (M : FilteredNilmanifold G k) :
    G.lowerCentral (k + 1) = ⊥ := by
  obtain ⟨F, _⟩ := Bch.logarithmFiltration G k M.toFilteredLieGroup
  exact lowerCentral_eq_bot F

set_option maxHeartbeats 3500000 in
private theorem selectComponent (j k c cp ce : ℕ) :
    ∃ C D : ℕ, ∀ {G : NilpotentLieGroup.{a,b}} {d : ℕ}
      (M : FilteredNilmanifold G k) (B : AdaptedIntegralBasis M d)
      (L : Filtration G (inputDegree (j + 1))) (A : ℝ) (N : ℕ) (φ : ScalarTest L M)
      (η : L.layer (inputTop (j + 1)) →ₗ[ℝ] ℝ) (P : PolarizedTests φ η A cp),
      2 ≤ A → LongEnough A D N → φ.IsControlled B A c → InverseCancellation P ce →
      InvMixedDataSpec.HasLargeMixedMean (j + 1)
        (castScalarTest (inputDegree_eq_tupleDegreeSet (j + 1)) φ) A c N →
      ∃ (h z y₀ y₀' : ℤ) (v : Fin (freeDim j) → ℤ) (m : ℕ) (coord : CoordPairs P.m (j+1))
        (R : NilpotentLieGroup.{0,0}) (e : ℕ) (Y : FilteredNilmanifold R (j+2))
        (E : AdaptedIntegralBasis Y e)
        (LR : Filtration R (GradedSpec.totalDegreeSet (freeDim j) (j+1)))
        (q : ScalarTest LR Y),
        (if j = 0 then h = 0 ∧ y₀ ∈ Finset.Icc 1 (N : ℤ) ∧ y₀' ∈ Finset.Icc 1 (N : ℤ)
          else h ∈ Finset.Icc 1 (N : ℤ) ∧ y₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
            y₀' ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) ∧
        |z| ≤ 3 * (N : ℤ) ∧
        LargeMean A c (finiteAverage (mixedDomain j N)
          (mixedValue j (fun h n => φ.eval ![(h : ℝ), (n : ℝ)]) h z y₀ y₀')) ∧
        (N : ℝ) / Q A C ≤ m ∧ (∀ i, |v i| ≤ (N : ℤ)) ∧
        integerBox v m ⊆ mixedDomain j N ∧
        LargeMean A C (finiteAverage (integerBox v m)
          (mixedValue j (fun h n => φ.eval ![(h : ℝ), (n : ℝ)]) h z y₀ y₀')) ∧
        q.IsControlled E A ce ∧
        (∀ x : Fin (freeDim j) → ℤ,
          let x' := fun i => (x i : ℝ)
          q.eval x' = mixedValue j (fun h n => φ.eval ![(h : ℝ), (n : ℝ)]) h z y₀ y₀' x *
            conjugate (polarizedValue P coord x')) ∧
        LargeMean A C (finiteAverage (integerBox v m) (fun x =>
          let x' := fun i => (x i : ℝ)
          polarizedValue P coord x' * q.eval x')) := by
  classical
  let r := freeDim j
  let t := j + 1
  let I := ScalarIndex j ⊕ CorrectionIndex j
  let cB := c + (1 + Fintype.card (ScalarIndex j))
  obtain ⟨Cbox, D, findBox⟩ := interiorBox j cB
  let Ccount := cp + (1 + 2 * t.factorial)
  let C := max Cbox (max cp Ccount) + (1 + 2)
  have hCB : Cbox ≤ C := (le_max_left _ _).trans (Nat.le_add_right _ _)
  refine ⟨C, D, ?_⟩
  intro G d M B L A N φ η P hA hN hφ hcancel hs
  let f : ℤ → ℤ → ℂ := fun h n => φ.eval ![(h : ℝ), (n : ℝ)]
  have hEvalCast : InvMixedDataSpec.integerEval
      (castScalarTest (inputDegree_eq_tupleDegreeSet (j + 1)) φ) = f := by
    funext h n
    exact castScalarTest_eval _ _ _
  unfold InvMixedDataSpec.HasLargeMixedMean at hs
  rw [hEvalCast, Nat.add_sub_cancel] at hs
  have hr : r ≤ t + 2 := by dsimp [r, t, freeDim]; split <;> omega
  have hn : Fintype.card I ≤ 8 * 2 ^ (t - 1) + 2 * t.factorial + (3 + 2 * t + 2 ^ (t + 1)) := by
    dsimp [I, t, ScalarIndex, CorrectionIndex]
    simp [Fintype.card_sum, Fintype.card_prod, CubeVertex, mul_comm]
  have cancel := hcancel r hr (Fintype.card I) hn
  obtain ⟨h, z, y₀, y₀', hpar, hz, hMean⟩ :
      ∃ h z y₀ y₀' : ℤ,
        (if j = 0 then h = 0 ∧ y₀ ∈ Finset.Icc 1 (N : ℤ) ∧ y₀' ∈ Finset.Icc 1 (N : ℤ)
          else h ∈ Finset.Icc 1 (N : ℤ) ∧ y₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
            y₀' ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) ∧
        |z| ≤ 3 * (N : ℤ) ∧
        LargeMean A c (finiteAverage (mixedDomain j N) (mixedValue j f h z y₀ y₀')) := by
    rcases hs with ⟨hj, z, y₀, y₀', hz, hy₀, hy₀', hm⟩ | ⟨hj, h, z, y₀, y₀', hh, hz, hy₀, hy₀', hm⟩
    · have hzj : j = 0 := by omega
      subst j
      exact ⟨0, z, y₀, y₀', by simp [hy₀, hy₀'], hz,
        (mixedDegreeOneMean_eq N f z y₀ y₀') ▸ hm⟩
    · exact ⟨h, z, y₀, y₀', by simp [show j ≠ 0 by omega, hh, hy₀, hy₀'], hz,
        (mixedCubeMean_eq (show j ≠ 0 by omega) N f h z y₀ y₀') ▸ hm⟩
  let aMixed := mixedValue j f h z y₀ y₀'
  have hsize x : ‖aMixed x‖ ≤ Q A cB := by
    refine (scalar_product_bound B hφ P h z y₀ y₀' x).trans ?_
    simpa only [Nat.cast_one, one_mul] using Q_absorbs hA c 1 (Fintype.card (ScalarIndex j))
  obtain ⟨v, m, hSide, hOffset, hSubset, hBox⟩ := findBox A N aMixed hA hN
    (fun x _ => hsize x) ((one_div_le_one_div_of_le (Q_pos A c) (Q_mono hA (Nat.le_add_right _ _))).trans hMean)
  let F := combinedFactors j h z y₀ y₀'
  obtain ⟨R, d', Y, E, LR, q, obs, hLR, hObs, hEval⟩ :=
    cancellation_family F cancel (combined_bounded j h z y₀ y₀' hA 0) (combined_tensor j h z y₀ y₀')
  let component (a : CoordPairs P.m t) (x : Fin r → ℤ) : ℂ :=
    polarizedValue P a (fun i => (x i : ℝ)) *
      obs (correctionCoord P h z y₀ y₀' a) (QuotientGroup.mk (q.eval (fun i => (x i : ℝ))))
  have hExpected (a : CoordPairs P.m t) (x : Fin r → ℤ) :
      obs (correctionCoord P h z y₀ y₀' a) (QuotientGroup.mk (q.eval (fun i => (x i : ℝ)))) =
        aMixed x * conjugate (polarizedValue P a (fun i => (x i : ℝ))) :=
    (hEval (correctionCoord P h z y₀ y₀' a) _).symm.trans (correction_product P h z y₀ y₀' a x)
  have hsummed (x : Fin r → ℤ) : (∑ a, component a x) = aMixed x := by
    simp only [component, hExpected]
    exact insert_coordinate_pair P _ _ _
  have hsumMean : finiteAverage (integerBox v m) (fun x => ∑ a, component a x) =
      finiteAverage (integerBox v m) aMixed :=
    congrArg (finiteAverage (integerBox v m)) (funext hsummed)
  obtain ⟨coord, hcoord⟩ := exists_large_component (integerBox v m) component
    (show 0 < precision A Cbox from one_div_pos.mpr (Q_pos _ _)) (hsumMean.symm ▸ hBox)
  have hCt : (Fintype.card (CoordPairs P.m t) : ℝ) ≤ Q A Ccount := by
    have hh : (P.m : ℝ) ≤ Q A cp := P.controlled_χ.1
    calc
      _ = (P.m : ℝ) ^ (2 * t.factorial) := by
        simp [Fintype.card_prod, pow_add, two_mul]
      _ ≤ Q A cp ^ (2 * t.factorial) := pow_le_pow_left₀ (by positivity) hh _
      _ ≤ _ := by
        simpa only [Nat.cast_one, one_mul] using Q_absorbs hA cp 1 (2 * t.factorial)
  have hCt' : Q A Cbox * (Fintype.card (CoordPairs P.m t) : ℝ) ≤ Q A C := by
    let v := max Cbox (max cp Ccount)
    calc
      _ ≤ Q A v * Q A v := mul_le_mul (Q_mono hA (le_max_left _ _))
        (hCt.trans (Q_mono hA ((le_max_right _ _).trans (le_max_right _ _)))) (by positivity)
        (Q_pos A v).le
      _ ≤ _ := by simpa only [Nat.cast_one, one_mul, pow_two] using Q_absorbs hA v 1 2
  have hComp : LargeMean A C (finiteAverage (integerBox v m) (component coord)) := by
    unfold LargeMean precision at *
    apply (div_le_iff₀ (Q_pos A C)).mpr
    have h₁ := (div_le_iff₀ (Q_pos A Cbox)).mp hcoord
    have h₂ := mul_le_mul_of_nonneg_right hCt' (norm_nonneg (finiteAverage (integerBox v m) (component coord)))
    linarith only [h₁, h₂, show
      (Fintype.card (CoordPairs P.m t) : ℝ) * ‖finiteAverage (integerBox v m) (component coord)‖ * Q A Cbox =
        Q A Cbox * (Fintype.card (CoordPairs P.m t) : ℝ) * ‖finiteAverage (integerBox v m) (component coord)‖ by ring,
      show ‖finiteAverage (integerBox v m) (component coord)‖ * Q A C =
        Q A C * ‖finiteAverage (integerBox v m) (component coord)‖ by ring]
  let lower : ScalarTest LR Y := ⟨q, obs (correctionCoord P h z y₀ y₀' coord)⟩
  exact ⟨h, z, y₀, y₀', v, m, coord, R, d', Y, E, LR, lower, hpar, hz, hMean,
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Q_pos A Cbox) (Q_mono hA hCB)).trans hSide,
    hOffset, hSubset, (one_div_le_one_div_of_le (Q_pos A Cbox) (Q_mono hA hCB)).trans hBox,
    ⟨hLR, hObs _⟩, hExpected coord, hComp⟩

set_option maxHeartbeats 2000000 in
/-- Assemble the mixed-mean obstruction on the common three-factor model. -/
theorem obstruction : obstructionStatement.{a,b} := by
  classical
  intro j k c cp ce
  obtain ⟨Cbox, D, select⟩ := selectComponent.{a,b} j k c cp ce
  obtain ⟨cr, restrict⟩ :=
    InvMulti.restrictTotal.{0,0,0} (freeDim j) (j + 1) (j + 2) (j + 2) ce
  obtain ⟨Cchar, characters⟩ := InvObstructionCharacters.modelCharacters.{a,b} j cp cr
  let C := max Cbox (max (max cp cr + 2) Cchar)
  have hCbox : Cbox ≤ C := le_max_left _ _
  have hCmodel : max cp cr + 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCchar : Cchar ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, D, ?_⟩
  intro G d M B L A N φ η P hA hN hφ hCanc hMixed
  obtain ⟨h, z, y₀, y₀', v, m, coord, R, e, Y, E, LR, q, hpar, hz, hm,
    hside, hoff, hsubset, hbox, hq, hval, hcomp⟩ :=
    select M B L A N φ η P hA hN hφ hCanc hMixed

  -- Restrict the error test to the ordinary degree of its trajectory.
  obtain ⟨_, R', Y', e', E', _, _, _, _, _, _, q', F', hrestrict⟩ :=
    restrict Y E LR A q le_rfl (ambientLowerCentral Y) hA hq
  rcases hrestrict with ⟨_, _, _, _, _, _, _, _, _, he', hE', _, _, _, _, _, _, _, _, _,
    hF', hq', _⟩
  change FilteredNilmanifold R' (j + 1) at Y'
  obtain ⟨X, hcoord₁, hcoord₂, hAxes, hlower, hπ, E'', hLowerControl, hπlower⟩ :=
    InvObstructionProductModel.assemble P E' q' F' coord.1 coord.2 hA he' hE' hCmodel
  obtain ⟨hObs, hVert, hFreq, hscale, hFreq₀, hSwap⟩ :=
    characters X E'' hA hAxes (fun x y => (hπ x y).1) (fun x y => (hπ x y).2) hπlower
      (hLowerControl hF')

  have hLowerValue x : X.lowerObservable (QuotientGroup.mk (X.lowerPolynomial.eval x)) =
      q.eval x := (hlower x).trans (hq' x)
  have hp₁ x : X.project₁ (QuotientGroup.mk (X.polynomial.eval x)) =
      QuotientGroup.mk (P.trajectory.eval (fun i => (polarizedForms j true i).eval x)) := by
    rw [X.project₁_mk, X.polynomial_coordinates]
  have hp₂ x : X.project₂ (QuotientGroup.mk (X.polynomial.eval x)) =
      QuotientGroup.mk (P.trajectory.eval (fun i => (polarizedForms j false i).eval x)) := by
    rw [X.project₂_mk, X.polynomial_coordinates]
  have hp₃ x : X.lowerObservable (X.projectLower (QuotientGroup.mk (X.polynomial.eval x))) =
      q.eval x := by
    rw [X.projectLower_mk, X.polynomial_coordinates]
    exact hLowerValue x
  have hvalue x : X.observable (QuotientGroup.mk (X.polynomial.eval x)) =
      polarizedValue P coord x * q.eval x := by
    simp only [ObstructionModel.observable, polarizedValue, hp₁, hp₂, hp₃, hcoord₁, hcoord₂]

  have hMeanBudget : precision A C ≤ precision A Cbox :=
    one_div_le_one_div_of_le (Q_pos _ _) (Q_mono hA hCbox)
  have hHeight {ξ : X.top →ₗ[ℝ] ℝ}
      (hξ : InvVerticalSpec.FrequencyHeight X.topBasis (Q A Cchar) ξ) :
      InvVerticalSpec.FrequencyHeight X.topBasis (Q A C) ξ := by
    intro i
    obtain ⟨r, hr, hBound⟩ := hξ i
    exact ⟨r, hr, hBound.trans (Q_mono hA hCchar)⟩
  refine ⟨h, z, y₀, y₀', v, m, X, hpar, hz, hm,
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Q_pos _ _) (Q_mono hA hCbox)).trans hside,
    hoff, hsubset, hMeanBudget.trans hbox, ?_, observable_mono hA hCchar hObs,
    ?_, hVert, hHeight hFreq, hscale, hHeight hFreq₀, ?_⟩
  · intro x
    simpa only [hLowerValue, hcoord₁, hcoord₂, polarizedValue] using hval x
  · simpa only [LargeMean, hvalue] using hMeanBudget.trans hcomp
  · intro a b
    obtain ⟨hControl, hVertical, hEval⟩ := hSwap a b
    exact ⟨observable_mono hA hCchar hControl, hVertical, hEval⟩

open InvPolySpec

private def binomialWeight {r : ℕ} (v : Fin r → ℝ) (α β : Fin r → ℕ) : ℝ :=
  ∏ i, v i ^ (α i - β i) * (α i).choose (β i)

private theorem binomialWeight_eq_zero {r : ℕ} (v : Fin r → ℝ) {α β : Fin r → ℕ}
    (h : ¬ β ≤ α) : binomialWeight v α β = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi), Nat.cast_zero, mul_zero])

private theorem monomial_translate {r k : ℕ} (α : MultiIndex r k) (x v : Fin r → ℝ) :
    monomial α.val (x + v) =
      ∑ β : MultiIndex r k, monomial β.val x * binomialWeight v α.val β.val := by
  classical
  let S := Fintype.piFinset (fun i => Finset.range (α.val i + 1))
  have hS (β : Fin r → ℕ) : β ∈ S ↔ β ≤ α.val := by
    simp [S, Fintype.mem_piFinset, Pi.le_def, Finset.mem_range]
  have hdegree (β : Fin r → ℕ) (hβ : β ∈ S) : totalDegree β ≤ k :=
    (Finset.sum_le_sum (fun i _ => (hS β).mp hβ i)).trans α.property
  calc
    _ = ∑ β ∈ S, monomial β x * binomialWeight v α.val β := by
      simp only [monomial, Pi.add_apply, add_pow, Finset.prod_univ_sum, S, binomialWeight,
        Finset.prod_mul_distrib, mul_assoc]
    _ = ∑ β ∈ (Finset.univ : Finset (MultiIndex r k)).filter (fun β => β.val ≤ α.val),
        monomial β.val x * binomialWeight v α.val β.val := by
      refine Finset.sum_bij' (fun β hβ => ⟨β, hdegree β hβ⟩) (fun β _ => β.val)
        (fun β hβ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS β).mp hβ⟩)
        (fun β hβ => (hS _).mpr (Finset.mem_filter.mp hβ).2)
        (fun _ _ => rfl) (fun _ _ => Subtype.ext rfl) (fun _ _ => rfl)
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro β _ hβ
      rw [binomialWeight_eq_zero v (fun h => hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)),
        mul_zero]

/-- Translating the variables mixes higher log coefficients into lower layers. -/
private theorem translatePolynomial {G : NilpotentLieGroup.{a,b}} {r k : ℕ}
    {F : FilteredLieGroup G k} (p : AdaptedPolynomial F r) (v : Fin r → ℝ) :
    ∃ q : AdaptedPolynomial F r, ∀ x, q.eval x = p.eval (x + v) := by
  classical
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration G k F
  let coeff (β : MultiIndex r k) : G.Algebra :=
    ∑ α : MultiIndex r k, binomialWeight v α.val β.val • p.coefficient α
  have hcoeff (β : MultiIndex r k) : coeff β ∈ F.lieLayer (totalDegree β.val) := by
    rw [← (hL _).1]
    apply (L.layer _).toSubmodule.sum_mem
    intro α _
    by_cases h : β.val ≤ α.val
    · have hdeg : totalDegree β.val ≤ totalDegree α.val := Finset.sum_le_sum (fun i _ => h i)
      have hα := p.mem_layer α
      rw [← (hL _).1] at hα
      exact (L.layer _).toSubmodule.smul_mem _ (L.decreasing hdeg hα)
    · rw [binomialWeight_eq_zero v h, zero_smul]
      exact (L.layer _).zero_mem
  refine ⟨⟨coeff, hcoeff⟩, fun x => ?_⟩
  unfold AdaptedPolynomial.eval
  congr 1
  simp only [AdaptedPolynomial.logPolynomial, coeff, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_smul, monomial_translate]

/-- Reindex a box with first integer point `v` by `[1,m]^r` for central factorization.
The adapted polynomial on the translated cube has the same group and filtration,
and the mean uses the original observable on the original quotient. -/
theorem recenterBox {G : NilpotentLieGroup.{a,b}} {r k : ℕ}
    {Y : FilteredNilmanifold G k} (p : AdaptedPolynomial Y.toFilteredLieGroup r)
    (F : Y.Quotient → ℂ) (v : Fin r → ℤ) (m : ℕ) :
    ∃ q : AdaptedPolynomial Y.toFilteredLieGroup r,
      (∀ x, q.eval x = p.eval (x + fun i => (v i : ℝ) - 1)) ∧
      finiteAverage (Fintype.piFinset (fun _ : Fin r => Finset.Icc (1 : ℤ) (m : ℤ)))
        (fun x => F (QuotientGroup.mk (q.eval (fun i => (x i : ℝ))))) =
      finiteAverage (integerBox v m) (fun x => F (QuotientGroup.mk (p.eval (fun i => (x i : ℝ))))) := by
  obtain ⟨q, hq⟩ := translatePolynomial p (fun i => (v i : ℝ) - 1)
  refine ⟨q, hq, ?_⟩
  let e : (Fin r → ℤ) ≃ (Fin r → ℤ) := Equiv.addRight (fun i => v i - 1)
  unfold finiteAverage
  apply Finset.expect_equiv e
  · intro x
    simp only [integerBox, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_Ico]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · have hi := h i
      change v i ≤ x i + (v i - 1) ∧ x i + (v i - 1) < v i + (m : ℤ)
      omega
    · have hi := h i
      change v i ≤ x i + (v i - 1) ∧ x i + (v i - 1) < v i + (m : ℤ) at hi
      omega
  · intro x _
    have hcast : (fun i => (x i : ℝ)) + (fun i => (v i : ℝ) - 1) =
        (fun i => (e x i : ℝ)) := by
      funext i
      change (x i : ℝ) + ((v i : ℝ) - 1) = ((x i + (v i - 1) : ℤ) : ℝ)
      push_cast
      rfl
    rw [hq, hcast]

end

end LocalUniformity.InvObstruction
